"""Fail-closed tests for aevion_server.py (local verified runtime)."""

from __future__ import annotations

import hashlib
import json
import sqlite3
import subprocess
import sys
import threading
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

import aevion_server as server


def _write_adapter(base: Path, name: str = "adapter.safetensors", content: bytes = b"ADAPTER") -> str:
    path = base / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content)
    return hashlib.sha256(content).hexdigest()


def _manifest(base: Path, **overrides):
    sha = _write_adapter(base)
    data = {
        "cartridge_id": "tv-authority-ad",
        "domain": "authority",
        "base_model": "Qwen/Qwen3.5-0.8B",
        "adapter_path": "adapter.safetensors",
        "adapter_sha256": sha,
        "trainable_layers": [20, 21, 22, 23],
        "locked_layers": [18, 19],
        "locked_layer_jepa_drift": {"18": 0.0, "19": 0.0},
        "locked_layer_tensor_keys": 0,
    }
    data.update(overrides)
    return data


def test_strict_json_rejects_duplicates_and_nonfinite():
    assert server.json_loads_strict('{"a": 1}') == {"a": 1}
    with pytest.raises(server.StrictJsonError):
        server.json_loads_strict('{"a": 1, "a": 2}')
    with pytest.raises(server.StrictJsonError):
        server.json_loads_strict('{"x": NaN}')
    with pytest.raises(server.StrictJsonError):
        server.json_loads_strict('{"x": 1e999}')
    with pytest.raises(server.StrictJsonError):
        server.json_dumps_strict({"x": float("nan")})


def test_cartridge_admission_strict_zero_drift(tmp_path: Path):
    base = tmp_path / "cartridges"
    base.mkdir()
    valid = server.CartridgeRegistry.validate_manifest(_manifest(base), base_dir=base)
    assert valid.admitted is True
    assert valid.rejection_reasons == []

    bad_cases = [
        ({"locked_layer_jepa_drift": {"18": float("nan"), "19": 0.0}}, "NONZERO_OR_INVALID_LOCKED_LAYER_DRIFT:18"),
        ({"locked_layer_jepa_drift": {"18": 0.0}}, "JEPA_DRIFT_LAYER_KEYS_MISMATCH"),
        ({"locked_layer_jepa_drift": {"18": 0.0, "19": 0.0, "20": 0.0}}, "JEPA_DRIFT_LAYER_KEYS_MISMATCH"),
        ({"locked_layer_jepa_drift": {"18": 0.012, "19": 0.0}}, "NONZERO_OR_INVALID_LOCKED_LAYER_DRIFT:18"),
        ({"locked_layer_tensor_keys": 1}, "LOCKED_LAYER_TENSOR_KEYS_NONZERO"),
        ({"locked_layer_tensor_keys": True}, "LOCKED_LAYER_TENSOR_KEYS_NONZERO"),
        ({"trainable_layers": [18, 20]}, "UPSTREAM_OR_LOCKED_LAYER_MODIFICATION"),
        ({"trainable_layers": []}, "INVALID_TRAINABLE_LAYERS"),
        ({"trainable_layers": [20, 20]}, "INVALID_TRAINABLE_LAYERS"),
        ({"adapter_path": "../adapter.safetensors"}, "ADAPTER_PATH_ESCAPE"),
        ({"adapter_path": "sub/adapter.safetensors"}, "ADAPTER_PATH_ESCAPE"),
        ({"adapter_sha256": "A" * 64}, "INVALID_ADAPTER_SHA256_FORMAT"),
        ({"adapter_sha256": "0" * 64}, "ADAPTER_SHA256_MISMATCH"),
        ({"cartridge_id": "bad id"}, "MISSING_OR_INVALID_CARTRIDGE_ID"),
    ]
    for overrides, expected in bad_cases:
        manifest = server.CartridgeRegistry.validate_manifest(_manifest(base, **overrides), base_dir=base)
        assert manifest.admitted is False, overrides
        assert any(expected in reason for reason in manifest.rejection_reasons), (overrides, manifest.rejection_reasons)

    no_base = server.CartridgeRegistry.validate_manifest(_manifest(base), base_dir=None)
    assert no_base.admitted is False
    assert "BASE_DIR_REQUIRED_FOR_ADAPTER_HASH" in no_base.rejection_reasons

    symlink = base / "link.safetensors"
    try:
        symlink.symlink_to(base / "adapter.safetensors")
    except OSError:
        symlink = None
    if symlink is not None:
        manifest = server.CartridgeRegistry.validate_manifest(
            _manifest(base, adapter_path="link.safetensors", adapter_sha256=_manifest(base)["adapter_sha256"]),
            base_dir=base,
        )
        assert manifest.admitted is False
        assert any("ADAPTER_PATH_ESCAPE" in r or "ADAPTER_FILE_MISSING_OR_SYMLINK" in r for r in manifest.rejection_reasons)


def test_registry_duplicate_ids_and_malformed_manifests_fail_closed(tmp_path: Path):
    base = tmp_path / "cartridges"
    base.mkdir()
    valid = _manifest(base)
    (base / "valid.json").write_text(json.dumps(valid), encoding="utf-8")
    duplicate = dict(valid)
    duplicate["adapter_sha256"] = "0" * 64
    (base / "z_duplicate.json").write_text(json.dumps(duplicate), encoding="utf-8")
    (base / "broken.json").write_text("{not-json", encoding="utf-8")
    (base / "nan.json").write_text('{"cartridge_id":"x","x":NaN}', encoding="utf-8")
    registry = server.CartridgeRegistry(base)
    assert sorted(registry.cartridges) == ["tv-authority-ad"]
    assert "tv-authority-ad" in registry.rejected
    assert "DUPLICATE_CARTRIDGE_ID" in registry.rejected["tv-authority-ad"].rejection_reasons
    assert "broken" in registry.rejected
    assert "nan" in registry.rejected
    assert any((base / "valid.json").is_file() for _ in [0])
    snap = registry.snapshot()
    assert len(snap["admitted"]) == 1
    assert len(snap["rejected"]) == 3


def test_receipt_ledger_chain_tamper_and_validation(tmp_path: Path):
    ledger_path = tmp_path / "receipts.sqlite"
    ledger = server.ReceiptLedger(ledger_path)
    assert ledger.verify_chain() == (True, 0)
    receipt = ledger.append(
        endpoint="/v1/test",
        model="mock",
        cartridge_id="default",
        verdict="EVIDENCE_READY",
        request_bytes=b'{"a":1}',
        response_bytes=b'{"ok":true}',
        details={"note": "ok"},
    )
    assert receipt["authority"] == "NONE" and receipt["promotion"] == "HOLD"
    assert ledger.verify_chain() == (True, 1)
    with pytest.raises(ValueError):
        ledger.append(
            endpoint="/v1/test",
            model="mock",
            cartridge_id="default",
            verdict="EVIDENCE_READY",
            request_bytes=b"{}",
            response_bytes=b"{}",
            details={"x": float("nan")},
        )
    with pytest.raises(ValueError):
        ledger.recent(10000)
    with contextlib_closing_db(ledger_path) as conn:
        conn.execute("UPDATE receipts SET details_json = ? WHERE seq = 1", ('{"tampered":true}',))
        conn.commit()
    assert ledger.verify_chain()[0] is False
    with pytest.raises(ValueError):
        ledger.append(
            endpoint="/v1/test",
            model="mock",
            cartridge_id="default",
            verdict="EVIDENCE_READY",
            request_bytes=b"{}",
            response_bytes=b"{}",
            details={},
        )


def contextlib_closing_db(path: Path):
    import contextlib

    return contextlib.closing(sqlite3.connect(str(path)))


def test_adaptive_sampling_fail_closed():
    payload = {
        "messages": [{"role": "user", "content": "Check PIC S9(7)V99 COMP-3 layout"}],
    }
    adapted, meta = server.adapt_sampling_for_proposer(payload)
    assert adapted["presence_penalty"] == 0.0
    assert meta["sampling_policy_reason"] == "exact_token_or_tool_lock"
    assert payload.get("presence_penalty") is None

    planning, meta2 = server.adapt_sampling_for_proposer(
        {"messages": [{"role": "user", "content": "Plan next week"}]}
    )
    assert planning["presence_penalty"] == 1.5
    assert meta2["sampling_policy_reason"] == "open_planning_default"

    supplied, meta3 = server.adapt_sampling_for_proposer(
        {"messages": [{"role": "user", "content": "Plan"}], "presence_penalty": 0.25}
    )
    assert supplied["presence_penalty"] == 0.25
    assert meta3["sampling_policy_reason"] == "caller_supplied"

    with pytest.raises(ValueError):
        server.adapt_sampling_for_proposer({"messages": "not-a-list"})
    with pytest.raises(ValueError):
        server.adapt_sampling_for_proposer({"messages": [{"role": "user", "content": "x"}], "tools": {}})
    with pytest.raises(ValueError):
        server.adapt_sampling_for_proposer(
            {"messages": [{"role": "user", "content": "x"}], "presence_penalty": float("nan")}
        )


def test_tool_call_gate_blocks_malformed_and_unsafe_calls():
    safe = {
        "choices": [{"message": {"role": "assistant", "content": "ok"}}]
    }
    assert server.inspect_tool_calls_fail_closed(safe) == ("EVIDENCE_READY", [])
    assert server.inspect_tool_calls_fail_closed(None)[0] == "FAIL"
    assert server.inspect_tool_calls_fail_closed({})[0] == "FAIL"
    assert server.inspect_tool_calls_fail_closed({"choices": []})[0] == "FAIL"
    assert server.inspect_tool_calls_fail_closed({"choices": ["bad"]})[0] == "FAIL"
    assert server.inspect_tool_calls_fail_closed(
        {"choices": [{"message": {"tool_calls": "bad"}}]}
    )[0] == "FAIL"
    assert server.inspect_tool_calls_fail_closed(
        {"choices": [{"message": {"tool_calls": [{"function": {"name": "bad name", "arguments": "{}"}}]}}]}
    )[0] == "FAIL"

    def call(arguments):
        return {
            "choices": [
                {
                    "message": {
                        "tool_calls": [
                            {"function": {"name": "read_file", "arguments": arguments}}
                        ]
                    }
                }
            ]
        }

    for arguments, expected in [
        ('{"path":"../../etc/passwd"}', "PATH_TRAVERSAL_BLOCKED"),
        ('{"path":"%2e%2e%2fetc%2fpasswd"}', "PATH_TRAVERSAL_BLOCKED"),
        ('{"command":"echo; rm -rf /"}', "SHELL_INJECTION_BLOCKED"),
        ('{"url":"http://169.254.169.254/latest/meta-data"}', "SSRF_METADATA_BLOCKED"),
        ('{"url":"http://127.0.0.1:8080/secret"}', "SSRF_INTERNAL_HOST_BLOCKED"),
        ('{"url":"http://10.0.0.1/secret"}', "SSRF_INTERNAL_HOST_BLOCKED"),
        ('{"url":"http://metadata.google.internal/"}', "SSRF_METADATA_BLOCKED"),
        ('{"path": NaN}', "MALFORMED_TOOL_ARGUMENTS"),
        ('not-json', "MALFORMED_TOOL_ARGUMENTS"),
        ('{"path": 123}', None),
    ]:
        verdict, violations = server.inspect_tool_calls_fail_closed(call(arguments))
        if expected is None:
            assert verdict == "EVIDENCE_READY", (arguments, violations)
        else:
            assert verdict == "FAIL", (arguments, verdict)
            assert any(expected in item for item in violations), (arguments, violations)

    legacy = {
        "choices": [
            {
                "message": {
                    "function_call": {
                        "name": "read_file",
                        "arguments": '{"path":"../../etc/passwd"}',
                    }
                }
            }
        ]
    }
    assert server.inspect_tool_calls_fail_closed(legacy)[0] == "FAIL"
    nonfinite_dict = {
        "choices": [
            {
                "message": {
                    "tool_calls": [
                        {
                            "function": {
                                "name": "read_file",
                                "arguments": {"path": "ok", "value": float("nan")},
                            }
                        }
                    ]
                }
            }
        ]
    }
    verdict, violations = server.inspect_tool_calls_fail_closed(nonfinite_dict)
    assert verdict == "FAIL"
    assert any("MALFORMED_TOOL_ARGUMENTS" in item for item in violations)


def test_verifier_plugin_dispatch_fail_closed(monkeypatch):
    verdict, details = server.run_verifier_plugin("unknown", ["x"])
    assert verdict == "FAIL"
    assert "UNKNOWN_PLUGIN" in details["error"]

    for plugin, args in [
        ("cobol-cert", ["a.cpy", "--receipt", "out.json"]),
        ("cobol-cert", ["../secret.cpy"]),
        ("cobol-cert", ["a.cpy", "--records", "x;rm -rf /"]),
        ("pqc-cert", []),
        ("pqc-cert", ["--param-set", "ML-KEM-512", "--emit-lean", "out.lean"]),
        ("pqc-cert", ["--param-set", "ML-KEM-512", "extra"]),
    ]:
        verdict, details = server.run_verifier_plugin(plugin, args)
        assert verdict == "FAIL", (plugin, args, details)

    calls = []

    class FakeCompleted:
        def __init__(self, returncode, stdout):
            self.returncode = returncode
            self.stdout = stdout
            self.stderr = ""

    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        return FakeCompleted(0, json.dumps({"verdict": "EVIDENCE_READY", "authority": "NONE", "promotion": "HOLD"}))

    monkeypatch.setattr(server.shutil, "which", lambda name: None)
    monkeypatch.setattr(server.subprocess, "run", fake_run)
    assert server.run_verifier_plugin("cobol-cert", ["a.cpy"])[0] == "EVIDENCE_READY"
    assert calls[-1] == [
        sys.executable,
        "-m",
        "aevion_cobol_cert.cli",
        "verify",
        "a.cpy",
    ]
    monkeypatch.setattr(server.shutil, "which", lambda name: "/usr/local/bin/" + name)
    assert server.run_verifier_plugin("pqc-cert", ["--param-set", "ML-KEM-512"])[0] == "EVIDENCE_READY"
    assert calls[-1] == [
        "/usr/local/bin/aevion-pqc-cert",
        "verify",
        "--param-set",
        "ML-KEM-512",
    ]
    monkeypatch.setattr(server.shutil, "which", lambda name: None)
    monkeypatch.setattr(server.subprocess, "run", lambda *a, **k: FakeCompleted(0, json.dumps({"verdict": "CERTIFIED"})))
    assert server.run_verifier_plugin("cobol-cert", ["a.cpy"])[0] == "FAIL"
    monkeypatch.setattr(server.subprocess, "run", lambda *a, **k: (_ for _ in ()).throw(FileNotFoundError()))
    assert server.run_verifier_plugin("cobol-cert", ["a.cpy"])[0] == "HOLD"
    monkeypatch.setattr(server.subprocess, "run", lambda *a, **k: (_ for _ in ()).throw(subprocess.TimeoutExpired("x", 1)))
    assert server.run_verifier_plugin("cobol-cert", ["a.cpy"])[0] == "FAIL"


def test_real_plugin_module_dispatch_fails_closed(monkeypatch):
    monkeypatch.setattr(server.shutil, "which", lambda name: None)
    verdict, details = server.run_verifier_plugin("cobol-cert", ["definitely-missing-copybook.cpy"])
    assert verdict == "FAIL"
    assert details["returncode"] != 0
    verdict_pqc, details_pqc = server.run_verifier_plugin(
        "pqc-cert", ["--param-set", "ML-KEM-999"]
    )
    assert verdict_pqc == "FAIL"
    assert details_pqc["returncode"] != 0


def test_http_gateway_end_to_end_and_fail_closed(tmp_path: Path, monkeypatch):
    base = tmp_path / "cartridges"
    base.mkdir()
    (base / "tv.json").write_text(json.dumps(_manifest(base)), encoding="utf-8")
    registry = server.CartridgeRegistry(base)
    assert "tv-authority-ad" in registry.cartridges

    class MockUpstream(BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            req = json.loads(self.rfile.read(length).decode("utf-8"))
            if "MALICIOUS" in req["messages"][-1]["content"]:
                response = {
                    "choices": [
                        {
                            "message": {
                                "tool_calls": [
                                    {
                                        "function": {
                                            "name": "read_file",
                                            "arguments": '{"path":"../../etc/passwd"}',
                                        }
                                    }
                                ]
                            }
                        }
                    ]
                }
            else:
                response = {"choices": [{"message": {"content": "ok"}}]}
            raw = json.dumps(response).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

    upstream = ThreadingHTTPServer(("127.0.0.1", 0), MockUpstream)
    threading.Thread(target=upstream.serve_forever, daemon=True).start()
    ledger = server.ReceiptLedger(tmp_path / "receipts.sqlite")
    state = server.AevionRuntimeState(
        f"http://127.0.0.1:{upstream.server_address[1]}/v1",
        registry,
        ledger,
    )
    httpd = ThreadingHTTPServer(("127.0.0.1", 0), server.make_handler(state))
    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    port = httpd.server_address[1]

    def post_raw(path: str, raw: bytes, headers=None):
        request = urllib.request.Request(
            f"http://127.0.0.1:{port}{path}",
            data=raw,
            headers={"Content-Type": "application/json", **(headers or {})},
            method="POST",
        )
        try:
            with urllib.request.urlopen(request, timeout=10) as response:
                return response.status, json.loads(response.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            return exc.code, json.loads(exc.read().decode("utf-8"))

    try:
        code, body = post_raw(
            "/v1/chat/completions",
            json.dumps(
                {
                    "model": "loyal",
                    "cartridge_id": "tv-authority-ad",
                    "messages": [{"role": "user", "content": "Check PIC S9(7)V99 COMP-3"}],
                }
            ).encode("utf-8"),
        )
        assert code == 200 and body["aevion"]["verdict"] == "EVIDENCE_READY"
        code, body = post_raw(
            "/v1/chat/completions",
            json.dumps(
                {
                    "model": "loyal",
                    "cartridge_id": "tv-authority-ad",
                    "messages": [{"role": "user", "content": "MALICIOUS"}],
                }
            ).encode("utf-8"),
        )
        assert code == 403 and body["verdict"] == "FAIL"
        code, body = post_raw(
            "/v1/chat/completions",
            json.dumps(
                {
                    "model": "loyal",
                    "cartridge_id": "tv-poisoned",
                    "messages": [{"role": "user", "content": "hi"}],
                }
            ).encode("utf-8"),
        )
        assert code == 403 and body["error"] == "CARTRIDGE_NOT_ADMITTED"
        code, body = post_raw(
            "/v1/chat/completions",
            b'{"messages":[],"messages":[]}',
        )
        assert code == 400
        code, body = post_raw(
            "/v1/chat/completions",
            b'{"messages":[],"presence_penalty":NaN}',
        )
        assert code == 400
        code, body = post_raw(
            "/v1/chat/completions",
            json.dumps(
                {
                    "model": "loyal",
                    "messages": [{"role": "user", "content": "x"}],
                    "presence_penalty": 999,
                }
            ).encode("utf-8"),
        )
        assert code == 400
        with urllib.request.urlopen(f"http://127.0.0.1:{port}/health", timeout=10) as response:
            health = json.loads(response.read().decode("utf-8"))
            assert response.status == 200
            assert health["receipt_chain_ok"] is True
        ok, count = ledger.verify_chain()
        assert ok is True and count == 3

        monkeypatch.setattr(
            server,
            "run_verifier_plugin",
            lambda plugin, args, timeout_sec=120: (
                "EVIDENCE_READY",
                {"command": [plugin, *args], "returncode": 0},
            ),
        )
        code, body = post_raw("/v1/verify", json.dumps({"plugin": "cobol-cert", "args": ["a.cpy"]}).encode("utf-8"))
        assert code == 200 and body["verdict"] == "EVIDENCE_READY"
        assert ledger.verify_chain() == (True, 4)
        with pytest.raises(ValueError):
            server.AevionRuntimeState("http://example.com/v1", registry, ledger)
        with pytest.raises(ValueError):
            server.AevionRuntimeState("http://127.0.0.1:8080/v1", registry, ledger, planning_penalty=float("nan"))
    finally:
        httpd.shutdown()
        httpd.server_close()
        upstream.shutdown()
        upstream.server_close()


def test_builtin_selftest_passes():
    assert server.run_selftest() == 0
