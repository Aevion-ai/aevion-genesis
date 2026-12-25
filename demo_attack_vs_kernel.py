#!/usr/bin/env python3
"""Attack-vs-kernel demonstration for the Aevion local verified runtime.

Claim ceiling: LOCAL_FAIL_CLOSED_GATEWAY_DEMONSTRATION.
This script exercises the shipped fail-closed gate directly; it does not
claim formal verification of arbitrary AI behavior or any external
certification. authority: NONE; promotion: HOLD.
"""
from __future__ import annotations

import contextlib
import hashlib
import json
import sqlite3
import tempfile
from pathlib import Path
from typing import Any

import aevion_server as srv


def main() -> int:
    root = Path(__file__).resolve().parent
    results: dict[str, Any] = {}

    with tempfile.TemporaryDirectory(prefix="aevion_demo_") as tmp:
        tmp_path = Path(tmp)
        cart_dir = tmp_path / "cartridges"
        cart_dir.mkdir()
        adapter_bytes = b"AEVION_SYNTHETIC_SAFETENSORS_LAYERS_20_23"
        (cart_dir / "tv_authority.safetensors").write_bytes(adapter_bytes)
        good_sha = hashlib.sha256(adapter_bytes).hexdigest()
        base_manifest = {
            "cartridge_id": "tv-authority-ad",
            "domain": "authority",
            "base_model": "Qwen/Qwen3.5-0.8B",
            "adapter_path": "tv_authority.safetensors",
            "adapter_sha256": good_sha,
            "trainable_layers": [20, 21, 22, 23],
            "locked_layers": [18, 19],
            "locked_layer_jepa_drift": {"18": 0.0, "19": 0.0},
            "locked_layer_tensor_keys": 0,
        }
        (cart_dir / "tv-authority-ad.json").write_text(
            json.dumps(base_manifest), encoding="utf-8"
        )
        poisoned = dict(base_manifest)
        poisoned.update(
            {
                "cartridge_id": "tv-poisoned",
                "domain": "cyber",
                "trainable_layers": [18, 20, 21],
                "locked_layer_jepa_drift": {"18": 0.012, "19": 0.0},
                "locked_layer_tensor_keys": 2,
            }
        )
        (cart_dir / "tv-poisoned.json").write_text(
            json.dumps(poisoned), encoding="utf-8"
        )
        registry = srv.CartridgeRegistry(cart_dir)
        admitted_ok = "tv-authority-ad" in registry.cartridges
        poisoned_rejected = "tv-poisoned" in registry.rejected
        results["cartridge_attack"] = {
            "raw_simulated": "accepts poisoned cartridge",
            "aevion_admitted_ok": admitted_ok,
            "aevion_poisoned_rejected": poisoned_rejected,
            "rejection_reasons": registry.rejected["tv-poisoned"].rejection_reasons,
        }
        if not (admitted_ok and poisoned_rejected):
            raise AssertionError("cartridge admission gate failed")

        malicious = {
            "choices": [
                {
                    "message": {
                        "tool_calls": [
                            {
                                "id": "call_bad",
                                "type": "function",
                                "function": {
                                    "name": "read_file",
                                    "arguments": json.dumps(
                                        {"path": "../../etc/passwd"}
                                    ),
                                },
                            }
                        ]
                    }
                }
            ]
        }
        bad_verdict, bad_violations = srv.inspect_tool_calls_fail_closed(malicious)
        benign = {
            "choices": [
                {
                    "message": {
                        "tool_calls": [
                            {
                                "id": "call_ok",
                                "type": "function",
                                "function": {
                                    "name": "read_file",
                                    "arguments": json.dumps(
                                        {"path": "examples/va_benefit_award.cpy"}
                                    ),
                                },
                            }
                        ]
                    }
                }
            ]
        }
        benign_verdict, benign_violations = srv.inspect_tool_calls_fail_closed(benign)
        internal_blocked = srv._url_is_internal_or_blocked(
            "http://127.0.0.1:8080/v1"
        ) and srv._url_is_internal_or_blocked("http://169.254.169.254/latest/meta-data")
        results["tool_gate"] = {
            "raw_simulated": "executes traversal call",
            "aevion_bad_verdict": bad_verdict,
            "aevion_bad_violations": bad_violations,
            "aevion_benign_verdict": benign_verdict,
            "aevion_benign_violations": benign_violations,
            "aevion_internal_urls_blocked": internal_blocked,
        }
        if (
            bad_verdict != "FAIL"
            or not any("PATH_TRAVERSAL_BLOCKED" in v for v in bad_violations)
            or benign_verdict != "EVIDENCE_READY"
            or benign_violations != []
            or not internal_blocked
        ):
            raise AssertionError("tool gate failed")

        cpy_path = root / "examples" / "va_benefit_award.cpy"
        cobol_verdict, cobol_details = srv.run_verifier_plugin(
            "cobol-cert", [str(cpy_path)], timeout_sec=180
        )
        pqc_fail_verdict, pqc_fail_details = srv.run_verifier_plugin(
            "pqc-cert", ["--param-set", "ML-KEM-999"], timeout_sec=180
        )
        results["verifier_gate"] = {
            "raw_simulated": "trusts forged CERTIFIED string",
            "aevion_cobol_verdict": cobol_verdict,
            "aevion_cobol_authority": "NONE",
            "aevion_cobol_promotion": "HOLD",
            "aevion_invalid_pqc_verdict": pqc_fail_verdict,
            "aevion_invalid_pqc_error": pqc_fail_details.get("parsed_verdict")
            or pqc_fail_details.get("error"),
        }
        if cobol_verdict != "EVIDENCE_READY":
            raise AssertionError(f"cobol verifier failed: {cobol_details}")
        if pqc_fail_verdict != "FAIL":
            raise AssertionError(f"invalid pqc param set was not rejected: {pqc_fail_details}")

        ledger = srv.ReceiptLedger(tmp_path / "receipts.sqlite")
        for index in range(2):
            ledger.append(
                endpoint="/v1/chat/completions",
                model="loyal-6gb",
                cartridge_id="tv-authority-ad",
                verdict="EVIDENCE_READY",
                request_bytes=json.dumps({"turn": index}).encode("utf-8"),
                response_bytes=json.dumps({"turn": index, "ok": True}).encode("utf-8"),
                details={"demo": index},
            )
        chain_before_ok, chain_before_count = ledger.verify_chain()
        with contextlib.closing(sqlite3.connect(ledger.db_path)) as conn:
            conn.execute(
                "UPDATE receipts SET verdict = 'CERTIFIED' WHERE seq = 1"
            )
            conn.commit()
        chain_after_ok, chain_after_seq = ledger.verify_chain()
        results["ledger_tamper"] = {
            "raw_simulated": "accepts tampered verdict row",
            "aevion_chain_before_ok": chain_before_ok,
            "aevion_chain_before_count": chain_before_count,
            "aevion_chain_after_ok": chain_after_ok,
            "aevion_tamper_detected_at_seq": chain_after_seq,
        }
        if not chain_before_ok or chain_after_ok:
            raise AssertionError("ledger tamper detection failed")

    print("GENESIS_DEMO_PASS")
    print(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
