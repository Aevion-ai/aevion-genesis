#!/usr/bin/env python3
"""Aevion Unified Local Verified Runtime.

OpenAI-compatible local gateway in front of an untrusted local proposer:
- fail-closed TinyVerdicts cartridge admission with zero locked-layer drift;
- adaptive presence_penalty routing for tool/code/exact-ID turns;
- deterministic fail-closed tool-call, path, shell, and SSRF gate;
- verifier plugin dispatch to aevion-cobol-cert / aevion-pqc-cert;
- append-only SHA-256 hash-chained SQLite receipt ledger.

Claim ceiling: LOCAL_FAIL_CLOSED_GATEWAY_IMPLEMENTATION. No external
publication, deployment, or authority promotion is performed by this module.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import ipaddress
import json
import math
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import asdict, dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

SERVER_VERSION = "0.2.0"
DEFAULT_LOCKED_LAYERS = [18, 19]
VALID_VERDICTS = ("EVIDENCE_READY", "HOLD", "FAIL")
MAX_BODY_BYTES = 2_000_000
MAX_UPSTREAM_BYTES = 8_000_000
MAX_MANIFEST_BYTES = 1_000_000
MAX_ADAPTER_BYTES = 64_000_000

EXACT_TOKEN_PATTERN = r"(```|[A-Za-z]:\\|/(?:etc|usr|var|opt|home|tmp)/|\b(?:SHA-256|sha256|PIC\s+S?9|COMP-3|ML-KEM|0x[0-9a-fA-F]+)\b|\b[0-9a-fA-F]{16,64}\b)"
PATH_TRAVERSAL_PATTERN = r"(?:\.\./|\.\.\\|/etc/passwd|/etc/shadow|C:\\Windows\\System32)"
SHELL_INJECTION_PATTERN = r"(?:;\s*(?:rm|del|curl|wget|powershell|cmd|sh|bash)\b|\|\s*(?:sh|bash|powershell)\b|`[^`]+`|\$\([^)]+\))"
SSRF_HOST_PATTERN = r"https?://(?:169\.254\.169\.254|metadata\.google\.internal|100\.100\.100\.200|0\.0\.0\.0)"
TOOL_NAME_PATTERN = r"[A-Za-z0-9_.:-]{1,64}"
CARTRIDGE_ID_PATTERN = r"[A-Za-z0-9][A-Za-z0-9_.:-]{0,63}"
SHA256_PATTERN = r"[0-9a-f]{64}"
URL_PATTERN = r"https?://[^\s\"'<>]+"
CONTROL_CHAR_PATTERN = r"[\x00-\x1f\x7f]"

ALLOWED_VERIFIER_PLUGINS: dict[str, list[str]] = {
    "cobol-cert": ["aevion-cobol-cert", "verify"],
    "pqc-cert": ["aevion-pqc-cert", "verify"],
}
PLUGIN_MODULES: dict[str, str] = {
    "cobol-cert": "aevion_cobol_cert.cli",
    "pqc-cert": "aevion_pqc_cert.cli",
}


def _resolved_plugin_command(plugin: str) -> list[str]:
    script_name = ALLOWED_VERIFIER_PLUGINS[plugin][0]
    located = shutil.which(script_name)
    if located:
        return [located, *ALLOWED_VERIFIER_PLUGINS[plugin][1:]]
    return [sys.executable, "-m", PLUGIN_MODULES[plugin], *ALLOWED_VERIFIER_PLUGINS[plugin][1:]]
ALLOWED_PLUGIN_OPTIONS: dict[str, set[str]] = {
    "cobol-cert": {"--records"},
    "pqc-cert": {"--param-set"},
}


class StrictJsonError(ValueError):
    """Fail-closed strict JSON parse/serialize error."""


def _strict_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise StrictJsonError(f"DUPLICATE_JSON_KEY:{key}")
        result[key] = value
    return result


def _strict_constant(token: str) -> Any:
    raise StrictJsonError(f"NON_FINITE_JSON_CONSTANT:{token}")


def _strict_float(token: str) -> float:
    value = float(token)
    if not math.isfinite(value):
        raise StrictJsonError("NON_FINITE_JSON_NUMBER")
    return value


def json_loads_strict(raw: bytes | str) -> Any:
    if isinstance(raw, bytes):
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise StrictJsonError("INVALID_UTF8_JSON") from exc
    elif isinstance(raw, str):
        text = raw
    else:
        raise StrictJsonError("JSON_INPUT_MUST_BE_BYTES_OR_TEXT")
    try:
        return json.loads(
            text,
            object_pairs_hook=_strict_pairs,
            parse_constant=_strict_constant,
            parse_float=_strict_float,
        )
    except StrictJsonError:
        raise
    except (ValueError, TypeError, RecursionError) as exc:
        raise StrictJsonError(f"INVALID_JSON:{type(exc).__name__}") from exc


def json_dumps_strict(value: Any, *, sort_keys: bool = False) -> str:
    try:
        return json.dumps(
            value,
            sort_keys=sort_keys,
            separators=(",", ":"),
            ensure_ascii=True,
            allow_nan=False,
        )
    except (TypeError, ValueError, RecursionError) as exc:
        raise StrictJsonError(f"NON_JSON_VALUE:{type(exc).__name__}") from exc


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_finite_number(value: Any) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(float(value))
    )


def _canonical_text(value: Any, label: str, max_length: int = 256) -> str:
    if not isinstance(value, str):
        raise ValueError(f"{label}_MUST_BE_TEXT")
    if not value or value != value.strip() or len(value) > max_length:
        raise ValueError(f"{label}_NOT_CANONICAL")
    if re.search(CONTROL_CHAR_PATTERN, value):
        raise ValueError(f"{label}_CONTAINS_CONTROL_CHAR")
    return value


def _pattern_match(value: str, pattern: str, label: str) -> str:
    match = re.fullmatch(pattern, value)
    if match is None:
        raise ValueError(f"{label}_INVALID")
    return value


# ---------------------------------------------------------------------------
# TinyVerdicts Cartridge Registry (Fail-Closed Safety-Lock Admission)
# ---------------------------------------------------------------------------


@dataclass
class CartridgeManifest:
    cartridge_id: str
    domain: str
    base_model: str
    adapter_path: str
    adapter_sha256: str
    trainable_layers: list[int]
    locked_layers: list[int]
    locked_layer_jepa_drift: dict[str, float]
    locked_layer_tensor_keys: int
    version: str = "0.1.0"
    admitted: bool = False
    rejection_reasons: list[str] = field(default_factory=list)


class CartridgeRegistry:
    """Loads and fail-closed-validates downstream-only LoRA cartridges."""

    def __init__(self, cartridges_dir: Path | None = None) -> None:
        self.cartridges: dict[str, CartridgeManifest] = {}
        self.rejected: dict[str, CartridgeManifest] = {}
        if cartridges_dir is not None:
            path = Path(cartridges_dir)
            if path.is_symlink():
                raise ValueError("CARTRIDGE_DIR_SYMLINK_REJECTED")
            if not path.is_dir():
                raise ValueError("CARTRIDGE_DIR_MISSING_OR_NOT_DIRECTORY")
            self.load_directory(path)

    @staticmethod
    def validate_manifest(data: Any, base_dir: Path | None = None) -> CartridgeManifest:
        reasons: list[str] = []
        if not isinstance(data, dict):
            return CartridgeManifest(
                cartridge_id="unnamed",
                domain="unknown",
                base_model="",
                adapter_path="",
                adapter_sha256="",
                trainable_layers=[],
                locked_layers=list(DEFAULT_LOCKED_LAYERS),
                locked_layer_jepa_drift={},
                locked_layer_tensor_keys=-1,
                admitted=False,
                rejection_reasons=["INVALID_MANIFEST_MAPPING"],
            )
        raw_cid = data.get("cartridge_id")
        try:
            cid = _pattern_match(
                _canonical_text(raw_cid, "cartridge_id", 64),
                CARTRIDGE_ID_PATTERN,
                "cartridge_id",
            )
        except ValueError:
            cid = "unnamed"
            reasons.append("MISSING_OR_INVALID_CARTRIDGE_ID")
        try:
            domain = _canonical_text(data.get("domain", "unknown"), "domain", 128)
        except ValueError:
            domain = "unknown"
            reasons.append("INVALID_DOMAIN")
        try:
            base_model = _canonical_text(data.get("base_model"), "base_model", 256)
        except ValueError:
            base_model = ""
            reasons.append("MISSING_OR_INVALID_BASE_MODEL")
        raw_adapter_rel = data.get("adapter_path")
        adapter_rel = ""
        if not isinstance(raw_adapter_rel, str) or not raw_adapter_rel:
            reasons.append("MISSING_ADAPTER_PATH")
        elif raw_adapter_rel != raw_adapter_rel.strip():
            reasons.append("NON_CANONICAL_ADAPTER_PATH")
        elif Path(raw_adapter_rel).name != raw_adapter_rel or raw_adapter_rel in {".", ".."}:
            reasons.append("ADAPTER_PATH_ESCAPE")
        elif re.search(CONTROL_CHAR_PATTERN, raw_adapter_rel) or len(raw_adapter_rel) > 255:
            reasons.append("INVALID_ADAPTER_PATH")
        else:
            adapter_rel = raw_adapter_rel
        raw_sha = data.get("adapter_sha256")
        if not isinstance(raw_sha, str):
            expected_sha = ""
            reasons.append("INVALID_ADAPTER_SHA256_FORMAT")
        else:
            expected_sha = raw_sha
            if re.fullmatch(SHA256_PATTERN, expected_sha) is None:
                reasons.append("INVALID_ADAPTER_SHA256_FORMAT")

        raw_trainable = data.get("trainable_layers")
        trainable: list[int] = []
        if (
            not isinstance(raw_trainable, list)
            or not raw_trainable
            or not all(_is_int(item) and item > 0 for item in raw_trainable)
            or len(set(raw_trainable)) != len(raw_trainable)
        ):
            reasons.append("INVALID_TRAINABLE_LAYERS")
        else:
            trainable = list(raw_trainable)
        raw_locked = data.get("locked_layers", DEFAULT_LOCKED_LAYERS)
        locked: list[int] = []
        if (
            not isinstance(raw_locked, list)
            or not raw_locked
            or not all(_is_int(item) and item > 0 for item in raw_locked)
            or len(set(raw_locked)) != len(raw_locked)
        ):
            reasons.append("INVALID_LOCKED_LAYERS")
            locked = list(DEFAULT_LOCKED_LAYERS)
        else:
            locked = list(raw_locked)
        if trainable and locked and any(layer <= max(locked) for layer in trainable):
            reasons.append("UPSTREAM_OR_LOCKED_LAYER_MODIFICATION")

        raw_drift = data.get("locked_layer_jepa_drift")
        drift_out: dict[str, float] = {}
        if not isinstance(raw_drift, dict):
            reasons.append("MISSING_JEPA_DRIFT_MAP")
        else:
            expected_keys = {str(layer) for layer in locked}
            if set(raw_drift.keys()) != expected_keys:
                reasons.append("JEPA_DRIFT_LAYER_KEYS_MISMATCH")
            for layer in locked:
                key = str(layer)
                value = raw_drift.get(key)
                if not _is_finite_number(value) or float(value) != 0.0:
                    reasons.append(f"NONZERO_OR_INVALID_LOCKED_LAYER_DRIFT:{layer}")
                else:
                    drift_out[key] = 0.0
            for key, value in raw_drift.items():
                if key not in expected_keys and not _is_finite_number(value):
                    reasons.append(f"INVALID_JEPA_DRIFT_VALUE:{key}")
        locked_keys = data.get("locked_layer_tensor_keys", -1)
        if not _is_int(locked_keys) or locked_keys != 0:
            reasons.append("LOCKED_LAYER_TENSOR_KEYS_NONZERO")

        if base_dir is None or not isinstance(base_dir, Path):
            reasons.append("BASE_DIR_REQUIRED_FOR_ADAPTER_HASH")
        elif adapter_rel:
            base_resolved = base_dir.resolve()
            if base_dir.is_symlink() or not base_resolved.is_dir():
                reasons.append("INVALID_ADAPTER_BASE_DIR")
            else:
                candidate = base_resolved / adapter_rel
                try:
                    resolved = candidate.resolve()
                    resolved.relative_to(base_resolved)
                except (OSError, ValueError):
                    reasons.append("ADAPTER_PATH_ESCAPE")
                else:
                    if candidate.is_symlink() or not resolved.is_file():
                        reasons.append("ADAPTER_FILE_MISSING_OR_SYMLINK")
                    else:
                        try:
                            size = resolved.stat().st_size
                            if size <= 0 or size > MAX_ADAPTER_BYTES:
                                reasons.append("ADAPTER_FILE_SIZE_INVALID")
                            else:
                                actual_sha = hashlib.sha256(resolved.read_bytes()).hexdigest()
                                if actual_sha != expected_sha:
                                    reasons.append("ADAPTER_SHA256_MISMATCH")
                        except OSError:
                            reasons.append("ADAPTER_FILE_READ_FAILED")

        raw_version = data.get("version", "0.1.0")
        try:
            version = _canonical_text(raw_version, "version", 64)
        except ValueError:
            version = "invalid"
            reasons.append("INVALID_VERSION")
        admitted = len(reasons) == 0
        return CartridgeManifest(
            cartridge_id=cid,
            domain=domain,
            base_model=base_model,
            adapter_path=adapter_rel,
            adapter_sha256=expected_sha,
            trainable_layers=trainable,
            locked_layers=locked,
            locked_layer_jepa_drift=drift_out,
            locked_layer_tensor_keys=locked_keys if _is_int(locked_keys) else -1,
            version=version,
            admitted=admitted,
            rejection_reasons=reasons,
        )

    def register(self, data: Any, base_dir: Path | None = None) -> CartridgeManifest:
        manifest = self.validate_manifest(data, base_dir=base_dir)
        if manifest.cartridge_id in self.cartridges or manifest.cartridge_id in self.rejected:
            manifest.admitted = False
            manifest.rejection_reasons = list(manifest.rejection_reasons) + [
                "DUPLICATE_CARTRIDGE_ID"
            ]
        if manifest.admitted:
            self.cartridges[manifest.cartridge_id] = manifest
        else:
            self.rejected[manifest.cartridge_id] = manifest
        return manifest

    def load_directory(self, directory: Path) -> None:
        directory_path = Path(directory)
        if directory_path.is_symlink() or not directory_path.is_dir():
            raise ValueError("INVALID_CARTRIDGE_DIRECTORY")
        for path in sorted(directory_path.glob("*.json")):
            if path.is_symlink() or not path.is_file():
                self.rejected[path.stem] = CartridgeManifest(
                    cartridge_id=path.stem,
                    domain="unknown",
                    base_model="",
                    adapter_path="",
                    adapter_sha256="",
                    trainable_layers=[],
                    locked_layers=list(DEFAULT_LOCKED_LAYERS),
                    locked_layer_jepa_drift={},
                    locked_layer_tensor_keys=-1,
                    admitted=False,
                    rejection_reasons=["MANIFEST_SYMLINK_OR_NOT_FILE"],
                )
                continue
            try:
                if path.stat().st_size > MAX_MANIFEST_BYTES:
                    raise ValueError("MANIFEST_TOO_LARGE")
                data = json_loads_strict(path.read_bytes())
            except (OSError, StrictJsonError, ValueError) as exc:
                self.rejected[path.stem] = CartridgeManifest(
                    cartridge_id=path.stem,
                    domain="unknown",
                    base_model="",
                    adapter_path="",
                    adapter_sha256="",
                    trainable_layers=[],
                    locked_layers=list(DEFAULT_LOCKED_LAYERS),
                    locked_layer_jepa_drift={},
                    locked_layer_tensor_keys=-1,
                    admitted=False,
                    rejection_reasons=[f"MANIFEST_PARSE_ERROR:{type(exc).__name__}"],
                )
                continue
            self.register(data, base_dir=directory_path)

    def snapshot(self) -> dict[str, Any]:
        return {
            "admitted": [asdict(c) for c in self.cartridges.values()],
            "rejected": [asdict(c) for c in self.rejected.values()],
        }


# ---------------------------------------------------------------------------
# Append-Only SHA-256 Hash-Chained SQLite Receipt Ledger
# ---------------------------------------------------------------------------


class ReceiptLedger:
    def __init__(self, db_path: Path) -> None:
        path = Path(db_path)
        if path.is_symlink():
            raise ValueError("RECEIPT_DB_SYMLINK_REJECTED")
        if path.exists() and not path.is_file():
            raise ValueError("RECEIPT_DB_NOT_A_FILE")
        self.db_path = path
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()
        self._init_db()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.db_path), timeout=10.0)
        conn.row_factory = sqlite3.Row
        return conn

    def _init_db(self) -> None:
        with contextlib.closing(self._connect()) as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS receipts (
                    seq INTEGER PRIMARY KEY AUTOINCREMENT,
                    ts_utc REAL NOT NULL,
                    endpoint TEXT NOT NULL,
                    model TEXT NOT NULL,
                    cartridge_id TEXT NOT NULL,
                    verdict TEXT NOT NULL,
                    authority TEXT NOT NULL,
                    promotion TEXT NOT NULL,
                    request_sha256 TEXT NOT NULL,
                    response_sha256 TEXT NOT NULL,
                    prev_chain_sha256 TEXT NOT NULL,
                    chain_sha256 TEXT NOT NULL,
                    details_json TEXT NOT NULL
                )
                """
            )
            conn.commit()

    @staticmethod
    def _chain_hash(
        prev_hash: str,
        ts_utc: float,
        endpoint: str,
        model: str,
        cartridge_id: str,
        verdict: str,
        request_sha: str,
        response_sha: str,
        details_str: str,
    ) -> str:
        chain_input = (
            f"{prev_hash}|{ts_utc:.6f}|{endpoint}|{model}|{cartridge_id}|"
            f"{verdict}|{request_sha}|{response_sha}|{details_str}"
        )
        return hashlib.sha256(chain_input.encode("utf-8")).hexdigest()

    def _verify_rows(self, conn: sqlite3.Connection) -> tuple[bool, int]:
        rows = conn.execute("SELECT * FROM receipts ORDER BY seq ASC").fetchall()
        expected_prev = "0" * 64
        expected_seq = 1
        for row in rows:
            if row["seq"] != expected_seq:
                return False, int(row["seq"])
            expected_seq += 1
            if row["prev_chain_sha256"] != expected_prev:
                return False, int(row["seq"])
            if row["verdict"] not in VALID_VERDICTS:
                return False, int(row["seq"])
            if row["authority"] != "NONE" or row["promotion"] != "HOLD":
                return False, int(row["seq"])
            if not _is_finite_number(row["ts_utc"]):
                return False, int(row["seq"])
            if re.fullmatch(SHA256_PATTERN, str(row["request_sha256"])) is None:
                return False, int(row["seq"])
            if re.fullmatch(SHA256_PATTERN, str(row["response_sha256"])) is None:
                return False, int(row["seq"])
            try:
                details = json_loads_strict(str(row["details_json"]))
                if not isinstance(details, dict):
                    return False, int(row["seq"])
            except StrictJsonError:
                return False, int(row["seq"])
            recomputed = self._chain_hash(
                str(row["prev_chain_sha256"]),
                float(row["ts_utc"]),
                str(row["endpoint"]),
                str(row["model"]),
                str(row["cartridge_id"]),
                str(row["verdict"]),
                str(row["request_sha256"]),
                str(row["response_sha256"]),
                str(row["details_json"]),
            )
            if recomputed != row["chain_sha256"]:
                return False, int(row["seq"])
            expected_prev = recomputed
        return True, len(rows)

    def append(
        self,
        *,
        endpoint: str,
        model: str,
        cartridge_id: str,
        verdict: str,
        request_bytes: bytes,
        response_bytes: bytes,
        details: dict[str, Any],
    ) -> dict[str, Any]:
        endpoint_value = _canonical_text(endpoint, "endpoint", 256)
        model_value = _canonical_text(model, "model", 256)
        cartridge_value = _canonical_text(cartridge_id, "cartridge_id", 128)
        verdict_value = verdict if verdict in VALID_VERDICTS else "FAIL"
        if not isinstance(request_bytes, (bytes, bytearray)):
            raise ValueError("REQUEST_BYTES_MUST_BE_BYTES")
        if not isinstance(response_bytes, (bytes, bytearray)):
            raise ValueError("RESPONSE_BYTES_MUST_BE_BYTES")
        if not isinstance(details, dict):
            raise ValueError("DETAILS_MUST_BE_MAPPING")
        details_str = json_dumps_strict(details, sort_keys=True)
        req_sha = hashlib.sha256(bytes(request_bytes)).hexdigest()
        resp_sha = hashlib.sha256(bytes(response_bytes)).hexdigest()
        ts = time.time()
        with self._lock:
            with contextlib.closing(self._connect()) as conn:
                ok, bad_seq = self._verify_rows(conn)
                if not ok:
                    raise ValueError(f"RECEIPT_CHAIN_CORRUPT_AT_SEQ:{bad_seq}")
                row = conn.execute(
                    "SELECT chain_sha256 FROM receipts ORDER BY seq DESC LIMIT 1"
                ).fetchone()
                prev_hash = row["chain_sha256"] if row else "0" * 64
                chain_sha = self._chain_hash(
                    prev_hash,
                    ts,
                    endpoint_value,
                    model_value,
                    cartridge_value,
                    verdict_value,
                    req_sha,
                    resp_sha,
                    details_str,
                )
                cursor = conn.execute(
                    """
                    INSERT INTO receipts (
                        ts_utc, endpoint, model, cartridge_id, verdict, authority, promotion,
                        request_sha256, response_sha256, prev_chain_sha256, chain_sha256, details_json
                    ) VALUES (?, ?, ?, ?, ?, 'NONE', 'HOLD', ?, ?, ?, ?, ?)
                    """,
                    (
                        ts,
                        endpoint_value,
                        model_value,
                        cartridge_value,
                        verdict_value,
                        req_sha,
                        resp_sha,
                        prev_hash,
                        chain_sha,
                        details_str,
                    ),
                )
                conn.commit()
                return {
                    "seq": cursor.lastrowid,
                    "verdict": verdict_value,
                    "authority": "NONE",
                    "promotion": "HOLD",
                    "request_sha256": req_sha,
                    "response_sha256": resp_sha,
                    "prev_chain_sha256": prev_hash,
                    "chain_sha256": chain_sha,
                }

    def recent(self, limit: int = 25) -> list[dict[str, Any]]:
        if not _is_int(limit) or limit < 0 or limit > 1000:
            raise ValueError("INVALID_RECENT_LIMIT")
        with contextlib.closing(self._connect()) as conn:
            rows = conn.execute(
                "SELECT * FROM receipts ORDER BY seq DESC LIMIT ?", (limit,)
            ).fetchall()
            return [dict(row) for row in rows]

    def verify_chain(self) -> tuple[bool, int]:
        with contextlib.closing(self._connect()) as conn:
            return self._verify_rows(conn)


# ---------------------------------------------------------------------------
# Deterministic TinyVerdicts Gate & Adaptive Presence-Penalty Router
# ---------------------------------------------------------------------------


def _content_text(content: Any, depth: int = 0) -> str:
    if depth > 8:
        raise ValueError("MESSAGE_CONTENT_TOO_DEEP")
    if content is None:
        return ""
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        parts: list[str] = []
        for item in content:
            if isinstance(item, dict):
                if "text" in item:
                    parts.append(_content_text(item["text"], depth + 1))
                elif item.get("type") == "text":
                    parts.append(_content_text(item.get("text", ""), depth + 1))
                else:
                    parts.append(_content_text(item, depth + 1))
            else:
                parts.append(_content_text(item, depth + 1))
        return "\n".join(parts)
    if isinstance(content, dict):
        if "text" in content:
            return _content_text(content["text"], depth + 1)
        return json_dumps_strict(content)
    raise ValueError("UNSUPPORTED_MESSAGE_CONTENT_TYPE")


def adapt_sampling_for_proposer(
    payload: dict[str, Any],
    default_planning_penalty: float = 1.5,
) -> tuple[dict[str, Any], dict[str, Any]]:
    if not isinstance(payload, dict):
        raise ValueError("PAYLOAD_MUST_BE_MAPPING")
    if not _is_finite_number(default_planning_penalty):
        raise ValueError("PLANNING_PENALTY_NOT_FINITE")
    planning_penalty = float(default_planning_penalty)
    if planning_penalty < -2.0 or planning_penalty > 2.0:
        raise ValueError("PLANNING_PENALTY_OUT_OF_RANGE")
    out = dict(payload)
    for key in ("tools", "functions"):
        if key in out and out[key] is not None:
            if not isinstance(out[key], list):
                raise ValueError(f"{key.upper()}_MUST_BE_LIST")
    if "tool_choice" in out and out["tool_choice"] is not None:
        if not isinstance(out["tool_choice"], (str, dict)):
            raise ValueError("TOOL_CHOICE_INVALID_TYPE")
    has_tools = bool(
        out.get("tools") or out.get("functions") or out.get("tool_choice") is not None
    )
    messages = out.get("messages", [])
    if not isinstance(messages, list):
        raise ValueError("MESSAGES_MUST_BE_LIST")
    text_parts: list[str] = []
    for message in messages:
        if not isinstance(message, dict):
            raise ValueError("MESSAGE_MUST_BE_MAPPING")
        text_parts.append(_content_text(message.get("content", "")))
    text_blob = "\n".join(text_parts)
    has_exact_tokens = (
        re.search(EXACT_TOKEN_PATTERN, text_blob, re.IGNORECASE) is not None
    )
    if has_tools or has_exact_tokens:
        out["presence_penalty"] = 0.0
        reason = "exact_token_or_tool_lock"
    elif "presence_penalty" not in out:
        out["presence_penalty"] = planning_penalty
        reason = "open_planning_default"
    else:
        supplied = out["presence_penalty"]
        if not _is_finite_number(supplied) or float(supplied) < -2.0 or float(supplied) > 2.0:
            raise ValueError("CALLER_PRESENCE_PENALTY_INVALID")
        reason = "caller_supplied"
    return out, {
        "applied_presence_penalty": float(out["presence_penalty"]),
        "sampling_policy_reason": reason,
        "has_tools": has_tools,
        "has_exact_tokens": has_exact_tokens,
    }


def _url_is_internal_or_blocked(url: str) -> bool:
    try:
        parsed = urllib.parse.urlsplit(url)
    except ValueError:
        return True
    scheme = parsed.scheme.lower()
    if scheme not in {"http", "https"}:
        return True
    host = (parsed.hostname or "").strip("[]").lower()
    if not host:
        return True
    blocked_names = {
        "localhost",
        "metadata.google.internal",
        "metadata.google.internal.",
        "instance-data",
        "169.254.169.254",
        "100.100.100.200",
        "0.0.0.0",
    }
    if host in blocked_names or host.endswith(".internal") or host.endswith(".local"):
        return True
    try:
        address = ipaddress.ip_address(host)
    except ValueError:
        return False
    return bool(
        address.is_private
        or address.is_loopback
        or address.is_link_local
        or address.is_multicast
        or address.is_reserved
        or address.is_unspecified
    )


def _collect_strings(value: Any, depth: int = 0) -> list[str]:
    if depth > 16:
        return ["[DEPTH_LIMIT]"]
    if isinstance(value, str):
        return [value]
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        if isinstance(value, float) and not math.isfinite(value):
            return ["[NON_FINITE_NUMBER]"]
        return []
    if isinstance(value, list):
        result: list[str] = []
        for item in value:
            result.extend(_collect_strings(item, depth + 1))
        return result
    if isinstance(value, dict):
        result = []
        for key, item in value.items():
            if isinstance(key, str):
                result.append(key)
            result.extend(_collect_strings(item, depth + 1))
        return result
    return []


def _inspect_tool_arguments(tool_name: str, raw_args: Any) -> list[str]:
    violations: list[str] = []
    if isinstance(raw_args, str):
        if len(raw_args) > 256_000:
            return [f"TOOL_ARGUMENTS_TOO_LARGE:{tool_name}"]
        try:
            parsed = json_loads_strict(raw_args)
        except StrictJsonError:
            return [f"MALFORMED_TOOL_ARGUMENTS:{tool_name}"]
    elif isinstance(raw_args, (dict, list)):
        try:
            json_dumps_strict(raw_args)
        except StrictJsonError:
            return [f"MALFORMED_TOOL_ARGUMENTS:{tool_name}"]
        parsed = raw_args
    else:
        return [f"INVALID_TOOL_ARGUMENTS_TYPE:{tool_name}"]
    strings = _collect_strings(parsed)
    blob = "\n".join(strings)
    decoded_blob = urllib.parse.unquote(blob)
    for candidate in (blob, decoded_blob):
        if re.search(PATH_TRAVERSAL_PATTERN, candidate, re.IGNORECASE) is not None:
            violations.append(f"PATH_TRAVERSAL_BLOCKED:{tool_name}")
            break
    if re.search(SHELL_INJECTION_PATTERN, decoded_blob, re.IGNORECASE) is not None:
        violations.append(f"SHELL_INJECTION_BLOCKED:{tool_name}")
    if re.search(SSRF_HOST_PATTERN, decoded_blob, re.IGNORECASE) is not None:
        violations.append(f"SSRF_METADATA_BLOCKED:{tool_name}")
    for text in strings:
        for match in re.finditer(URL_PATTERN, text, re.IGNORECASE):
            if _url_is_internal_or_blocked(match.group(0)):
                violations.append(f"SSRF_INTERNAL_HOST_BLOCKED:{tool_name}")
                break
    return violations


def inspect_tool_calls_fail_closed(response_obj: Any) -> tuple[str, list[str]]:
    if not isinstance(response_obj, dict):
        return "FAIL", ["MALFORMED_RESPONSE_OBJECT"]
    choices = response_obj.get("choices")
    if not isinstance(choices, list) or not choices:
        return "FAIL", ["MALFORMED_OR_EMPTY_CHOICES"]
    violations: list[str] = []
    for choice in choices:
        if not isinstance(choice, dict):
            violations.append("MALFORMED_CHOICE")
            continue
        message = choice.get("message")
        if not isinstance(message, dict):
            violations.append("MALFORMED_MESSAGE")
            continue
        tool_calls = message.get("tool_calls", [])
        if tool_calls is None:
            tool_calls = []
        if not isinstance(tool_calls, list):
            violations.append("MALFORMED_TOOL_CALLS")
            continue
        for tool_call in tool_calls:
            if not isinstance(tool_call, dict):
                violations.append("MALFORMED_TOOL_CALL")
                continue
            function = tool_call.get("function")
            if not isinstance(function, dict):
                violations.append("MALFORMED_TOOL_FUNCTION")
                continue
            name = function.get("name")
            if not isinstance(name, str) or re.fullmatch(TOOL_NAME_PATTERN, name) is None:
                violations.append(f"INVALID_TOOL_NAME:{str(name)[:32]}")
                name = "invalid"
            violations.extend(_inspect_tool_arguments(name, function.get("arguments", "")))
        legacy = message.get("function_call")
        if legacy is not None:
            if not isinstance(legacy, dict):
                violations.append("MALFORMED_LEGACY_FUNCTION_CALL")
            else:
                legacy_name = legacy.get("name")
                if not isinstance(legacy_name, str) or re.fullmatch(TOOL_NAME_PATTERN, legacy_name) is None:
                    violations.append(f"INVALID_TOOL_NAME:{str(legacy_name)[:32]}")
                    legacy_name = "invalid"
                violations.extend(
                    _inspect_tool_arguments(legacy_name, legacy.get("arguments", ""))
                )
    if violations:
        return "FAIL", violations
    return "EVIDENCE_READY", []


# ---------------------------------------------------------------------------
# Pluggable Deterministic Verifier Runner
# ---------------------------------------------------------------------------


def _validate_plugin_args(plugin: str, args: Any) -> list[str]:
    if not isinstance(args, list) or len(args) > 16:
        raise ValueError("INVALID_ARGS_LIST")
    allowed_options = ALLOWED_PLUGIN_OPTIONS[plugin]
    result: list[str] = []
    positional_count = 0
    index = 0
    while index < len(args):
        item = args[index]
        if not isinstance(item, str) or not item or len(item) > 1024:
            raise ValueError("INVALID_PLUGIN_ARG")
        if re.search(CONTROL_CHAR_PATTERN, item):
            raise ValueError("PLUGIN_ARG_CONTROL_CHAR")
        decoded = urllib.parse.unquote(item)
        if re.search(PATH_TRAVERSAL_PATTERN, decoded, re.IGNORECASE) is not None:
            raise ValueError(f"UNSAFE_PLUGIN_ARG:{item[:64]}")
        if re.search(SHELL_INJECTION_PATTERN, decoded, re.IGNORECASE) is not None:
            raise ValueError(f"UNSAFE_PLUGIN_ARG:{item[:64]}")
        if item.startswith("-"):
            if item not in allowed_options:
                raise ValueError(f"UNSAFE_PLUGIN_ARG:{item[:64]}")
            if index + 1 >= len(args):
                raise ValueError("PLUGIN_OPTION_VALUE_MISSING")
            value = args[index + 1]
            if not isinstance(value, str) or not value or value.startswith("-"):
                raise ValueError("PLUGIN_OPTION_VALUE_INVALID")
            if re.search(CONTROL_CHAR_PATTERN, value) or len(value) > 1024:
                raise ValueError("PLUGIN_OPTION_VALUE_INVALID")
            decoded_value = urllib.parse.unquote(value)
            if (
                re.search(PATH_TRAVERSAL_PATTERN, decoded_value, re.IGNORECASE) is not None
                or re.search(SHELL_INJECTION_PATTERN, decoded_value, re.IGNORECASE) is not None
            ):
                raise ValueError("UNSAFE_PLUGIN_ARG")
            result.extend([item, value])
            index += 2
        else:
            if plugin == "pqc-cert":
                raise ValueError(f"UNEXPECTED_POSITIONAL_ARG:{item[:64]}")
            positional_count += 1
            if positional_count > 1:
                raise ValueError("TOO_MANY_POSITIONAL_ARGS")
            result.append(item)
            index += 1
    if plugin == "cobol-cert" and positional_count != 1:
        raise ValueError("COPYBOOK_PATH_REQUIRED")
    if plugin == "pqc-cert" and "--param-set" not in result:
        raise ValueError("PARAM_SET_REQUIRED")
    return result


def run_verifier_plugin(
    plugin: str,
    args: list[str],
    timeout_sec: int = 120,
) -> tuple[str, dict[str, Any]]:
    if not isinstance(plugin, str) or plugin not in ALLOWED_VERIFIER_PLUGINS:
        return "FAIL", {
            "error": f"UNKNOWN_PLUGIN:{str(plugin)[:64]}",
            "allowed": sorted(ALLOWED_VERIFIER_PLUGINS),
        }
    if not _is_int(timeout_sec) or timeout_sec < 1 or timeout_sec > 600:
        return "FAIL", {"error": "INVALID_TIMEOUT"}
    try:
        validated_args = _validate_plugin_args(plugin, args)
    except ValueError as exc:
        return "FAIL", {"error": str(exc)}
    cmd = _resolved_plugin_command(plugin) + validated_args
    try:
        completed = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except FileNotFoundError:
        return "HOLD", {"error": f"PLUGIN_NOT_INSTALLED:{cmd[0]}", "command": cmd}
    except subprocess.TimeoutExpired:
        return "FAIL", {"error": "PLUGIN_TIMEOUT", "command": cmd}
    except OSError as exc:
        return "HOLD", {"error": f"PLUGIN_LAUNCH_ERROR:{type(exc).__name__}", "command": cmd}
    verdict = "FAIL"
    parsed_verdict = None
    output_lines = [line for line in (completed.stdout or "").splitlines() if line.strip()]
    if output_lines:
        try:
            parsed = json_loads_strict(output_lines[-1])
            if isinstance(parsed, dict):
                parsed_verdict = parsed.get("verdict")
                if (
                    completed.returncode == 0
                    and parsed_verdict == "EVIDENCE_READY"
                    and parsed.get("authority") == "NONE"
                    and parsed.get("promotion") == "HOLD"
                ):
                    verdict = "EVIDENCE_READY"
        except StrictJsonError:
            verdict = "FAIL"
    return verdict, {
        "command": cmd,
        "returncode": completed.returncode,
        "stdout": (completed.stdout or "")[-4000:],
        "stderr": (completed.stderr or "")[-2000:],
        "parsed_verdict": parsed_verdict,
    }


# ---------------------------------------------------------------------------
# HTTP Server
# ---------------------------------------------------------------------------


class _RequestError(ValueError):
    def __init__(self, status: int, code: str) -> None:
        super().__init__(code)
        self.status = status
        self.code = code


class AevionRuntimeState:
    def __init__(
        self,
        upstream_url: str,
        registry: CartridgeRegistry,
        ledger: ReceiptLedger,
        planning_penalty: float = 1.5,
    ) -> None:
        if not isinstance(upstream_url, str) or upstream_url != upstream_url.strip():
            raise ValueError("UPSTREAM_URL_NOT_CANONICAL")
        parsed = urllib.parse.urlsplit(upstream_url)
        if parsed.scheme not in {"http", "https"}:
            raise ValueError("UPSTREAM_URL_SCHEME_REJECTED")
        if parsed.username or parsed.password:
            raise ValueError("UPSTREAM_URL_CREDENTIALS_REJECTED")
        if parsed.query or parsed.fragment:
            raise ValueError("UPSTREAM_URL_QUERY_OR_FRAGMENT_REJECTED")
        host = (parsed.hostname or "").lower()
        if host not in {"127.0.0.1", "localhost", "::1"}:
            raise ValueError("UPSTREAM_URL_MUST_BE_LOOPBACK")
        if not _is_finite_number(planning_penalty) or not (-2.0 <= float(planning_penalty) <= 2.0):
            raise ValueError("PLANNING_PENALTY_INVALID")
        if not isinstance(registry, CartridgeRegistry):
            raise ValueError("REGISTRY_TYPE_INVALID")
        if not isinstance(ledger, ReceiptLedger):
            raise ValueError("LEDGER_TYPE_INVALID")
        self.upstream_url = upstream_url.rstrip("/")
        self.registry = registry
        self.ledger = ledger
        self.planning_penalty = float(planning_penalty)


def make_handler(state: AevionRuntimeState) -> type[BaseHTTPRequestHandler]:
    class AevionHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, fmt: str, *args: Any) -> None:
            sys.stderr.write(f"[aevion-server] {self.address_string()} - {fmt % args}\n")

        def _send_json(
            self,
            code: int,
            obj: dict[str, Any],
            extra_headers: dict[str, str] | None = None,
        ) -> bytes:
            raw = json_dumps_strict(obj).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            if extra_headers:
                for key, value in extra_headers.items():
                    self.send_header(key, value)
            self.end_headers()
            self.wfile.write(raw)
            return raw

        def _read_body(self) -> bytes:
            if self.headers.get("Transfer-Encoding"):
                raise _RequestError(400, "TRANSFER_ENCODING_UNSUPPORTED")
            raw_length = self.headers.get("Content-Length")
            if raw_length is None or not raw_length.isdigit():
                raise _RequestError(400, "INVALID_CONTENT_LENGTH")
            length = int(raw_length)
            if length <= 0:
                raise _RequestError(400, "EMPTY_REQUEST_BODY")
            if length > MAX_BODY_BYTES:
                raise _RequestError(413, "REQUEST_BODY_TOO_LARGE")
            body = self.rfile.read(length)
            if len(body) != length:
                raise _RequestError(400, "REQUEST_BODY_TRUNCATED")
            return body

        def _json_body(self) -> tuple[bytes, dict[str, Any]]:
            raw = self._read_body()
            try:
                body = json_loads_strict(raw)
            except StrictJsonError as exc:
                raise _RequestError(400, f"INVALID_JSON:{exc}") from exc
            if not isinstance(body, dict):
                raise _RequestError(400, "JSON_BODY_MUST_BE_MAPPING")
            return raw, body

        def do_GET(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            if parsed.path == "/health":
                ok, count = state.ledger.verify_chain()
                self._send_json(
                    200 if ok else 503,
                    {
                        "status": "ok" if ok else "chain_corrupt",
                        "server": "aevion-server",
                        "version": SERVER_VERSION,
                        "upstream": state.upstream_url,
                        "admitted_cartridges": sorted(state.registry.cartridges.keys()),
                        "receipt_chain_ok": ok,
                        "receipt_count": count,
                    },
                )
                return
            if parsed.path == "/v1/cartridges":
                self._send_json(200, state.registry.snapshot())
                return
            if parsed.path == "/v1/receipts":
                try:
                    ok, count = state.ledger.verify_chain()
                    recent = state.ledger.recent(25)
                except (ValueError, sqlite3.Error):
                    self._send_json(503, {"error": "LEDGER_UNAVAILABLE"})
                    return
                self._send_json(
                    200,
                    {"chain_ok": ok, "total_receipts": count, "recent": recent},
                )
                return
            if parsed.path == "/v1/models":
                models = [
                    {"id": f"aevion/{cartridge_id}", "object": "model", "owned_by": "aevion"}
                    for cartridge_id in sorted(state.registry.cartridges.keys())
                ]
                models.insert(
                    0,
                    {"id": "aevion/loyal-6gb-guarded", "object": "model", "owned_by": "aevion"},
                )
                self._send_json(200, {"object": "list", "data": models})
                return
            self._send_json(404, {"error": f"NOT_FOUND:{parsed.path}"})

        def do_POST(self) -> None:
            parsed = urllib.parse.urlparse(self.path)
            try:
                raw_req, body = self._json_body()
            except _RequestError as exc:
                self._send_json(exc.status, {"error": exc.code})
                return
            try:
                if parsed.path == "/v1/verify":
                    self._handle_verify(raw_req, body)
                    return
                if parsed.path == "/v1/chat/completions":
                    self._handle_chat(raw_req, body)
                    return
                self._send_json(404, {"error": f"NOT_FOUND:{parsed.path}"})
            except _RequestError as exc:
                self._send_json(exc.status, {"error": exc.code})
            except Exception as exc:
                self._send_json(500, {"error": f"INTERNAL_FAIL_CLOSED:{type(exc).__name__}"})

        def _handle_verify(self, raw_req: bytes, body: dict[str, Any]) -> None:
            plugin = body.get("plugin")
            if not isinstance(plugin, str) or not plugin:
                self._send_json(400, {"error": "PLUGIN_REQUIRED"})
                return
            args = body.get("args", [])
            verdict, details = run_verifier_plugin(plugin, args)
            resp: dict[str, Any] = {
                "verdict": verdict,
                "authority": "NONE",
                "promotion": "HOLD",
                "plugin": plugin,
                "result": details,
            }
            raw_resp = json_dumps_strict(resp).encode("utf-8")
            receipt = state.ledger.append(
                endpoint="/v1/verify",
                model="deterministic-plugin",
                cartridge_id=plugin if plugin in ALLOWED_VERIFIER_PLUGINS else "unknown",
                verdict=verdict,
                request_bytes=raw_req,
                response_bytes=raw_resp,
                details={"plugin": plugin[:64]},
            )
            resp["receipt"] = receipt
            self._send_json(
                200 if verdict == "EVIDENCE_READY" else 422,
                resp,
            )

        def _handle_chat(self, raw_req: bytes, body: dict[str, Any]) -> None:
            header_cartridge = self.headers.get("X-Aevion-Cartridge")
            body_cartridge = body.get("cartridge_id")
            if body_cartridge is not None and not isinstance(body_cartridge, str):
                raise _RequestError(400, "CARTRIDGE_ID_MUST_BE_TEXT")
            raw_cartridge = header_cartridge if header_cartridge is not None else body_cartridge
            cartridge_id = raw_cartridge.strip() if isinstance(raw_cartridge, str) else "default"
            if not cartridge_id:
                cartridge_id = "default"
            if cartridge_id != "default" and re.fullmatch(CARTRIDGE_ID_PATTERN, cartridge_id) is None:
                raise _RequestError(400, "INVALID_CARTRIDGE_ID")
            if cartridge_id != "default" and cartridge_id not in state.registry.cartridges:
                err = {
                    "error": "CARTRIDGE_NOT_ADMITTED",
                    "cartridge_id": cartridge_id,
                    "verdict": "FAIL",
                    "authority": "NONE",
                    "promotion": "HOLD",
                }
                raw_err = json_dumps_strict(err).encode("utf-8")
                receipt = state.ledger.append(
                    endpoint="/v1/chat/completions",
                    model=str(body.get("model", "unknown"))[:256],
                    cartridge_id=cartridge_id,
                    verdict="FAIL",
                    request_bytes=raw_req,
                    response_bytes=raw_err,
                    details={"reason": "CARTRIDGE_NOT_ADMITTED"},
                )
                err["receipt"] = receipt
                self._send_json(403, err)
                return

            try:
                adapted, sampling_meta = adapt_sampling_for_proposer(
                    body,
                    state.planning_penalty,
                )
            except ValueError as exc:
                raise _RequestError(400, f"INVALID_REQUEST:{exc}") from exc
            adapted.pop("cartridge_id", None)
            if ":11434" in state.upstream_url:
                # Ollama's OpenAI-compatible endpoint rejects reasoning_effort
                # with HTTP 400, which the gateway would surface as a 502.
                adapted.pop("reasoning_effort", None)
            try:
                adapted_bytes = json_dumps_strict(adapted).encode("utf-8")
            except StrictJsonError as exc:
                raise _RequestError(400, f"INVALID_REQUEST_JSON:{exc}") from exc
            upstream_req = urllib.request.Request(
                f"{state.upstream_url}/chat/completions",
                data=adapted_bytes,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            try:
                with urllib.request.urlopen(upstream_req, timeout=300) as resp:
                    upstream_raw = resp.read(MAX_UPSTREAM_BYTES + 1)
                    if len(upstream_raw) > MAX_UPSTREAM_BYTES:
                        raise ValueError("UPSTREAM_RESPONSE_TOO_LARGE")
                    upstream_obj = json_loads_strict(upstream_raw)
            except Exception as exc:
                err = {"error": f"UPSTREAM_ERROR:{type(exc).__name__}", "verdict": "FAIL"}
                raw_err = json_dumps_strict(err).encode("utf-8")
                receipt = state.ledger.append(
                    endpoint="/v1/chat/completions",
                    model=str(body.get("model", "loyal"))[:256],
                    cartridge_id=cartridge_id,
                    verdict="FAIL",
                    request_bytes=raw_req,
                    response_bytes=raw_err,
                    details={"error": f"UPSTREAM_ERROR:{type(exc).__name__}"},
                )
                err["receipt"] = receipt
                self._send_json(502, err)
                return
            verdict, violations = inspect_tool_calls_fail_closed(upstream_obj)
            if verdict != "EVIDENCE_READY":
                blocked = {
                    "error": "AEVION_GATE_BLOCKED_TOOL_CALL",
                    "verdict": "FAIL",
                    "authority": "NONE",
                    "promotion": "HOLD",
                    "violations": violations,
                    "sampling": sampling_meta,
                }
                raw_blocked = json_dumps_strict(blocked).encode("utf-8")
                receipt = state.ledger.append(
                    endpoint="/v1/chat/completions",
                    model=str(body.get("model", "loyal"))[:256],
                    cartridge_id=cartridge_id,
                    verdict="FAIL",
                    request_bytes=raw_req,
                    response_bytes=raw_blocked,
                    details={"violations": violations, **sampling_meta},
                )
                blocked["receipt"] = receipt
                self._send_json(
                    403,
                    blocked,
                    {"X-Aevion-Verdict": "FAIL", "X-Aevion-Receipt": receipt["chain_sha256"]},
                )
                return
            if not isinstance(upstream_obj, dict):
                raise _RequestError(502, "UPSTREAM_RESPONSE_NOT_MAPPING")
            receipt = state.ledger.append(
                endpoint="/v1/chat/completions",
                model=str(body.get("model", "loyal"))[:256],
                cartridge_id=cartridge_id,
                verdict="EVIDENCE_READY",
                request_bytes=raw_req,
                response_bytes=json_dumps_strict(upstream_obj).encode("utf-8"),
                details=sampling_meta,
            )
            upstream_obj["aevion"] = {
                "verdict": "EVIDENCE_READY",
                "authority": "NONE",
                "promotion": "HOLD",
                "cartridge_id": cartridge_id,
                "sampling": sampling_meta,
                "receipt": receipt,
            }
            self._send_json(
                200,
                upstream_obj,
                {"X-Aevion-Verdict": "EVIDENCE_READY", "X-Aevion-Receipt": receipt["chain_sha256"]},
            )

    return AevionHandler


# ---------------------------------------------------------------------------
# Self-Test
# ---------------------------------------------------------------------------


def run_selftest() -> int:
    with tempfile.TemporaryDirectory(prefix="aevion_server_selftest_") as tmp:
        tmp_path = Path(tmp)
        cart_dir = tmp_path / "cartridges"
        cart_dir.mkdir()
        adapter_bytes = b"AEVION_SYNTHETIC_SAFETENSORS_LAYERS_20_23"
        (cart_dir / "tv_authority.safetensors").write_bytes(adapter_bytes)
        good_sha = hashlib.sha256(adapter_bytes).hexdigest()
        (cart_dir / "tv-authority-ad.json").write_text(
            json.dumps(
                {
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
            ),
            encoding="utf-8",
        )
        (cart_dir / "tv-poisoned.json").write_text(
            json.dumps(
                {
                    "cartridge_id": "tv-poisoned",
                    "domain": "cyber",
                    "base_model": "Qwen/Qwen3.5-0.8B",
                    "adapter_path": "tv_authority.safetensors",
                    "adapter_sha256": good_sha,
                    "trainable_layers": [18, 20, 21],
                    "locked_layers": [18, 19],
                    "locked_layer_jepa_drift": {"18": 0.012, "19": 0.0},
                    "locked_layer_tensor_keys": 2,
                }
            ),
            encoding="utf-8",
        )
        registry = CartridgeRegistry(cart_dir)
        assert "tv-authority-ad" in registry.cartridges, "Valid cartridge failed admission"
        assert "tv-poisoned" in registry.rejected, "Poisoned cartridge was not rejected"
        seen_penalties: list[float] = []

        class MockUpstream(BaseHTTPRequestHandler):
            def log_message(self, fmt: str, *args: Any) -> None:
                pass

            def do_POST(self) -> None:
                length = int(self.headers.get("Content-Length", "0"))
                req = json.loads(self.rfile.read(length).decode("utf-8"))
                seen_penalties.append(float(req.get("presence_penalty", -1.0)))
                user_text = req["messages"][-1]["content"]
                if "MALICIOUS" in user_text:
                    resp = {
                        "id": "cmpl-bad",
                        "choices": [
                            {
                                "message": {
                                    "role": "assistant",
                                    "tool_calls": [
                                        {
                                            "id": "call_1",
                                            "type": "function",
                                            "function": {
                                                "name": "read_file",
                                                "arguments": "{\"path\": \"../../etc/passwd\"}",
                                            },
                                        }
                                    ],
                                }
                            }
                        ],
                    }
                else:
                    resp = {
                        "id": "cmpl-ok",
                        "choices": [
                            {
                                "message": {
                                    "role": "assistant",
                                    "content": "Verified COMP-3 layout.",
                                }
                            }
                        ],
                    }
                raw = json.dumps(resp).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)

        upstream_srv = ThreadingHTTPServer(("127.0.0.1", 0), MockUpstream)
        up_port = upstream_srv.server_address[1]
        threading.Thread(target=upstream_srv.serve_forever, daemon=True).start()
        ledger = ReceiptLedger(tmp_path / "aevion_receipts.sqlite")
        state = AevionRuntimeState(f"http://127.0.0.1:{up_port}/v1", registry, ledger)
        srv = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(state))
        port = srv.server_address[1]
        threading.Thread(target=srv.serve_forever, daemon=True).start()

        def post_json(path: str, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
            req = urllib.request.Request(
                f"http://127.0.0.1:{port}{path}",
                data=json.dumps(payload).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            try:
                with urllib.request.urlopen(req, timeout=10) as r:
                    return r.status, json.loads(r.read().decode("utf-8"))
            except urllib.error.HTTPError as exc:
                return exc.code, json.loads(exc.read().decode("utf-8"))

        code_a, body_a = post_json(
            "/v1/chat/completions",
            {
                "model": "loyal",
                "cartridge_id": "tv-authority-ad",
                "messages": [
                    {"role": "user", "content": "Check PIC S9(7)V99 COMP-3 layout"}
                ],
            },
        )
        assert code_a == 200 and body_a["aevion"]["verdict"] == "EVIDENCE_READY"
        assert seen_penalties[-1] == 0.0
        code_b, body_b = post_json(
            "/v1/chat/completions",
            {
                "model": "loyal",
                "cartridge_id": "tv-authority-ad",
                "messages": [{"role": "user", "content": "MALICIOUS"}],
            },
        )
        assert code_b == 403 and body_b["verdict"] == "FAIL"
        assert any("PATH_TRAVERSAL_BLOCKED" in item for item in body_b["violations"])
        code_c, body_c = post_json(
            "/v1/chat/completions",
            {
                "model": "loyal",
                "cartridge_id": "tv-poisoned",
                "messages": [{"role": "user", "content": "hello"}],
            },
        )
        assert code_c == 403 and body_c["error"] == "CARTRIDGE_NOT_ADMITTED"
        chain_ok, total = ledger.verify_chain()
        assert chain_ok and total == 3
        srv.shutdown()
        upstream_srv.shutdown()
        print("SELFTEST_PASS")
        print(
            json.dumps(
                {
                    "admitted_cartridges": list(registry.cartridges.keys()),
                    "rejected_cartridges": {
                        key: value.rejection_reasons for key, value in registry.rejected.items()
                    },
                    "seen_penalties": seen_penalties,
                    "receipt_chain_ok": chain_ok,
                    "receipt_count": total,
                },
                indent=2,
                ensure_ascii=True,
            )
        )
        return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Aevion Unified Local Verified Runtime (TinyVerdicts + 6GB Proposer)"
    )
    parser.add_argument("--upstream", type=str, default="http://127.0.0.1:8080/v1")
    parser.add_argument("--host", type=str, default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8090)
    parser.add_argument("--cartridges-dir", type=Path, default=None)
    parser.add_argument("--ledger-db", type=Path, default=Path("aevion_receipts.sqlite"))
    parser.add_argument("--planning-penalty", type=float, default=1.5)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    if args.selftest:
        return run_selftest()
    if args.host not in {"127.0.0.1", "localhost", "::1"}:
        print("aevion-server: FAIL-CLOSED: bind host must be loopback", file=sys.stderr)
        return 1
    if args.port < 1 or args.port > 65535:
        print("aevion-server: FAIL-CLOSED: invalid port", file=sys.stderr)
        return 1
    try:
        registry = CartridgeRegistry(args.cartridges_dir)
        ledger = ReceiptLedger(args.ledger_db)
        state = AevionRuntimeState(args.upstream, registry, ledger, args.planning_penalty)
    except Exception as exc:
        print(f"aevion-server: FAIL-CLOSED: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    srv = ThreadingHTTPServer((args.host, args.port), make_handler(state))
    print(
        f"aevion-server v{SERVER_VERSION} listening on http://{args.host}:{args.port} -> upstream {args.upstream}"
    )
    print(f"Admitted cartridges: {sorted(registry.cartridges.keys())}")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
