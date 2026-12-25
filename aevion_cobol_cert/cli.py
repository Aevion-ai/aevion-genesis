"""CLI for aevion-cobol-cert."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

from .auditor import audit_lean_source
from .lean_gen import find_lean_binary, generate_lean, write_lean_file
from .lean_gen import LEAN_COMP3_THEOREM, LEAN_THEOREM
from .model import (
    CopybookError,
    build_certificate,
    decode_field,
    parse_copybook,
    verify_certificate,
)

MAX_INPUT_BYTES = 4_000_000


def _read_input_file(path: Path, label: str) -> bytes:
    candidate = Path(path)
    if candidate.is_symlink():
        raise CopybookError(f"{label} symlink rejected: {candidate}")
    if not candidate.is_file():
        raise CopybookError(f"{label} file missing or not a regular file: {candidate}")
    data = candidate.read_bytes()
    if len(data) > MAX_INPUT_BYTES:
        raise CopybookError(f"{label} exceeds size limit: {candidate}")
    return data


def _load_records(path: Path, layout: Any) -> list[dict[str, Any]]:
    data = _read_input_file(path, "records")
    if len(data) != layout.total_bytes:
        raise CopybookError(
            f"records file length {len(data)} does not equal layout total_bytes {layout.total_bytes}"
        )
    decoded = [decode_field(field, data) for field in layout.fields]
    return [
        {
            "path": str(path),
            "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
            "hex": data.hex(),
            "fields": decoded,
        }
    ]


def _write_json_new(path: Path, value: dict[str, Any]) -> str:
    candidate = Path(path)
    if candidate.exists():
        raise FileExistsError(f"refusing to overwrite existing receipt: {candidate}")
    if candidate.is_symlink():
        raise CopybookError("receipt output symlink rejected")
    candidate.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, sort_keys=True, ensure_ascii=True, indent=2) + "\n").encode("utf-8")
    candidate.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def verify_copybook(
    copybook_path: Path,
    *,
    records_path: Path | None = None,
    emit_lean: Path | None = None,
    receipt: Path | None = None,
    lean_binary: Path | None = None,
) -> dict[str, Any]:
    source_bytes = _read_input_file(copybook_path, "copybook")
    try:
        source_text = source_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CopybookError(f"copybook is not valid UTF-8: {exc}") from exc
    layout = parse_copybook(source_text)
    records = _load_records(records_path, layout) if records_path is not None else None
    lean_source = generate_lean(layout)
    emitted_sha = None
    emitted_path = None
    if emit_lean is not None:
        emitted_path = Path(emit_lean)
        emitted_sha = write_lean_file(lean_source, emitted_path)
    audit_report = audit_lean_source(
        lean_source,
        source_path=emitted_path,
        lean_binary=lean_binary,
    )
    if not audit_report["passed"]:
        raise CopybookError(
            "Lean anti-cheat audit failed: " + "; ".join(audit_report["errors"])
        )
    binary = Path(lean_binary) if lean_binary is not None else find_lean_binary()
    proof = {
        "lean_binary": str(binary),
        "exit_code": 0,
        "stdout": audit_report["witness_axioms"].get("output", ""),
        "stderr": "",
        "source_sha256": audit_report["source_sha256"],
        "theorems": [LEAN_THEOREM, LEAN_COMP3_THEOREM],
        "sorry_free": True,
        "kernel_checked": True,
        "verdict": "EVIDENCE_READY",
        "anti_cheat_schema": audit_report["schema"],
        "witness_theorems": audit_report["witness_theorems"],
        "witness_axioms": audit_report["witness_axioms"],
        "statement_ast_sha256": audit_report["def_lock_before"]["lock_sha256"],
        "declaration_count": audit_report["def_lock_before"]["declaration_count"],
        "def_drift": audit_report["def_drift"],
        "lint_violations": audit_report["lint_violations"],
        "mutations": audit_report["mutations"],
        "mutations_killed": audit_report["mutations_killed"],
        "mutations_total": audit_report["mutations_total"],
    }
    if emit_lean is not None:
        proof["emitted_path"] = str(emit_lean)
        proof["emitted_file_sha256"] = emitted_sha
    certificate = build_certificate(layout, records=records, lean_proof=proof)
    errors = verify_certificate(certificate)
    if errors:
        raise CopybookError(f"internal certificate verification failed: {errors}")
    receipt_sha = _write_json_new(Path(receipt), certificate) if receipt is not None else None
    return {
        "schema": "aevion.cobol_copybook_verify_summary.v1",
        "verdict": "EVIDENCE_READY",
        "authority": "NONE",
        "promotion": "HOLD",
        "claim_ceiling": "COPYBOOK_LAYOUT_AND_PACKED_DECIMAL_EXACT_MODEL",
        "record_name": layout.record_name,
        "total_bytes": layout.total_bytes,
        "field_count": len(layout.fields),
        "overlap_count": len(layout.overlaps),
        "certificate_sha256": certificate["certificate_sha256"],
        "lean_kernel_checked": True,
        "lean_theorems": proof["theorems"],
        "record_count": len(records) if records is not None else 0,
        "receipt_path": str(receipt) if receipt is not None else None,
        "receipt_file_sha256": receipt_sha,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="aevion-cobol-cert")
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser("verify", help="Verify a copybook and emit a Lean-checked certificate")
    verify_parser.add_argument("copybook", type=Path)
    verify_parser.add_argument("--records", type=Path, default=None)
    verify_parser.add_argument("--emit-lean", type=Path, default=None)
    verify_parser.add_argument("--receipt", type=Path, default=None)
    verify_parser.add_argument("--lean-binary", type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        summary = verify_copybook(
            args.copybook,
            records_path=args.records,
            emit_lean=args.emit_lean,
            receipt=args.receipt,
            lean_binary=args.lean_binary,
        )
    except Exception as exc:
        print(f"aevion-cobol-cert: FAIL-CLOSED: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(summary, sort_keys=True, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
