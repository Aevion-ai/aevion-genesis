"""CLI for aevion-pqc-cert."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

from .auditor import audit_lean_source
from .certificate import build_certificate, verify_certificate
from .lean_gen import (
    LEAN_PARAM_THEOREM,
    find_lean_binary,
    generate_lean,
    write_lean_file,
)
from .mlkem_ntt import PARAM_SETS, MlKemError, verify_param_set

MAX_RECEIPT_TARGET_BYTES = 4_000_000


def _write_json_new(path: Path, value: dict[str, Any]) -> str:
    candidate = Path(path)
    if candidate.exists():
        raise FileExistsError(f"refusing to overwrite existing receipt: {candidate}")
    if candidate.is_symlink():
        raise MlKemError("receipt output symlink rejected")
    raw = (json.dumps(value, sort_keys=True, ensure_ascii=True, indent=2) + "\n").encode("utf-8")
    if len(raw) > MAX_RECEIPT_TARGET_BYTES:
        raise MlKemError("receipt output exceeds size limit")
    candidate.parent.mkdir(parents=True, exist_ok=True)
    candidate.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


def verify_pqc(
    param_set: str,
    *,
    emit_lean: Path | None = None,
    receipt: Path | None = None,
    lean_binary: Path | None = None,
) -> dict[str, Any]:
    arith_report = verify_param_set(param_set)
    lean_source = generate_lean(param_set)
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
        raise MlKemError(
            "Lean anti-cheat audit failed: " + "; ".join(audit_report["errors"])
        )
    binary = Path(lean_binary) if lean_binary is not None else find_lean_binary()
    proof = {
        "lean_binary": str(binary),
        "exit_code": 0,
        "stdout": audit_report["witness_axioms"].get("output", ""),
        "stderr": "",
        "source_sha256": audit_report["source_sha256"],
        "theorems": [
            "witness_zeta_order",
            "witness_ntt_roundtrip",
            "witness_mul_ntt_equiv",
            LEAN_PARAM_THEOREM,
        ],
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
    certificate = build_certificate(
        param_set=param_set,
        arithmetic=arith_report["arithmetic"],
        vector_report=arith_report["ntt_vectors"],
        lean_proof=proof,
    )
    errors = verify_certificate(certificate)
    if errors:
        raise MlKemError(f"internal certificate verification failed: {errors}")
    receipt_sha = _write_json_new(Path(receipt), certificate) if receipt is not None else None
    return {
        "schema": "aevion.pqc_verify_summary.v1",
        "verdict": "EVIDENCE_READY",
        "authority": "NONE",
        "promotion": "HOLD",
        "claim_ceiling": "FIPS203_MLKEM_RING_AND_NTT_EXACT_MODEL",
        "param_set": param_set,
        "parameters": arith_report["parameters"],
        "q": arith_report["q"],
        "n": arith_report["n"],
        "zeta": arith_report["zeta"],
        "inv128": arith_report["inv128"],
        "zetas_sha256": arith_report["zetas_sha256"],
        "vectors_checked": arith_report["ntt_vectors"]["vectors_checked"],
        "witness_theorems": proof["witness_theorems"],
        "mutations_killed": f"{proof['mutations_killed']}/{proof['mutations_total']}",
        "statement_ast_sha256": proof["statement_ast_sha256"],
        "certificate_sha256": certificate["certificate_sha256"],
        "receipt_path": str(receipt) if receipt is not None else None,
        "receipt_file_sha256": receipt_sha,
        "emitted_lean_path": str(emit_lean) if emit_lean is not None else None,
        "emitted_lean_sha256": emitted_sha,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="aevion-pqc-cert")
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser(
        "verify", help="Verify ML-KEM arithmetic and emit a Lean-checked certificate"
    )
    verify_parser.add_argument(
        "--param-set",
        required=True,
        choices=sorted(PARAM_SETS),
    )
    verify_parser.add_argument("--emit-lean", type=Path, default=None)
    verify_parser.add_argument("--receipt", type=Path, default=None)
    verify_parser.add_argument("--lean-binary", type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        summary = verify_pqc(
            args.param_set,
            emit_lean=args.emit_lean,
            receipt=args.receipt,
            lean_binary=args.lean_binary,
        )
    except Exception as exc:
        print(f"aevion-pqc-cert: FAIL-CLOSED: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(summary, sort_keys=True, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
