#!/usr/bin/env python3
"""Standalone four-gate anti-cheat auditor CLI for Lean 4 certificate files.

Gates:
A. Non-vacuity witness theorems present and #print axioms clean.
B. Transitive declaration/statement SHA-256 lock with drift detection.
C. Junk-value and proof-cheat linter.
D. Three negative-control mutations must all be rejected by the Lean kernel.

The CLI auto-selects the COBOL-certificate or ML-KEM-certificate mutation
profile from the source content, and otherwise uses the fail-closed generic
profile (three distinct numeral mutations required).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from aevion_cobol_cert.auditor import audit_lean_source as audit_cobol_source
from aevion_pqc_cert.auditor import audit_lean_source as audit_pqc_source


def _choose_profile(source: str, requested: str) -> tuple[str, object]:
    if requested == "pqc":
        return "pqc", audit_pqc_source
    if requested == "cobol":
        return "cobol", audit_cobol_source
    if requested != "auto":
        raise ValueError(f"unsupported profile: {requested}")
    if "def q : Nat := 3329" in source and "witness_zeta_order" in source:
        return "pqc", audit_pqc_source
    if "structure FieldRow" in source or "copybook_layout_certified" in source:
        return "cobol", audit_cobol_source
    return "cobol-generic", audit_cobol_source


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="aevion-lean-auditor")
    parser.add_argument("lean_file", type=Path)
    parser.add_argument("--profile", choices=["auto", "cobol", "pqc"], default="auto")
    parser.add_argument("--lean-binary", type=Path, default=None)
    parser.add_argument("--timeout-seconds", type=int, default=120)
    parser.add_argument("--report-out", type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        path = args.lean_file
        if path.is_symlink():
            raise ValueError("Lean source symlink rejected")
        if not path.is_file():
            raise ValueError(f"Lean source file missing: {path}")
        source = path.read_text(encoding="utf-8")
        profile, auditor = _choose_profile(source, args.profile)
        report = auditor(
            source,
            source_path=path,
            lean_binary=args.lean_binary,
            timeout_seconds=args.timeout_seconds,
        )
        report["profile"] = profile
    except Exception as exc:
        print(f"aevion-lean-auditor: FAIL-CLOSED: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    if args.report_out is not None:
        out = Path(args.report_out)
        if out.exists():
            print(f"aevion-lean-auditor: FAIL-CLOSED: refusing to overwrite report: {out}", file=sys.stderr)
            return 1
        try:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(
                json.dumps(report, sort_keys=True, ensure_ascii=True, indent=2) + "\n",
                encoding="utf-8",
            )
        except OSError as exc:
            print(f"aevion-lean-auditor: FAIL-CLOSED: report write failed: {exc}", file=sys.stderr)
            return 1
    print(json.dumps(report, sort_keys=True, ensure_ascii=True, indent=2))
    if not report.get("passed"):
        for error in report.get("errors", []):
            print(f"AEVION_LEAN_AUDIT_FAILED: {error}", file=sys.stderr)
        return 2
    print("AEVION_LEAN_AUDIT_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
