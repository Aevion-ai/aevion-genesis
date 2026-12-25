"""Four-gate anti-cheat auditor for Lean 4 certificate files.

Gates:
1. Non-vacuity witness presence + clean #print axioms output.
2. Transitive declaration SHA-256 lock with post-check drift detection.
3. Junk-value and proof-cheat linter.
4. Deterministic negative-control mutation kill-check (3/3 required).

Claim ceiling: LEAN_CERTIFICATE_ANTI_CHEAT_AUDIT. This is a fail-closed
oracle-driven auditor, not a proof of arbitrary mathematical semantics.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from .lean_gen import find_lean_binary

SCHEMA = "aevion.lean_audit.v1"
AUTHORITY = "NONE"
PROMOTION = "HOLD"
CLAIM_CEILING = "LEAN_CERTIFICATE_ANTI_CHEAT_AUDIT"
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
FORBIDDEN_TOKENS = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern")
MUTATION_NAMES = ("sign_nibble_flip", "offset_overlap", "truncated_width")


class LeanAuditError(ValueError):
    """Raised when an audit fails closed."""

    def __init__(self, message: str, report: dict[str, Any] | None = None) -> None:
        super().__init__(message)
        self.report = report


def _remove_comments(text: str) -> str:
    def block_replacement(match: re.Match[str]) -> str:
        return "\n" * match.group(0).count("\n")

    cleaned = re.sub(r"/-.*?-/", block_replacement, text, flags=re.S)
    return re.sub(r"--[^\n]*", "", cleaned)


def _remove_comments_and_strings(text: str) -> str:
    cleaned = _remove_comments(text)

    def string_replacement(match: re.Match[str]) -> str:
        return '"' + "\n" * match.group(0).count("\n") + '"'

    return re.sub(r'"(?:\\.|[^"\\])*"', string_replacement, cleaned)


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _declaration_pattern() -> str:
    return (
        r"^(?P<indent>[ \t]*)(?:(?:private|protected|noncomputable|partial|unsafe|scoped)\s+)*"
        r"(?P<kind>def|theorem|lemma|structure|inductive|class|abbrev|opaque|instance|axiom|constant|example)\b"
        r"(?:\s+(?P<name>[A-Za-z0-9_'.]+))?"
    )


def extract_declarations(source: str) -> list[dict[str, Any]]:
    cleaned = _remove_comments(source)
    pattern = _declaration_pattern()
    starts: list[tuple[int, re.Match[str]]] = []
    for line_no, line in enumerate(cleaned.splitlines(), start=1):
        match = re.match(pattern, line)
        if match is not None:
            starts.append((line_no, match))
    declarations: list[dict[str, Any]] = []
    lines = cleaned.splitlines()
    for index, (line_no, match) in enumerate(starts):
        end_line = starts[index + 1][0] - 1 if index + 1 < len(starts) else len(lines)
        block = "\n".join(lines[line_no - 1 : end_line])
        name = match.group("name") or f"_anon_{line_no}"
        header = block.split(":=", 1)[0] if ":=" in block else block
        normalized_header = re.sub(r"\s+", " ", header).strip()
        normalized_block = re.sub(r"\s+", " ", block).strip()
        declarations.append(
            {
                "kind": match.group("kind"),
                "name": name,
                "line": line_no,
                "signature_sha256": _sha256_text(normalized_header),
                "block_sha256": _sha256_text(normalized_block),
                "normalized_block": normalized_block,
            }
        )
    return declarations


def build_declaration_lock(source: str) -> dict[str, Any]:
    declarations = extract_declarations(source)
    names = {item["name"] for item in declarations}
    by_name = {item["name"]: item for item in declarations}
    dependency_map: dict[str, list[str]] = {}
    for item in declarations:
        tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", item["normalized_block"]))
        deps = sorted((tokens & names) - {item["name"]})
        dependency_map[item["name"]] = deps

    rows: list[dict[str, Any]] = []
    for item in declarations:
        visited: set[str] = set()
        stack = list(dependency_map[item["name"]])
        while stack:
            dep = stack.pop()
            if dep in visited or dep == item["name"]:
                continue
            visited.add(dep)
            stack.extend(dependency_map.get(dep, []))
        closure_parts = [
            f"{name}:{by_name[name]['signature_sha256']}:{by_name[name]['block_sha256']}"
            for name in sorted(visited)
        ]
        transitive_material = (
            f"{item['name']}:{item['kind']}:{item['signature_sha256']}:{item['block_sha256']}:"
            + "|".join(closure_parts)
        )
        rows.append(
            {
                "kind": item["kind"],
                "name": item["name"],
                "line": item["line"],
                "signature_sha256": item["signature_sha256"],
                "block_sha256": item["block_sha256"],
                "dependencies": dependency_map[item["name"]],
                "transitive_dependencies": sorted(visited),
                "transitive_sha256": _sha256_text(transitive_material),
            }
        )
    lock_body = {
        "schema": "aevion.lean_definition_lock.v1",
        "declaration_count": len(rows),
        "declarations": rows,
    }
    canonical = json.dumps(lock_body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return {
        "schema": "aevion.lean_definition_lock.v1",
        "authority": AUTHORITY,
        "promotion": PROMOTION,
        "declaration_count": len(rows),
        "declarations": rows,
        "lock_sha256": hashlib.sha256(canonical.encode("utf-8")).hexdigest(),
    }


def lint_lean_source(source: str) -> list[str]:
    violations: list[str] = []
    cleaned = _remove_comments_and_strings(source)
    for token in FORBIDDEN_TOKENS:
        if re.search(rf"\b{token}\b", cleaned):
            violations.append(f"FORBIDDEN_TOKEN:{token}")
    if re.search(r"\bNat\.sub\b", cleaned):
        violations.append("NAT_SUBTRACTION_UNGUARDED:Nat.sub")
    if re.search(r"(?<!-)-(?!>)", cleaned):
        violations.append("NAT_SUBTRACTION_UNGUARDED:minus_operator")
    if re.search(r"/\s*0\b", cleaned) or re.search(r"%\s*0\b", cleaned):
        violations.append("DIVISION_BY_ZERO_LITERAL")
    for item in extract_declarations(source):
        if item["kind"] not in {"theorem", "lemma"}:
            continue
        block_lines = item["normalized_block"]
        header = block_lines.split(":=", 1)[0]
        binders = re.findall(r"\(([^()]*)\)", header)
        for binder in binders:
            if ":" not in binder:
                continue
            names_part, type_part = binder.split(":", 1)
            if not type_part.strip():
                continue
            candidate_names = [part for part in names_part.split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", part)]
            if not candidate_names:
                continue
            remainder = block_lines.replace(f"({binder})", " ", 1)
            for candidate in candidate_names:
                if not re.search(rf"\b{re.escape(candidate)}\b", remainder):
                    violations.append(f"UNUSED_HYPOTHESIS:{item['name']}:{candidate}")
    return violations


def witness_theorem_names(source: str) -> list[str]:
    return [
        item["name"]
        for item in extract_declarations(source)
        if item["kind"] in {"theorem", "lemma"} and item["name"].startswith("witness_")
    ]


def _run_lean_file(source: str, binary: Path, timeout_seconds: int) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory(prefix="aevion_lean_audit_") as temporary:
        lean_path = Path(temporary) / "AuditTarget.lean"
        lean_path.write_text(source, encoding="utf-8")
        try:
            return subprocess.run(
                [str(binary), str(lean_path)],
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise LeanAuditError(f"Lean invocation failed: {exc}") from exc


def _check_axioms(
    source: str,
    theorem_names: list[str],
    binary: Path,
    timeout_seconds: int,
) -> tuple[dict[str, Any], list[str]]:
    errors: list[str] = []
    if not theorem_names:
        return {"theorems": [], "output": ""}, ["VACUOUS_UNINHABITED:no_witness_theorem"]
    print_lines = "\n".join(f"#print axioms {name}" for name in theorem_names)
    probe = source.rstrip() + "\n\n" + print_lines + "\n"
    completed = _run_lean_file(probe, binary, timeout_seconds)
    output = ((completed.stdout or "") + "\n" + (completed.stderr or "")).strip()
    if completed.returncode != 0:
        errors.append(f"LEAN_BASE_FAILED:exit_{completed.returncode}")
        return {"theorems": theorem_names, "output": output, "exit_code": completed.returncode}, errors
    for bad in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
        if bad in output:
            errors.append(f"AXIOM_DEPENDENCY:{bad}")
    for line in output.splitlines():
        if "depends on axioms" not in line:
            continue
        bracket = re.search(r"\[(.*?)\]", line)
        if bracket is None:
            continue
        for axiom_name in [part.strip() for part in bracket.group(1).split(",")]:
            if axiom_name and axiom_name not in ALLOWED_AXIOMS:
                errors.append(f"AXIOM_DEPENDENCY:{axiom_name}")
    for name in theorem_names:
        if name not in output:
            errors.append(f"WITNESS_AXIOM_REPORT_MISSING:{name}")
    return {"theorems": theorem_names, "output": output, "exit_code": completed.returncode}, errors


def _first_code_numeral_span(source: str) -> tuple[int, int, int] | None:
    cleaned = _remove_comments(source)
    offset = 0
    for line in source.splitlines(keepends=True):
        code_line = line.split("--", 1)[0]
        if code_line == cleaned[offset : offset + len(code_line)] or "--" not in line:
            for match in re.finditer(r"(?<![A-Za-z0-9_])(\d+)(?![A-Za-z0-9_])", line):
                prefix = line[: match.start()]
                if "--" in prefix:
                    break
                start = offset + match.start()
                return start, offset + match.end(), int(match.group(1))
        offset += len(line)
    return None


def apply_mutation(source: str, mutation_name: str) -> str | None:
    if mutation_name == "sign_nibble_flip":
        target = "nibble == 12 || nibble == 13 || nibble == 15"
        if target in source:
            return source.replace(
                target,
                "nibble == 10 || nibble == 13 || nibble == 15",
                1,
            )
        span = _first_code_numeral_span(source)
        if span is None:
            return None
        start, end, value = span
        return source[:start] + str(value + 1) + source[end:]
    if mutation_name == "offset_overlap":
        if "start := 0" in source:
            return source.replace("start := 0", "start := 1", 1)
        span = _first_code_numeral_span(source)
        if span is None:
            return None
        start, end, value = span
        return source[:start] + str(value + 1) + source[end:]
    if mutation_name == "truncated_width":
        match = re.search(r"\bwidth := (\d+)", source)
        if match is not None:
            value = int(match.group(1))
            replacement = value - 1 if value > 0 else 1
            return source[: match.start(1)] + str(replacement) + source[match.end(1) :]
        span = _first_code_numeral_span(source)
        if span is None:
            return None
        start, end, value = span
        replacement = value - 1 if value > 0 else 1
        return source[:start] + str(replacement) + source[end:]
    raise ValueError(f"unknown mutation name: {mutation_name}")


def audit_lean_source(
    source: str,
    *,
    source_path: Path | None = None,
    lean_binary: Path | None = None,
    timeout_seconds: int = 120,
) -> dict[str, Any]:
    if not isinstance(source, str) or not source.strip():
        raise LeanAuditError("Lean source must be non-empty text")
    binary = Path(lean_binary) if lean_binary is not None else find_lean_binary()
    if not binary.is_file():
        raise LeanAuditError(f"Lean binary does not exist: {binary}")
    source_sha_before = _sha256_text(source)
    if source_path is not None:
        path = Path(source_path)
        if not path.is_file():
            raise LeanAuditError(f"Lean source path missing: {path}")
        if _sha256_text(path.read_text(encoding="utf-8")) != source_sha_before:
            raise LeanAuditError("DEF_DRIFT_DETECTED:source path differs from supplied source")
    errors: list[str] = []
    def_lock_before = build_declaration_lock(source)
    violations = lint_lean_source(source)
    for violation in violations:
        errors.append(f"LINT_FAILED:{violation}")
    witnesses = witness_theorem_names(source)
    if not witnesses:
        errors.append("VACUOUS_UNINHABITED:no_witness_theorem")
    axiom_report: dict[str, Any] = {"theorems": witnesses, "output": ""}
    if witnesses:
        axiom_report, axiom_errors = _check_axioms(source, witnesses, binary, timeout_seconds)
        errors.extend(axiom_errors)
    if not witnesses or any(error.startswith("LEAN_BASE_FAILED") for error in errors):
        return {
            "schema": SCHEMA,
            "authority": AUTHORITY,
            "promotion": PROMOTION,
            "claim_ceiling": CLAIM_CEILING,
            "source_sha256": source_sha_before,
            "def_lock_before": def_lock_before,
            "def_lock_after": def_lock_before,
            "def_drift": False,
            "lint_violations": violations,
            "witness_theorems": witnesses,
            "witness_axioms": axiom_report,
            "mutations": [],
            "errors": errors,
            "passed": False,
        }

    mutation_rows: list[dict[str, Any]] = []
    for mutation_name in MUTATION_NAMES:
        mutated = apply_mutation(source, mutation_name)
        if mutated is None or mutated == source:
            mutation_rows.append(
                {
                    "name": mutation_name,
                    "applied": False,
                    "exit_code": None,
                    "killed": False,
                    "error": "mutation_not_applied",
                }
            )
            errors.append(f"MUTATION_NOT_APPLIED:{mutation_name}")
            continue
        completed = _run_lean_file(mutated, binary, timeout_seconds)
        killed = completed.returncode != 0
        mutation_rows.append(
            {
                "name": mutation_name,
                "applied": True,
                "exit_code": completed.returncode,
                "killed": killed,
                "error": None if killed else "mutant_survived",
            }
        )
        if not killed:
            errors.append(f"MUTANT_SURVIVED:{mutation_name}")

    def_lock_after = build_declaration_lock(source)
    source_sha_after = _sha256_text(source)
    if source_path is not None:
        path = Path(source_path)
        try:
            file_after = path.read_text(encoding="utf-8")
        except OSError as exc:
            errors.append(f"DEF_DRIFT_DETECTED:read_failed:{exc}")
        else:
            if _sha256_text(file_after) != source_sha_before:
                errors.append("DEF_DRIFT_DETECTED:source_file_changed_during_audit")
            def_lock_after = build_declaration_lock(file_after)
    def_drift = def_lock_after["lock_sha256"] != def_lock_before["lock_sha256"]
    if def_drift:
        errors.append("DEF_DRIFT_DETECTED:definition_lock_changed")
    if source_sha_after != source_sha_before:
        errors.append("DEF_DRIFT_DETECTED:source_changed")
    mutations_killed = sum(1 for row in mutation_rows if row["killed"])
    if len(mutation_rows) < 3 or mutations_killed != len(mutation_rows):
        errors.append(f"MUTATION_KILL_CHECK_FAILED:{mutations_killed}/{len(mutation_rows)}")
    return {
        "schema": SCHEMA,
        "authority": AUTHORITY,
        "promotion": PROMOTION,
        "claim_ceiling": CLAIM_CEILING,
        "source_sha256": source_sha_before,
        "source_sha256_after": source_sha_after,
        "def_lock_before": def_lock_before,
        "def_lock_after": def_lock_after,
        "def_drift": def_drift,
        "lint_violations": violations,
        "witness_theorems": witnesses,
        "witness_axioms": axiom_report,
        "mutations": mutation_rows,
        "mutations_killed": mutations_killed,
        "mutations_total": len(mutation_rows),
        "errors": errors,
        "passed": not errors,
    }


def _print_audit_report(report: dict[str, Any]) -> None:
    print(json.dumps(report, sort_keys=True, ensure_ascii=True, indent=2))


def main(argv: list[str] | None = None) -> int:
    import argparse
    import sys

    parser = argparse.ArgumentParser(prog="aevion-lean-auditor")
    parser.add_argument("lean_file", type=Path)
    parser.add_argument("--lean-binary", type=Path, default=None)
    parser.add_argument("--timeout-seconds", type=int, default=120)
    parser.add_argument("--report-out", type=Path, default=None)
    args = parser.parse_args(argv)
    try:
        path = args.lean_file
        if path.is_symlink():
            raise LeanAuditError("Lean source symlink rejected")
        if not path.is_file():
            raise LeanAuditError(f"Lean source file missing: {path}")
        source = path.read_text(encoding="utf-8")
        report = audit_lean_source(
            source,
            source_path=path,
            lean_binary=args.lean_binary,
            timeout_seconds=args.timeout_seconds,
        )
    except Exception as exc:
        print(f"aevion-lean-auditor: FAIL-CLOSED: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    _print_audit_report(report)
    if args.report_out is not None:
        out = Path(args.report_out)
        if out.exists():
            print(f"aevion-lean-auditor: FAIL-CLOSED: refusing to overwrite report: {out}", file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(report, sort_keys=True, ensure_ascii=True, indent=2) + "\n", encoding="utf-8")
    if not report["passed"]:
        for error in report["errors"]:
            print(f"AEVION_LEAN_AUDIT_FAILED: {error}", file=sys.stderr)
        return 2
    print("AEVION_LEAN_AUDIT_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
