"""Certificate construction and fail-closed verification for ML-KEM certs."""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any

from .mlkem_ntt import (
    AUTHORITY,
    CLAIM_CEILING,
    INV128,
    N,
    PARAM_SETS,
    PROMOTION,
    Q,
    SCHEMA,
    ZETA,
    MlKemError,
)

CERTIFICATE_SCHEMA = SCHEMA
VERDICT = "EVIDENCE_READY"
_SHA256_PATTERN = r"^[0-9a-f]{64}$"
_ARITHMETIC_KEYS = {
    "q",
    "q_prime",
    "n",
    "zeta",
    "power_128",
    "power_128_equals_minus_one",
    "power_256",
    "power_256_equals_one",
    "smallest_positive_order",
    "order_exactly_256",
    "inv128",
    "inv128_product_mod_q",
    "inv128_ok",
    "ok",
}
_REQUIRED_WITNESSES = {
    "witness_zeta_order",
    "witness_ntt_roundtrip",
    "witness_mul_ntt_equiv",
}
_ALLOWED_AXIOMS = {"propext", "Quot.sound"}
_FORBIDDEN_AXIOMS = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")
_MUTATION_NAMES = {"q_nonprime", "zeta_corrupted", "inv128_wrong"}
_ALLOWED_LINT = ([], None)


def _strict_int(value: Any) -> bool:
    return type(value) is int


def _sha256_text(value: Any) -> bool:
    return isinstance(value, str) and re.fullmatch(_SHA256_PATTERN, value) is not None


def _is_json_value(value: Any, depth: int = 0) -> bool:
    if depth > 64:
        return False
    if value is None or isinstance(value, (str, bool, int)):
        return True
    if isinstance(value, float):
        return value == value and value not in (float("inf"), float("-inf"))
    if isinstance(value, list):
        return all(_is_json_value(item, depth + 1) for item in value)
    if isinstance(value, dict):
        return all(isinstance(key, str) and _is_json_value(item, depth + 1) for key, item in value.items())
    return False


def canonical_sha256(value: Any) -> str:
    if not _is_json_value(value):
        raise MlKemError("certificate body is not finite JSON")
    raw = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def build_certificate(
    *,
    param_set: str,
    arithmetic: dict[str, Any],
    vector_report: dict[str, Any],
    lean_proof: dict[str, Any],
) -> dict[str, Any]:
    if param_set not in PARAM_SETS:
        raise MlKemError(f"unsupported parameter set: {param_set}")
    body: dict[str, Any] = {
        "schema": CERTIFICATE_SCHEMA,
        "authority": AUTHORITY,
        "promotion": PROMOTION,
        "claim_ceiling": CLAIM_CEILING,
        "verdict": VERDICT,
        "param_set": param_set,
        "parameters": dict(PARAM_SETS[param_set]),
        "q": Q,
        "n": N,
        "zeta": ZETA,
        "inv128": INV128,
        "arithmetic": arithmetic,
        "ntt_vectors": vector_report,
        "lean_proof": lean_proof,
    }
    body["certificate_sha256"] = canonical_sha256(body)
    return body


def verify_certificate(certificate: Any) -> list[str]:
    errors: list[str] = []
    if not isinstance(certificate, dict):
        return ["certificate must be a mapping"]
    if not _is_json_value(certificate):
        return ["certificate must be finite JSON"]
    if certificate.get("schema") != CERTIFICATE_SCHEMA:
        errors.append("schema mismatch")
    if certificate.get("authority") != AUTHORITY:
        errors.append("authority must be NONE")
    if certificate.get("promotion") != PROMOTION:
        errors.append("promotion must be HOLD")
    if certificate.get("claim_ceiling") != CLAIM_CEILING:
        errors.append("claim ceiling mismatch")
    if certificate.get("verdict") != VERDICT:
        errors.append("verdict must be EVIDENCE_READY")
    if not (_strict_int(certificate.get("q")) and certificate.get("q") == Q) or not (
        _strict_int(certificate.get("n")) and certificate.get("n") == N
    ):
        errors.append("ring constants mismatch")
    if not (_strict_int(certificate.get("zeta")) and certificate.get("zeta") == ZETA) or not (
        _strict_int(certificate.get("inv128")) and certificate.get("inv128") == INV128
    ):
        errors.append("zeta or inverse mismatch")
    param_set = certificate.get("param_set")
    if not isinstance(param_set, str) or param_set not in PARAM_SETS:
        errors.append("unknown parameter set")
    else:
        parameters = certificate.get("parameters")
        if (
            not isinstance(parameters, dict)
            or set(parameters) != set(PARAM_SETS[param_set])
            or any(not _strict_int(parameters[key]) or parameters[key] != PARAM_SETS[param_set][key] for key in parameters)
        ):
            errors.append("parameter set constants mismatch")
    arithmetic = certificate.get("arithmetic")
    if not isinstance(arithmetic, dict) or set(arithmetic) != _ARITHMETIC_KEYS:
        errors.append("arithmetic report malformed")
    elif arithmetic.get("ok") is not True:
        errors.append("arithmetic report not ok")
    else:
        if not (_strict_int(arithmetic.get("q")) and arithmetic.get("q") == Q):
            errors.append("arithmetic q mismatch")
        if not (_strict_int(arithmetic.get("n")) and arithmetic.get("n") == N):
            errors.append("arithmetic n mismatch")
        if not (_strict_int(arithmetic.get("zeta")) and arithmetic.get("zeta") == ZETA):
            errors.append("arithmetic zeta mismatch")
        if not (_strict_int(arithmetic.get("inv128")) and arithmetic.get("inv128") == INV128):
            errors.append("arithmetic inv128 mismatch")
        if not (_strict_int(arithmetic.get("power_128")) and arithmetic.get("power_128") == Q - 1):
            errors.append("arithmetic power_128 value mismatch")
        if not (_strict_int(arithmetic.get("power_256")) and arithmetic.get("power_256") == 1):
            errors.append("arithmetic power_256 value mismatch")
        if not (
            _strict_int(arithmetic.get("smallest_positive_order"))
            and arithmetic.get("smallest_positive_order") == 256
        ):
            errors.append("arithmetic smallest order mismatch")
        if not (_strict_int(arithmetic.get("inv128_product_mod_q")) and arithmetic.get("inv128_product_mod_q") == 1):
            errors.append("arithmetic inv128 product mismatch")
        for key in (
            "q_prime",
            "power_128_equals_minus_one",
            "power_256_equals_one",
            "order_exactly_256",
            "inv128_ok",
        ):
            if arithmetic.get(key) is not True:
                errors.append(f"arithmetic check failed: {key}")
    vector_report = certificate.get("ntt_vectors")
    if not isinstance(vector_report, dict) or set(vector_report) != {"vectors_checked", "rows", "all_ok"}:
        errors.append("NTT vector report malformed")
    elif vector_report.get("all_ok") is not True:
        errors.append("NTT vector report not ok")
    else:
        rows = vector_report.get("rows")
        checked = vector_report.get("vectors_checked")
        if not isinstance(rows, list) or len(rows) < 5:
            errors.append("NTT vector report has too few vectors")
        elif not _strict_int(checked) or checked != len(rows):
            errors.append("NTT vectors_checked mismatch")
        else:
            seen_names: set[str] = set()
            for row in rows:
                if not isinstance(row, dict):
                    errors.append("NTT vector row is not a mapping")
                    continue
                name = row.get("name")
                if (
                    not isinstance(name, str)
                    or not name
                    or name != name.strip()
                    or name in seen_names
                    or len(name) > 128
                    or any(ord(ch) < 32 or ord(ch) == 127 for ch in name)
                ):
                    errors.append("NTT vector row name malformed or duplicate")
                else:
                    seen_names.add(name)
                if row.get("roundtrip_ok") is not True or row.get("mul_equiv_ok") is not True:
                    errors.append(f"NTT vector row failed: {name}")
                if not _sha256_text(row.get("product_sha256")):
                    errors.append("NTT vector row product hash malformed")
    proof = certificate.get("lean_proof")
    if not isinstance(proof, dict):
        errors.append("lean_proof missing or malformed")
    else:
        if proof.get("verdict") != VERDICT:
            errors.append("lean proof verdict must be EVIDENCE_READY")
        if proof.get("kernel_checked") is not True or proof.get("sorry_free") is not True:
            errors.append("Lean kernel check not clean")
        if not _strict_int(proof.get("exit_code")) or proof.get("exit_code") != 0:
            errors.append("Lean exit code not zero")
        witnesses = proof.get("witness_theorems")
        if (
            not isinstance(witnesses, list)
            or not witnesses
            or any(not isinstance(item, str) or not item for item in witnesses)
            or len(set(witnesses)) != len(witnesses)
            or not _REQUIRED_WITNESSES.issubset(set(witnesses))
        ):
            errors.append("required witness theorems missing")
        axioms = proof.get("witness_axioms")
        if not isinstance(axioms, dict) or not isinstance(axioms.get("output"), str):
            errors.append("witness axiom report malformed")
        else:
            output = axioms["output"]
            for bad in _FORBIDDEN_AXIOMS:
                if bad in output:
                    errors.append(f"forbidden axiom dependency: {bad}")
            for match in re.finditer(r"depends on axioms: \[([^\]]*)\]", output):
                names = [part.strip() for part in match.group(1).split(",") if part.strip()]
                for name in names:
                    if name not in _ALLOWED_AXIOMS:
                        errors.append(f"unexpected axiom dependency: {name}")
        statement_hash = proof.get("statement_ast_sha256")
        if not _sha256_text(statement_hash):
            errors.append("statement AST hash missing or malformed")
        if proof.get("def_drift") is not False:
            errors.append("definition drift not false")
        if proof.get("lint_violations") not in _ALLOWED_LINT:
            errors.append("Lean lint violations present")
        declaration_count = proof.get("declaration_count")
        if not _strict_int(declaration_count) or declaration_count <= 0:
            errors.append("declaration count malformed")
        mutations = proof.get("mutations")
        if not isinstance(mutations, list) or len(mutations) != 3:
            errors.append("expected exactly 3 mutation records")
        else:
            seen_mutations: set[str] = set()
            for mutation in mutations:
                if not isinstance(mutation, dict):
                    errors.append("mutation record malformed")
                    continue
                name = mutation.get("name")
                if name not in _MUTATION_NAMES or name in seen_mutations:
                    errors.append("mutation name malformed or duplicate")
                else:
                    seen_mutations.add(name)
                if mutation.get("applied") is not True or mutation.get("killed") is not True:
                    errors.append(f"mutation did not kill: {name}")
            if seen_mutations != _MUTATION_NAMES:
                errors.append("mutation set incomplete")
        if (
            not _strict_int(proof.get("mutations_killed"))
            or not _strict_int(proof.get("mutations_total"))
            or proof.get("mutations_killed") != 3
            or proof.get("mutations_total") != 3
        ):
            errors.append("mutation kill count must be 3/3")
    body = dict(certificate)
    claimed = body.pop("certificate_sha256", None)
    if not _sha256_text(claimed):
        errors.append("certificate_sha256 must be lowercase SHA-256")
    else:
        try:
            recomputed = canonical_sha256(body)
        except MlKemError:
            errors.append("certificate body is not canonical JSON")
        else:
            if claimed != recomputed:
                errors.append("certificate_sha256 mismatch")
    return errors
