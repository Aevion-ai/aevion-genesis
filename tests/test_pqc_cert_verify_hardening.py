"""Fail-closed verifier regressions for the ML-KEM certificate."""

from __future__ import annotations

import copy
import hashlib
import json

import pytest

from aevion_pqc_cert import cli
from aevion_pqc_cert.certificate import canonical_sha256, verify_certificate
from aevion_pqc_cert.mlkem_ntt import MlKemError


@pytest.fixture(scope="module")
def valid_certificate():
    report = cli.verify_pqc("ML-KEM-768")
    assert report["verdict"] == "EVIDENCE_READY"
    # Reconstruct through the same public builder path without re-running Lean.
    from aevion_pqc_cert.certificate import build_certificate
    from aevion_pqc_cert.mlkem_ntt import verify_param_set

    arith = verify_param_set("ML-KEM-768")
    lean_proof = {
        "lean_binary": "lean",
        "exit_code": 0,
        "stdout": "",
        "stderr": "",
        "source_sha256": "a" * 64,
        "theorems": [
            "witness_zeta_order",
            "witness_ntt_roundtrip",
            "witness_mul_ntt_equiv",
            "mlkem_parametric_certified",
        ],
        "sorry_free": True,
        "kernel_checked": True,
        "verdict": "EVIDENCE_READY",
        "anti_cheat_schema": "aevion.lean_audit.v1",
        "witness_theorems": [
            "witness_zeta_order",
            "witness_ntt_roundtrip",
            "witness_mul_ntt_equiv",
        ],
        "witness_axioms": {
            "theorems": [
                "witness_zeta_order",
                "witness_ntt_roundtrip",
                "witness_mul_ntt_equiv",
            ],
            "output": "'witness_zeta_order' does not depend on any axioms\n",
        },
        "statement_ast_sha256": "b" * 64,
        "declaration_count": 12,
        "def_drift": False,
        "lint_violations": [],
        "mutations": [
            {"name": "q_nonprime", "applied": True, "killed": True},
            {"name": "zeta_corrupted", "applied": True, "killed": True},
            {"name": "inv128_wrong", "applied": True, "killed": True},
        ],
        "mutations_killed": 3,
        "mutations_total": 3,
    }
    cert = build_certificate(
        param_set="ML-KEM-768",
        arithmetic=arith["arithmetic"],
        vector_report=arith["ntt_vectors"],
        lean_proof=lean_proof,
    )
    assert verify_certificate(cert) == []
    return cert


def _resign(cert: dict) -> dict:
    body = {key: value for key, value in cert.items() if key != "certificate_sha256"}
    cert["certificate_sha256"] = canonical_sha256(body)
    return cert


def test_valid_certificate_and_non_json_rejection(valid_certificate):
    assert verify_certificate(valid_certificate) == []
    assert verify_certificate([]) == ["certificate must be a mapping"]
    bad = copy.deepcopy(valid_certificate)
    bad["extra"] = float("nan")
    assert verify_certificate(bad) == ["certificate must be finite JSON"]
    with pytest.raises(MlKemError, match="finite JSON"):
        canonical_sha256({"x": float("inf")})


@pytest.mark.parametrize(
    "mutate",
    [
        lambda c: c.__setitem__("schema", "wrong"),
        lambda c: c.__setitem__("authority", "OWNER"),
        lambda c: c.__setitem__("promotion", "CERTIFIED"),
        lambda c: c.__setitem__("claim_ceiling", "FULL"),
        lambda c: c.__setitem__("verdict", "CERTIFIED"),
        lambda c: c.__setitem__("q", True),
        lambda c: c.__setitem__("n", 255),
        lambda c: c.__setitem__("zeta", True),
        lambda c: c.__setitem__("inv128", 3301),
        lambda c: c.__setitem__("param_set", "ML-KEM-999"),
        lambda c: c.__setitem__("parameters", {"k": 2}),
        lambda c: c["parameters"].__setitem__("k", True),
        lambda c: c["parameters"].__setitem__("k", 9),
        lambda c: c["parameters"].pop("k"),
        lambda c: c["parameters"].__setitem__("extra", 1),
    ],
)
def test_identity_and_parameter_mutations_reject(valid_certificate, mutate):
    cert = copy.deepcopy(valid_certificate)
    mutate(cert)
    _resign(cert)
    assert verify_certificate(cert)


@pytest.mark.parametrize(
    "mutate",
    [
        lambda a: a.pop("ok"),
        lambda a: a.__setitem__("ok", 1),
        lambda a: a.__setitem__("extra", True),
        lambda a: a.__setitem__("q", 3327),
        lambda a: a.__setitem__("n", True),
        lambda a: a.__setitem__("zeta", 19),
        lambda a: a.__setitem__("inv128", 3301),
        lambda a: a.__setitem__("power_128", 1),
        lambda a: a.__setitem__("power_256", True),
        lambda a: a.__setitem__("smallest_positive_order", 128),
        lambda a: a.__setitem__("inv128_product_mod_q", 2),
        lambda a: a.__setitem__("q_prime", 1),
        lambda a: a.__setitem__("order_exactly_256", False),
        lambda a: a.__setitem__("inv128_ok", None),
    ],
)
def test_arithmetic_report_mutations_reject(valid_certificate, mutate):
    cert = copy.deepcopy(valid_certificate)
    mutate(cert["arithmetic"])
    _resign(cert)
    assert verify_certificate(cert)


@pytest.mark.parametrize(
    "mutate",
    [
        lambda v: v.pop("all_ok"),
        lambda v: v.__setitem__("all_ok", 1),
        lambda v: v.__setitem__("extra", True),
        lambda v: v.__setitem__("rows", []),
        lambda v: v.__setitem__("vectors_checked", True),
        lambda v: v.__setitem__("vectors_checked", 4),
        lambda v: v["rows"].__setitem__(0, "bad"),
        lambda v: v["rows"][0].__setitem__("name", ""),
        lambda v: v["rows"][0].__setitem__("name", " bad"),
        lambda v: v["rows"][0].__setitem__("name", "x\ny"),
        lambda v: v["rows"][0].__setitem__("name", 123),
        lambda v: v["rows"][1].__setitem__("name", v["rows"][0]["name"]),
        lambda v: v["rows"][0].__setitem__("roundtrip_ok", 1),
        lambda v: v["rows"][0].__setitem__("mul_equiv_ok", False),
        lambda v: v["rows"][0].__setitem__("product_sha256", "BAD"),
        lambda v: v["rows"][0].__setitem__("product_sha256", "A" * 64),
    ],
)
def test_vector_report_mutations_reject(valid_certificate, mutate):
    cert = copy.deepcopy(valid_certificate)
    mutate(cert["ntt_vectors"])
    _resign(cert)
    assert verify_certificate(cert)


@pytest.mark.parametrize(
    "mutate",
    [
        lambda p: p.__setitem__("verdict", "CERTIFIED"),
        lambda p: p.__setitem__("kernel_checked", 1),
        lambda p: p.__setitem__("sorry_free", False),
        lambda p: p.__setitem__("exit_code", True),
        lambda p: p.__setitem__("exit_code", 1),
        lambda p: p.__setitem__("witness_theorems", []),
        lambda p: p.__setitem__("witness_theorems", ["witness_zeta_order"]),
        lambda p: p.__setitem__("witness_theorems", ["witness_zeta_order", "witness_zeta_order", "witness_ntt_roundtrip", "witness_mul_ntt_equiv"]),
        lambda p: p.__setitem__("witness_axioms", "bad"),
        lambda p: p.__setitem__("witness_axioms", {"output": "depends on axioms: [Classical.choice]"}),
        lambda p: p.__setitem__("witness_axioms", {"output": "depends on axioms: [propext, Classical.choice]"}),
        lambda p: p.__setitem__("statement_ast_sha256", "bad"),
        lambda p: p.__setitem__("statement_ast_sha256", "A" * 64),
        lambda p: p.__setitem__("def_drift", 0),
        lambda p: p.__setitem__("lint_violations", ["X"]),
        lambda p: p.__setitem__("lint_violations", {"bad": True}),
        lambda p: p.__setitem__("declaration_count", True),
        lambda p: p.__setitem__("declaration_count", 0),
        lambda p: p.__setitem__("mutations", []),
        lambda p: p.__setitem__("mutations", [{"name": "q_nonprime", "applied": True, "killed": True}]),
        lambda p: p["mutations"].__setitem__(0, "bad"),
        lambda p: p["mutations"][0].__setitem__("name", "unknown"),
        lambda p: p["mutations"][1].__setitem__("name", "q_nonprime"),
        lambda p: p["mutations"][0].__setitem__("applied", 1),
        lambda p: p["mutations"][0].__setitem__("killed", False),
        lambda p: p.__setitem__("mutations_killed", True),
        lambda p: p.__setitem__("mutations_killed", 2),
        lambda p: p.__setitem__("mutations_total", 4),
    ],
)
def test_lean_proof_mutations_reject(valid_certificate, mutate):
    cert = copy.deepcopy(valid_certificate)
    mutate(cert["lean_proof"])
    _resign(cert)
    assert verify_certificate(cert)


def test_digest_must_be_lowercase_sha256(valid_certificate):
    cert = copy.deepcopy(valid_certificate)
    cert["certificate_sha256"] = "A" * 64
    assert any("lowercase SHA-256" in item for item in verify_certificate(cert))
    cert = copy.deepcopy(valid_certificate)
    cert["certificate_sha256"] = True
    assert any("lowercase SHA-256" in item for item in verify_certificate(cert))
    cert = copy.deepcopy(valid_certificate)
    cert["certificate_sha256"] = "0" * 64
    assert any("mismatch" in item for item in verify_certificate(cert))


def test_accepted_axiom_whitelist_only():
    from aevion_pqc_cert.certificate import _ALLOWED_AXIOMS

    assert _ALLOWED_AXIOMS == {"propext", "Quot.sound"}
    assert "sorryAx" not in _ALLOWED_AXIOMS


def test_whitelisted_axiom_output_is_accepted(valid_certificate):
    cert = copy.deepcopy(valid_certificate)
    cert["lean_proof"]["witness_axioms"]["output"] = "depends on axioms: [propext, Quot.sound]"
    _resign(cert)
    assert verify_certificate(cert) == []
