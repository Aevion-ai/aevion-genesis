"""Acceptance tests for aevion-pqc-cert FIPS 203 ML-KEM verifier."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from aevion_pqc_cert import auditor as pqc_auditor
from aevion_pqc_cert import cli
from aevion_pqc_cert.certificate import verify_certificate
from aevion_pqc_cert.lean_gen import generate_lean
from aevion_pqc_cert.mlkem_ntt import (
    INV128,
    N,
    PARAM_SETS,
    Q,
    ZETA,
    ZETAS,
    MlKemError,
    base_case_multiply,
    bit_reverse_7,
    compute_zetas,
    deterministic_vectors,
    gamma_for_pair,
    intt,
    is_prime,
    multiply_ntts,
    negacyclic_convolution,
    ntt,
    validate_poly,
    verify_param_set,
    verify_zeta_order,
)


def test_ring_constants_and_zeta_order_exact():
    assert Q == 3329
    assert N == 256
    assert ZETA == 17
    assert INV128 == 3303
    assert is_prime(Q) is True
    assert is_prime(3327) is False
    report = verify_zeta_order()
    assert report["ok"] is True
    assert report["q_prime"] is True
    assert report["power_128"] == Q - 1
    assert report["power_256"] == 1
    assert report["smallest_positive_order"] == 256
    assert report["order_exactly_256"] is True
    assert report["inv128_product_mod_q"] == 1
    assert len(ZETAS) == 128
    assert ZETAS == [pow(17, bit_reverse_7(index), Q) for index in range(128)]
    assert ZETAS[:4] == [1, 1729, 2580, 3289]
    assert compute_zetas() == ZETAS
    for index in range(128):
        expected_gamma = pow(17, 2 * bit_reverse_7(index) + 1, Q)
        assert gamma_for_pair(index) == expected_gamma


def test_ntt_roundtrip_and_negacyclic_convolution_all_basis_and_vectors():
    for vector in deterministic_vectors():
        left = vector["left"]
        right = vector["right"]
        assert intt(ntt(left)) == left
        assert intt(multiply_ntts(ntt(left), ntt(right))) == negacyclic_convolution(left, right)
    fixed = deterministic_vectors()[-1]["right"]
    fixed_ntt = ntt(fixed)
    for index in range(N):
        basis = [0] * N
        basis[index] = 1
        assert intt(ntt(basis)) == basis
        product = intt(multiply_ntts(ntt(basis), fixed_ntt))
        assert product == negacyclic_convolution(basis, fixed)
    boundary_left = [Q - 1] * N
    boundary_right = [0] * (N - 1) + [Q - 1]
    assert intt(multiply_ntts(ntt(boundary_left), ntt(boundary_right))) == negacyclic_convolution(
        boundary_left, boundary_right
    )


def test_base_case_multiply_matches_schoolbook_quadratic():
    for gamma in (17, ZETAS[1], Q - 1):
        for a0, a1, b0, b1 in (
            (0, 0, 0, 0),
            (Q - 1, Q - 1, Q - 1, Q - 1),
            (1234, 2345, 456, 789),
            (1, 0, 0, 1),
        ):
            c0, c1 = base_case_multiply(a0, a1, b0, b1, gamma)
            expected_c0 = (a0 * b0 + a1 * b1 * gamma) % Q
            expected_c1 = (a0 * b1 + a1 * b0) % Q
            assert (c0, c1) == (expected_c0, expected_c1)


@pytest.mark.parametrize("param_set", sorted(PARAM_SETS))
def test_all_parameter_sets_verify_vectors_and_lean_kernel(param_set: str):
    report = verify_param_set(param_set)
    assert report["param_set"] == param_set
    assert report["parameters"] == PARAM_SETS[param_set]
    assert report["q"] == Q and report["n"] == N
    assert report["arithmetic"]["ok"] is True
    assert report["ntt_vectors"]["all_ok"] is True
    assert report["ntt_vectors"]["vectors_checked"] >= 5
    source = generate_lean(param_set)
    for name in ("witness_zeta_order", "witness_ntt_roundtrip", "witness_mul_ntt_equiv"):
        assert "theorem " + name in source
    for token in ("sorry", "admit", "axiom", "native_decide", "unsafe"):
        assert token not in source
    audit = pqc_auditor.audit_lean_source(source)
    assert audit["passed"] is True, audit["errors"]
    assert audit["errors"] == []
    assert audit["lint_violations"] == []
    assert audit["def_drift"] is False
    assert len(audit["statement_ast_sha256"] if "statement_ast_sha256" in audit else audit["def_lock_before"]["lock_sha256"]) == 64
    assert set(audit["witness_theorems"]) >= {
        "witness_zeta_order",
        "witness_ntt_roundtrip",
        "witness_mul_ntt_equiv",
    }
    assert "sorryAx" not in audit["witness_axioms"]["output"]
    assert audit["mutations_killed"] == 3
    assert audit["mutations_total"] == 3
    assert [row["name"] for row in audit["mutations"]] == [
        "q_nonprime",
        "zeta_corrupted",
        "inv128_wrong",
    ]
    assert all(row["applied"] is True and row["killed"] is True for row in audit["mutations"])


def test_lean_auditor_linter_and_mutations_fail_closed():
    source = generate_lean("ML-KEM-768")
    assert pqc_auditor.lint_lean_source(source) == []
    assert pqc_auditor.lint_lean_source("theorem bad : True := by sorry") == [
        "FORBIDDEN_TOKEN:sorry"
    ]
    assert any(
        item.startswith("DIVISION_BY_ZERO_LITERAL")
        for item in pqc_auditor.lint_lean_source("def bad : Nat := 10 / 0")
    )
    assert any(
        item.startswith("NAT_SUBTRACTION_UNGUARDED")
        for item in pqc_auditor.lint_lean_source("def bad (a b : Nat) : Nat := a - b")
    )
    assert any(
        item.startswith("UNUSED_HYPOTHESIS")
        for item in pqc_auditor.lint_lean_source("theorem bad (h : True) : True := by trivial")
    )
    assert pqc_auditor.apply_mutation(source, "q_nonprime") != source
    assert "def q : Nat := 3327" in pqc_auditor.apply_mutation(source, "q_nonprime")
    assert "def zeta : Nat := 19" in pqc_auditor.apply_mutation(source, "zeta_corrupted")
    assert "def inv128 : Nat := 3301" in pqc_auditor.apply_mutation(source, "inv128_wrong")
    with pytest.raises(ValueError):
        pqc_auditor.apply_mutation(source, "unknown_mutation")


def test_standalone_aevion_lean_auditor_cli(tmp_path: Path):
    lean_path = tmp_path / "mlkem_512.lean"
    lean_path.write_text(generate_lean("ML-KEM-512"), encoding="utf-8")
    auditor_script = Path(__file__).resolve().parents[1] / "aevion_lean_auditor.py"
    completed = subprocess.run(
        [sys.executable, str(auditor_script), str(lean_path), "--profile", "pqc"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    assert "AEVION_LEAN_AUDIT_PASS" in completed.stdout
    bad_path = tmp_path / "bad.lean"
    bad_path.write_text("theorem no_witness : True := by trivial\n", encoding="utf-8")
    bad = subprocess.run(
        [sys.executable, str(auditor_script), str(bad_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert bad.returncode == 2
    assert "VACUOUS_UNINHABITED" in bad.stderr


def test_cli_verify_emits_lean_and_receipt(tmp_path: Path, capsys):
    out_lean = tmp_path / "mlkem_768.lean"
    out_receipt = tmp_path / "mlkem_768.receipt.json"
    code = cli.main(
        [
            "verify",
            "--param-set",
            "ML-KEM-768",
            "--emit-lean",
            str(out_lean),
            "--receipt",
            str(out_receipt),
        ]
    )
    assert code == 0
    summary = json.loads(capsys.readouterr().out)
    assert summary["verdict"] == "EVIDENCE_READY"
    assert summary["verdict"] != "CERTIFIED"
    assert summary["authority"] == "NONE"
    assert summary["promotion"] == "HOLD"
    assert summary["param_set"] == "ML-KEM-768"
    assert summary["q"] == 3329
    assert summary["n"] == 256
    assert summary["zeta"] == 17
    assert summary["inv128"] == 3303
    assert summary["mutations_killed"] == "3/3"
    assert summary["vectors_checked"] >= 5
    assert out_lean.is_file()
    assert out_receipt.is_file()
    lean_text = out_lean.read_text(encoding="utf-8")
    assert "theorem witness_ntt_roundtrip" in lean_text
    assert "theorem mlkem_parametric_certified" in lean_text
    receipt = json.loads(out_receipt.read_text(encoding="utf-8"))
    assert verify_certificate(receipt) == []
    assert receipt["verdict"] == "EVIDENCE_READY"
    assert receipt["lean_proof"]["kernel_checked"] is True
    assert receipt["lean_proof"]["mutations_killed"] == 3
    assert receipt["lean_proof"]["mutations_total"] == 3
    assert receipt["certificate_sha256"] == summary["certificate_sha256"]
    tampered = dict(receipt)
    tampered["verdict"] = "CERTIFIED"
    assert any("verdict" in item for item in verify_certificate(tampered))
    tampered_proof = json.loads(json.dumps(receipt))
    tampered_proof["lean_proof"]["mutations_killed"] = 2
    assert any("mutation kill count" in item for item in verify_certificate(tampered_proof))


def test_cli_and_validation_fail_closed(capsys):
    with pytest.raises(MlKemError):
        verify_param_set("ML-KEM-999")
    with pytest.raises(MlKemError):
        ntt([0] * 255)
    with pytest.raises(MlKemError):
        ntt([True] + [0] * 255)
    with pytest.raises(MlKemError):
        validate_poly([Q] + [0] * 255)
    with pytest.raises(MlKemError):
        base_case_multiply(0, 0, 0, 0, Q)
    with pytest.raises(MlKemError):
        bit_reverse_7(128)
    with pytest.raises(MlKemError):
        cli.verify_pqc("ML-KEM-999")
    with pytest.raises(SystemExit) as exc_info:
        cli.main(["verify", "--param-set", "ML-KEM-999"])
    assert exc_info.value.code == 2
