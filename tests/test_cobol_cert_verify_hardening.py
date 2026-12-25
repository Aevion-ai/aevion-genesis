"""Fail-closed verifier and exhaustive boundary regressions for COBOL cert."""

from __future__ import annotations

import copy
import hashlib
import json

import pytest

from aevion_cobol_cert.model import (
    CopybookError,
    build_certificate,
    decode_unscaled,
    encode_unscaled,
    parse_copybook,
    verify_certificate,
)

SINGLE = """       01  ONE-REC.
           05  ONLY-FIELD PIC 9(1).
"""
TWO = """       01  TWO-REC.
           05  FIRST-FIELD PIC 9(1).
           05  SECOND-FIELD PIC 9(1).
"""


def _single_cert() -> dict:
    return build_certificate(parse_copybook(SINGLE))


def _resign(cert: dict) -> dict:
    body = {key: value for key, value in cert.items() if key != "certificate_sha256"}
    cert["certificate_sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode(
            "utf-8"
        )
    ).hexdigest()
    return cert


def test_minimal_certificate_validates_and_rejects_bool_identity_fields():
    cert = _single_cert()
    assert verify_certificate(cert) == []
    for key, value in [
        ("field_count", True),
        ("total_bytes", True),
        ("total_bytes", 0),
        ("source_sha256", "bad"),
        ("source_sha256", "A" * 64),
        ("record_name", ""),
        ("record_name", " ONE-REC"),
    ]:
        mutated = copy.deepcopy(cert)
        mutated[key] = value
        _resign(mutated)
        assert verify_certificate(mutated), key


def test_invariant_set_must_be_exact_and_strictly_true():
    cert = _single_cert()
    for mutate in [
        lambda c: c["invariants"].pop("widths_positive"),
        lambda c: c["invariants"].__setitem__("extra", True),
        lambda c: c["invariants"].__setitem__("widths_positive", 1),
        lambda c: c["invariants"].__setitem__("widths_positive", False),
    ]:
        mutated = copy.deepcopy(cert)
        mutate(mutated)
        _resign(mutated)
        assert verify_certificate(mutated)


@pytest.mark.parametrize(
    "mutate",
    [
        lambda f: f.pop("name"),
        lambda f: f.__setitem__("path", ""),
        lambda f: f.__setitem__("name", " NAME"),
        lambda f: f.__setitem__("level", True),
        lambda f: f.__setitem__("level", 0),
        lambda f: f.__setitem__("level", 50),
        lambda f: f.__setitem__("category", "BAD"),
        lambda f: f.__setitem__("usage", "BAD"),
        lambda f: f.__setitem__("signed", 1),
        lambda f: f.__setitem__("sign_separate", True),
        lambda f: f.__setitem__("sign_position", "SIDEWAYS"),
        lambda f: f.__setitem__("digits", True),
        lambda f: f.__setitem__("width_bytes", 0),
        lambda f: f.__setitem__("width_bytes", True),
        lambda f: f.__setitem__("offset_end", 2),
        lambda f: f.__setitem__("offset_start", 1),
        lambda f: f.__setitem__("occurrence_index", True),
        lambda f: f.__setitem__("occurrence_index", 0),
        lambda f: f.__setitem__("redefines_targets", "bad"),
        lambda f: f.__setitem__("redefines_targets", [1]),
        lambda f: f.__setitem__("encoding", "WRONG"),
        lambda f: f.__setitem__("pic", "9(2)"),
        lambda f: f.__setitem__("pic", "BAD"),
        lambda f: f.__setitem__("boundary_vectors", []),
        lambda f: f.__setitem__("boundary_vectors", ["bad"]),
        lambda f: f["boundary_vectors"][0].__setitem__("roundtrip_ok", 1),
        lambda f: f["boundary_vectors"][0].__setitem__("width_bytes", 2),
        lambda f: f["boundary_vectors"][0].__setitem__("hex", "zz"),
        lambda f: f["boundary_vectors"][0].__setitem__("hex", "0000"),
    ],
)
def test_field_rows_reject_corruption_even_with_recomputed_digest(mutate):
    cert = _single_cert()
    mutate(cert["fields"][0])
    _resign(cert)
    assert verify_certificate(cert)


def test_duplicate_paths_and_total_mismatch_reject():
    cert = build_certificate(parse_copybook(TWO))
    assert verify_certificate(cert) == []
    duplicate = copy.deepcopy(cert)
    duplicate["fields"][1]["path"] = duplicate["fields"][0]["path"]
    _resign(duplicate)
    assert verify_certificate(duplicate)
    wrong_total = copy.deepcopy(cert)
    wrong_total["total_bytes"] = 3
    _resign(wrong_total)
    assert verify_certificate(wrong_total)
    bool_digest = copy.deepcopy(cert)
    bool_digest["certificate_sha256"] = True
    assert verify_certificate(bool_digest)


def test_exhaustive_numeric_layout_and_boundary_roundtrips():
    for digits in range(1, 9):
        for signed in (False, True):
            for usage in ("DISPLAY", "COMP-3"):
                for fraction in (0, 1):
                    pic = ("S" if signed else "") + f"9({digits})" + (f"V9({fraction})" if fraction else "")
                    source = f"       01  R.\n           05  F PIC {pic} USAGE {usage}.\n"
                    layout = parse_copybook(source)
                    field = layout.fields[0]
                    total_digits = digits + fraction
                    if usage == "COMP-3":
                        expected_width = (total_digits + 2) // 2
                    else:
                        expected_width = total_digits
                    assert field.width_bytes == expected_width
                    assert field.offset_start == 0 and field.offset_end == expected_width
                    assert layout.total_bytes == expected_width
                    cert = build_certificate(layout)
                    assert verify_certificate(cert) == []
                    max_unscaled = 10**total_digits - 1
                    values = [0, 1, max_unscaled]
                    if signed:
                        values.extend([-1, -max_unscaled])
                    for value in values:
                        encoded = encode_unscaled(field, value)
                        assert len(encoded) == expected_width
                        assert decode_unscaled(field, encoded) == value
                    if not signed:
                        with pytest.raises(CopybookError):
                            encode_unscaled(field, -1)


def test_comp3_padding_and_nibble_validation_invariants():
    for digits in (1, 2, 3, 4, 5, 8):
        for signed in (False, True):
            pic = ("S" if signed else "") + f"9({digits})"
            source = f"       01  R.\n           05  F PIC {pic} USAGE COMP-3.\n"
            field = parse_copybook(source).fields[0]
            encoded = bytearray(encode_unscaled(field, 0))
            width = (digits + 2) // 2
            assert len(encoded) == width
            pad_nibbles = width * 2 - (digits + 1)
            if pad_nibbles:
                encoded[0] |= 0x10
                with pytest.raises(CopybookError):
                    decode_unscaled(field, bytes(encoded))
            malformed_sign = bytearray(encode_unscaled(field, 0))
            malformed_sign[-1] = (malformed_sign[-1] & 0xF0) | 0xA
            with pytest.raises(CopybookError):
                decode_unscaled(field, bytes(malformed_sign))
            wrong_sign = bytearray(encode_unscaled(field, 0))
            nibble = 0xF if signed else 0xD
            wrong_sign[-1] = (wrong_sign[-1] & 0xF0) | nibble
            with pytest.raises(CopybookError):
                decode_unscaled(field, bytes(wrong_sign))
            bad_digit = bytearray(encode_unscaled(field, 0))
            bad_digit[0] = (0xA << 4) | (bad_digit[0] & 0x0F)
            with pytest.raises(CopybookError):
                decode_unscaled(field, bytes(bad_digit))
