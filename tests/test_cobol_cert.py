"""Acceptance tests for aevion_cobol_cert copybook and COMP-3 verifier."""

from __future__ import annotations

import hashlib
import json
from decimal import Decimal
from pathlib import Path

import pytest

from aevion_cobol_cert import cli
from aevion_cobol_cert.lean_gen import (
    LEAN_COMP3_THEOREM,
    LEAN_THEOREM,
    generate_lean,
    run_lean_check,
)
from aevion_cobol_cert.model import (
    CopybookError,
    build_certificate,
    decode_decimal,
    decode_field,
    decode_unscaled,
    encode_decimal,
    encode_text,
    encode_unscaled,
    parse_copybook,
    parse_pic,
    verify_certificate,
)

ROOT = Path(__file__).resolve().parents[1]
COPYBOOK = ROOT / "examples" / "va_benefit_award.cpy"
RECORD = ROOT / "examples" / "va_benefit_award_record.bin"


def _layout():
    return parse_copybook(COPYBOOK.read_text(encoding="utf-8"))


def _field(layout, suffix):
    for item in layout.fields:
        if item.path.endswith(suffix):
            return item
    raise AssertionError(f"field not found: {suffix}")


def test_demo_layout_offsets_redefines_occurs_and_certificate():
    layout = _layout()
    assert layout.record_name == "VA-BENEFIT-AWARD"
    assert layout.total_bytes == 82
    assert len(layout.fields) == 13
    assert len(layout.overlaps) == 1
    overlap = layout.overlaps[0]
    assert overlap.declared_redefines is True
    assert {overlap.left_path, overlap.right_path} == {
        "VA-BENEFIT-AWARD.BENEFIT-AMOUNT",
        "VA-BENEFIT-AWARD.ALTERNATE-VIEW",
    }
    assert overlap.overlap_start == 24 and overlap.overlap_end == 29
    assert _field(layout, "AWARD-RECORD-ID").width_bytes == 12
    assert _field(layout, "BENEFIT-AMOUNT").width_bytes == 5
    assert _field(layout, "BENEFIT-AMOUNT").offset_start == 24
    assert _field(layout, "ALTERNATE-VIEW").offset_start == 24
    assert _field(layout, "SCHEDULE-ITEM(1).SCHEDULE-DATE").offset_start == 58
    assert _field(layout, "SCHEDULE-ITEM(2).SCHEDULE-DATE").offset_start == 70
    assert _field(layout, "SCHEDULE-ITEM(2).SCHEDULE-AMOUNT").offset_end == 82
    assert any(group.path.endswith("SCHEDULE-ITEM(2)") for group in layout.groups)
    cert = build_certificate(layout)
    assert verify_certificate(cert) == []
    assert cert["authority"] == "NONE"
    assert cert["promotion"] == "HOLD"
    assert cert["invariants"]["overlaps_declared_redefines_only"] is True


def test_comp3_exact_scale_boundaries_and_strict_nibbles(tmp_path: Path):
    layout = _layout()
    benefit = _field(layout, "BENEFIT-AMOUNT")
    assert benefit.usage == "COMP-3" and benefit.fraction_digits == 2
    max_value = Decimal("9999999.99")
    values = [
        Decimal("0.00"),
        Decimal("0.01"),
        max_value,
        Decimal("-0.01"),
        Decimal("-123456.78"),
        -max_value,
    ]
    for value in values:
        encoded = encode_decimal(benefit, value)
        assert len(encoded) == 5
        assert decode_decimal(benefit, encoded) == value
        assert encode_unscaled(benefit, decode_unscaled(benefit, encoded)) == encoded
    assert encode_decimal(benefit, Decimal("123456.78")).hex() == "012345678c"
    assert encode_decimal(benefit, Decimal("-123456.78")).hex() == "012345678d"

    even = parse_copybook("       01 EVEN.\n           05 AMT PIC S9(4) USAGE COMP-3.\n")
    field = _field(even, "AMT")
    assert field.width_bytes == 3
    assert encode_decimal(field, Decimal("1")).hex() == "00001c"
    assert decode_decimal(field, bytes.fromhex("00001c")) == Decimal("1")
    assert decode_decimal(field, bytes.fromhex("00001d")) == Decimal("-1")

    with pytest.raises(CopybookError, match="more fractional precision"):
        encode_decimal(benefit, Decimal("1.234"))
    with pytest.raises(CopybookError, match="PIC digit capacity"):
        encode_decimal(benefit, Decimal("10000000.00"))
    unsigned = parse_copybook("       01 UNS.\n           05 AMT PIC 9(3) USAGE COMP-3.\n")
    ufield = _field(unsigned, "AMT")
    with pytest.raises(CopybookError, match="sign nibble"):
        decode_unscaled(ufield, bytes.fromhex("123c"))
    with pytest.raises(CopybookError, match="sign nibble"):
        decode_unscaled(benefit, bytes.fromhex("012345678e"))
    with pytest.raises(CopybookError, match="sign nibble"):
        decode_unscaled(benefit, bytes.fromhex("012345678a"))
    with pytest.raises(CopybookError, match="digit nibble"):
        decode_unscaled(benefit, bytes.fromhex("01234567ac"))
    with pytest.raises(CopybookError, match="length mismatch"):
        decode_unscaled(benefit, b"\x00\x00")
    with pytest.raises(CopybookError, match="pad nibble"):
        decode_unscaled(field, bytes.fromhex("10001c"))


def test_display_signed_and_text_models():
    layout = parse_copybook(
        "       01 DISP.\n"
        "           05 PLAIN PIC 9(4).\n"
        "           05 SEP PIC S9(3)V99 SIGN IS LEADING SEPARATE USAGE DISPLAY.\n"
        "           05 OVER PIC S9(2) USAGE DISPLAY.\n"
        "           05 TXT PIC X(4).\n"
    )
    plain = _field(layout, "PLAIN")
    sep = _field(layout, "SEP")
    over = _field(layout, "OVER")
    txt = _field(layout, "TXT")
    assert encode_decimal(plain, Decimal("1234")) == b"1234"
    assert decode_decimal(plain, b"1234") == Decimal("1234")
    assert encode_decimal(sep, Decimal("-12.34")) == b"-01234"
    assert decode_decimal(sep, b"+01234") == Decimal("12.34")
    assert encode_unscaled(over, -5) == b"0N"
    assert decode_unscaled(over, b"0N") == -5
    assert encode_unscaled(over, 5) == b"0E"
    assert decode_unscaled(over, b"0E") == 5
    with pytest.raises(CopybookError, match="overpunch"):
        decode_unscaled(over, b"0Z")
    assert encode_text(txt, "AB12") == b"AB12"
    with pytest.raises(CopybookError, match="length must match"):
        encode_text(txt, "ABC")
    with pytest.raises(CopybookError, match="ASCII"):
        encode_text(txt, "AB\u00e9")


@pytest.mark.parametrize(
    ("pic", "signed", "int_digits", "frac_digits", "char_width"),
    [
        ("S9(5)V9(2)", True, 5, 2, 0),
        ("9(4)", False, 4, 0, 0),
        ("X(7)", False, 0, 0, 7),
        ("XXX", False, 0, 0, 3),
        ("S999V99", True, 3, 2, 0),
    ],
)
def test_parse_pic_forms(pic, signed, int_digits, frac_digits, char_width):
    spec = parse_pic(pic)
    assert spec.signed is signed
    assert spec.integer_digits == int_digits
    assert spec.fraction_digits == frac_digits
    assert spec.char_width == char_width


def test_parser_fail_closed_rejections():
    cases = [
        ("       05 FIELD PIC 9(2).\n", "non-01"),
        (
            "       01 R.\n"
            "           05 F PIC 9(2) OCCURS 2 TIMES DEPENDING ON X.\n",
            "DEPENDING",
        ),
        (
            "       01 R.\n"
            "           05 F COMP-1.\n",
            "COMP-1",
        ),
        (
            "       01 R.\n"
            "           05 F PIC 9(2) VALUE 0.\n",
            "VALUE",
        ),
        (
            "       01 R.\n"
            "           05 F PIC X(5) USAGE COMP-3.\n",
            "text PIC cannot use COMP-3",
        ),
        (
            "       01 R.\n"
            "           05 F PIC S9(2) USAGE COMP-3 SIGN IS LEADING SEPARATE.\n",
            "SIGN",
        ),
        (
            "       01 R.\n"
            "           05 F REDEFINES MISSING PIC 9(2).\n",
            "REDEFINES target",
        ),
        (
            "       01 R.\n"
            "           05 F PIC 9(2).\n"
            "           05 F PIC 9(2).\n",
            "duplicate",
        ),
        (
            "       01 R.\n"
            "           05 F PIC 9(2).\n"
            "       01 S.\n",
            "multiple 01",
        ),
        (
            "       01 R.\n"
            "           05 F PIC 9(2) OCCURS 0.\n",
            "OCCURS",
        ),
        (
            "       01 R.\n"
            "           05 F PIC 9(2) UNKNOWN-CLAUSE.\n",
            "unsupported clause",
        ),
    ]
    for source, message in cases:
        with pytest.raises(CopybookError, match=message):
            parse_copybook(source)


def test_lean_certificate_generation_and_kernel_check():
    layout = _layout()
    source = generate_lean(layout)
    assert "by decide" in source
    assert "sorry" not in source and "admit" not in source and "axiom" not in source
    assert "theorem " + LEAN_THEOREM in source
    assert "theorem " + LEAN_COMP3_THEOREM in source
    proof = run_lean_check(source)
    assert proof["kernel_checked"] is True
    assert proof["sorry_free"] is True
    assert proof["exit_code"] == 0
    assert proof["source_sha256"] == hashlib.sha256(source.encode("utf-8")).hexdigest()


def test_cli_verify_records_emit_lean_and_receipt(tmp_path: Path, capsys):
    out_lean = tmp_path / "va_benefit_award.lean"
    out_receipt = tmp_path / "va_benefit_award.receipt.json"
    code = cli.main(
        [
            "verify",
            str(COPYBOOK),
            "--records",
            str(RECORD),
            "--emit-lean",
            str(out_lean),
            "--receipt",
            str(out_receipt),
        ]
    )
    assert code == 0
    summary = json.loads(capsys.readouterr().out)
    assert summary["verdict"] == "EVIDENCE_READY"
    assert summary["authority"] == "NONE"
    assert summary["promotion"] == "HOLD"
    assert summary["record_name"] == "VA-BENEFIT-AWARD"
    assert summary["total_bytes"] == 82
    assert summary["field_count"] == 13
    assert summary["overlap_count"] == 1
    assert summary["lean_kernel_checked"] is True
    assert summary["record_count"] == 1
    assert out_lean.is_file()
    assert out_receipt.is_file()
    assert "theorem " + LEAN_THEOREM in out_lean.read_text(encoding="utf-8")
    receipt = json.loads(out_receipt.read_text(encoding="utf-8"))
    assert verify_certificate(receipt) == []
    assert receipt["authority"] == "NONE"
    assert receipt["promotion"] == "HOLD"
    assert receipt["lean_proof"]["kernel_checked"] is True
    assert receipt["lean_proof"]["verdict"] == "EVIDENCE_READY"
    assert set(receipt["lean_proof"]["witness_theorems"]) >= {
        "witness_layout_row",
        "witness_comp3_shape",
    }
    assert receipt["lean_proof"]["mutations_killed"] == 3
    assert receipt["lean_proof"]["mutations_total"] == 3
    assert receipt["lean_proof"]["def_drift"] is False
    assert len(receipt["lean_proof"]["statement_ast_sha256"]) == 64
    decoded = {row["path"]: row for row in receipt["records"][0]["fields"]}
    assert decoded["VA-BENEFIT-AWARD.BENEFIT-AMOUNT"]["decimal"] == "123456.78"
    assert decoded["VA-BENEFIT-AWARD.WITHHOLDING-AMOUNT"]["decimal"] == "-1234.56"
    assert decoded["VA-BENEFIT-AWARD.ALTERNATE-VIEW"]["unscaled"] == 12345678
    assert receipt["certificate_sha256"] == summary["certificate_sha256"]

    again = cli.main(["verify", str(COPYBOOK), "--records", str(RECORD), "--receipt", str(out_receipt)])
    assert again == 1
    assert "refusing to overwrite" in capsys.readouterr().err


def test_cli_rejects_bad_copybook_and_bad_record_length(tmp_path: Path, capsys):
    bad_copybook = tmp_path / "bad.cpy"
    bad_copybook.write_text("       01 R.\n           05 F PIC 9(2) VALUE 0.\n", encoding="utf-8")
    assert cli.main(["verify", str(bad_copybook)]) == 1
    assert "FAIL-CLOSED" in capsys.readouterr().err
    bad_record = tmp_path / "bad.bin"
    bad_record.write_bytes(b"short")
    assert cli.main(["verify", str(COPYBOOK), "--records", str(bad_record)]) == 1
    assert "does not equal layout total_bytes" in capsys.readouterr().err
