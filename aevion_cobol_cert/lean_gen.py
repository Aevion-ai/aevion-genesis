"""Self-contained Lean 4.34.1 certificate generator for parsed copybook layouts."""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from .model import CopybookError, CopybookLayout, boundary_vectors

LEAN_THEOREM = "copybook_layout_certified"
LEAN_COMP3_THEOREM = "comp3_boundary_certified"
DEFAULT_LEAN_CANDIDATES = (
    Path(r"C:\Users\Scott\.elan\toolchains\leanprover--lean4---v4.34.1\bin\lean.exe"),
)


def _bool(value: bool) -> str:
    return "true" if value else "false"


def generate_lean(layout: CopybookLayout) -> str:
    field_lines = []
    comp3_shape_lines = []
    comp3_vector_lines = []
    for field in layout.fields:
        redefines = bool(field.redefines_targets)
        field_lines.append(
            "  { start := %d, width := %d, endExcl := %d, redefines := %s, comp3 := %s, digits := %d, intDigits := %d, fracDigits := %d }"
            % (
                field.offset_start,
                field.width_bytes,
                field.offset_end,
                _bool(redefines),
                _bool(field.usage == "COMP-3"),
                field.digits,
                field.integer_digits,
                field.fraction_digits,
            )
        )
        if field.usage == "COMP-3" and field.category == "NUMERIC":
            comp3_shape_lines.append(
                "  { digits := %d, intDigits := %d, fracDigits := %d, width := %d }"
                % (field.digits, field.integer_digits, field.fraction_digits, field.width_bytes)
            )
            for vector in boundary_vectors(field):
                data = bytes.fromhex(vector["hex"])
                byte_list = "[" + ", ".join(str(byte) for byte in data) + "]"
                comp3_vector_lines.append("  (%d, %s)" % (field.width_bytes, byte_list))

    if not field_lines:
        raise CopybookError("cannot emit Lean certificate for empty layout")
    first_field = layout.fields[0]
    first_comp3 = next(
        (
            field
            for field in layout.fields
            if field.usage == "COMP-3" and field.category == "NUMERIC"
        ),
        None,
    )
    witness_comp3_digits = first_comp3.digits if first_comp3 else 2
    witness_comp3_int = first_comp3.integer_digits if first_comp3 else 2
    witness_comp3_frac = first_comp3.fraction_digits if first_comp3 else 0
    witness_comp3_width = first_comp3.width_bytes if first_comp3 else 2
    if comp3_shape_lines:
        comp3_shapes = "[\n" + ",\n".join(dict.fromkeys(comp3_shape_lines)) + "\n]"
    else:
        comp3_shapes = "[]"
    comp3_vectors = "[" + ", ".join(dict.fromkeys(comp3_vector_lines)) + "]"

    source = f"""-- Generated Aevion COBOL copybook layout certificate.
-- Claim ceiling: COPYBOOK_LAYOUT_AND_PACKED_DECIMAL_EXACT_MODEL
-- authority: NONE; promotion: HOLD
-- copybook source SHA-256: {layout.source_sha256}
-- record: {layout.record_name}; total bytes: {layout.total_bytes}

structure FieldRow where
  start : Nat
  width : Nat
  endExcl : Nat
  redefines : Bool
  comp3 : Bool
  digits : Nat
  intDigits : Nat
  fracDigits : Nat

structure Comp3Shape where
  digits : Nat
  intDigits : Nat
  fracDigits : Nat
  width : Nat

def fieldRows : List FieldRow := [
{",".join(chr(10) + line for line in field_lines)}
]

def totalBytes : Nat := {layout.total_bytes}

def nonRedefRows : List FieldRow :=
  fieldRows.filter (fun r => r.redefines == false)

def pairOk (a b : FieldRow) : Bool :=
  (a.start == b.start && a.endExcl == b.endExcl) ||
  a.endExcl <= b.start || b.endExcl <= a.start

def allPairsOk (rows : List FieldRow) : Bool :=
  rows.all (fun a => rows.all (fun b => pairOk a b))

def maxEnd (rows : List FieldRow) : Nat :=
  rows.foldl (fun acc r => Nat.max acc r.endExcl) 0

def widthsOk : Bool :=
  fieldRows.all (fun r => r.width > 0 && r.start + r.width == r.endExcl && r.endExcl <= totalBytes)

def totalOk : Bool :=
  maxEnd fieldRows == totalBytes

def comp3Shapes : List Comp3Shape := {comp3_shapes}

def comp3ShapeOk : Bool :=
  comp3Shapes.all (fun r => r.digits == r.intDigits + r.fracDigits && r.width == (r.digits + 2) / 2)

def comp3Vectors : List (Nat × List Nat) := {comp3_vectors}

def lastByte (bytes : List Nat) : Nat :=
  match bytes.reverse with
  | [] => 999
  | b :: _ => b

def comp3VectorLengthsOk : Bool :=
  comp3Vectors.all (fun v => v.2.length == v.1)

def comp3SignNibblesOk : Bool :=
  comp3Vectors.all (fun v =>
    let nibble := lastByte v.2 % 16
    nibble == 12 || nibble == 13 || nibble == 15)

def copybookLayoutCheck : Bool :=
  widthsOk && totalOk && allPairsOk nonRedefRows && comp3ShapeOk

def comp3BoundaryCheck : Bool :=
  comp3VectorLengthsOk && comp3SignNibblesOk

def witnessLayoutRow : FieldRow :=
  {{ start := {first_field.offset_start}, width := {first_field.width_bytes}, endExcl := {first_field.offset_end}, redefines := {_bool(bool(first_field.redefines_targets))}, comp3 := {_bool(first_field.usage == "COMP-3")}, digits := {first_field.digits}, intDigits := {first_field.integer_digits}, fracDigits := {first_field.fraction_digits} }}

def witnessComp3Shape : Comp3Shape :=
  {{ digits := {witness_comp3_digits}, intDigits := {witness_comp3_int}, fracDigits := {witness_comp3_frac}, width := {witness_comp3_width} }}

theorem witness_layout_row : (witnessLayoutRow.start + witnessLayoutRow.width == witnessLayoutRow.endExcl) = true := by decide
theorem witness_comp3_shape : (witnessComp3Shape.width == (witnessComp3Shape.digits + 2) / 2) = true := by decide

theorem {LEAN_THEOREM} : copybookLayoutCheck = true := by decide
theorem {LEAN_COMP3_THEOREM} : comp3BoundaryCheck = true := by decide
"""
    return source


def find_lean_binary() -> Path:
    for env_name in ("AEVION_LEAN_BIN", "LEAN_BIN"):
        value = os.environ.get(env_name)
        if value:
            candidate = Path(value)
            if candidate.is_file():
                return candidate
            raise CopybookError(f"{env_name} does not point to a Lean file: {candidate}")
    located = shutil.which("lean")
    if located:
        return Path(located)
    for candidate in DEFAULT_LEAN_CANDIDATES:
        if candidate.is_file():
            return candidate
    raise CopybookError("Lean binary not found; set AEVION_LEAN_BIN or install Lean 4.34.1")


def check_lean_source(source: str) -> None:
    for token in ("sorry", "admit", "axiom"):
        if re.search(rf"\b{token}\b", source):
            raise CopybookError(f"generated Lean source contains forbidden token: {token}")


def run_lean_check(source: str, *, lean_binary: Path | None = None, timeout_seconds: int = 120) -> dict[str, Any]:
    check_lean_source(source)
    binary = Path(lean_binary) if lean_binary is not None else find_lean_binary()
    if not binary.is_file():
        raise CopybookError(f"Lean binary does not exist: {binary}")
    with tempfile.TemporaryDirectory(prefix="aevion_cobol_cert_") as temporary:
        lean_path = Path(temporary) / "CopybookCertificate.lean"
        lean_path.write_text(source, encoding="utf-8")
        try:
            completed = subprocess.run(
                [str(binary), str(lean_path)],
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise CopybookError(f"Lean check failed to start or timed out: {exc}") from exc
    stderr = completed.stderr or ""
    stdout = completed.stdout or ""
    if completed.returncode != 0:
        raise CopybookError(
            f"Lean kernel rejected certificate (exit {completed.returncode}): {stderr.strip() or stdout.strip()}"
        )
    if re.search(r"\bsorry\b|\badmit\b", stderr + "\n" + stdout):
        raise CopybookError("Lean output reported an incomplete proof")
    return {
        "lean_binary": str(binary),
        "exit_code": completed.returncode,
        "stdout": stdout,
        "stderr": stderr,
        "source_sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
        "theorems": [LEAN_THEOREM, LEAN_COMP3_THEOREM],
        "sorry_free": True,
        "kernel_checked": True,
    }


def write_lean_file(source: str, output_path: Path) -> str:
    check_lean_source(source)
    path = Path(output_path)
    if path.exists():
        raise FileExistsError(f"refusing to overwrite existing Lean file: {path}")
    if path.is_symlink():
        raise CopybookError("Lean output symlink rejected")
    path.parent.mkdir(parents=True, exist_ok=True)
    data = source.encode("utf-8")
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()
