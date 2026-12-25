#!/usr/bin/env python3
"""Deterministic verifier for the Aevion Genesis release bundle.

Checks:
1. SHA256SUMS.txt covers every release file (except itself and GENESIS_ROOT.txt)
   with no missing, duplicate, traversal, or mismatched entries.
2. GENESIS_ROOT.txt matches a deterministic Merkle root of the covered file hashes.
3. Every genesis_proofs/**/*.lean file is scanned (comments stripped) for
   sorry, admit, axiom, native_decide, or unsafe.
4. Every .lean file is kernel-checked by Lean 4.34.1; output must show at least
   one #print axioms result and only standard axioms in
   {propext, Quot.sound, Classical.choice}, with no sorryAx.

Claim ceiling: RELEASE_BUNDLE_INTEGRITY_AND_NARROW_LEAN_KERNEL_CHECK.
No third-party certification; authority: NONE; promotion: HOLD.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

FORBIDDEN_TOKEN_PATTERN = r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
SHA256_PATTERN = r"^[0-9a-f]{64}$"
AXIOM_LINE_PATTERN = r"depends on axioms:\s*\[([^\]]*)\]"
NO_AXIOM_LINE_PATTERN = r"does not depend on any axioms"
EXCLUDED_FROM_MANIFEST = {"SHA256SUMS.txt", "GENESIS_ROOT.txt"}
SKIP_DIR_NAMES = {"__pycache__", ".pytest_cache"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    depth = 0
    in_string = False
    length = len(text)
    while i < length:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_string:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < length:
                out.append(text[i + 1])
                i += 2
                continue
            if text[i] == '"':
                in_string = False
            i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if text.startswith("--", i):
            newline = text.find("\n", i)
            if newline == -1:
                break
            out.append("\n")
            i = newline + 1
            continue
        if text[i] == '"':
            in_string = True
        out.append(text[i])
        i += 1
    return "".join(out)


def load_manifest(root: Path) -> tuple[dict[str, str], list[str]]:
    errors: list[str] = []
    manifest_path = root / "SHA256SUMS.txt"
    if manifest_path.is_symlink() or not manifest_path.is_file():
        return {}, ["SHA256SUMS.txt missing or not a regular file"]
    entries: dict[str, str] = {}
    for lineno, line in enumerate(
        manifest_path.read_text(encoding="utf-8").splitlines(), 1
    ):
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            errors.append(f"SHA256SUMS.txt:{lineno}: malformed line")
            continue
        digest, rel = parts[0].strip().lower(), parts[1].strip()
        if re.fullmatch(SHA256_PATTERN, digest) is None:
            errors.append(f"SHA256SUMS.txt:{lineno}: invalid digest")
            continue
        rel_path = Path(rel)
        if rel_path.is_absolute() or ".." in rel_path.parts or "\\" in rel:
            errors.append(f"SHA256SUMS.txt:{lineno}: unsafe path {rel}")
            continue
        normalized = rel_path.as_posix()
        if normalized in entries:
            errors.append(f"SHA256SUMS.txt:{lineno}: duplicate path {normalized}")
            continue
        entries[normalized] = digest
    return entries, errors


def walk_release_files(root: Path) -> list[str]:
    files: list[str] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIR_NAMES)
        for name in sorted(filenames):
            path = Path(dirpath) / name
            rel = path.relative_to(root).as_posix()
            if rel in EXCLUDED_FROM_MANIFEST:
                continue
            files.append(rel)
    return sorted(files)


def merkle_root(entries: dict[str, str]) -> str:
    leaves = sorted(
        digest
        for rel, digest in entries.items()
        if rel not in EXCLUDED_FROM_MANIFEST
    )
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    while len(leaves) > 1:
        if len(leaves) % 2 == 1:
            leaves.append(leaves[-1])
        leaves = [
            hashlib.sha256((leaves[i] + leaves[i + 1]).encode("ascii")).hexdigest()
            for i in range(0, len(leaves), 2)
        ]
    return leaves[0]


def check_hashes(root: Path, entries: dict[str, str]) -> list[str]:
    errors: list[str] = []
    for rel in walk_release_files(root):
        if rel not in entries:
            errors.append(f"manifest missing release file: {rel}")
    for rel, expected in entries.items():
        path = root / rel
        if path.is_symlink() or not path.is_file():
            errors.append(f"manifest file missing or symlink: {rel}")
            continue
        actual = sha256_file(path)
        if actual != expected:
            errors.append(f"hash mismatch: {rel}")
    return errors


def check_merkle(root: Path, entries: dict[str, str]) -> tuple[str, list[str]]:
    computed = merkle_root(entries)
    root_path = root / "GENESIS_ROOT.txt"
    errors: list[str] = []
    if root_path.is_symlink() or not root_path.is_file():
        return computed, ["GENESIS_ROOT.txt missing or not a regular file"]
    text = root_path.read_text(encoding="utf-8").strip()
    recorded = text.split("=", 1)[1] if text.startswith("merkle_root=") else text
    recorded = recorded.strip().lower()
    if re.fullmatch(SHA256_PATTERN, recorded) is None:
        errors.append("GENESIS_ROOT.txt has invalid merkle root format")
    elif recorded != computed:
        errors.append("GENESIS_ROOT.txt merkle root mismatch")
    return computed, errors


def find_lean_binary(explicit: str | None) -> Path | None:
    candidates: list[str] = []
    if explicit:
        candidates.append(explicit)
    env_value = os.environ.get("LEAN_BIN")
    if env_value:
        candidates.append(env_value)
    located = shutil.which("lean")
    if located:
        candidates.append(located)
    candidates.append(
        r"C:\Users\Scott\.elan\toolchains\leanprover--lean4---v4.34.1\bin\lean.exe"
    )
    for candidate in candidates:
        path = Path(candidate)
        if path.is_file():
            return path
    return None


def scan_lean_sources(root: Path) -> list[str]:
    errors: list[str] = []
    lean_files = sorted((root / "genesis_proofs").rglob("*.lean"))
    if not lean_files:
        return ["no Lean files found under genesis_proofs/"]
    for path in lean_files:
        rel = path.relative_to(root).as_posix()
        if path.is_symlink():
            errors.append(f"symlink Lean file rejected: {rel}")
            continue
        text = path.read_text(encoding="utf-8")
        stripped = strip_lean_comments(text)
        match = re.search(FORBIDDEN_TOKEN_PATTERN, stripped)
        if match is not None:
            errors.append(f"forbidden Lean token {match.group(0)} in {rel}")
    return errors


def check_lean(root: Path, lean_binary: Path) -> tuple[list[dict[str, object]], list[str]]:
    records: list[dict[str, object]] = []
    errors: list[str] = []
    for path in sorted((root / "genesis_proofs").rglob("*.lean")):
        rel = path.relative_to(root).as_posix()
        try:
            completed = subprocess.run(
                [str(lean_binary), str(path)],
                cwd=str(root),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=240,
                check=False,
            )
        except subprocess.TimeoutExpired:
            errors.append(f"lean timeout: {rel}")
            records.append({"file": rel, "status": "TIMEOUT"})
            continue
        output = (completed.stdout or "") + (completed.stderr or "")
        axioms: set[str] = set()
        printed_checks = 0
        for line in output.splitlines():
            match = re.search(AXIOM_LINE_PATTERN, line)
            if match is not None:
                printed_checks += 1
                for item in match.group(1).split(","):
                    name = item.strip()
                    if name:
                        axioms.add(name)
                continue
            if re.search(NO_AXIOM_LINE_PATTERN, line) is not None:
                printed_checks += 1
        if completed.returncode != 0:
            errors.append(f"lean exit {completed.returncode}: {rel}")
        if printed_checks == 0:
            errors.append(f"no kernel axiom report captured: {rel}")
        bad_axioms = sorted(axioms - ALLOWED_AXIOMS)
        if bad_axioms:
            errors.append(f"non-whitelisted axioms {bad_axioms}: {rel}")
        records.append(
            {
                "file": rel,
                "returncode": completed.returncode,
                "axiom_checks": printed_checks,
                "axioms": sorted(axioms),
                "status": "KERNEL_OK" if completed.returncode == 0 and not bad_axioms else "FAIL",
            }
        )
    return records, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify the Aevion Genesis release bundle")
    parser.add_argument("--lean", default=None, help="path to the Lean 4 binary")
    parser.add_argument("--root", default=None, help="release root (default: script directory)")
    args = parser.parse_args(argv)
    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parent
    errors: list[str] = []

    entries, manifest_errors = load_manifest(root)
    errors.extend(manifest_errors)
    if not manifest_errors:
        errors.extend(check_hashes(root, entries))
    root_hash, merkle_errors = check_merkle(root, entries)
    errors.extend(merkle_errors)
    errors.extend(scan_lean_sources(root))

    lean_binary = find_lean_binary(args.lean)
    records: list[dict[str, object]] = []
    if lean_binary is None:
        errors.append("Lean binary not found; set LEAN_BIN or pass --lean")
    else:
        records, lean_errors = check_lean(root, lean_binary)
        errors.extend(lean_errors)

    summary = {
        "status": "GENESIS_VERIFY_PASS" if not errors else "GENESIS_VERIFY_FAIL",
        "claim_ceiling": "RELEASE_BUNDLE_INTEGRITY_AND_NARROW_LEAN_KERNEL_CHECK",
        "authority": "NONE",
        "promotion": "HOLD",
        "root": str(root),
        "manifest_entries": len(entries),
        "merkle_root": root_hash,
        "lean_binary": str(lean_binary) if lean_binary is not None else None,
        "lean_files": records,
        "errors": errors,
    }
    print(json.dumps(summary, indent=2, ensure_ascii=True))
    if errors:
        return 1
    print("GENESIS_VERIFY_PASS")
    print(f"GENESIS_MERKLE_ROOT={root_hash}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
