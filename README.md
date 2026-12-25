---
license: mit
tags:
- aevion
- genesis
- lean4
- verified-runtime
- tool-gate
- receipts
---

# Aevion Genesis

A zero-dependency reference node for a verifiable, fail-closed local AI runtime, paired with narrow Lean 4.34.1 kernel-checked certificates and a deterministic release verifier.

**Claim ceiling:** `LOCAL_FAIL_CLOSED_RUNTIME_AND_NARROW_LEAN_CERTIFICATES`. This repository does not claim safety guarantees, third-party certification, regulatory approval, or formal verification of arbitrary AI behavior. Verdict strings produced by the runtime are `EVIDENCE_READY`, `HOLD`, or `FAIL`; they are never `CERTIFIED`. `authority: NONE`; `promotion: HOLD`.

## The four invariants

1. **Non-self-certifying authority** - execution agents have `authority: NONE` and `promotion: HOLD`; a self-asserted `CERTIFIED` verdict is rejected. Only a verifier's `EVIDENCE_READY` with `authority: NONE` and `promotion: HOLD` is admitted, and only an owner may promote.
2. **Zero-drift cartridge admission** - a downstream adapter is admitted only when locked-layer edits are zero, locked-layer drift is exactly `0.0` (NaN/Inf rejected), and the adapter SHA-256 matches.
3. **Fail-closed tool and boundary gate** - pre-execution checks reject path traversal (including percent-encoded), shell injection, and loopback/metadata SSRF before an unsafe tool call leaves the gateway.
4. **Append-only hash-chained ledger** - every admission, tool decision, and verifier verdict is SHA-256 chained in SQLite; a mutated row halts the chain.

## What is in this repository

| Path | Purpose |
|---|---|
| `aevion_server.py` | single-file OpenAI-compatible local gateway (`127.0.0.1:8090` -> local proposer), cartridge admission, adaptive `presence_penalty`, tool gate, verifier dispatch, hash-chained ledger |
| `aevion_cobol_cert/` | COBOL copybook layout + `COMP-3` exact model, Lean certificate generator, `aevion-cobol-cert` CLI |
| `aevion_pqc_cert/` | FIPS 203 ML-KEM `q=3329, n=256` ring/NTT model, Lean certificate generator, `aevion-pqc-cert` CLI |
| `aevion_lean_auditor.py` | standalone Lean anti-cheat auditor (witness, transitive statement hash lock, junk-token/axiom whitelist, 3/3 mutation kill-check) |
| `demo_attack_vs_kernel.py` | executable attack-vs-kernel demo: poisoned cartridge, traversal tool call, invalid verifier params, tampered ledger row |
| `verify_genesis.py` | deterministic bundle verifier: manifest hashes, Merkle root, Lean source scan, Lean kernel replay |
| `genesis_proofs/` | seven narrow Breakthrough Sprint Lean certificates plus the 41/41 kernel-replayed 004c Born/LatticeGate bundle |
| `tests/`, `examples/` | focused regression tests and VA-style COBOL fixture |

## Quickstart

```powershell
python aevion_server.py --selftest
python demo_attack_vs_kernel.py
python verify_genesis.py
python eval  # not present; use tests below
python -m pytest -p no:cacheprovider tests -q
```

Verifier CLIs:

```powershell
python -m aevion_cobol_cert.cli verify examples/va_benefit_award.cpy --emit-lean out.lean
python -m aevion_pqc_cert.cli verify --param-set ML-KEM-768 --emit-lean out.lean
```

A local Lean 4.34.1 toolchain is required for Lean certificate emission/replay (`LEAN_BIN` or `--lean`). The runtime itself has zero third-party dependencies.

## Verification status of this drop

Locally executed before release:

- `aevion_server.py --selftest` -> exit 0, `SELFTEST_PASS`.
- `demo_attack_vs_kernel.py` -> exit 0, `GENESIS_DEMO_PASS` (poisoned cartridge rejected, traversal tool call blocked, invalid verifier params rejected, tampered ledger row detected at seq 1).
- `python -m pytest -p no:cacheprovider tests -q` -> `143 passed`.
- `verify_genesis.py` -> exit 0, `GENESIS_VERIFY_PASS`; all 48 Lean files (7 Breakthrough Sprint + 41 004c) kernel-checked, manifest and Merkle root verified, no forbidden tokens or non-whitelisted axioms.

`verify_genesis.py` re-checks every included Lean file and rejects any `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, non-whitelisted axiom, or missing kernel axiom report. No claim is made that these finite certificates resolve the Clay Millennium problems or establish continuum-limit statements.

## License and authority

MIT, see `LICENSE`. Authority: `NONE`. Promotion: `HOLD`. External publication or promotion is an owner action.
