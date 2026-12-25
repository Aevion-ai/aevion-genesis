# AEVION: A Zero-Trust Proof Kernel for Local Agents

## 1. Abstract

Local agents now act on files, shells, and enterprise data while trusting a model's own assertion that a result is correct. This paper specifies a small, executable kernel for a different discipline: an untrusted proposer may suggest, but only deterministic checks may clear, and no component may certify itself. The reference implementation is one zero-third-party-dependency Python gateway, two finite-domain verifier packages, and a Lean 4.34.1 certificate bundle. The claim is narrow and falsifiable: the rules below hold on the implemented gate and finite certificates, not that arbitrary AI behavior has been formally verified or that any open mathematical problem has been solved.

## 2. Non-Self-Certifying Authority Calculus

Let a worker's output carry a status in `{EVIDENCE_READY, HOLD, FAIL, UNKNOWN}`. A worker has `authority: NONE` and `promotion: HOLD`. An output that asserts `CERTIFIED` is not a valid admission token: the kernel rejects self-certification and only accepts a verifier result when all three conditions hold simultaneously:

1. the verifier process exits `0`;
2. its final strict-JSON line has `verdict == "EVIDENCE_READY"`;
3. it declares `authority == "NONE"` and `promotion == "HOLD"`.

Promotion to any stronger status is an explicit owner action outside the worker's authority. This separates generation from adjudication and makes the word "certified" impossible to forge by prompting a model.

## 3. Zero-Drift Cartridge Admission

A post-trained adapter or cartridge is admitted only if all of the following are true:

- the manifest is strict JSON with no duplicate keys and no non-finite numbers;
- `trainable_layers` and `locked_layers` are disjoint, and every locked layer has an explicit drift value;
- every locked-layer drift is exactly `0.0` (booleans, NaN, and infinity are rejected);
- `locked_layer_tensor_keys == 0`;
- the adapter file is a regular non-symlink file within the cartridge directory and its SHA-256 matches the manifest.

Any failed condition rejects the cartridge fail-closed. The rule is syntactic and deterministic, so there is no neural classifier to drift underneath the check.

## 4. Fail-Closed Tool and Boundary Gate

Before returning a proposer's tool call to a client, the kernel inspects all tool names and argument strings, including percent-decoded forms. It rejects:

- traversal sequences such as `../`, `..\`, and absolute sensitive paths;
- shell-injection patterns such as command chaining and pipe-to-shell;
- URLs that resolve to loopback, private, link-local, or metadata endpoints, including cloud metadata hostnames and numeric forms.

A call is cleared only if no violation is found and the response object itself is structurally valid. Benign calls pass unchanged. The gate is intentionally conservative: false positives are returned as `FAIL` with a reason and can be retried with corrected arguments.

## 5. Append-Only Hash-Chained Ledger

Every admission decision, tool-gate decision, and verifier result is written to an append-only SQLite table. Each row stores the previous row's chain digest and a SHA-256 digest over the sequence, timestamp, endpoint, model, cartridge id, verdict, request digest, response digest, and canonical details. Before appending, the ledger re-verifies the existing chain. A direct edit to any column breaks the recomputation and halts subsequent appends and `verify_chain()` calls.

The ledger records failure as well as success: a blocked attack is evidence, not silence.

## 6. Narrow Executable-Spec Verification

Two shipped products target domains where ground truth is an executable specification rather than a referee's memory:

- **COBOL copybook + COMP-3** - parse `PIC` clauses, `USAGE DISPLAY`, `COMP-3`, `REDEFINES`, and `OCCURS`; reject malformed input; encode/decode packed decimal with strict nibble and sign validation; emit a Lean 4.34.1 certificate covering layout width/offset/non-overlap and packed-decimal boundary invariants.
- **FIPS 203 ML-KEM ring/NTT** - check `q = 3329`, `n = 256`, primitive root `zeta = 17`, twiddle table, `128^{-1} = 3303`, NTT/INTT round-trip, and negacyclic multiplication equivalence; emit a Lean certificate with concrete witnesses and a 3/3 mutation kill-check.

Both CLIs return `EVIDENCE_READY` or `FAIL`, never `CERTIFIED`. Their Lean files are checked by a standalone auditor for non-vacuity witnesses, a transitive definition/signature hash lock, forbidden tokens and non-whitelisted axioms, and deterministic mutation rejection.

## 7. Finite Lean Certificates: Exact Scope

The Breakthrough Sprint certificates shipped with this release are finite, exact-arithmetic certificates. They include:

- a finite N=6 local-SW2 gap certificate for a 2-rail SU(2) ladder;
- a finite N=8 6-site local-compression gap certificate where raw and SW1 witnesses fail;
- a max-margin perturbation-stability theorem;
- finite Pauli-expectation pi-adic SDE invariance and T-count lower-bound checks;
- finite Kum_8 discriminant-form and overlattice checks;
- scaling-bound examples;
- a separately replayed 41-file 004c Born/LatticeGate bundle.

These are narrow finite facts checked by the Lean kernel. They are **not** proofs of the Yang-Mills mass gap, the Riemann Hypothesis, BSD, Hodge, Navier-Stokes, or P vs NP, and this release makes no such claim. Where a file depends on Lean's standard `Classical.choice` axiom, the axiom report and verifier whitelist state that explicitly.

## 8. The Public Gauntlet

The release is designed to be attacked. Four concrete challenges are shipped in code and tests:

1. Slip a cartridge past admission with a non-zero, NaN, or disguised locked-layer drift.
2. Get the gateway or plugin dispatch to accept a `CERTIFIED` or otherwise unauthorized verdict.
3. Escape the tool gate with traversal, encoding, shell injection, or an internal URL.
4. Mutate a ledger row, drop a row, or reorder rows without breaking the chain check.

Each attack should produce a deterministic failure and a receipt; a reproducible bypass is a valid bug report.

## 9. Limitations and Non-Claims

- The runtime does not make a proposer truthful; it constrains what execution the proposer can trigger and records what happened.
- The tool gate is a pattern-and-parser boundary, not a proof over arbitrary tool semantics.
- The Lean certificates cover the exact finite statements in their files; the Python models cover the executable specs listed above.
- No third-party certification, regulatory approval, or independent audit is claimed.
- The system is not immune to a compromised host, a malicious verifier binary supplied by the operator, or a forged release manifest accepted from an untrusted channel.
- `authority: NONE`; `promotion: HOLD`. External promotion is an owner decision.

## 10. Genesis Anchor

The integrity anchor of this release is the SHA-256 manifest and deterministic Merkle root in `SHA256SUMS.txt` and `GENESIS_ROOT.txt`, as published in the release commit. The narrow purpose of the anchor is reproducibility: any third party can recompute every listed digest and every Lean kernel check without trusting the publisher's narrative.

## 11. Reproduce

```powershell
python aevion_server.py --selftest
python demo_attack_vs_kernel.py
python verify_genesis.py
python -m pytest -p no:cacheprovider tests -q
```

No external publication, deployment, or promotion is performed by these commands.
