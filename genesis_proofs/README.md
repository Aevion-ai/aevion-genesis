# Genesis Proofs

Narrow, kernel-checked Lean 4.34.1 certificates. Claim ceiling:
`NARROW_FINITE_CERTIFICATE_KERNEL_CHECK`. These files prove only the exact
finite statements encoded in each file; they are not general proofs of the
Clay Millennium problems, Yang-Mills continuum limits, or arbitrary AI safety.

## Included certificates (`breakthrough/`)

| File | Narrow object | Lean axiom report |
|---|---|---|
| `DualCertScalingBound.lean` | integer-pair rational scaling bound examples | no axioms |
| `LatticeGate_SU2_LocalSW2_GapCert.lean` | finite N=6 PBC ladder local-SW2 Knabe gap certificate | `[propext]` |
| `MaxMarginSurvivalTheorem.lean` | max-margin perturbation stability theorem | `[propext, Classical.choice, Quot.sound]` |
| `PauliSdeMagicTheorem.lean` | finite Pauli-expectation pi-adic SDE invariance checks | no axioms |
| `PauliSdeTCountLowerBound.lean` | Clifford+T T-count lower-bound finite checks | no axioms |
| `Kum8DiscriminantOverlattice.lean` | finite Kum_8 discriminant-form overlattice checks | no axioms |
| `LatticeGate_SU2_BeyondRawKnabe_GapCert.lean` | finite N=8 ladder 6-site local compression certificate | `[propext]` |

`MaxMarginSurvivalTheorem.lean` is the only included file whose `#print axioms`
report includes `Classical.choice`; this is Lean's standard choice axiom and is
listed explicitly in the verifier whitelist. Every file is checked by
`verify_genesis.py` for comment-stripped forbidden tokens, Lean exit status,
and allowed axiom output. `004c/` contains the verified 41-file finite
Born/LatticeGate certificate bundle: all 41/41 kernel replay passes with
`[propext]` only and no `sorryAx`. Two files required the reproducibility-only
elaboration setting `set_option maxRecDepth 10000`; their old/new SHA-256
values and the exact one-line patch are recorded in
`004c/004C_LOCAL_LEAN_RECEIPT_v2.json`. The original `C:\aevion\staging\004c_lean_proven`
source was left untouched.

## Reproduce

```powershell
python verify_genesis.py
```

The script verifies `SHA256SUMS.txt`, recomputes the Merkle root, scans all
Lean sources, and runs Lean on every certificate. It requires a local Lean
4.34.1 toolchain; pass `--lean <path>` or set `LEAN_BIN` if it is not on PATH.

Authority: `NONE`. Promotion: `HOLD`. No external certification is claimed.
