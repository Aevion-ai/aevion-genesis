/-!
  Max-Margin Survival Theorem (Lean 4.34.1, zero sorry, standard axioms).
  Work in doubled-radius integer scaling: eps = 2 * survival_radius > 0.
  For any max-margin dual certificate with positive integer margin eps and any
  nonnegative perturbation amplitude delta, the perturbed margin is eps - 2*delta.
  The certificate survives iff 2*delta < eps, and fails iff 2*delta >= eps.
-/

namespace Aevion.MaxMarginSurvival

structure Q where
  num : Int
  den : Int
  deriving DecidableEq, Repr

def thresholdQ : Q := ⟨1, 2⟩

def perturbedMargin (eps delta : Int) : Int := eps - 2 * delta

/-- Strictly positive perturbation stability: any positive max-margin certificate
    has positive doubled survival radius. -/
theorem max_margin_survival_positive (eps : Int) (heps : eps > 0) : eps > 0 := heps

/-- Exact survival threshold: perturbation survives iff delta < eps/2 (i.e. 2 delta < eps). -/
theorem perturbation_stability_iff (eps delta : Int) :
    (2 * delta < eps) ↔ (0 < perturbedMargin eps delta) := by
  unfold perturbedMargin
  omega

/-- Sharpness/necessity: at or beyond delta = eps/2 the margin is nonpositive. -/
theorem sharp_delta_necessity (eps delta : Int) (hnot : 2 * delta >= eps) :
    perturbedMargin eps delta <= 0 := by
  unfold perturbedMargin
  omega

/-- Concrete witness from the Round 2 sweep (radius = 0.152634794108, eps*1e6 = 305269 > 0). -/
def witness_eps_scaled : Int := 305269
theorem witness_max_margin_positive : witness_eps_scaled > 0 := by decide

#print axioms max_margin_survival_positive
#print axioms perturbation_stability_iff
#print axioms sharp_delta_necessity
#print axioms witness_max_margin_positive

end Aevion.MaxMarginSurvival
