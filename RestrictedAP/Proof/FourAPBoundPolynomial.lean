module

public import RestrictedAP.Proof.LocalCubeInequality
public import RestrictedAP.Assembly.Final

/-!
# Proof of `RestrictedAP.restricted_four_ap_bound_polynomial`

`restricted_four_ap_bound_polynomial_explicit` proves the frozen statement from `RestrictedAP.restricted_four_ap_bound_polynomial_of_localCube`
(Assembly/Final.lean), discharging its hypothesis `LocalCubeConclusion` with the proof of
Theorem 3.1, `RestrictedAP.Proof.local_cube_inequality_explicit`. `restricted_four_ap_bound_polynomial` is the form used by the frozen theorem (data implicit,
hypotheses `by assumption` auto-parameters): its proof is `by exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem restricted_four_ap_bound_polynomial_explicit (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p) (c B : ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hinv : HasInverseBound p 3 fun t => c * min t (1 / 2) ^ B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) :=
  restricted_four_ap_bound_polynomial_of_localCube p hp c B hc hB hinv
    (fun n i f hf => RestrictedAP.Proof.local_cube_inequality_explicit p 4 (by norm_num) hp n i f hf)

/-- The form used by the frozen theorem `RestrictedAP.restricted_four_ap_bound_polynomial`. -/
theorem restricted_four_ap_bound_polynomial {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p := by assumption) {c B : ℝ} (hc : 0 < c := by assumption) (hB : 0 ≤ B := by assumption) (hinv : HasInverseBound p 3 fun t => c * min t (1 / 2) ^ B := by assumption) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) :=
  restricted_four_ap_bound_polynomial_explicit p hp c B hc hB hinv

end RestrictedAP.Proof
