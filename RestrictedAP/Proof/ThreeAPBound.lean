module

public import RestrictedAP.Proof.LocalCubeInequality
public import RestrictedAP.Assembly.Final

/-!
# Proof of `RestrictedAP.restricted_three_ap_bound`

`restricted_three_ap_bound_explicit` proves the frozen statement from `RestrictedAP.restricted_three_ap_bound_of_localCube`
(Assembly/Final.lean), discharging its hypothesis `LocalCubeConclusion` with the proof of
Theorem 3.1, `RestrictedAP.Proof.local_cube_inequality_explicit`. `restricted_three_ap_bound` is the form used by the frozen theorem (data implicit,
hypotheses `by assumption` auto-parameters): its proof is `by exact RestrictedAP.Proof.restricted_three_ap_bound`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem restricted_three_ap_bound_explicit (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) :=
  restricted_three_ap_bound_of_localCube p hp
    (fun n i f hf => RestrictedAP.Proof.local_cube_inequality_explicit p 3 le_rfl hp n i f hf)

/-- The form used by the frozen theorem `RestrictedAP.restricted_three_ap_bound`. -/
theorem restricted_three_ap_bound {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p := by assumption) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) :=
  restricted_three_ap_bound_explicit p hp

end RestrictedAP.Proof
