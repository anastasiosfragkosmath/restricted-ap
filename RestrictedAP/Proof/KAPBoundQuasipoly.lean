module

public import RestrictedAP.Proof.LocalCubeInequality
public import RestrictedAP.Assembly.Final

/-!
# Proof of `RestrictedAP.restricted_kap_bound_quasipoly`

`restricted_kap_bound_quasipoly_explicit` proves the frozen statement from `RestrictedAP.restricted_kap_bound_quasipoly_of_localCube`
(Assembly/Final.lean), discharging its hypothesis `LocalCubeConclusion` with the proof of
Theorem 3.1, `RestrictedAP.Proof.local_cube_inequality_explicit`. `restricted_kap_bound_quasipoly` is the form used by the frozen theorem (data implicit,
hypotheses `by assumption` auto-parameters): its proof is `by exact RestrictedAP.Proof.restricted_kap_bound_quasipoly`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem restricted_kap_bound_quasipoly_explicit (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (A C₀ : ℝ) (hA : 1 ≤ A)
    (hinv : HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) :=
  restricted_kap_bound_quasipoly_of_localCube p k hk hkp A C₀ hA hinv
    (fun n i f hf => RestrictedAP.Proof.local_cube_inequality_explicit p k (by omega) hkp n i f hf)

/-- The form used by the frozen theorem `RestrictedAP.restricted_kap_bound_quasipoly`. -/
theorem restricted_kap_bound_quasipoly {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 4 ≤ k := by assumption) (hkp : k ≤ p := by assumption) {A C₀ : ℝ} (hA : 1 ≤ A := by assumption) (hinv : HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A)) := by assumption) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) :=
  restricted_kap_bound_quasipoly_explicit p k hk hkp A C₀ hA hinv

end RestrictedAP.Proof
