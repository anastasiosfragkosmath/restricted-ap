module

public import RestrictedAP.Proof.LocalCubeInequality
public import RestrictedAP.Assembly.Final

/-!
# Proof of `RestrictedAP.restricted_kap_bound_tower`

`restricted_kap_bound_tower_explicit` proves the frozen statement from `RestrictedAP.restricted_kap_bound_tower_of_localCube`
(Assembly/Final.lean), discharging its hypothesis `LocalCubeConclusion` with the proof of
Theorem 3.1, `RestrictedAP.Proof.local_cube_inequality_explicit`. `restricted_kap_bound_tower` is the form used by the frozen theorem (data implicit,
hypotheses `by assumption` auto-parameters): its proof is `by exact RestrictedAP.Proof.restricted_kap_bound_tower`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem restricted_kap_bound_tower_explicit (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k) (hkp : k ≤ p)
    (h : ℕ) (hh : 1 ≤ h) (C₀ : ℝ)
    (hinv : HasInverseBound p (k - 1) fun t => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) :=
  restricted_kap_bound_tower_of_localCube p k hk hkp h hh C₀ hinv
    (fun n i f hf => RestrictedAP.Proof.local_cube_inequality_explicit p k (by omega) hkp n i f hf)

/-- The form used by the frozen theorem `RestrictedAP.restricted_kap_bound_tower`. -/
theorem restricted_kap_bound_tower {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 4 ≤ k := by assumption) (hkp : k ≤ p := by assumption) {h : ℕ} (hh : 1 ≤ h := by assumption) {C₀ : ℝ} (hinv : HasInverseBound p (k - 1) fun t => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹ := by assumption) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) :=
  restricted_kap_bound_tower_explicit p k hk hkp h hh C₀ hinv

end RestrictedAP.Proof
