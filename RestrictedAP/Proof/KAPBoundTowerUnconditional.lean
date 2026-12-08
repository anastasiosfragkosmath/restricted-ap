module

public import RestrictedAP.Proof.KAPBoundQuasipoly
public import RestrictedAP.Unconditional.Glue
public import RestrictedAP.Unconditional.TowerCompare

/-!
# Proof of `RestrictedAP.restricted_kap_bound_tower_unconditional`

The unconditional Theorem 1.2 bound (the conditional `RestrictedAP.Proof.restricted_kap_bound_quasipoly_explicit`,
the proof of `RestrictedAP.restricted_kap_bound_quasipoly`, with the hypothesis of `RestrictedAP.hinv_kap`) turned into the fixed-height bound of table row 4 by the comparison lemma
`RestrictedAP.tower_of_quasipoly` (Unconditional/TowerCompare.lean). No tower inverse theorem is used. The data are
implicit and the hypotheses `by assumption` auto-parameters, so that the frozen body is
`by exact RestrictedAP.Proof.restricted_kap_bound_tower_unconditional`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- **Fixed-height bound, unconditional**, with the type of the frozen theorem. -/
theorem restricted_kap_bound_tower_unconditional {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 4 ≤ k := by assumption) (hkp : k ≤ p := by assumption) {h : ℕ}
    (hh : 1 ≤ h := by assumption) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) := by
  obtain ⟨A, C₀, hA, hinv⟩ := RestrictedAP.hinv_kap p k hk hkp
  obtain ⟨C, c, hC, hc, hev⟩ := RestrictedAP.Proof.restricted_kap_bound_quasipoly_explicit p k hk hkp A C₀ hA hinv
  exact RestrictedAP.tower_of_quasipoly (fun n => restrictedAPDensity p k n) hA hC hc hev h hh

end RestrictedAP.Proof
