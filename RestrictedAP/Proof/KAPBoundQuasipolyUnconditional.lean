module

public import RestrictedAP.Proof.KAPBoundQuasipoly
public import RestrictedAP.Unconditional.Glue

/-!
# Proof of `RestrictedAP.restricted_kap_bound_quasipoly_unconditional`

The conditional Theorem 1.2 (`RestrictedAP.Proof.restricted_kap_bound_quasipoly_explicit`, the proof of
`RestrictedAP.restricted_kap_bound_quasipoly`) applied to the hypothesis `hinv` supplied by
`RestrictedAP.hinv_kap` (Unconditional/Glue.lean), which comes from [Mil26] Theorem 2 as proved in
restrictedAP-inverse (`RestrictedAPInverse.uk_inverse_quasipoly`) at the arity `k - 1`. It uses the proof
module rather than the conditional theorem's own module, so that `Solution.lean`, which restates the
conditional theorem, can import it.
The data are implicit and the hypotheses `by assumption` auto-parameters, so that the frozen body is
`by exact RestrictedAP.Proof.restricted_kap_bound_quasipoly_unconditional`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- **Theorem 1.2, unconditional**, with the type of the frozen theorem. -/
theorem restricted_kap_bound_quasipoly_unconditional {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 4 ≤ k := by assumption) (hkp : k ≤ p := by assumption) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) := by
  obtain ⟨A, C₀, hA, hinv⟩ := RestrictedAP.hinv_kap p k hk hkp
  obtain ⟨C, c, hC, hc, hev⟩ := RestrictedAP.Proof.restricted_kap_bound_quasipoly_explicit p k hk hkp A C₀ hA hinv
  exact ⟨A, hA, C, c, hC, hc, hev⟩

end RestrictedAP.Proof
