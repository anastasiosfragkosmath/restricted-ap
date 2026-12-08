module

public import RestrictedAP.Proof.FourAPBoundPolynomial
public import RestrictedAP.Unconditional.Glue

/-!
# Proof of `RestrictedAP.restricted_four_ap_bound_polynomial_unconditional`

The conditional table-row-3 bound (`RestrictedAP.Proof.restricted_four_ap_bound_polynomial_explicit`, the proof
of `RestrictedAP.restricted_four_ap_bound_polynomial`) applied, for each prime `p ≥ 5`, to `c` and `B = B₀ p³`
and the hypothesis `hinv` supplied by `RestrictedAP.hinv_four` (Unconditional/Glue.lean), which comes from
[GGMT2] Corollary 1.2 as proved in restrictedAP-inverse (`RestrictedAPInverse.u3_inverse_odd`, absolute
`c, B₀ > 0`). It uses the proof module rather than the conditional theorem's own module, so that
`Solution.lean`, which restates the conditional theorem, can import it. The frozen body is
`by exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial_unconditional`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- **Sharper four-term bound, unconditional**, with the type of the frozen theorem. -/
theorem restricted_four_ap_bound_polynomial_unconditional :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p 4 n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * (B₀ * (p : ℝ) ^ 3))) := by
  obtain ⟨c, B₀, hc, hB₀, H⟩ := RestrictedAP.hinv_four
  refine ⟨B₀, hB₀, fun p _ hp => ?_⟩
  exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial_explicit p hp c (B₀ * (p : ℝ) ^ 3) hc (by positivity)
    (H p hp)

end RestrictedAP.Proof
