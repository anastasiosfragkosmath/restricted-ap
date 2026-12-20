module

public import RestrictedAP.Frozen.Definitions
public import RestrictedKAP.PIT.RanFinalProved

/-!
# Proof of `RestrictedAP.restricted_kap_bound_polynomial_unconditional`

Theorem 1.2 of the revision of December 17, 2026, rows `4 ≤ k ≤ p`: the statement of
`RestrictedKAP.restricted_kap_bound_polynomial_unconditional` (`RestrictedKAP/PIT/RanFinalProved.lean`),
whose exponent `RestrictedKAP.polyExponentK k B` unfolds to `k (2^{k-1} + B)`. That theorem combines
the polynomial bound `RestrictedKAP.restricted_kap_bound_polynomial` (Corollary 6.5(a) of the
revision) with the polynomial inverse theorem `RestrictedKAP.PIT.polynomial_inverse_theorem`.
The data are implicit and the hypotheses `by assumption` auto-parameters, so that the frozen body is
`by exact RestrictedAP.Proof.restricted_kap_bound_polynomial_unconditional`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem restricted_kap_bound_polynomial_unconditional_explicit (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / ((k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B) - 1))) :=
  RestrictedKAP.restricted_kap_bound_polynomial_unconditional p k hk hkp

/-- The form used by the frozen theorem `RestrictedAP.restricted_kap_bound_polynomial_unconditional`. -/
theorem restricted_kap_bound_polynomial_unconditional {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 4 ≤ k := by assumption)
    (hkp : k ≤ p := by assumption) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / ((k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B) - 1))) :=
  restricted_kap_bound_polynomial_unconditional_explicit p k hk hkp

end RestrictedAP.Proof
