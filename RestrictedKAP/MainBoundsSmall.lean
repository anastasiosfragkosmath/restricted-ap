module

public import RestrictedKAP.Bounds.Unconditional
public import RestrictedKAP.PIT.SmallArity
public import RestrictedAP.Proof.ThreeAPBound

/-!
# Main bounds for `3 ≤ k ≤ 7` without the open halving at arity `≥ 4`

`k = 3` is the base's 3-AP bound; `4 ≤ k ≤ 7` uses `U^{k-1}`, `k - 1 ≤ 6`, which needs `Ran_q`
for `q ≤ k - 4 ≤ 3` only.
-/

@[expose] public section

open Filter Topology

namespace RestrictedKAP

open RestrictedAP

/-- `Ran_q` for `q ≤ k - 4` suffices for the rows `4 ≤ k ≤ p`. -/
theorem restricted_kap_bound_polynomial_of_ran (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 4 ≤ k) (hkp : k ≤ p) (hk7 : k ≤ 7) (hRan : PIT.RanUpTo p 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  obtain ⟨c, B, hc, -, hB, h⟩ :=
    PIT.polynomial_inverse_theorem_of_ran 3 (k - 1) (by omega) (by omega) p (by omega) hRan
  exact ⟨B, hB, restricted_kap_bound_polynomial p k hk hkp c B hc hB
    (hasInverseBound_of_inverseHolds hc hB h)⟩

/-- **Theorem 1.2 (Main bounds), rows `3 ≤ k ≤ 7`, sorry-free.** Same conclusions as
`main_bounds`, restricted to `k ≤ 7`. -/
theorem main_bounds_small (p : ℕ) [Fact p.Prime] :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p → k ≤ 7 →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  refine ⟨fun hp => RestrictedAP.Proof.restricted_three_ap_bound_explicit p hp, fun k hk hkp hk7 => ?_⟩
  have hp3 : 3 ≤ p := by omega
  exact restricted_kap_bound_polynomial_of_ran p k hk hkp hk7 (PIT.ranUpTo_three p hp3)

end RestrictedKAP
