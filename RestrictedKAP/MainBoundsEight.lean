module

public import RestrictedKAP.PIT.RanCrossEight
public import RestrictedKAP.PIT.Thm14S5Final

/-!
# Main bounds for `3 ≤ k ≤ 8`

`k = 8` uses `U^7`, which needs `Ran_q` for `q ≤ 4`; the halving at arity four is
`RanSteps.Cross.MeanStmtFour p`, proved for `p ≥ 3` in `PIT/Thm14S5Final.lean`
(`Thm14.S5.Final.meanStmtFour`, from the stages (S1)-(S6) of `PIT/Thm14B.lean`).
-/

@[expose] public section

open Filter Topology

namespace RestrictedKAP

open RestrictedAP

/-- **Theorem 1.2 (Main bounds), rows `3 ≤ k ≤ 8`, sorry-free.** Same conclusions as
`main_bounds`, restricted to `k ≤ 8`. -/
theorem main_bounds_eight (p : ℕ) [Fact p.Prime] :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p → k ≤ 8 →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  main_bounds_eight_of_mean p fun hp => PIT.Thm14.S5.Final.meanStmtFour p (by omega)

end RestrictedKAP
