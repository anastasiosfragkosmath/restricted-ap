module

public import RestrictedKAP.PIT.SmallArity
public import RestrictedKAP.PIT.RanCrossEight
public import RestrictedKAP.PIT.Thm14S5Final

/-!
# Sorry-free Theorem 1.1 of [PIT26] for `3 ≤ s ≤ 7`

`Ran_q` for `q ≤ 4` (`Ran_4` from `Thm14.S5.Final.meanStmtFour`) gives `U^s`, `s ≤ 7`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT

/-- `Ran_d` for all `2 ≤ d ≤ 4`, for `p ≥ 3`. -/
theorem ranUpTo_four (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : RanUpTo p 4 :=
  RanSteps.Cross.ranUpTo_four_of_mean p hp (Thm14.S5.Final.meanStmtFour p hp)

/-- **Theorem 1.1 for `3 ≤ s ≤ 7`, sorry-free** (`p > s - 1`). -/
theorem polynomial_inverse_theorem_le7 (s : ℕ) (hs : 3 ≤ s) (hs7 : s ≤ 7) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C :=
  polynomial_inverse_theorem_of_ran 4 s hs hs7 p hps (ranUpTo_four p (by omega))

end RestrictedKAP.PIT
