module

public import RestrictedKAP.PIT.Main
public import RestrictedKAP.PIT.RanFinal
public import RestrictedKAP.PIT.RanThree2

/-!
# Sorry-free small-arity versions of Theorem 1.1

Arity bookkeeping.  The inductive step `U^{s-1} -> U^s` (`norm_induction_of_steps_of`) with
`j = s - 2` uses Prop 6.1 for `j`-linear forms, whose chart has `d = j - 1 = s - 3` and uses
`Ran_q` for `2 <= q <= s - 3` only (`s = 4`: unary chart, no `Ran`).  Hence
`Ran_q` for `q <= D` gives `InverseHolds` for `U^s`, `s <= D + 3`, and `main_bounds` for
`k <= D + 4` (it uses `U^{k-1}`).  The proved arities are `D = 3`: `s <= 6`, `k <= 7`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT

open CommonFactors

/-- `Ran_d` for all arities `2 <= d <= D`. -/
def RanUpTo (p D : ℕ) [Fact p.Prime] : Prop :=
  ∀ d, 2 ≤ d → d ≤ D → CommonFactorsRan p d

/-- `Ran_d` is proved (sorry-free) for `d ≤ 3`, `p ≥ 3`. -/
theorem ranUpTo_three (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : RanUpTo p 3 := by
  intro d h2 h3
  obtain rfl | rfl : d = 2 ∨ d = 3 := by omega
  · exact (RanSteps.Raw.combined_two p hp).1
  · exact (RanSteps.Three.combined_three p hp).1

theorem inverseHolds_succ_of (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s) (hps : s - 1 < p)
    (hRan : RanUpTo p (s - 3))
    {c' C' : ℝ} (hc' : 0 < c') (hc'1 : c' ≤ 1) (hC' : 0 ≤ C')
    (hprev : InverseHolds p (s - 1) c' C') :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C := by
  obtain ⟨D, hD, H⟩ := norm_induction_of_steps_of p s hs hps fun q h1 h2 => hRan q h1 h2
  set A := D * (1 + C' + Real.logb p (1 / c')) with hAdef
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog : 0 ≤ Real.logb p (1 / c') :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hc']; linarith)
  have hA : 1 ≤ A := by
    have : 1 ≤ 1 + C' + Real.logb p (1 / c') := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ D * (1 + C' + Real.logb p (1 / c')) := mul_le_mul hD this zero_le_one (by linarith)
  refine ⟨c' * (p : ℝ) ^ (-(A * C')), A * C', ?_, ?_, by positivity,
    inverseHolds_of_norm_induction p s hs hc' hc'1 hC' hA hprev ?_⟩
  · have : (0 : ℝ) < p := by linarith
    positivity
  · have h1 : (p : ℝ) ^ (-(A * C')) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by nlinarith)
    calc c' * (p : ℝ) ^ (-(A * C')) ≤ 1 * 1 :=
          mul_le_mul hc'1 h1 (by positivity) zero_le_one
      _ = 1 := by ring
  · intro n f hf δ hδ hδ1 hfδ
    exact H c' C' hc' hc'1 hC' hprev n f hf δ hδ hδ1 hfδ

/-- **Theorem 1.1 for `3 ≤ s ≤ D + 3`**, given `Ran_q` for `q ≤ D`. -/
theorem polynomial_inverse_theorem_of_ran (D : ℕ) (s : ℕ) (hs : 3 ≤ s) (hsD : s ≤ D + 3)
    (p : ℕ) [Fact p.Prime] (hps : s - 1 < p) (hRan : RanUpTo p D) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C := by
  induction s, hs using Nat.le_induction with
  | base =>
    exact inverseHolds_three p (by omega)
  | succ s hs ih =>
    obtain ⟨c, C, hc, hc1, hC, h⟩ := ih (by omega) (by omega)
    exact inverseHolds_succ_of p (s + 1) (by omega) hps
      (fun q h1 h2 => hRan q h1 (by omega)) hc hc1 hC (by simpa using h)

/-- **Theorem 1.1 for `3 ≤ s ≤ 6`, sorry-free** (`p > s - 1`). -/
theorem polynomial_inverse_theorem_le (s : ℕ) (hs : 3 ≤ s) (hs6 : s ≤ 6) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C :=
  polynomial_inverse_theorem_of_ran 3 s hs hs6 p hps (ranUpTo_three p (by omega))

end RestrictedKAP.PIT
