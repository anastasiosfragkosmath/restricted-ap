module

public import RestrictedKAP.PIT.RanCross
public import RestrictedKAP.MainBoundsSmall

/-!
# What `Ran_4` gives: Theorem 1.1 for `s ≤ 7` and Theorem 1.2 for `k ≤ 8` (conditional)

`Ran_4` is **not** proved (see the status section of `RanCross.lean`).  This file records, with
complete proofs, the implications from the one remaining statement at arity four:

`MeanStmtFour p` (the mean form of the raw halving at arity four, `Raw.RawHalvingMean p 4`)
`⟹ Raw.Combined p 4` (`combined_four_of_mean`)
`⟹ PIT.RanUpTo p 4` (`ranUpTo_four_of_mean`)
`⟹` Theorem 1.1 of [PIT26] for `3 ≤ s ≤ 7` (`polynomial_inverse_theorem_le_seven_of_ran`)
`⟹` Theorem 1.2 for `3 ≤ k ≤ 8` (`main_bounds_eight_of_ran`, `main_bounds_eight_of_mean`).

The lower-arity inputs `Combined p 2`, `Combined p 3` are proved (`Raw.combined_two`,
`Three.combined_three`), so no other hypothesis is needed.
-/

@[expose] public noncomputable section

open Filter Topology

namespace RestrictedKAP.PIT.RanSteps.Cross
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps
  RestrictedKAP.PIT.RanSteps.Raw

/-- **The remaining statement at arity four**: the mean form of the raw halving. Not proved. -/
def MeanStmtFour (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean p 4 L₀ C₀ N

/-- The raw halving at arity four from its mean form. -/
theorem rawStmt_four_of_mean {p : ℕ} [Fact p.Prime] (h : MeanStmtFour p) : RawStmt p 4 := by
  obtain ⟨L₀, C₀, N, hC₀, hN, hm⟩ := h
  exact ⟨L₀, C₀, N, hC₀, hN, rawHalving_of_mean hm⟩

/-- `Ran_4` and the ledger-form relative capture at arity four from the raw halving at arity
four (the lower arities are proved). -/
theorem combined_four_of_raw (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : RawStmt p 4) :
    Combined p 4 :=
  combined_of_ledgerStmt (by norm_num) (ledgerStmt_of_raw h (fun q h2 hq => by
    obtain rfl | rfl : q = 2 ∨ q = 3 := by omega
    · exact (combined_two p hp).2
    · exact (Three.combined_three p hp).2))

/-- `Ran_4` and the ledger-form relative capture at arity four from the mean halving. -/
theorem combined_four_of_mean (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : MeanStmtFour p) :
    Combined p 4 :=
  combined_four_of_raw p hp (rawStmt_four_of_mean h)

/-- `Ran_d` for `d ≤ 4` from `Ran_4`. -/
theorem ranUpTo_four_of_ran (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : CommonFactorsRan p 4) :
    RanUpTo p 4 := by
  intro d h2 h4
  rcases Nat.eq_or_lt_of_le h4 with rfl | h3
  · exact h
  · exact ranUpTo_three p hp d h2 (by omega)

/-- `Ran_d` for `d ≤ 4` from the mean halving at arity four. -/
theorem ranUpTo_four_of_mean (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : MeanStmtFour p) :
    RanUpTo p 4 :=
  ranUpTo_four_of_ran p hp (combined_four_of_mean p hp h).1

/-- **Theorem 1.1 for `3 ≤ s ≤ 7` from `Ran_4`** (`p > s - 1`). -/
theorem polynomial_inverse_theorem_le_seven_of_ran (s : ℕ) (hs : 3 ≤ s) (hs7 : s ≤ 7) (p : ℕ)
    [Fact p.Prime] (hps : s - 1 < p) (h : CommonFactorsRan p 4) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C :=
  polynomial_inverse_theorem_of_ran 4 s hs hs7 p hps (ranUpTo_four_of_ran p (by omega) h)

end RestrictedKAP.PIT.RanSteps.Cross

namespace RestrictedKAP

open RestrictedAP

/-- `Ran_q` for `q ≤ 4` suffices for the rows `4 ≤ k ≤ 8`, `k ≤ p`. -/
theorem restricted_kap_bound_polynomial_of_ran_four (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 4 ≤ k) (hkp : k ≤ p) (hk8 : k ≤ 8) (hRan : PIT.RanUpTo p 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  obtain ⟨c, B, hc, -, hB, h⟩ :=
    PIT.polynomial_inverse_theorem_of_ran 4 (k - 1) (by omega) (by omega) p (by omega) hRan
  exact ⟨B, hB, restricted_kap_bound_polynomial p k hk hkp c B hc hB
    (hasInverseBound_of_inverseHolds hc hB h)⟩

/-- **Theorem 1.2 (Main bounds), rows `3 ≤ k ≤ 8`, from `Ran_4`** (which is needed for the row
`k = 8` only; the rows `k ≤ 7` are `main_bounds_small`). -/
theorem main_bounds_eight_of_ran (p : ℕ) [Fact p.Prime]
    (hRan4 : 8 ≤ p → PIT.CommonFactors.CommonFactorsRan p 4) :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p → k ≤ 8 →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  refine ⟨(main_bounds_small p).1, fun k hk hkp hk8 => ?_⟩
  rcases Nat.eq_or_lt_of_le hk8 with rfl | hk7
  · exact restricted_kap_bound_polynomial_of_ran_four p 8 hk hkp le_rfl
      (PIT.RanSteps.Cross.ranUpTo_four_of_ran p (by omega) (hRan4 hkp))
  · exact (main_bounds_small p).2 k hk hkp (by omega)

/-- **Theorem 1.2 (Main bounds), rows `3 ≤ k ≤ 8`, from the mean halving at arity four.** -/
theorem main_bounds_eight_of_mean (p : ℕ) [Fact p.Prime]
    (h : 8 ≤ p → PIT.RanSteps.Cross.MeanStmtFour p) :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p → k ≤ 8 →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  main_bounds_eight_of_ran p fun hp =>
    (PIT.RanSteps.Cross.combined_four_of_mean p (by omega) (h hp)).1

end RestrictedKAP
