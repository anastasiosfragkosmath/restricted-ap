module

public import RestrictedKAP.PIT.GenBP2
public import RestrictedKAP.PIT.GenOSBridge
public import RestrictedKAP.PIT.GenPS5
public import RestrictedKAP.PIT.GenVS12

/-!
# The general-arity chain, assembled

* `Gen.rinputTop` : **`RInputTop p`** ([R, Theorem 5.1]) unconditionally, from the
  parameter-slot lemma `GenPS.paramSlot_of_stmt` ([R, Lemma 3.5]).
* `RanSteps.Raw.ledger_halving_proved` : **`LedgerHalvingStmt p`** (the ledger halving of
  [PIT26, §4]) for every prime `p`, without `sorry`.
* `PIT.polynomial_inverse_theorem_proved` : **[PIT26, Theorem 1.1]**, every `s ≥ 3`, without
  `sorry`.
* `main_bounds_proved` : **Theorem 1.2 (Main bounds), all rows**, the statement of
  `main_bounds`, without `sorry`.

No `sorry`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Topology

namespace RestrictedKAP.PIT.Gen

open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenRIn

/-- **`RInputTop p`** ([R, Theorem 5.1]), unconditionally. -/
theorem rinputTop (p : ℕ) [Fact p.Prime] : RInputTop p := by
  refine SyzBox.rinputTop_of_paramSlot ?_
  intro ι _ _ hd hcap hlow h h2 hh hM ι' _ _ hcard
  have hlow' : LowM p (Fintype.card ι') := hcard ▸ hlow
  have hcap' : ∀ q, 2 ≤ q → q < Fintype.card ι' → CapAdjoin.CapAdjoinStmt p q :=
    fun q hq hq' => hcap q hq (hcard ▸ hq')
  obtain ⟨L, C, hP⟩ := GenPS.paramSlot_of_stmt (ι := ι') hlow' hcap' h h2 (by omega)
  exact ⟨L, max C 0, le_max_right _ _, SyzBox.ParamSlot.mono hP le_rfl (le_max_left _ _)⟩

end RestrictedKAP.PIT.Gen

namespace RestrictedKAP.PIT.RanSteps.Raw

/-- **The ledger halving** `LedgerHalvingStmt p` ([PIT26, §4.1–§4.4]), every prime `p`,
without `sorry`. -/
theorem ledger_halving_proved (p : ℕ) [Fact p.Prime] : LedgerHalvingStmt p :=
  Gen.ledger_halving_of_rinput_bp p (Gen.rinputTop p)
    fun d _ _ hlow => GenBP.bpStmt_of_top (Gen.rinputTop p) d hlow

end RestrictedKAP.PIT.RanSteps.Raw

namespace RestrictedKAP.PIT

/-- **[PIT26, Theorem 1.1] (polynomial inverse theorem), every `s ≥ 3`, without `sorry`**
(the statement of `polynomial_inverse_theorem`). -/
theorem polynomial_inverse_theorem_proved (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C :=
  polynomial_inverse_theorem_of_ran (s - 3) s hs (by omega) p hps fun d hd hdD =>
    RanSteps.Raw.commonFactorsRan_of_ledgerStmt p (by omega)
      (RanSteps.Raw.ledger_halving_proved p) d hd (by omega)

end RestrictedKAP.PIT

namespace RestrictedKAP

open RestrictedAP RestrictedKAP.PIT.RanSteps.Raw

/-- **Theorem 1.2 (Main bounds), all rows, without `sorry`** (the statement of `main_bounds`). -/
theorem main_bounds_proved (p : ℕ) [Fact p.Prime] :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  main_bounds_of_rinput p (PIT.Gen.rinputTop p)
    (fun d _ _ hlow => PIT.GenBP.bpStmt_of_top (PIT.Gen.rinputTop p) d hlow)
    (fun d _ _ hlow => PIT.Gen.SyzBox.osStmt_of_rinput (PIT.Gen.rinputTop p) d hlow)

end RestrictedKAP
