module

public import RestrictedKAP.PIT.GenWire
public import RestrictedKAP.PIT.GenSyzBoxFinal

/-!
# Wiring: `ledger_halving` from the reinsertion statement and the two presentation inputs

No `sorry`.

* `Gen.mfull_of_top` : `M(d, h)` (`Gen14.MFull p (Fin d) h`) for `2 ≤ h < d` from
  `Gen14.RInputTop p` and `Combined p q` (`2 ≤ q < d`).
* `Gen.syzBoxStmt_of_top` : `Cert.SyzBoxStmt p d` from `Gen14.RInputTop p`, `Combined p q`
  (`2 ≤ q < d`), and the two inputs `SyzBox.BPStmt p d` ([H, Proposition 4.2]) and
  `SyzBox.OSStmt p d` ([R, Lemma 3.3] on fewer than `d` slots).
* `Gen.ledger_halving_of_rinput` : `LedgerHalvingStmt p` from `Gen14.RInputTop p` and the two
  inputs at the arities `5 ≤ d < p`.
* `main_bounds_of_rinput` : the statement of `main_bounds` from the same hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open Filter Topology

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger

/-- `M(d, h)` for `2 ≤ h < d` from the reinsertion statement and `Combined p q`, `2 ≤ q < d`. -/
theorem mfull_of_top {p : ℕ} [Fact p.Prime] (hR : Gen14.RInputTop p) (d : ℕ)
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) :
    ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, Gen14.MFull p (Fin d) h C ϑ := by
  intro h h2 hh
  obtain ⟨C, ϑ, -, -, hM⟩ := Gen14.mfull_all (Gen14.rinput_of_top hR) d (Fin d)
    (Fintype.card_fin d) (capAdjoinStmt_of_combined hlow) h h2 (by simpa using hh)
  exact ⟨C, ϑ, hM⟩

/-- **The syzygy bound on a box at arity `d`** from the reinsertion statement, `Combined p q`
(`2 ≤ q < d`), the bounded presentation and the one-sided presentation. -/
theorem syzBoxStmt_of_top {p : ℕ} [Fact p.Prime] (hR : Gen14.RInputTop p) (d : ℕ)
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q)
    (hBP : SyzBox.BPStmt p d) (hOS : SyzBox.OSStmt p d) : Cert.SyzBoxStmt p d :=
  SyzBox.syzBoxStmt_of_inputs (mfull_of_top hR d hlow) hBP hOS

/-- **`ledger_halving` from the reinsertion statement `RInputTop p`**, the bounded presentation
`BPStmt p d` and the one-sided presentation `OSStmt p d` at the arities `5 ≤ d < p`. -/
theorem ledger_halving_of_rinput (p : ℕ) [Fact p.Prime] (hR : Gen14.RInputTop p)
    (hBP : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → SyzBox.BPStmt p d)
    (hOS : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → SyzBox.OSStmt p d) :
    LedgerHalvingStmt p :=
  ledger_halving_of_top p hR fun d h5 hdp hlow =>
    syzBoxStmt_of_top hR d hlow (hBP d h5 hdp hlow) (hOS d h5 hdp hlow)

end RestrictedKAP.PIT.Gen

namespace RestrictedKAP

open RestrictedAP RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Gen

/-- **Theorem 1.2 (Main bounds), all rows, from the reinsertion statement, the bounded
presentation and the one-sided presentation** (the statement of `main_bounds`). -/
theorem main_bounds_of_rinput (p : ℕ) [Fact p.Prime] (hR : PIT.Gen14.RInputTop p)
    (hBP : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) →
      PIT.Gen.SyzBox.BPStmt p d)
    (hOS : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) →
      PIT.Gen.SyzBox.OSStmt p d) :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  main_bounds_of_top p hR fun d h5 hdp hlow =>
    PIT.Gen.syzBoxStmt_of_top hR d hlow (hBP d h5 hdp hlow) (hOS d h5 hdp hlow)

end RestrictedKAP
