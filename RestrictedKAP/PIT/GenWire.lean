module

public import RestrictedKAP.PIT.GenRemaining
public import RestrictedKAP.PIT.GenCert
public import RestrictedKAP.PIT.GenPeel
public import RestrictedKAP.PIT.GenCoreR7

/-!
# Wiring: `ledger_halving` from the reinsertion statement and the syzygy bound on a box

No `sorry`.

* `Gen.coreStmt_of_top` : `Gen14.RInputTop p` and `Combined p q` (`2 ≤ q < d`) give
  `Gen14.CoreStmt p (Fin d)`.
* `Gen.ledger_halving_of_top` : `LedgerHalvingStmt p` from `Gen14.RInputTop p` and the syzygy
  bound on a box `Gen.Cert.SyzBoxStmt p d` at the arities `5 ≤ d < p`.
* `main_bounds_of_top` : the statement of `main_bounds` from the same two hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open Filter Topology

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger

/-- `CoreStmt` at arity `d` from the reinsertion statement and capture at the arities `< d`. -/
theorem coreStmt_of_top_cap {p : ℕ} [Fact p.Prime] (hR : Gen14.RInputTop p) (d : ℕ)
    (hcap : ∀ q, 2 ≤ q → q < d → CapAdjoin.CapAdjoinStmt p q) :
    Gen14.CoreStmt p (Fin d) := by
  have hin := Gen14.rinput_of_top hR
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  refine Gen14.coreStmt_of_rstep (fun q h2 hq => hcap q h2 (by rw [hcard] at hq; omega))
    fun h h2 hh => ?_
  have hlow : Gen14.LowM p (Fintype.card (Fin d)) := fun ι' _ _ hlt =>
    Gen14.mfull_all hin (Fintype.card ι') ι' rfl fun q h2 hq => hcap q h2 (by
      rw [hcard] at hlt
      omega)
  exact hin (Fin d) (by rw [hcard] at hh ⊢; omega)
    (fun q h2 hq => hcap q h2 (by rwa [hcard] at hq)) hlow h h2 hh

/-- `CoreStmt` at arity `d` from the reinsertion statement and `Combined p q`, `2 ≤ q < d`. -/
theorem coreStmt_of_top {p : ℕ} [Fact p.Prime] (hR : Gen14.RInputTop p) (d : ℕ)
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) : Gen14.CoreStmt p (Fin d) :=
  coreStmt_of_top_cap hR d (capAdjoinStmt_of_combined hlow)

/-- **`ledger_halving` from the reinsertion statement `RInputTop p` and the syzygy bound on a
box at the arities `5 ≤ d < p`.** -/
theorem ledger_halving_of_top (p : ℕ) [Fact p.Prime] (hR : Gen14.RInputTop p)
    (hS : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → Cert.SyzBoxStmt p d) :
    LedgerHalvingStmt p :=
  ledger_halving_of_cert_peel p fun d h5 hdp hlow =>
    ⟨Cert.uCertStmt_of_syzBox hlow (hS d h5 hdp hlow),
      peelStmt_of_core (by omega) (coreStmt_of_top hR d hlow)⟩

end RestrictedKAP.PIT.Gen

namespace RestrictedKAP

open RestrictedAP RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Gen

/-- **Theorem 1.2 (Main bounds), all rows, from the reinsertion statement and the syzygy bound
on a box at the arities `5 ≤ d < p`** (the statement of `main_bounds`). -/
theorem main_bounds_of_top (p : ℕ) [Fact p.Prime] (hR : PIT.Gen14.RInputTop p)
    (hS : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) →
      PIT.Gen.Cert.SyzBoxStmt p d) :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  main_bounds_of_components p fun d h5 hdp hlow =>
    halvingComponents_of_cert_peel (by omega)
      (PIT.Gen.Cert.uCertStmt_of_syzBox hlow (hS d h5 hdp hlow))
      (peelStmt_of_core (by omega) (coreStmt_of_top hR d hlow))

end RestrictedKAP
