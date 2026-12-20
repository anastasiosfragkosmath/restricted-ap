module

public import RestrictedKAP.PIT.GenCoreR5
public import RestrictedKAP.PIT.GenFinal

/-!
# Theorem 1.4 at every arity from capture and the reinsertion step: the induction on `d`

Reference: [R] = `thm14_reinsertion.tex`, Theorem 7.2.

* `mfull_of_core` : `M(d, h)` for all `2 ≤ h < d` on the slots `ι` from `CoreStmt p ι`.
* `LowM p d` : the lower-arity input (I2) of [R, §2.1] in the internal language:
  `M(d', h)` on every slot type with `d' < d` slots.  (Freeness at the arities `< d`, input
  (I1), follows from it by `GenFree.reg_top`.)
* `RInput p` : **the remaining statement** ([R, Theorem 5.1] with its inputs): for `d = |ι| ≥ 4`,
  capture at the arities `< d` and `LowM p d` give `RStep p ι h` for `2 ≤ h ≤ d - 2`.
  Not proved here.
* `mfull_all` : `RInput p` gives `M(d, h)` on every slot type with `d` slots, given capture at
  the arities `< d` (induction on `d`).
* `thm14_all` : `RInput p` and capture at the arities `< d` give
  `Gen.EstimateStmt p d ∧ Gen.FreeStmt p d`.
* `thm14_of_combined` : the same from `Combined p q`, `2 ≤ q < d`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse

variable {p : ℕ} [Fact p.Prime]

/-- `M(d, h)` for all `2 ≤ h < d` from `M_{d-2}(d, ·)` ([G, Theorem 5.3, Proposition 3.6]). -/
theorem mfull_of_core {ι : Type} [Fintype ι] [DecidableEq ι] (hcore : CoreStmt p ι) :
    ∀ h, 2 ≤ h → h < Fintype.card ι → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h C ϑ := by
  intro h h2 hh
  obtain ⟨C, ϑ, hC, hϑ, hM⟩ := hcore
  obtain ⟨C', ϑ', hC', hϑ', hM'⟩ := top_degree (by omega) hC hϑ hM
  exact ⟨C', ϑ', hC', by linarith, mfull_of_mat h2 hC' (by linarith) (hM' h h2 (by omega))⟩

/-- The lower-arity input: `M(d', h)` on every type of `d' < d` slots. -/
def LowM (p : ℕ) [Fact p.Prime] (d : ℕ) : Prop :=
  ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'], Fintype.card ι' < d →
    ∀ h, 2 ≤ h → h < Fintype.card ι' → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι' h C ϑ

/-- **The remaining statement** ([R, Theorem 5.1] with its inputs (I1)–(I4)): for `d = |ι| ≥ 4`
and `2 ≤ h ≤ d - 2`, capture at the arities `< d` and `M` at the arities `< d` give the
reinsertion step `RStep p ι h` (i.e. `M(d, h')`, `h' < h`, implies `R'(d, h)`).
Not proved here. -/
def RInput (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 4 ≤ Fintype.card ι →
    (∀ q, 2 ≤ q → q < Fintype.card ι → CapAdjoin.CapAdjoinStmt p q) →
    LowM p (Fintype.card ι) → ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 → RStep p ι h

/-- `M(d, h)` on every slot type, by induction on the number of slots. -/
theorem mfull_all (hin : RInput p) : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → (∀ q, 2 ≤ q → q < n → CapAdjoin.CapAdjoinStmt p q) →
    ∀ h, 2 ≤ h → h < Fintype.card ι → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h C ϑ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι _ _ hn hcap
    have hlow : LowM p (Fintype.card ι) := fun ι' _ _ hlt =>
      ih (Fintype.card ι') (by omega) ι' rfl fun q h2 hq => hcap q h2 (by omega)
    refine mfull_of_core (coreStmt_of_rstep (fun q h2 hq => hcap q h2 (by omega))
      fun h h2 hh => ?_)
    exact hin ι (by omega) (fun q h2 hq => hcap q h2 (by omega)) hlow h h2 hh

/-- **Theorem 1.4 at arity `d`** from the reinsertion statement `RInput p` and capture at the
arities `< d`. -/
theorem thm14_all (hin : RInput p) (d : ℕ)
    (hcap : ∀ q, 2 ≤ q → q < d → CapAdjoin.CapAdjoinStmt p q) :
    Gen.EstimateStmt p d ∧ Gen.FreeStmt p d := by
  rcases Nat.lt_or_ge d 3 with hd | hd
  · exact ⟨estimateStmt_le_two (by omega), GenFree.freeStmt_le_two (by omega)⟩
  refine thm14_of_rstep hd hcap fun h h2 hh => ?_
  have hlow : LowM p (Fintype.card (Fin d)) := fun ι' _ _ hlt =>
    mfull_all hin (Fintype.card ι') ι' rfl fun q h2 hq => hcap q h2 (by
      simp at hlt
      omega)
  exact hin (Fin d) (by simp; omega) (fun q h2 hq => hcap q h2 (by simpa using hq)) hlow h h2
    (by simpa using hh)

/-- The same from the induction hypothesis `Combined p q`, `2 ≤ q < d`. -/
theorem thm14_of_combined (hin : RInput p) (d : ℕ)
    (hlow : ∀ q, 2 ≤ q → q < d → RanSteps.Raw.Combined p q) :
    Gen.EstimateStmt p d ∧ Gen.FreeStmt p d :=
  thm14_all hin d (Gen.capAdjoinStmt_of_combined hlow)

end RestrictedKAP.PIT.Gen14
