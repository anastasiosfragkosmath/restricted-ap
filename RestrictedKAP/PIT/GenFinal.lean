module

public import RestrictedKAP.PIT.GenHalving
public import RestrictedKAP.MainBoundsEight

/-!
# The halving at every arity from the component statements: the wiring

No `sorry`.  Everything below is proved; the hypotheses are the component statements of
`GenStmts.lean` at the arities `d ≥ 5` (the arities `d ≤ 4` are machine-checked:
`combined_two`, `Three.combined_three`, `UH4.meanStmtFour'`).

* `HalvingComponents p d`: the six statements consumed by the wiring at arity `d`:
  `UInitStmt`, `UStageStmt`, `UOutStmt` (they give `UH_d`, `uhStmt_of_components`) and
  `HInitStmt`, `HStageStmt`, `HOutStmt` (they give `H_d` from `UH_d`,
  `meanHalving_of_components`).
* `AlgInputs p d`: the algebraic inputs at arity `d` from which the stages are to be proved
  (Theorem 1.4 at arity `d` in its three forms, Lemma N).  They are not used by the wiring; they
  only organize the hypotheses of `ledger_halving_of_inputs`.
* `meanStmt_of_components`, `combined_of_components` (**(a)**: one arity),
  `highMeanStmt_of_components`, `ledger_halving_of_components` (**(b), (c)**),
  `combined_all_of_components` (all arities `d ≥ 2`, `p ≥ 3`, no hypothesis `d < p`),
  `commonFactorsRan_of_components`, `main_bounds_of_components`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators
open Filter Topology

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High RestrictedKAP.PIT.RanSteps.High4

/-- **The components of the halving at arity `d`** consumed by the wiring. -/
structure HalvingComponents (p d : ℕ) [Fact p.Prime] : Prop where
  /-- level `0` of [U, Theorem 7.1] -/
  uinit : UInitStmt p d
  /-- [U, Corollary 6.2] -/
  ustage : UStageStmt p d
  /-- the conclusion of [U, Theorem 7.1] -/
  uout : UOutStmt p d
  /-- level `0` of [H, §7] -/
  hinit : HInitStmt p d
  /-- [H, Corollary 6.4] -/
  hstage : HStageStmt p d
  /-- the output of [H, §7] -/
  hout : HOutStmt p d

/-- **The algebraic inputs at arity `d`** ([H, §3 (2)], [U, §2.2]): Theorem 1.4 at the arities
`≤ d` and its consequences.  (`Cap_q` and the ledger are proved from the induction hypothesis:
`capAdjoinStmt_of_combined`, `regStmt_of_combined`.) -/
structure AlgInputs (p d : ℕ) [Fact p.Prime] : Prop where
  /-- `F(d')`, `d' ≤ d` -/
  free : ∀ d', 2 ≤ d' → d' ≤ d → FreeStmt p d'
  /-- `M(d, h)` -/
  estimate : EstimateStmt p d
  /-- [H, Proposition 4.1] -/
  peel : PeelStmt p d
  /-- [H, Proposition 4.2] -/
  boundedPres : BoundedPresStmt p d
  /-- [U, Theorem 3.1] -/
  syz : SyzStmt p d
  /-- [H, Lemma 4.4] -/
  lemmaN : LemmaNStmt p d

/-- `Cap_q` ([G, Hypothesis 7.1]) at the arities covered by the induction hypothesis
([C, Corollary 4.3], Lean: `CapAdjoin.capAdjoinStmt_of_lcapStmt`). -/
theorem capAdjoinStmt_of_combined {p d : ℕ} [Fact p.Prime]
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) :
    ∀ q, 2 ≤ q → q < d → CapAdjoin.CapAdjoinStmt p q :=
  fun q h2 hq => CapAdjoin.capAdjoinStmt_of_lcapStmt (hlow q h2 hq).2

/-- **(a), mean form**: [U, Theorem 7.1] and [H, Theorem 2.3] at arity `d`. -/
theorem meanStmt_of_components {p d : ℕ} [Fact p.Prime]
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) (h : HalvingComponents p d) (hd2 : 2 ≤ d) :
    ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean p d L₀ C₀ N :=
  have hreg := regStmt_of_combined hlow
  meanHalving_of_components (uhStmt_of_components hreg h.uinit h.ustage h.uout) hreg h.hinit
    h.hstage h.hout hd2

/-- `UH_d` from the components. -/
theorem uhStmt_of_halvingComponents {p d : ℕ} [Fact p.Prime]
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) (h : HalvingComponents p d) : UHStmt p d :=
  uhStmt_of_components (regStmt_of_combined hlow) h.uinit h.ustage h.uout

/-- **(a)**: `Comb_d` from `Comb_q`, `q < d`, and the components at arity `d`
([U, Corollary 7.3]). -/
theorem combined_of_components {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) (h : HalvingComponents p d) : Combined p d := by
  obtain ⟨L₀, C₀, N, hC₀, hN, hm⟩ := meanStmt_of_components hlow h hd
  exact combined_of_ledgerStmt hd
    (ledgerStmt_of_raw ⟨L₀, C₀, N, hC₀, hN, rawHalving_of_mean hm⟩
      fun q h2 hq => (hlow q h2 hq).2)

/-- **(b)**: the mean halving at the arities `4 ≤ d < p` from the components at the arities
`5 ≤ d < p` (arity four is `UH4.meanStmtFour'`). -/
theorem highMeanStmt_of_components (p : ℕ) [Fact p.Prime]
    (h : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → HalvingComponents p d) :
    HighMeanStmt p := by
  intro d hd hdp hlow
  rcases Nat.eq_or_lt_of_le hd with rfl | h5
  · exact RestrictedKAP.PIT.Thm14.UH4.meanStmtFour' p (by omega)
  · exact meanStmt_of_components hlow (h d h5 hdp hlow) (by omega)

/-- **(c)**: the open statement `RanSteps.Raw.ledger_halving` from the components at the
arities `5 ≤ d < p`. -/
theorem ledger_halving_of_components (p : ℕ) [Fact p.Prime]
    (h : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → HalvingComponents p d) :
    LedgerHalvingStmt p :=
  ledgerHalvingStmt_of_highMean p (highMeanStmt_of_components p h)

/-- The same, with the hypotheses split in two layers: the algebraic inputs at arity `d`
(Theorem 1.4 at arity `d`, from the lower arities) and the stages (from the algebraic inputs). -/
theorem ledger_halving_of_inputs (p : ℕ) [Fact p.Prime]
    (h14 : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → AlgInputs p d)
    (hst : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → AlgInputs p d →
      HalvingComponents p d) : LedgerHalvingStmt p :=
  ledger_halving_of_components p fun d h5 hdp hlow => hst d h5 hdp hlow (h14 d h5 hdp hlow)

/-- `Comb_d` for all `2 ≤ d < p` from the components. -/
theorem combined_of_components_lt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (h : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → HalvingComponents p d) :
    ∀ d, 2 ≤ d → d < p → Combined p d :=
  combined_of_ledger p hp (ledger_halving_of_components p h)

/-- **`Comb_d` for every `d ≥ 2` and every prime `p ≥ 3`** ([U, Corollary 7.3]; no hypothesis
`d < p`) from the components at all arities `d ≥ 5`. -/
theorem combined_all_of_components (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (h : ∀ d, 5 ≤ d → (∀ q, 2 ≤ q → q < d → Combined p q) → HalvingComponents p d) :
    ∀ d, 2 ≤ d → Combined p d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd
  have hlow : ∀ q, 2 ≤ q → q < d → Combined p q := fun q h2 hq => ih q hq h2
  by_cases h5 : 5 ≤ d
  · exact combined_of_components hd hlow (h d h5 hlow)
  · have h3 : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases h3 with rfl | rfl | rfl
    · exact combined_two p hp
    · exact Three.combined_three p hp
    · exact Cross.combined_four_of_mean p hp (RestrictedKAP.PIT.Thm14.UH4.meanStmtFour' p hp)

/-- **[PIT26, Theorem 1.3] part `Ran_d`, `2 ≤ d < p`, from the components.** -/
theorem commonFactorsRan_of_components (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (h : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → HalvingComponents p d) :
    ∀ d, 2 ≤ d → d < p → CommonFactorsRan p d :=
  commonFactorsRan_of_ledgerStmt p hp (ledger_halving_of_components p h)

end RestrictedKAP.PIT.Gen

namespace RestrictedKAP

open RestrictedAP RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Gen

/-- **Theorem 1.2 (Main bounds), all rows, from the components of the halving at the arities
`5 ≤ d < p`** (the statement of `main_bounds`). -/
theorem main_bounds_of_components (p : ℕ) [Fact p.Prime]
    (h : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → HalvingComponents p d) :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  refine ⟨(main_bounds_small p).1, fun k hk hkp => ?_⟩
  have hRan : PIT.RanUpTo p (k - 4) := fun d h2 hd =>
    commonFactorsRan_of_components p (by omega) h d h2 (by omega)
  obtain ⟨c, B, hc, -, hB, hinv⟩ :=
    PIT.polynomial_inverse_theorem_of_ran (k - 4) (k - 1) (by omega) (by omega) p (by omega) hRan
  exact ⟨B, hB, restricted_kap_bound_polynomial p k hk hkp c B hc hB
    (hasInverseBound_of_inverseHolds hc hB hinv)⟩

end RestrictedKAP
