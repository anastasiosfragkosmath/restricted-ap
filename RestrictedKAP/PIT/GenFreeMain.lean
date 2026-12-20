module

public import RestrictedKAP.PIT.GenFreeReg

/-!
# Freeness half of Theorem 1.4 at general arity: `F(d)` from `M(d, h)`

Reference: [G] = `thm14_general.tex`, Theorem 5.1 and Corollary 6.1(a),(b).

* `freeStmt_of_mfull` : **[G, Theorem 5.1]** `M(d, h)` for all `2 ≤ h < d` (in the internal form
  `Gen14.MFull p (Fin d) h C ϑ`, constants allowed to depend on `h`) implies `Gen.FreeStmt p d`.
  The hypothesis `F(d')`, `d' < d`, of [G, Theorem 5.1] is **not needed**: on a proper degree
  `I ⊊ [d]`, `M(d, h)` itself is applied on the spaces `G i × 𝔽_p` (`GenFreeReg.reg_top`).
* `freeStmt_step` : the same in the shape of [G, Theorem 5.1] (with the unused hypothesis).
* `freeStmt_of_core` : `F(d)` from `Gen14.CoreStmt p (Fin d)`, `d ≥ 3`.
* `freeStmt_le_two`, `freeStmt_three`, `freeStmt_le_three` : **the base cases `d ≤ 3`, every prime
  `p`**, with no hypothesis ([G, Corollary 6.1(a),(b)]).

The proof.  A list is free through all square-free degrees as soon as every nonempty sublist `T`
contains a generator which is a nonzerodivisor modulo the rest of `T` in every square-free degree
(`GenFreeReps.free_of_reg`; the elementary form of the syzygy criterion [Exp, Proposition 6.9]).
In a sublist `T` take `k₀` of maximal size.  If `|J_{k₀}| ≥ 2`, the zero-error case of
`M(d, |J_{k₀}|)`, with any marked slot `j ∈ J_{k₀}`, gives the property (`reg_top`); otherwise
all members of `T` are unaries, and independent linear forms have it (`reg_unary`).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenFree
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14

variable {p : ℕ} [Fact p.Prime]

/-- **[G, Theorem 5.1] (freeness from the quantitative statement).**  If `M(d, h)` holds for all
`2 ≤ h < d` (form `Gen14.MFull`), then `F(d)` holds: `Gen.FreeStmt p d`. -/
theorem freeStmt_of_mfull {d : ℕ}
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, MFull p (Fin d) h C ϑ) : Gen.FreeStmt p d := by
  classical
  have hM' : ∀ h, ∃ C ϑ : ℝ, 2 ≤ h → h < d → MFull p (Fin d) h C ϑ := by
    intro h
    by_cases hh : 2 ≤ h ∧ h < d
    · obtain ⟨C, ϑ, hCϑ⟩ := hM h hh.1 hh.2
      exact ⟨C, ϑ, fun _ _ => hCϑ⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  choose C ϑ hCϑ using hM'
  set thr : ℝ := ∑ h ∈ Finset.range d, |ϑ h| with hthr
  have hϑ : ∀ h, h < d → ϑ h ≤ thr := fun h hh =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun h => |ϑ h|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hh))
  refine ⟨fun _ => thr, ?_⟩
  intro G _ _ _ L hprop hstrong
  refine free_of_reg L fun T hT => ?_
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image T (fun k => (L.supp k).card) hT
  by_cases h2 : 2 ≤ (L.supp k₀).card
  · obtain ⟨j, hj⟩ := L.supp_nonempty k₀
    have hlt : (L.supp k₀).card < d := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hprop k₀))
      simpa using this
    exact ⟨k₀, hk₀, reg_top hk₀ (fun k _ => L.isForm k)
      (fun k _ => ⟨L.supp_nonempty k, hprop k⟩) hj (fun k hk _ => hmax k hk)
      (hCϑ _ h2 hlt) (fun _ => thr) (fun _ => hϑ _ hlt)
      (fun A hA => (slope_of_hasSlope L A thr (hstrong.2 A hA)).mono (Finset.subset_univ T))⟩
  · have h1 : ∀ l ∈ T, (L.supp l).card = 1 := fun l hl => by
      have := hmax l hl
      have := Finset.card_pos.2 (L.supp_nonempty l)
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (h1 k₀ hk₀)
    refine ⟨k₀, hk₀, reg_unary L hstrong.1 hi fun l hl hil => ?_⟩
    obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 (h1 l hl)
    rw [hi'] at hil ⊢
    rw [Finset.mem_singleton.1 hil]

/-- [G, Theorem 5.1] in its stated shape.  The hypothesis on the lower arities is not used. -/
theorem freeStmt_step {d : ℕ} (hlow : ∀ d', d' < d → Gen.FreeStmt p d')
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, MFull p (Fin d) h C ϑ) : Gen.FreeStmt p d :=
  freeStmt_of_mfull hM

/-- `F(d)` for `d ≤ 2`, every prime `p` ([G, Corollary 6.1(a)]; no `h` with `2 ≤ h < d`). -/
theorem freeStmt_le_two {d : ℕ} (hd : d ≤ 2) : Gen.FreeStmt p d :=
  freeStmt_of_mfull fun h h2 hh => by omega

/-- `F(d)` from `CoreStmt p (Fin d)` (`M_{d-2}(d, ·)`), `d ≥ 3`: [G, Theorem 5.3],
[G, Proposition 3.6] and [G, Theorem 5.1]. -/
theorem freeStmt_of_core {d : ℕ} (hd : 3 ≤ d) (hcore : CoreStmt p (Fin d)) :
    Gen.FreeStmt p d := by
  obtain ⟨C, ϑ, hC, hϑ, hM⟩ := hcore
  obtain ⟨C', ϑ', hC', hϑ', hM'⟩ := top_degree (by simpa using hd) hC hϑ hM
  exact freeStmt_of_mfull fun h h2 hhd =>
    ⟨C', ϑ', mfull_of_mat h2 hC' (by linarith) (hM' h h2 (by simp; omega))⟩

/-- **`F(3)`, every prime `p`** ([G, Corollary 6.1(b)]). -/
theorem freeStmt_three : Gen.FreeStmt p 3 :=
  freeStmt_of_core le_rfl (coreStmt_of_card_le_three (by simp))

/-- **The qualitative Theorem 1.4 at the arities `d ≤ 3`, every prime `p`.** -/
theorem freeStmt_le_three {d : ℕ} (hd : d ≤ 3) : Gen.FreeStmt p d := by
  rcases Nat.lt_or_ge d 3 with h | h
  · exact freeStmt_le_two (by omega)
  · obtain rfl : d = 3 := le_antisymm hd h
    exact freeStmt_three

end RestrictedKAP.PIT.GenFree
