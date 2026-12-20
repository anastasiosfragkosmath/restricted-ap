module

public import RestrictedKAP.PIT.Thm14S5

/-!
# (S5) at arity four: the stage statement with list-level slopes, and the list ledger

* `StageS p L₀ C₁ N₁`: the stage hypothesis (S2)-(S5) with the *list-level* hypothesis
  `StrongList p L₀ J₀ φ₀` (instead of the tensor slopes `Slopes4` of `Stage4`).  This is the
  statement proved on paper in `Thm14S5.lean` (Lemma N of §5 there uses `HasSlope`).
* `stage4_imp_stageS`: `Stage4 p L₀ C₁ N₁ → StageS p L₀ C₁ N₁` (so `StageS` is the weaker
  target).
* `meanStmtFour_of_stageS`: `StageS p L₀ C₁ N₁ → MeanStmtFour p` (proved, as
  `meanStmtFour_of_stage`).
* `regOK_four`: the regularization ledger `Raw.RegOK p 4 L ω` for all `L ≥ L_s`,
  `ω ≥ A_s L + 1` (from the proved `Combined p 2`, `Combined p 3`); this is the regularization
  used between the stages (§4 of `Thm14S5.lean`), it replaces the ternary regularization.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16

open Classical in
/-- **The stage hypothesis (S2)-(S5) at arity four, list-level slopes.**  As `Stage4`, for a list
which is strong at the threshold `L₀`. -/
def StageS (p : ℕ) [Fact p.Prime] (L₀ : ℝ) (C₁ : ℝ) (N₁ : ℕ) : Prop :=
  3 ≤ p → ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      StrongList p L₀ J₀ φ₀ →
      ∀ (R₀ : ℕ) (𝔗 : Tab4 J₀ φ₀ T R₀),
        ∃ dec : (Fin N₁ → Λ) → Out4 J₀ φ₀ T,
          ∀ 𝒦 : Submodule (ZMod p) Λ, (∀ h ∈ 𝒦, 𝔗.has h) →
            ∃ t : Fin N₁ → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).good h) ∧
              ((fcd (yBox J₀ φ₀) (dec t).Yf + (dec t).k : ℕ) : ℝ) ≤ C₁ * R₀ ∧
              ∑ h : 𝒦, ((fcd (dec t).Yf ((dec t).N h) + (dec t).m h : ℕ) : ℝ) ≤
                Fintype.card 𝒦 * ((R₀ : ℝ) / 4)

/-- `Stage4` (tensor slopes) implies `StageS` (list slopes): `StageS` is the weaker statement. -/
theorem stage4_imp_stageS (p : ℕ) [Fact p.Prime] {L₀ : ℕ} {C₁ : ℝ} {N₁ : ℕ}
    (h : Stage4 p L₀ C₁ N₁) : StageS p (L₀ : ℝ) C₁ N₁ := by
  intro hp G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs R₀ 𝔗
  have hsl := slopes4_of_strong (Nat.cast_nonneg L₀) hs
  rw [Nat.floor_natCast] at hsl
  exact h hp G Λ T hT m₀ J₀ φ₀ hs.1 hs.2.1 hsl R₀ 𝔗

open Classical in
/-- **(S1) + (S6): the list-level stage hypothesis gives the mean raw halving at arity four.** -/
theorem meanStmtFour_of_stageS (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) {L₀ : ℝ} {C₁ : ℝ} {N₁ : ℕ}
    (hst : StageS p L₀ C₁ N₁) : RanSteps.Cross.MeanStmtFour p := by
  refine ⟨L₀, max C₁ 0 + (N₁ + 1 : ℕ), N₁ + 1, by positivity, ?_, ?_⟩
  · have := le_max_right C₁ 0
    push_cast
    linarith
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  have hP := hs.1
  set R₀ : ℕ := ⌊ρ⌋₊ with hR₀
  have hRρ : (R₀ : ℝ) ≤ ρ := Nat.floor_le hρ
  obtain ⟨𝔗, h𝔗⟩ := exists_tab4 hP T R₀
  obtain ⟨dec, hdec⟩ := hst hp G Λ T hT m₀ J₀ φ₀ hs R₀ 𝔗
  let out : (Fin (N₁ + 1) → Λ) × Fin (N₁ + 1) → Out4 J₀ φ₀ T :=
    fun t => dec (fun k => t.1 (Fin.castSucc k))
  choose n Jn φn hn hPn hrel using fun t => out_list4 hP hT.2 (out t)
  refine ⟨n, Jn, φn, fun K hK => ?_⟩
  obtain ⟨t1, ht1, hgood, hcost, hmean⟩ := hdec K (fun h hh => (h𝔗 h).2 (hK h hh))
  let t : (Fin (N₁ + 1) → Λ) × Fin (N₁ + 1) :=
    (fun i => if hi : i.1 < N₁ then t1 ⟨i.1, hi⟩ else 0, 0)
  have ht : out t = dec t1 := by
    show dec _ = dec t1
    congr 1
    funext k
    simp [t]
  refine ⟨t, ?_, hPn t, fun h => fcd (out t).Yf ((out t).N h) + (out t).m h,
    fun h hh => hrel t h (by rw [ht]; exact hgood h hh), ?_⟩
  · rw [hn t]
    rw [ht]
    have h1 : C₁ * (R₀ : ℝ) ≤ (max C₁ 0 + (N₁ + 1 : ℕ)) * ρ := by
      have hm : C₁ ≤ max C₁ 0 + (N₁ + 1 : ℕ) := by
        have := le_max_left C₁ 0
        have : (0 : ℝ) ≤ (N₁ + 1 : ℕ) := Nat.cast_nonneg _
        linarith
      have h0 : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      have hc : 0 ≤ max C₁ 0 + (N₁ + 1 : ℕ) := by
        have := le_max_right C₁ 0
        have : (0 : ℝ) ≤ (N₁ + 1 : ℕ) := Nat.cast_nonneg _
        linarith
      calc C₁ * (R₀ : ℝ) ≤ (max C₁ 0 + (N₁ + 1 : ℕ)) * (R₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hm h0
        _ ≤ (max C₁ 0 + (N₁ + 1 : ℕ)) * ρ := mul_le_mul_of_nonneg_left hRρ hc
    exact hcost.trans h1
  · rw [ht] at *
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRρ (by norm_num))
      (Nat.cast_nonneg _))
    exact hmean

/-- **The list ledger at arity four** (the regularization between the stages): there are
`L_s, A_s ≥ 0` such that for every threshold `L ≥ L_s` and weight `ω ≥ A_s L + 1` every list of
proper factors on four slots is dominated by a list which is strong at `L`, with no larger
weighted length.  From the ledger-form relative captures at the arities two and three. -/
theorem regOK_four (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ Ls As : ℝ, 0 ≤ Ls ∧ 0 ≤ As ∧ ∀ L ω : ℝ, Ls ≤ L → As * L + 1 ≤ ω → RegOK p 4 L ω := by
  obtain ⟨L2, A2, C2, hL2, hA2, hC2, h2⟩ := (combined_two p hp).2
  obtain ⟨L3, A3, C3, hL3, hA3, hC3, h3⟩ := (RanSteps.Three.combined_three p hp).2
  refine ⟨L2 + L3, A2 + A3 + C2 + C3, by positivity, by positivity, fun L ω hL hω => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hω1 : 1 ≤ ω := by nlinarith [mul_nonneg (show 0 ≤ A2 + A3 + C2 + C3 by positivity) hL0]
  have hω2 : A2 * L + 1 ≤ ω := by
    nlinarith [mul_nonneg (show 0 ≤ A3 + C2 + C3 by positivity) hL0]
  have hω3 : A3 * L + 1 ≤ ω := by
    nlinarith [mul_nonneg (show 0 ≤ A2 + C2 + C3 by positivity) hL0]
  have hc2 : C2 * L + 1 ≤ ω := by
    nlinarith [mul_nonneg (show 0 ≤ A2 + A3 + C3 by positivity) hL0]
  have hc3 : C3 * L + 1 ≤ ω := by
    nlinarith [mul_nonneg (show 0 ≤ A2 + A3 + C2 by positivity) hL0]
  refine regularize' (K := fun q => if q = 2 then C2 * ω ^ (2 - 2) else C3 * ω ^ (3 - 2))
    (supCap_of_lCap fun q hq2 hq4 => ?_) (fun q hq2 hq4 => ?_) hω1 (fun q hq2 hq4 => ?_)
  · have hq : q = 2 ∨ q = 3 := by omega
    rcases hq with rfl | rfl
    · simp only [ite_true]
      exact h2 L ω (by linarith) hω2
    · simp only [show (3 : ℕ) ≠ 2 by norm_num, ite_false]
      exact h3 L ω (by linarith) hω3
  · split_ifs
    · exact mul_nonneg hC2 (pow_nonneg (by linarith) _)
    · exact mul_nonneg hC3 (pow_nonneg (by linarith) _)
  · have hq : q = 2 ∨ q = 3 := by omega
    rcases hq with rfl | rfl
    · simp only [ite_true]
      norm_num
      linarith
    · simp only [show (3 : ℕ) ≠ 2 by norm_num, ite_false]
      norm_num
      nlinarith [mul_nonneg hC3 hL0, mul_nonneg (mul_nonneg hC3 hL0) (show (0:ℝ) ≤ ω - 1 by linarith)]

end RestrictedKAP.PIT.Thm14.S5
