module

public import RestrictedKAP.PIT.Thm14S16TabProof
public import RestrictedKAP.PIT.RanCrossEight

/-!
# Arity four, stages (S1) and (S6): the assembly

`Slopes4`, `slopes4_of_strong`: (S1) the strong list gives the tensor-level slopes.
`Stage4`: the stage hypothesis (S2)-(S5).
`meanStmtFour_of_stage`: `Stage4 → MeanStmtFour p`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14S16
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.Thm14 (Bil Ten Tri van SlopeS SlopeT Low3)
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw

section Main

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- **The slopes of the tensor setup** (the hypotheses of `Thm14.Setup` and of (B3)): strict slope
`L` of the six `𝒬^{st}` and slope `L` of the four `𝒯_v` on the box of the unary factors. -/
structure Slopes4 (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (L : ℕ) :
    Prop where
  s01 : SlopeS (yBox J₀ φ₀ 0) (yBox J₀ φ₀ 1) L (qS J₀ φ₀ 0 1)
  s02 : SlopeS (yBox J₀ φ₀ 0) (yBox J₀ φ₀ 2) L (qS J₀ φ₀ 0 2)
  s03 : SlopeS (yBox J₀ φ₀ 0) (yBox J₀ φ₀ 3) L (qS J₀ φ₀ 0 3)
  s12 : SlopeS (yBox J₀ φ₀ 1) (yBox J₀ φ₀ 2) L (qS J₀ φ₀ 1 2)
  s13 : SlopeS (yBox J₀ φ₀ 1) (yBox J₀ φ₀ 3) L (qS J₀ φ₀ 1 3)
  s23 : SlopeS (yBox J₀ φ₀ 2) (yBox J₀ φ₀ 3) L (qS J₀ φ₀ 2 3)
  t123 : SlopeT (yBox J₀ φ₀ 1) (yBox J₀ φ₀ 2) (yBox J₀ φ₀ 3) L (qS J₀ φ₀ 1 2) (qS J₀ φ₀ 1 3)
    (qS J₀ φ₀ 2 3) (tS J₀ φ₀ 1 2 3)
  t023 : SlopeT (yBox J₀ φ₀ 0) (yBox J₀ φ₀ 2) (yBox J₀ φ₀ 3) L (qS J₀ φ₀ 0 2) (qS J₀ φ₀ 0 3)
    (qS J₀ φ₀ 2 3) (tS J₀ φ₀ 0 2 3)
  t013 : SlopeT (yBox J₀ φ₀ 0) (yBox J₀ φ₀ 1) (yBox J₀ φ₀ 3) L (qS J₀ φ₀ 0 1) (qS J₀ φ₀ 0 3)
    (qS J₀ φ₀ 1 3) (tS J₀ φ₀ 0 1 3)
  t012 : SlopeT (yBox J₀ φ₀ 0) (yBox J₀ φ₀ 1) (yBox J₀ φ₀ 2) L (qS J₀ φ₀ 0 1) (qS J₀ φ₀ 0 2)
    (qS J₀ φ₀ 1 2) (tS J₀ φ₀ 0 1 2)

/-- **(S1), slopes**: a strong list of threshold `L ≥ 0` has the tensor-level slopes `⌊L⌋`. -/
theorem slopes4_of_strong {L : ℝ} (hL : 0 ≤ L) (hs : StrongList p L J₀ φ₀) :
    Slopes4 J₀ φ₀ ⌊L⌋₊ := by
  obtain ⟨hP, -, hsl⟩ := hs
  have hp : ∀ a b : Fin 4, a ≠ b → HasSlope p J₀ φ₀ {a, b} L := fun a b hab =>
    hsl {a, b} (by rw [Finset.card_pair hab]) (by revert a b; decide)
  have ht : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → HasSlope p J₀ φ₀ {a, b, c} L :=
    fun a b c hab hac hbc => hsl {a, b, c} (by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]; omega)
      (by revert a b c; decide)
  exact
    { s01 := slopeS_of_hasSlope hP (by decide) (hp 0 1 (by decide))
      s02 := slopeS_of_hasSlope hP (by decide) (hp 0 2 (by decide))
      s03 := slopeS_of_hasSlope hP (by decide) (hp 0 3 (by decide))
      s12 := slopeS_of_hasSlope hP (by decide) (hp 1 2 (by decide))
      s13 := slopeS_of_hasSlope hP (by decide) (hp 1 3 (by decide))
      s23 := slopeS_of_hasSlope hP (by decide) (hp 2 3 (by decide))
      t123 := slopeT_of_hasSlope hP (by decide) (by decide) (by decide) hL
        (ht 1 2 3 (by decide) (by decide) (by decide))
      t023 := slopeT_of_hasSlope hP (by decide) (by decide) (by decide) hL
        (ht 0 2 3 (by decide) (by decide) (by decide))
      t013 := slopeT_of_hasSlope hP (by decide) (by decide) (by decide) hL
        (ht 0 1 3 (by decide) (by decide) (by decide))
      t012 := slopeT_of_hasSlope hP (by decide) (by decide) (by decide) hL
        (ht 0 1 2 (by decide) (by decide) (by decide)) }


/-- A box of submodules as a `Box4` of the tensor setup. -/
def toBox4 (B : ∀ i : Fin 4, Submodule (ZMod p) (G i)) :
    Thm14.Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3) := ⟨B 0, B 1, B 2, B 3⟩

theorem fcd_eq_cd4 (Y N : ∀ i : Fin 4, Submodule (ZMod p) (G i)) :
    fcd Y N = Thm14.cd4 (toBox4 Y) (toBox4 N) := by
  simp [fcd, Thm14.cd4, toBox4, Fin.sum_univ_four]

/-- **(S1), the tensor setup**: the strong list, a sub-box `X` of the box of the unary factors and
binary-binary error products give a `Thm14.Setup` (the data of (B2), (B3), (S2)). -/
def Slopes4.setup {L : ℕ} (hs : Slopes4 J₀ φ₀ L) (X : Thm14.Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
    (hXY : X.le (toBox4 (yBox J₀ φ₀))) {E2 E3 E4 : Type}
    (A2 : E2 → Bil (ZMod p) (G 0) (G 1)) (B2 : E2 → Bil (ZMod p) (G 2) (G 3))
    (A3 : E3 → Bil (ZMod p) (G 0) (G 2)) (B3 : E3 → Bil (ZMod p) (G 1) (G 3))
    (A4 : E4 → Bil (ZMod p) (G 0) (G 3)) (B4 : E4 → Bil (ZMod p) (G 1) (G 2)) :
    Thm14.Setup (ZMod p) (G 0) (G 1) (G 2) (G 3) E2 E3 E4 where
  Y := toBox4 (yBox J₀ φ₀)
  X := X
  hXY := hXY
  L := L
  𝒬12 := qS J₀ φ₀ 0 1
  𝒬13 := qS J₀ φ₀ 0 2
  𝒬14 := qS J₀ φ₀ 0 3
  𝒬23 := qS J₀ φ₀ 1 2
  𝒬24 := qS J₀ φ₀ 1 3
  𝒬34 := qS J₀ φ₀ 2 3
  h12 := hs.s01
  h13 := hs.s02
  h14 := hs.s03
  h23 := hs.s12
  h24 := hs.s13
  h34 := hs.s23
  A2 := A2
  B2 := B2
  A3 := A3
  B3 := B3
  A4 := A4
  B4 := B4

open Classical in
/-- **The stage hypothesis (S2)-(S5) at arity four** (the analogue of `abs_core` of
`RanThree2Abs`, with the decoder as a function of the `N₁` anchors and training tuples of the
transcript).  For a list with the tensor-level slopes `L₀` and an initial table of relative rank
`R₀`, there is a decoder from `Fin N₁ → Λ` to `Out4` such that, for every subspace `𝒦` of
labels with a row, there is a transcript in `𝒦` with all labels of `𝒦` good, cost
`≤ C₁ R₀` and mean codimension plus error `≤ R₀ / 4`. -/
def Stage4 (p : ℕ) [Fact p.Prime] (L₀ : ℕ) (C₁ : ℝ) (N₁ : ℕ) : Prop :=
  3 ≤ p → ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ → Slopes4 J₀ φ₀ L₀ →
      ∀ (R₀ : ℕ) (𝔗 : Tab4 J₀ φ₀ T R₀),
        ∃ dec : (Fin N₁ → Λ) → Out4 J₀ φ₀ T,
          ∀ 𝒦 : Submodule (ZMod p) Λ, (∀ h ∈ 𝒦, 𝔗.has h) →
            ∃ t : Fin N₁ → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).good h) ∧
              ((fcd (yBox J₀ φ₀) (dec t).Yf + (dec t).k : ℕ) : ℝ) ≤ C₁ * R₀ ∧
              ∑ h : 𝒦, ((fcd (dec t).Yf ((dec t).N h) + (dec t).m h : ℕ) : ℝ) ≤
                Fintype.card 𝒦 * ((R₀ : ℝ) / 4)

open Classical in
/-- **(S1) + (S6): the stage hypothesis gives the mean raw halving at arity four.** -/
theorem meanStmtFour_of_stage (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) {L₀ : ℕ} {C₁ : ℝ} {N₁ : ℕ}
    (hst : Stage4 p L₀ C₁ N₁) : RanSteps.Cross.MeanStmtFour p := by
  refine ⟨(L₀ : ℝ), max C₁ 0 + (N₁ + 1 : ℕ), N₁ + 1, by positivity, ?_, ?_⟩
  · have := le_max_right C₁ 0
    push_cast
    linarith
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  have hsl := slopes4_of_strong (Nat.cast_nonneg L₀) hs
  rw [Nat.floor_natCast] at hsl
  obtain ⟨hP, hU, -⟩ := hs
  set R₀ : ℕ := ⌊ρ⌋₊ with hR₀
  have hRρ : (R₀ : ℝ) ≤ ρ := Nat.floor_le hρ
  obtain ⟨𝔗, h𝔗⟩ := exists_tab4 hP T R₀
  obtain ⟨dec, hdec⟩ := hst hp G Λ T hT m₀ J₀ φ₀ hP hU hsl R₀ 𝔗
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

end Main

end RestrictedKAP.PIT.Thm14S16
