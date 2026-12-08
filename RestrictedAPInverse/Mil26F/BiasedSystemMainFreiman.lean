module

public import RestrictedAPInverse.Frozen.Mil26.Invhomm

/-!
# [Mil26] §6: the fibrewise Freiman step of `biasedsystemmm`

Freiman multihomomorphism step of `biasedsystemmm` ([Mil26] L1482-L1484), the generic core. A map `A : G₀ → W → H` (`W` the
fibre index, `G_{[k-1]}` in the source) such that, in total over `w ∈ W`, at least `c |G₀|³ |W|` additive quadruples
`(x + a, x, y + a, y)` in `X` have `A(x+a, w) - A(x, w) = A(y+a, w) - A(y, w)` (the source's "`A` respects at least
`c⁸|G₀|³|G_{[k-1]}|` additive quadruples in direction `G₀`") is a Freiman homomorphism in `x` on a set `Y ⊆ X × W` of density
`(c/2)^{C+1}`. This is the printed "averaging and applying Theorem `invhomm`" (`Mil26.invhomm`): average over `w` to
the set `W'` of fibres with at least `(c/2)|G₀|³` respected quadruples (`|W'| ≥ (c/2)|W|`), apply `invhomm` on each such fibre to
get an affine `Φ_w` agreeing with `A(·, w)` on a set `S_w` of density `(c/2)^C`, and put `Y = {(x, w) : w ∈ W', x ∈ S_w}`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

open Classical in
/-- **The Freiman multihomomorphism step of `biasedsystemmm`, generic core** ([Mil26] L1482-L1484). -/
theorem freiman_fibre_core (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G₀ W H : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] [Fintype W]
        [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (X : Finset G₀) (A : G₀ → W → H) (c : ℝ), 0 < c →
        c * (Fintype.card G₀ : ℝ) ^ 3 * Fintype.card W ≤ ∑ w : W, ((Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
              t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.1 + t.2.2 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧
                A (t.1 + t.2.2) w - A t.1 w = A (t.2.1 + t.2.2) w - A t.2.1 w).card : ℝ) →
        ∃ Y : Finset (G₀ × W), (∀ y ∈ Y, y.1 ∈ X) ∧
          (c / 2) ^ (C + 1) * ((Fintype.card G₀ : ℝ) * Fintype.card W) ≤ Y.card ∧
          ∀ (w : W) (x₁ x₂ x₃ x₄ : G₀), x₁ + x₂ = x₃ + x₄ → (x₁, w) ∈ Y → (x₂, w) ∈ Y → (x₃, w) ∈ Y →
            (x₄, w) ∈ Y → A x₁ w + A x₂ w = A x₃ w + A x₄ w := by
  obtain ⟨C, hC, HI⟩ := Mil26.invhomm p
  refine ⟨C, hC, ?_⟩
  intro G₀ W H _ _ _ _ _ _ _ X A c hc hmain
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hN3 : 0 < N ^ 3 := by positivity
  set Nw : W → ℕ := fun w => (Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
              t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.1 + t.2.2 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧
                A (t.1 + t.2.2) w - A t.1 w = A (t.2.1 + t.2.2) w - A t.2.1 w).card with hNw
  have hNwle : ∀ w, (Nw w : ℝ) ≤ N ^ 3 := by
    intro w
    have : Nw w ≤ Fintype.card (G₀ × G₀ × G₀) := Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_prod] at this
    have h2 : (Nw w : ℝ) ≤ (Fintype.card G₀ * (Fintype.card G₀ * Fintype.card G₀) : ℕ) := by exact_mod_cast this
    push_cast at h2
    rw [hN]; nlinarith
  set W' : Finset W := Finset.univ.filter fun w => c / 2 * N ^ 3 ≤ (Nw w : ℝ) with hW'
  have hW'card : c / 2 * (Fintype.card W : ℝ) ≤ W'.card := by
    have h1 : ∑ w : W, (Nw w : ℝ) ≤ W'.card * N ^ 3 + (Fintype.card W : ℝ) * (c / 2 * N ^ 3) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => c / 2 * N ^ 3 ≤ (Nw w : ℝ))]
      refine add_le_add ?_ ?_
      · calc ∑ w ∈ W', (Nw w : ℝ) ≤ ∑ _w ∈ W', N ^ 3 := Finset.sum_le_sum fun w _ => hNwle w
          _ = W'.card * N ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ w ∈ Finset.univ.filter (fun w => ¬ c / 2 * N ^ 3 ≤ (Nw w : ℝ)), (Nw w : ℝ)
            ≤ ∑ _w ∈ Finset.univ.filter (fun w => ¬ c / 2 * N ^ 3 ≤ (Nw w : ℝ)), c / 2 * N ^ 3 :=
              Finset.sum_le_sum fun w hw => (not_le.1 (Finset.mem_filter.1 hw).2).le
          _ ≤ ∑ _w : W, c / 2 * N ^ 3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
          _ = (Fintype.card W : ℝ) * (c / 2 * N ^ 3) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : c * N ^ 3 * Fintype.card W ≤ W'.card * N ^ 3 + (Fintype.card W : ℝ) * (c / 2 * N ^ 3) :=
      le_trans hmain h1
    have h3 : c / 2 * (Fintype.card W : ℝ) * N ^ 3 ≤ W'.card * N ^ 3 := by nlinarith
    exact le_of_mul_le_mul_right h3 hN3
  have hex : ∀ w ∈ W', ∃ Φ : G₀ → H, (∀ a b d : G₀, Φ (a + b - d) = Φ a + Φ b - Φ d) ∧
      (c / 2) ^ C * N ≤ ((X.filter fun x => A x w = Φ x).card : ℝ) := by
    intro w hw
    have hwN : c / 2 * N ^ 3 ≤ (Nw w : ℝ) := (Finset.mem_filter.1 hw).2
    exact HI G₀ H X (fun x => A x w) (c / 2) (by positivity) hwN
  choose! Φ hΦ hΦc using hex
  set Y : Finset (G₀ × W) := Finset.univ.filter fun q => q.2 ∈ W' ∧ q.1 ∈ X ∧ A q.1 q.2 = Φ q.2 q.1 with hY
  have hYcard : (∑ w ∈ W', ((X.filter fun x => A x w = Φ w x).card : ℝ)) = (Y.card : ℝ) := by
    rw [hY, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.card_filter]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => w ∈ W')]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun w => w ∉ W') (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hw]), add_zero]
    refine Finset.sum_congr (by ext; simp) fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp [hw, Finset.mem_filter, and_comm]
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro y hy
    exact (Finset.mem_filter.1 hy).2.2.1
  · rw [← hYcard]
    have hCpos : (0 : ℝ) < c / 2 := by positivity
    calc (c / 2) ^ (C + 1) * (N * Fintype.card W) = (c / 2 * Fintype.card W) * ((c / 2) ^ C * N) := by
          rw [Real.rpow_add hCpos, Real.rpow_one]; ring
      _ ≤ (W'.card : ℝ) * ((c / 2) ^ C * N) :=
          mul_le_mul_of_nonneg_right hW'card (by positivity)
      _ = ∑ _w ∈ W', (c / 2) ^ C * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hΦc
  · intro w x₁ x₂ x₃ x₄ hq h₁ h₂ h₃ h₄
    simp only [hY, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ h₃ h₄
    have hw : w ∈ W' := h₁.1
    have hx4 : x₄ = x₁ + x₂ - x₃ := by rw [eq_sub_iff_add_eq, add_comm x₄ x₃, ← hq]
    have := hΦ w hw x₁ x₂ x₃
    rw [← hx4] at this
    rw [h₁.2.2, h₂.2.2, h₃.2.2, h₄.2.2, this]
    abel

end RestrictedAPInverse.Mil26F
