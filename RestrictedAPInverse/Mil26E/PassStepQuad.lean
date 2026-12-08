module

public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity

/-!
# [Mil26] §2.3: the quadruple count of the pass step

Step `quadruple-density` of `mlmaps-pass-step-proposition` (arXiv:2609.33733v2/multihom2.tex L720-L723): the Cauchy-Schwarz
counting `card_goodQuads`.

Reading (the printed chain has a repeated factor `id_{S_{x₂}}`): the intended count is that of the patterns
`(x, x + d, x' + d, x')` (additive quadruples `x₁ + x₃ = x₂ + x₄`) with all four sets `S_x` containing a common point `y`, by two
applications of Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq` in `d`, then Jensen in `y`). Constants: if the total mass is
`∑_{x ∈ X} |S x| ≥ δ |G₀| |Y|` (in [Mil26] `δ = (c/2) · eplog(c)`), at least `(δ⁴/2) |G₀|³` quadruples have a common
intersection of size at least `(δ⁴/2)|Y|`. The proof is a pure double counting, independent of the multilinear setting.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Quad

variable {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The quadruples `(x₁, x₂, x₃, x₄) ∈ X⁴` with `x₁ + x₃ = x₂ + x₄` whose sets `S x_i` have a common intersection of
size at least `θ |Y|`. -/
def goodQuads (X : Finset G₀) (S : G₀ → Finset Y) (θ : ℝ) : Finset (G₀ × G₀ × G₀ × G₀) :=
  (X ×ˢ X ×ˢ X ×ˢ X).filter fun q =>
    q.1 + q.2.2.1 = q.2.1 + q.2.2.2 ∧
      θ * Fintype.card Y ≤ ((S q.1 ∩ S q.2.1 ∩ S q.2.2.1 ∩ S q.2.2.2).card : ℝ)

/-- The indicator of `{(x, y) : x ∈ X, y ∈ S x}`. -/
def slInd (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) (x : G₀) : ℝ := if x ∈ X ∧ y ∈ S x then 1 else 0

lemma slInd_nonneg (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) (x : G₀) : 0 ≤ slInd X S y x := by
  unfold slInd; split_ifs <;> norm_num

/-- `r_y(d) = ∑_x 1_{T_y}(x) 1_{T_y}(x + d)`. -/
def slR (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) (d : G₀) : ℝ :=
  ∑ x, slInd X S y x * slInd X S y (x + d)

lemma sum_slR (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) :
    ∑ d, slR X S y d = (∑ x, slInd X S y x) ^ 2 := by
  unfold slR
  rw [Finset.sum_comm, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  have : ∑ d, slInd X S y (x + d) = ∑ d, slInd X S y d :=
    Equiv.sum_comp (Equiv.addLeft x) (slInd X S y)
  rw [this, Finset.mul_sum]

lemma slT_pow_le (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) :
    (∑ x, slInd X S y x) ^ 4 ≤ (Fintype.card G₀ : ℝ) * ∑ d, slR X S y d ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G₀)) (f := fun d => slR X S y d)
  rw [sum_slR] at h
  simpa [← pow_mul] using h

lemma slR_sq (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) (d : G₀) :
    slR X S y d ^ 2 = ∑ x, ∑ x', slInd X S y x * slInd X S y (x + d) * (slInd X S y x' * slInd X S y (x' + d)) := by
  unfold slR
  rw [sq, Finset.sum_mul_sum]

lemma slInd_prod (X : Finset G₀) (S : G₀ → Finset Y) (y : Y) (x d x' : G₀) :
    slInd X S y x * slInd X S y (x + d) * (slInd X S y x' * slInd X S y (x' + d)) =
      if x ∈ X ∧ x + d ∈ X ∧ x' ∈ X ∧ x' + d ∈ X then
        (if y ∈ S x ∩ S (x + d) ∩ S x' ∩ S (x' + d) then (1 : ℝ) else 0) else 0 := by
  unfold slInd
  by_cases h1 : x ∈ X <;> by_cases h2 : x + d ∈ X <;> by_cases h3 : x' ∈ X <;> by_cases h4 : x' + d ∈ X <;>
    by_cases g1 : y ∈ S x <;> by_cases g2 : y ∈ S (x + d) <;> by_cases g3 : y ∈ S x' <;>
    by_cases g4 : y ∈ S (x' + d) <;> simp [h1, h2, h3, h4, g1, g2, g3, g4]

/-- The weight of a triple `(x, d, x')`: the common intersection size when all four points lie in `X`. -/
def slW (X : Finset G₀) (S : G₀ → Finset Y) (τ : G₀ × G₀ × G₀) : ℝ :=
  if τ.1 ∈ X ∧ τ.1 + τ.2.1 ∈ X ∧ τ.2.2 ∈ X ∧ τ.2.2 + τ.2.1 ∈ X then
    ((S τ.1 ∩ S (τ.1 + τ.2.1) ∩ S τ.2.2 ∩ S (τ.2.2 + τ.2.1)).card : ℝ) else 0

lemma sum_slR_sq (X : Finset G₀) (S : G₀ → Finset Y) :
    ∑ y, ∑ d, slR X S y d ^ 2 = ∑ τ : G₀ × G₀ × G₀, slW X S τ := by
  simp only [slR_sq, slInd_prod]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ y, ∑ d, ∑ x, ∑ x', (if x ∈ X ∧ x + d ∈ X ∧ x' ∈ X ∧ x' + d ∈ X then
        (if y ∈ S x ∩ S (x + d) ∩ S x' ∩ S (x' + d) then (1 : ℝ) else 0) else 0) =
      ∑ x, ∑ d, ∑ x', (if x ∈ X ∧ x + d ∈ X ∧ x' ∈ X ∧ x' + d ∈ X then
        (if y ∈ S x ∩ S (x + d) ∩ S x' ∩ S (x' + d) then (1 : ℝ) else 0) else 0) :=
    fun y => Finset.sum_comm
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  unfold slW
  by_cases h : x ∈ X ∧ x + d ∈ X ∧ x' ∈ X ∧ x' + d ∈ X
  · simp only [h, and_self, ite_true]
    rw [Finset.sum_boole]
    congr 2
    ext y
    simp [and_assoc]
  · simp [h]

lemma sum_slT (X : Finset G₀) (S : G₀ → Finset Y) :
    ∑ y, ∑ x, slInd X S y x = ∑ x ∈ X, ((S x).card : ℝ) := by
  rw [Finset.sum_comm]
  have : ∀ x, ∑ y, slInd X S y x = if x ∈ X then ((S x).card : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ X
    · simp [slInd, hx, Finset.sum_boole]
    · simp [slInd, hx]
  simp only [this]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

lemma lower_N (X : Finset G₀) (S : G₀ → Finset Y) (δ : ℝ) (hδ : 0 ≤ δ) [Nonempty Y] [Nonempty G₀]
    (hS : δ * Fintype.card G₀ * Fintype.card Y ≤ ∑ x ∈ X, ((S x).card : ℝ)) :
    δ ^ 4 * (Fintype.card G₀ : ℝ) ^ 3 * Fintype.card Y ≤ ∑ y, ∑ d, slR X S y d ^ 2 := by
  have hG : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set t : Y → ℝ := fun y => ∑ x, slInd X S y x with ht
  have ht0 : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ t y := fun y _ =>
    Finset.sum_nonneg fun x _ => slInd_nonneg X S y x
  have h1 : ∑ y, t y ^ 4 ≤ Fintype.card G₀ * ∑ y, ∑ d, slR X S y d ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => slT_pow_le X S y
  have h2 := pow_sum_div_card_le_sum_pow ht0 3
  have hT : ∑ y, t y = ∑ x ∈ X, ((S x).card : ℝ) := sum_slT X S
  rw [hT] at h2
  have h3 : (δ * Fintype.card G₀ * Fintype.card Y) ^ 4 ≤ (∑ x ∈ X, ((S x).card : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hS 4
  have h4 : (δ * Fintype.card G₀ * Fintype.card Y) ^ 4 / (Fintype.card Y : ℝ) ^ 3 ≤
      Fintype.card G₀ * ∑ y, ∑ d, slR X S y d ^ 2 := by
    refine le_trans ?_ (h2.trans h1)
    simp only [Finset.card_univ]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  rw [div_le_iff₀ (by positivity)] at h4
  have h5 : (Fintype.card G₀ : ℝ) * (δ ^ 4 * (Fintype.card G₀ : ℝ) ^ 3 * Fintype.card Y) * (Fintype.card Y : ℝ) ^ 3
      ≤ (Fintype.card G₀ * ∑ y, ∑ d, slR X S y d ^ 2) * (Fintype.card Y : ℝ) ^ 3 := by
    calc _ = (δ * Fintype.card G₀ * Fintype.card Y) ^ 4 := by ring
      _ ≤ _ := h4
  have h6 := le_of_mul_le_mul_right h5 (by positivity)
  exact le_of_mul_le_mul_left h6 hG

/-- **`mlmaps-pass-step-proposition` (`quadruple-density`)** ([Mil26] L720-L723): if the sets `S x` (`x ∈ X`) have total
mass `∑_{x ∈ X} |S x| ≥ δ |G₀| |Y|`, then at least `(δ⁴/2) |G₀|³` quadruples `x₁ + x₃ = x₂ + x₄` in `X` have
`|S x₁ ∩ S x₂ ∩ S x₃ ∩ S x₄| ≥ (δ⁴/2) |Y|`. (`Y` is assumed nonempty.) -/
theorem card_goodQuads (X : Finset G₀) (S : G₀ → Finset Y) (δ : ℝ) (hδ : 0 ≤ δ) [Nonempty Y]
    (hS : δ * Fintype.card G₀ * Fintype.card Y ≤ ∑ x ∈ X, ((S x).card : ℝ)) :
    δ ^ 4 / 2 * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((goodQuads X S (δ ^ 4 / 2)).card : ℝ) := by
  haveI : Nonempty G₀ := ⟨0⟩
  have hG : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set θ : ℝ := δ ^ 4 / 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hN := lower_N X S δ hδ hS
  rw [sum_slR_sq] at hN
  set Good : Finset (G₀ × G₀ × G₀) := Finset.univ.filter fun τ =>
    (τ.1 ∈ X ∧ τ.1 + τ.2.1 ∈ X ∧ τ.2.2 ∈ X ∧ τ.2.2 + τ.2.1 ∈ X) ∧
      θ * Fintype.card Y ≤ ((S τ.1 ∩ S (τ.1 + τ.2.1) ∩ S τ.2.2 ∩ S (τ.2.2 + τ.2.1)).card : ℝ) with hGood
  have hpt : ∀ τ : G₀ × G₀ × G₀, slW X S τ ≤ (if τ ∈ Good then (Fintype.card Y : ℝ) else 0) + θ * Fintype.card Y := by
    intro τ
    by_cases hτ : τ ∈ Good
    · rw [if_pos hτ]
      have : slW X S τ ≤ (Fintype.card Y : ℝ) := by
        unfold slW
        split_ifs
        · exact_mod_cast (Finset.card_le_univ _)
        · positivity
      nlinarith [mul_nonneg hθ0 hY.le]
    · rw [if_neg hτ, zero_add]
      unfold slW
      split_ifs with hv
      · by_contra hlt
        have hlt' := not_le.1 hlt
        exact hτ (by simp only [hGood, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hv, hlt'.le⟩)
      · exact mul_nonneg hθ0 hY.le
  have hsum : ∑ τ : G₀ × G₀ × G₀, slW X S τ ≤
      (Fintype.card Y : ℝ) * Good.card + θ * Fintype.card Y * (Fintype.card G₀ : ℝ) ^ 3 := by
    refine (Finset.sum_le_sum fun τ _ => hpt τ).trans ?_
    have e1 : ∑ τ : G₀ × G₀ × G₀, (if τ ∈ Good then (Fintype.card Y : ℝ) else 0) =
        Fintype.card Y * Good.card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have e2 : ∑ _τ : G₀ × G₀ × G₀, θ * (Fintype.card Y : ℝ) =
        (Fintype.card G₀ : ℝ) ^ 3 * (θ * Fintype.card Y) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_add_distrib, e1, e2]
    exact le_of_eq (by ring)
  have hmain : (Fintype.card Y : ℝ) * (θ * (Fintype.card G₀ : ℝ) ^ 3) ≤ (Fintype.card Y : ℝ) * Good.card := by
    have hθ' : δ ^ 4 = 2 * θ := by rw [hθ]; ring
    have hN' := hN
    rw [hθ'] at hN'
    have := hN'.trans hsum
    linarith
  have hGd : θ * (Fintype.card G₀ : ℝ) ^ 3 ≤ Good.card := le_of_mul_le_mul_left hmain hY
  have hinj : Good.card ≤ (goodQuads X S θ).card := by
    apply Finset.card_le_card_of_injOn (fun τ => (τ.1, τ.1 + τ.2.1, τ.2.2 + τ.2.1, τ.2.2))
    · intro τ hτ
      simp only [Finset.mem_coe, hGood, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hτ
      simp only [Finset.mem_coe, goodQuads, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨h1, h2, h4, h3⟩, by abel, ?_⟩
      have : S τ.1 ∩ S (τ.1 + τ.2.1) ∩ S (τ.2.2 + τ.2.1) ∩ S τ.2.2 =
          S τ.1 ∩ S (τ.1 + τ.2.1) ∩ S τ.2.2 ∩ S (τ.2.2 + τ.2.1) := by
        ext y; simp only [Finset.mem_inter]; tauto
      simpa only [this] using h5
    · intro τ _ τ' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hd : τ.2.1 = τ'.2.1 := by rw [h1] at h2; exact add_left_cancel h2
      exact Prod.ext h1 (Prod.ext hd h4)
  have hinj' : (Good.card : ℝ) ≤ ((goodQuads X S θ).card : ℝ) := by exact_mod_cast hinj
  linarith

end Quad

end RestrictedAPInverse.Mil26E
