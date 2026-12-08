module

public import RestrictedAPInverse.Mil26F.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# [Mil26] §8: the counting of the combined tuples in `combine-equalities`
Part of combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019-L2021): the tuples
`(a, y_{[16]}, z_{[16] × [2d]}, q_{[16] × [2d] × [4]})` obtained by composing (eqn4), (eqn3), (eqn2).

`comp_count`: for a family of "representation sets" `R v ⊆ W` of the values `v`, the tuples `w : κ → W` such that the
tuple of values lies in `Q` and each `w m` represents its value number at least `|Q| α^{|κ|}` when every `R v` has at least `α`
elements. Applied three times, `top_count`: the tuples `w : Fin n₄ → Fin n₃ → W₂` of leaves with `a ∈ S`, the 16-tuple `y`
representing `a`, each 2d-tuple representing `y_j` and each leaf representing the entry of the `2d`-tuple.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

namespace CombineCount

section Generic

variable {V W : Type*}

lemma comp_count1 [Fintype W] (F : W → V) (R : V → Finset W) (hR : ∀ v, ∀ w ∈ R v, F w = v) (Q : Finset V)
    (α : ℝ) (hQ : ∀ v ∈ Q, α ≤ (R v).card) :
    (Q.card : ℝ) * α ≤ ((Finset.univ.filter fun w : W => F w ∈ Q ∧ w ∈ R (F w)).card : ℝ) := by
  have hset : (Finset.univ.filter fun w : W => F w ∈ Q ∧ w ∈ R (F w)) = Q.biUnion R := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨F w, h1, h2⟩
    · rintro ⟨v, hv, hw⟩
      have := hR v w hw
      subst this
      exact ⟨hv, hw⟩
  rw [hset, Finset.card_biUnion]
  · push_cast
    simpa using Finset.card_nsmul_le_sum Q (fun v => ((R v).card : ℝ)) α hQ
  · intro v _ v' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact hne ((hR v w hw).symm.trans (hR v' w hw'))

variable {κ : Type*} [Fintype κ]

lemma comp_count [Fintype W] (F : W → V) (R : V → Finset W) (hR : ∀ v, ∀ w ∈ R v, F w = v) (Q : Finset (κ → V))
    (α : ℝ) (hα : 0 ≤ α) (hQ : ∀ u ∈ Q, ∀ m, α ≤ (R (u m)).card) :
    (Q.card : ℝ) * α ^ Fintype.card κ ≤
      ((Finset.univ.filter fun w : κ → W => (fun m => F (w m)) ∈ Q ∧ ∀ m, w m ∈ R (F (w m))).card : ℝ) := by
  have hset : (Finset.univ.filter fun w : κ → W => (fun m => F (w m)) ∈ Q ∧ ∀ m, w m ∈ R (F (w m))) =
      Q.biUnion (fun u => Fintype.piFinset fun m => R (u m)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, h2⟩
    · rintro ⟨u, hu, hw⟩
      have : (fun m => F (w m)) = u := funext fun m => hR _ _ (hw m)
      subst this
      exact ⟨hu, hw⟩
  rw [hset, Finset.card_biUnion]
  · push_cast
    have : ∀ u ∈ Q, α ^ Fintype.card κ ≤ ((Fintype.piFinset fun m => R (u m)).card : ℝ) := by
      intro u hu
      rw [Fintype.card_piFinset]
      push_cast
      calc α ^ Fintype.card κ = ∏ _m : κ, α := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hα) (fun m _ => hQ u hu m)
    simpa using Finset.card_nsmul_le_sum Q (fun u => (((Fintype.piFinset fun m => R (u m)).card : ℕ) : ℝ))
      (α ^ Fintype.card κ) this
  · intro u _ u' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Fintype.mem_piFinset] at hw hw'
    exact hne (funext fun m => (hR _ _ (hw m)).symm.trans (hR _ _ (hw' m)))

end Generic

section Tree

variable {V W : Type*} [AddCommGroup V] [Fintype W] {n₃ n₄ : ℕ}

/-- The second-level representation sets: `n₃`-tuples of leaves `w` with `(F₂ w_i)_i ∈ R₃ y` and `w_i ∈ R₂ (F₂ w_i)`. -/
def rep3 (F₂ : W → V) (R₃ : V → Finset (Fin n₃ → V)) (R₂ : V → Finset W) (y : V) : Finset (Fin n₃ → W) :=
  Finset.univ.filter fun w => (fun i => F₂ (w i)) ∈ R₃ y ∧ ∀ i, w i ∈ R₂ (F₂ (w i))

/-- The first-level representation sets: `n₄`-tuples of the second-level tuples. -/
def rep4 (F₂ : W → V) (R₃ : V → Finset (Fin n₃ → V)) (R₂ : V → Finset W) (R₄ : V → Finset (Fin n₄ → V)) (a : V) :
    Finset (Fin n₄ → Fin n₃ → W) :=
  Finset.univ.filter fun w => (fun j => altSum (fun i => F₂ (w j i))) ∈ R₄ a ∧
    ∀ j, w j ∈ rep3 F₂ R₃ R₂ (altSum (fun i => F₂ (w j i)))

/-- The set of combined leaf tuples. -/
def top (F₂ : W → V) (R₃ : V → Finset (Fin n₃ → V)) (R₂ : V → Finset W) (R₄ : V → Finset (Fin n₄ → V))
    (S : Finset V) : Finset (Fin n₄ → Fin n₃ → W) :=
  Finset.univ.filter fun w => altSum (fun j => altSum (fun i => F₂ (w j i))) ∈ S ∧
    w ∈ rep4 F₂ R₃ R₂ R₄ (altSum (fun j => altSum (fun i => F₂ (w j i))))

/-- Membership in `top`, unfolded. -/
lemma mem_top {F₂ : W → V} {R₃ : V → Finset (Fin n₃ → V)} {R₂ : V → Finset W} {R₄ : V → Finset (Fin n₄ → V)}
    {S : Finset V} {w : Fin n₄ → Fin n₃ → W} (h : w ∈ top F₂ R₃ R₂ R₄ S) :
    altSum (fun j => altSum (fun i => F₂ (w j i))) ∈ S ∧
      (fun j => altSum (fun i => F₂ (w j i))) ∈ R₄ (altSum (fun j => altSum (fun i => F₂ (w j i)))) ∧
      ∀ j, (fun i => F₂ (w j i)) ∈ R₃ (altSum (fun i => F₂ (w j i))) ∧ ∀ i, w j i ∈ R₂ (F₂ (w j i)) := by
  simp only [top, rep4, rep3, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, h3⟩

/-- **The count of the combined tuples.** -/
theorem top_count (F₂ : W → V) (R₃ : V → Finset (Fin n₃ → V)) (R₂ : V → Finset W) (R₄ : V → Finset (Fin n₄ → V))
    (S : Finset V) (X₃ U : Set V) (σ α₄ α₃ α₂ : ℝ) (hα₄ : 0 ≤ α₄) (hα₃ : 0 ≤ α₃) (hα₂ : 0 ≤ α₂)
    (hR₂sum : ∀ z, ∀ w ∈ R₂ z, F₂ w = z) (hR₃sum : ∀ y, ∀ z ∈ R₃ y, altSum z = y)
    (hR₄sum : ∀ a, ∀ y ∈ R₄ a, altSum y = a)
    (hX₃ : ∀ a y, y ∈ R₄ a → ∀ j, y j ∈ X₃) (hU : ∀ y z, z ∈ R₃ y → ∀ i, z i ∈ U)
    (hS : σ ≤ S.card) (h₄ : ∀ a ∈ S, α₄ ≤ (R₄ a).card) (h₃ : ∀ y ∈ X₃, α₃ ≤ (R₃ y).card)
    (h₂ : ∀ z ∈ U, α₂ ≤ (R₂ z).card) :
    σ * α₄ * (α₃ * α₂ ^ n₃) ^ n₄ ≤ ((top F₂ R₃ R₂ R₄ S).card : ℝ) := by
  -- level 3
  have hl3 : ∀ y ∈ X₃, α₃ * α₂ ^ n₃ ≤ ((rep3 F₂ R₃ R₂ y).card : ℝ) := by
    intro y hy
    have := comp_count (κ := Fin n₃) F₂ R₂ hR₂sum (R₃ y) α₂ hα₂
      (fun u hu m => h₂ _ (hU y u hu m))
    simp only [Fintype.card_fin] at this
    refine le_trans (mul_le_mul_of_nonneg_right (h₃ y hy) (by positivity)) (le_trans this (le_of_eq ?_))
    unfold rep3
    convert rfl
  have hrep3sum : ∀ y, ∀ w ∈ rep3 F₂ R₃ R₂ y, altSum (fun i => F₂ (w i)) = y := by
    intro y w hw
    simp only [rep3, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hR₃sum y _ hw.1
  -- level 4
  have hl4 : ∀ a ∈ S, α₄ * (α₃ * α₂ ^ n₃) ^ n₄ ≤ ((rep4 F₂ R₃ R₂ R₄ a).card : ℝ) := by
    intro a ha
    have := comp_count (κ := Fin n₄) (fun z : Fin n₃ → W => altSum (fun i => F₂ (z i)))
      (rep3 F₂ R₃ R₂) hrep3sum (R₄ a) (α₃ * α₂ ^ n₃) (by positivity)
      (fun u hu m => hl3 _ (hX₃ a u hu m))
    simp only [Fintype.card_fin] at this
    refine le_trans (mul_le_mul_of_nonneg_right (h₄ a ha) (by positivity)) (le_trans this (le_of_eq ?_))
    unfold rep4
    convert rfl
  have hrep4sum : ∀ a, ∀ w ∈ rep4 F₂ R₃ R₂ R₄ a, altSum (fun j => altSum (fun i => F₂ (w j i))) = a := by
    intro a w hw
    simp only [rep4, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hR₄sum a _ hw.1
  have := comp_count1 (fun w : Fin n₄ → Fin n₃ → W => altSum (fun j => altSum (fun i => F₂ (w j i))))
    (rep4 F₂ R₃ R₂ R₄) hrep4sum S (α₄ * (α₃ * α₂ ^ n₃) ^ n₄) hl4
  rw [← mul_assoc] at this
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS hα₄) (by positivity))
    (le_trans this (le_of_eq ?_))
  unfold top
  convert rfl

end Tree

end CombineCount

end RestrictedAPInverse.Mil26F
