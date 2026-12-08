module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic

/-!
# [GT] §4: averaging lemmas

* [GT] Lemma 4.1 (666-675): `expect_expect_add_eq`, `exists_norm_expect_add_ge`.
* [GT] Lemma 4.3 (715-721): `norm_expect_expect_mul_le`, `expect_norm_le_sqrt`, `ofReal_expect_norm_sq_eq`,
  `norm_expect_expect_mul_sq_le`.
* van der Corput ([GT] 724-727): `norm_sq_expect_expect_mul_le_vdc`.

The bounded function `𝔅(x)` of the source is a function `b` with `‖b x‖ ≤ 1`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse.Averaging

section avg1

variable {G : Type*} [AddCommGroup G] {α : Type*} [AddCommMonoid α] [Module ℚ≥0 α]

/-- [GT] Lemma 4.1, first claim: if `H` is invariant under translation by each element of `A`
(for example `A ⊆ H` and `H` a finite subgroup), then `𝔼_{x∈H} 𝔼_{a∈A} f(x + a) = 𝔼_{y∈H} f(y)`.
Stated for functions with values in any `ℚ≥0`-module (`ℂ` or `ℝ`). -/
theorem expect_expect_add_eq (H A : Finset G) (hA : A.Nonempty) (hinv : ∀ a ∈ A, ∀ x, x + a ∈ H ↔ x ∈ H)
    (f : G → α) : 𝔼 x ∈ H, 𝔼 a ∈ A, f (x + a) = 𝔼 y ∈ H, f y := by
  rw [Finset.expect_comm]
  have : ∀ a ∈ A, 𝔼 x ∈ H, f (x + a) = 𝔼 y ∈ H, f y := by
    intro a ha
    refine Finset.expect_nbij (fun x => x + a) (fun x hx => (hinv a ha x).2 hx)
      (fun x _ => rfl) (fun x _ y _ h => add_right_cancel h) ?_
    intro y hy
    refine ⟨y - a, ?_, by simp⟩
    have : y - a + a ∈ H := by simpa using hy
    exact (hinv a ha _).1 this
  rw [Finset.expect_congr rfl this]
  simp [Finset.expect_const hA]

/-- [GT] Lemma 4.1, second claim: pigeonhole, some `x ∈ H` has `|𝔼_{a∈A} f(x+a)| ≥ |𝔼_{y∈H} f(y)|`. -/
theorem exists_norm_expect_add_ge (H A : Finset G) (hH : H.Nonempty) (hA : A.Nonempty)
    (hinv : ∀ a ∈ A, ∀ x, x + a ∈ H ↔ x ∈ H) (f : G → ℂ) :
    ∃ x ∈ H, ‖𝔼 y ∈ H, f y‖ ≤ ‖𝔼 a ∈ A, f (x + a)‖ := by
  have h := expect_expect_add_eq H A hA hinv f
  have h1 : ‖𝔼 y ∈ H, f y‖ ≤ 𝔼 x ∈ H, ‖𝔼 a ∈ A, f (x + a)‖ := by
    rw [← h]; exact RCLike.norm_expect_le (K := ℂ)
  exact Finset.exists_le_of_le_expect hH h1

/-- Real-valued pigeonhole form of [GT] Lemma 4.1: some `x ∈ H` has `𝔼_{y∈H} g(y) ≤ 𝔼_{a∈A} g(x + a)`. -/
theorem exists_expect_le_expect_add (H A : Finset G) (hH : H.Nonempty) (hA : A.Nonempty)
    (hinv : ∀ a ∈ A, ∀ x, x + a ∈ H ↔ x ∈ H) (g : G → ℝ) :
    ∃ x ∈ H, 𝔼 y ∈ H, g y ≤ 𝔼 a ∈ A, g (x + a) := by
  classical
  have h := expect_expect_add_eq H A hA hinv g
  exact Finset.exists_le_of_le_expect hH h.symm.le

end avg1

section cz

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]

/-- [GT] Lemma 4.3, first inequality:
`|𝔼_{x,y} F(x,y) 𝔅(x)| ≤ 𝔼_x |𝔼_y F(x,y)|` for `‖𝔅‖ ≤ 1`. -/
theorem norm_expect_expect_mul_le (F : X → Y → ℂ) (b : X → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, F x y * b x‖ ≤ 𝔼 x, ‖𝔼 y, F x y‖ := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun x _ => ?_)
  rw [← Finset.expect_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

/-- [GT] Lemma 4.3, second inequality: `𝔼_x |g x| ≤ (𝔼_x |g x|²)^{1/2}`. -/
theorem expect_norm_le_sqrt (g : X → ℂ) :
    𝔼 x, ‖g x‖ ≤ Real.sqrt (𝔼 x, ‖g x‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun _ => (1 : ℝ)) (fun x => ‖g x‖)
  simpa using this

/-- [GT] Lemma 4.3, last equality: `𝔼_x |𝔼_y F(x,y)|² = 𝔼_{x,y,y'} F(x,y') conj F(x,y)` (as a complex number). -/
theorem ofReal_expect_norm_sq_eq (F : X → Y → ℂ) :
    ((𝔼 x, ‖𝔼 y, F x y‖ ^ 2 : ℝ) : ℂ) = 𝔼 x, 𝔼 y, 𝔼 y', F x y' * conj (F x y) := by
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Finset.expect_mul_expect, Finset.expect_comm]

/-- [GT] Lemma 4.3 in the squared form used downstream:
`|𝔼_{x,y} F(x,y) 𝔅(x)|² ≤ |𝔼_{x,y,y'} F(x,y') conj F(x,y)|`. -/
theorem norm_expect_expect_mul_sq_le (F : X → Y → ℂ) (b : X → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, F x y * b x‖ ^ 2 ≤ ‖𝔼 x, 𝔼 y, 𝔼 y', F x y' * conj (F x y)‖ := by
  have h1 := norm_expect_expect_mul_le F b hb
  have h2 := expect_norm_le_sqrt (fun x => 𝔼 y, F x y)
  have h3 : ‖𝔼 x, 𝔼 y, F x y * b x‖ ^ 2 ≤ 𝔼 x, ‖𝔼 y, F x y‖ ^ 2 := by
    have := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun _ => (1 : ℝ))
      (fun x => ‖𝔼 y, F x y‖)
    calc ‖𝔼 x, 𝔼 y, F x y * b x‖ ^ 2 ≤ (𝔼 x, ‖𝔼 y, F x y‖) ^ 2 := by gcongr
      _ ≤ _ := by simpa using this
  rw [← ofReal_expect_norm_sq_eq] at *
  calc _ ≤ _ := h3
    _ = ‖((𝔼 x, ‖𝔼 y, F x y‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg]
        exact Finset.expect_nonneg fun _ _ => by positivity

end cz

section vdc

variable {X G : Type*} [Fintype X] [Nonempty X] [AddCommGroup G] [Fintype G]

/-- Van der Corput ([GT] 724-727), squared form: for `f : X × G → ℂ` and `‖𝔅‖ ≤ 1`,
`|𝔼_{x,y} f(x,y) 𝔅(x)|² ≤ |𝔼_{x,y,h} f(x,y+h) conj f(x,y)|`. -/
theorem norm_sq_expect_expect_mul_le_vdc (f : X → G → ℂ) (b : X → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f x y * b x‖ ^ 2 ≤ ‖𝔼 x, 𝔼 y, 𝔼 h, f x (y + h) * conj (f x y)‖ := by
  refine (norm_expect_expect_mul_sq_le f b hb).trans_eq ?_
  congr 1
  refine Finset.expect_congr rfl fun x _ => ?_
  refine Finset.expect_congr rfl fun y _ => ?_
  exact (Fintype.expect_equiv (Equiv.addLeft y) (fun h => f x (y + h) * conj (f x y))
    (fun y' => f x y' * conj (f x y)) (fun h => rfl)).symm

/-- Van der Corput, square-root form of [GT] (the displayed inequality `vdc`). -/
theorem norm_expect_expect_mul_le_vdc (f : X → G → ℂ) (b : X → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f x y * b x‖ ≤ Real.sqrt ‖𝔼 x, 𝔼 y, 𝔼 h, f x (y + h) * conj (f x y)‖ :=
  Real.le_sqrt_of_sq_le (norm_sq_expect_expect_mul_le_vdc f b hb)

end vdc

end RestrictedAPInverse.Averaging
