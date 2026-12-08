module

public import RestrictedAPInverse.Phase.Bias
public import RestrictedAPInverse.Fourier.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Quadratic phases and the bias norm `polyBias 3`

Small lemmas about `polyBias` needed by the symmetry argument: a quadratic form `x ↦ (M x)·x + ℓ·x + c` is a
polynomial of total degree at most `2`, so `‖𝔼_{x∈B} f x e_p(-(...))‖ ≤ polyBias 3 B f`
(this is the `u³`-invariance of [GT] §6, Step 3: translation and quadratic modulation of a global
polynomial of degree at most `2` is again one), together with the bilinear-form algebra used for `M`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace RestrictedAPInverse.Symmetry

open RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

/-- The polynomial `∑_{i,j} M_{ij} X_j X_i + ∑_i ℓ_i X_i + c`. -/
noncomputable def quadPoly (M : Matrix (Fin n) (Fin n) (ZMod p)) (ℓ : Fin n → ZMod p) (c : ZMod p) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ i, ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j * MvPolynomial.X i +
    ∑ i, MvPolynomial.C (ℓ i) * MvPolynomial.X i + MvPolynomial.C c

theorem totalDegree_quadPoly_le (M : Matrix (Fin n) (Fin n) (ZMod p)) (ℓ : Fin n → ZMod p)
    (c : ZMod p) : (quadPoly M ℓ c).totalDegree ≤ 2 := by
  unfold quadPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ?_ ?_)) (by simp [MvPolynomial.totalDegree_C]))
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (M i j) : MvPolynomial (Fin n) (ZMod p)) (MvPolynomial.X j)
    have h2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (M i j) * MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) (MvPolynomial.X i)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at h1 h2
    omega
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem eval_quadPoly (M : Matrix (Fin n) (Fin n) (ZMod p)) (ℓ : Fin n → ZMod p) (c : ZMod p)
    (x : Fin n → ZMod p) :
    MvPolynomial.eval x (quadPoly M ℓ c) = (M *ᵥ x) ⬝ᵥ x + ℓ ⬝ᵥ x + c := by
  simp only [quadPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.mulVec, dotProduct, Finset.sum_mul]

/-- A quadratic phase is an admissible test phase of `polyBias 3`:
the `u³`-invariance of [GT] §6, Step 3. -/
theorem norm_expect_quad_le_polyBias_three (B : Finset (Fin n → ZMod p))
    (f : (Fin n → ZMod p) → ℂ) (M : Matrix (Fin n) (Fin n) (ZMod p)) (ℓ : Fin n → ZMod p)
    (c : ZMod p) :
    ‖𝔼 x ∈ B, f x * ep p (-((M *ᵥ x) ⬝ᵥ x + ℓ ⬝ᵥ x + c))‖ ≤ polyBias 3 B f := by
  have := le_polyBias 3 B f _ (totalDegree_quadPoly_le M ℓ c)
  simp only [eval_quadPoly] at this
  exact this

/-- `(M x) · y = (Mᵀ y) · x`. -/
theorem mulVec_dotProduct_comm (M : Matrix (Fin n) (Fin n) (ZMod p)) (x y : Fin n → ZMod p) :
    (M *ᵥ x) ⬝ᵥ y = (Mᵀ *ᵥ y) ⬝ᵥ x := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Translating a quadratic phase gives a quadratic phase. -/
theorem quad_shift (M : Matrix (Fin n) (Fin n) (ZMod p)) (ℓ y : Fin n → ZMod p) :
    ∃ (ℓ' : Fin n → ZMod p) (c : ZMod p), ∀ t : Fin n → ZMod p,
      (M *ᵥ (t - y)) ⬝ᵥ (t - y) + ℓ ⬝ᵥ (t - y) = (M *ᵥ t) ⬝ᵥ t + ℓ' ⬝ᵥ t + c := by
  refine ⟨ℓ - Mᵀ *ᵥ y - M *ᵥ y, (M *ᵥ y) ⬝ᵥ y - ℓ ⬝ᵥ y, fun t => ?_⟩
  have h1 : (M *ᵥ t) ⬝ᵥ y = (Mᵀ *ᵥ y) ⬝ᵥ t := mulVec_dotProduct_comm M t y
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [h1]
  ring

end RestrictedAPInverse.Symmetry
