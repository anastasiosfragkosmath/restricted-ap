module

public import RestrictedAPInverse.Phase.Bias
public import RestrictedAPInverse.Phase.BiasProps
public import RestrictedAPInverse.Fourier.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Localization of the bias norm ([GT] Main Theorem 1 (ii))

For a subspace `W ≤ 𝔽_pⁿ`, every `y` and every `f`,
`‖f‖_{u³} ≥ (|W| / pⁿ) ‖f‖_{u³(y+W)}`, where both norms are `polyBias 3`.  The proof expands the
indicator of the coset `y + W` over the annihilator `W^⊥` (for the dot product).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace Phase

variable {p n : ℕ} [Fact p.Prime]

local notation "𝔽" => (Fin n → ZMod p)

/-- The dot product as a bilinear form. -/
noncomputable def dotForm : LinearMap.BilinForm (ZMod p) 𝔽 :=
  Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) (ZMod p))

theorem dotForm_apply (v w : 𝔽) : dotForm v w = v ⬝ᵥ w := by
  simp [dotForm, Matrix.toBilin'_apply']

theorem dotForm_nondegenerate : (dotForm (p := p) (n := n)).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

theorem dotForm_isRefl : (dotForm (p := p) (n := n)).IsRefl :=
  (Matrix.isSymm_toBilin'_iff_isSymm.2 Matrix.isSymm_one).isRefl

/-- The annihilator `W^⊥` of `W` for the dot product. -/
noncomputable def perp (W : Submodule (ZMod p) 𝔽) : Submodule (ZMod p) 𝔽 :=
  dotForm.orthogonal W

theorem mem_perp {W : Submodule (ZMod p) 𝔽} {ξ : 𝔽} : ξ ∈ perp W ↔ ∀ w ∈ W, ξ ⬝ᵥ w = 0 := by
  unfold perp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun w _ => ?_
  rw [dotForm_apply, dotProduct_comm]

theorem perp_perp (W : Submodule (ZMod p) 𝔽) : perp (perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondegenerate dotForm_isRefl W

theorem natCard_mul_natCard_perp (W : Submodule (ZMod p) 𝔽) :
    Nat.card W * Nat.card (perp W) = p ^ n := by
  have h := LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate (p := p) (n := n)) W
  have hle : Module.finrank (ZMod p) W ≤ Module.finrank (ZMod p) 𝔽 := Submodule.finrank_le W
  have hn : Module.finrank (ZMod p) 𝔽 = n := by simp
  have hW := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
  have hP := Module.natCard_eq_pow_finrank (K := ZMod p) (V := perp W)
  have hp : Module.finrank (ZMod p) (perp W) = n - Module.finrank (ZMod p) W := by
    have e : perp W = dotForm.orthogonal W := rfl
    rw [e, h, hn]
  rw [hW, hP, hp, Nat.card_zmod, ← pow_add]
  congr 1; omega

open Classical in
theorem sum_ep_perp (W : Submodule (ZMod p) 𝔽) (v : 𝔽) :
    ∑ ξ : perp W, ep p (ξ.1 ⬝ᵥ v) = if v ∈ W then (Nat.card (perp W) : ℂ) else 0 := by
  split_ifs with hv
  · have : ∀ ξ : perp W, ep p (ξ.1 ⬝ᵥ v) = 1 := fun ξ => by
      rw [mem_perp.1 ξ.2 v hv, ep_zero]
    simp [this, Nat.card_eq_fintype_card]
  · rw [← perp_perp W] at hv
    unfold perp at hv
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, not_forall] at hv
    obtain ⟨ξ0, hξ0, h0⟩ := hv
    have h0' : ξ0 ⬝ᵥ v ≠ 0 := by rw [dotForm_apply] at h0; exact h0
    set S := ∑ ξ : perp W, ep p (ξ.1 ⬝ᵥ v)
    have hshift : S = ep p (ξ0 ⬝ᵥ v) * S := by
      have := Fintype.sum_equiv (Equiv.addRight (⟨ξ0, hξ0⟩ : perp W))
        (fun ξ : perp W => ep p ((ξ.1 + ξ0) ⬝ᵥ v)) (fun ξ : perp W => ep p (ξ.1 ⬝ᵥ v))
        (fun ξ => by simp)
      refine this.symm.trans ?_
      simp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [add_dotProduct, ep_add, mul_comm]
    have h1 : (ep p (ξ0 ⬝ᵥ v) - 1) * S = 0 := by rw [sub_mul, ← hshift]; ring
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) (ep_ne_one p h0')
    · exact h2

theorem card_coset (W : Submodule (ZMod p) 𝔽) (y : 𝔽) :
    (cosetFinset W y).card = Nat.card W := by
  classical
  have e : (cosetFinset W y) ≃ W :=
    { toFun := fun z => ⟨z.1 - y, (mem_cosetFinset W y z.1).1 z.2⟩
      invFun := fun w => ⟨w.1 + y, (mem_cosetFinset W y _).2 (by simp)⟩
      left_inv := fun z => by ext; simp
      right_inv := fun w => by ext; simp }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_coe]

open Classical in
theorem expect_coset_eq_sum_perp (W : Submodule (ZMod p) 𝔽) (y : 𝔽) (g : 𝔽 → ℂ) :
    𝔼 x ∈ cosetFinset W y, g x
      = ∑ ξ : perp W, ep p (-(ξ.1 ⬝ᵥ y)) * 𝔼 x, g x * ep p (ξ.1 ⬝ᵥ x) := by
  have h1 : ∑ ξ : perp W, ep p (-(ξ.1 ⬝ᵥ y)) * 𝔼 x, g x * ep p (ξ.1 ⬝ᵥ x)
      = 𝔼 x, g x * ∑ ξ : perp W, ep p (ξ.1 ⬝ᵥ (x - y)) := by
    simp only [Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    have : ep p (ξ.1 ⬝ᵥ (x - y)) = ep p (-(ξ.1 ⬝ᵥ y)) * ep p (ξ.1 ⬝ᵥ x) := by
      rw [← ep_add, dotProduct_sub]; congr 1; ring
    rw [this]; ring
  rw [h1]
  simp only [sum_ep_perp, ← mem_cosetFinset W y]
  have hN : ((Nat.card W : ℂ)) * (Nat.card (perp W) : ℂ) = (p : ℂ) ^ n := by
    exact_mod_cast natCard_mul_natCard_perp W
  have hW : (Nat.card W : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hp : (p : ℂ) ^ n ≠ 0 := by
    have := (Fact.out : p.Prime).pos
    exact pow_ne_zero _ (by exact_mod_cast this.ne')
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_coset]
  simp only [mul_ite, mul_zero, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow]
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun x => x ∈ cosetFinset W y) = cosetFinset W y := by
    ext x; simp
  rw [this, ← Finset.sum_mul]
  rw [div_eq_div_iff hW hp]
  rw [← hN]; ring

/-- The linear polynomial `x ↦ ξ ⬝ᵥ x`. -/
noncomputable def linPoly (ξ : 𝔽) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i

theorem eval_linPoly (ξ x : 𝔽) : MvPolynomial.eval x (linPoly ξ) = ξ ⬝ᵥ x := by
  simp [linPoly, dotProduct]

theorem totalDegree_linPoly_le (ξ : 𝔽) : (linPoly ξ).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Bound for the bias norm on a coset by the sum over the annihilator. -/
theorem polyBias_coset_le_card_perp (W : Submodule (ZMod p) 𝔽) (y : 𝔽) (f : 𝔽 → ℂ) :
    polyBias 3 (cosetFinset W y) f ≤ (Nat.card (perp W) : ℝ) * polyBias 3 Finset.univ f := by
  classical
  refine polyBias_le_of_forall fun P hP => ?_
  rw [expect_coset_eq_sum_perp W y]
  refine (norm_sum_le _ _).trans ?_
  have hξ : ∀ ξ : perp W, ‖ep p (-(ξ.1 ⬝ᵥ y)) *
      𝔼 x, f x * ep p (-MvPolynomial.eval x P) * ep p (ξ.1 ⬝ᵥ x)‖ ≤ polyBias 3 Finset.univ f := by
    intro ξ
    rw [norm_mul, norm_ep, one_mul]
    have h : (𝔼 x, f x * ep p (-MvPolynomial.eval x P) * ep p (ξ.1 ⬝ᵥ x))
        = 𝔼 x, f x * ep p (-MvPolynomial.eval x (P - linPoly ξ.1)) := by
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [mul_assoc, ← ep_add, map_sub, eval_linPoly]
      congr 2; ring
    rw [h]
    exact le_polyBias 3 _ f _ ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le hP (totalDegree_linPoly_le _ |>.trans (by norm_num))))
  refine (Finset.sum_le_sum fun ξ _ => hξ ξ).trans ?_
  simp [Nat.card_eq_fintype_card]

/-- **[GT] Main Theorem 1 (ii), second inequality.**  For every subspace `W ≤ 𝔽_pⁿ`, every `y` and
every `f`, `‖f‖_{u³} ≥ (|W| / pⁿ) ‖f‖_{u³(y+W)}`. -/
theorem polyBias_three_localize (W : Submodule (ZMod p) 𝔽) [Fintype W] (y : 𝔽) (f : 𝔽 → ℂ) :
    (Fintype.card W : ℝ) / (p : ℝ) ^ n * polyBias 3 (cosetFinset W y) f
      ≤ polyBias 3 Finset.univ f := by
  have h := polyBias_coset_le_card_perp W y f
  have hN : ((Nat.card W : ℝ)) * (Nat.card (perp W) : ℝ) = (p : ℝ) ^ n := by
    exact_mod_cast natCard_mul_natCard_perp W
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := by
    have := (Fact.out : p.Prime).pos
    positivity
  rw [Nat.card_eq_fintype_card] at hN
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, ← hN]
  have hc : (0 : ℝ) ≤ (Fintype.card W : ℝ) := Nat.cast_nonneg _
  calc (Fintype.card W : ℝ) * polyBias 3 (cosetFinset W y) f
      ≤ (Fintype.card W : ℝ) * ((Nat.card (perp W) : ℝ) * polyBias 3 Finset.univ f) :=
        mul_le_mul_of_nonneg_left h hc
    _ = polyBias 3 Finset.univ f * ((Fintype.card W : ℝ) * (Nat.card (perp W) : ℝ)) := by ring

end Phase
end RestrictedAPInverse
