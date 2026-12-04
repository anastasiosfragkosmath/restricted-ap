module

public import RestrictedAP.LocalCube.Thm.Sampling
public import RestrictedAP.LocalCube.Directional

/-!
# Steps 2-4 of Theorem 3.1: box Cauchy-Schwarz and the bit cube

At fixed external data `(χ, ρ, y)` the box Cauchy-Schwarz inequality is applied to the `s`
masked bit vectors; the resulting cube average is identified with the comparison form
`𝒬(f_i; η_{ℓ,χ})` of the bit-difference laws (eq. `eq:kap-bit-cube`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP
namespace LocalCubeThm

variable (p : ℕ) [Fact p.Prime]

/-- The nonzero coefficient `a_ℓ = i - ℓ` (as an element of `𝔽_p`) of the `ℓ`-th bit vector in
the target `f_i`. -/
def aSc {s : ℕ} (i : Fin (s + 1)) (ℓ : Fin s) : ZMod p :=
  ((i : ℕ) : ZMod p) - compScalar p i ℓ

/-- The law of `a (B¹ - B⁰)` for two independent uniform masked bit vectors, as a weight on
`𝔽_p^n`. -/
def bitDiffLaw {n : ℕ} (χ : Fin n → Bool) (a : ZMod p) (h : Fin n → ZMod p) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : (Fin n → Bool) × (Fin n → Bool) =>
      a • (maskBits p χ u.2 - maskBits p χ u.1) = h), (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n

lemma maskBits_cubeVertex {n s : ℕ} (χ : Fin n → Bool) (β0 β1 : Fin s → Fin n → Bool)
    (ω : Fin s → Fin 2) (ℓ : Fin s) :
    maskBits p χ (cubeVertex (Ω := fun _ : Fin s => Fin n → Bool) β0 β1 ω ℓ) =
      maskBits p χ (β0 ℓ) + ((ω ℓ : Fin 2) : ℕ) • (maskBits p χ (β1 ℓ) - maskBits p χ (β0 ℓ)) := by
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (ω ℓ) with h | h <;>
    simp [cubeVertex, h]

/-- The vertex products of the cube average are the cube product of the difference directions. -/
lemma cubeProd_vertex {n s : ℕ} (i : Fin (s + 1)) (f : (Fin n → ZMod p) → ℂ) (χ : Fin n → Bool)
    (c : Fin n → ZMod p) (β0 β1 : Fin s → Fin n → Bool) :
    ∏ ω : Fin s → Fin 2, (starRingEnd ℂ)^[∑ ℓ, (ω ℓ : ℕ)]
        (f (c + ∑ ℓ, aSc p i ℓ • maskBits p χ
          (cubeVertex (Ω := fun _ : Fin s => Fin n → Bool) β0 β1 ω ℓ))) =
      cubeProd s f (fun ℓ => aSc p i ℓ • (maskBits p χ (β1 ℓ) - maskBits p χ (β0 ℓ)))
        (c + ∑ ℓ, aSc p i ℓ • maskBits p χ (β0 ℓ)) := by
  unfold cubeProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 2
  simp only [maskBits_cubeVertex, smul_add, Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [smul_comm]

/-- **Steps 3-4 (identification).** Averaging the cube average over the base point `y` gives
the comparison form of the bit-difference laws. -/
theorem expect_cubeAvg_eq {n s : ℕ} (i : Fin (s + 1)) (f : (Fin n → ZMod p) → ℂ)
    (χ : Fin n → Bool) (c : Fin n → ZMod p) :
    𝔼 y : Fin n → ZMod p, cubeAvg (Ω := fun _ : Fin s => Fin n → Bool)
        (fun _ _ => (1 / 2 : ℝ) ^ n)
        (fun β => f (y + c + ∑ ℓ, aSc p i ℓ • maskBits p χ (β ℓ))) =
      localCubeForm p s f (fun ℓ => bitDiffLaw p χ (aSc p i ℓ)) := by
  classical
  set Φ : (Fin s → (Fin n → ZMod p)) → ℂ := fun h => 𝔼 x, cubeProd s f h x with hΦ
  set hh : (Fin s → Fin n → Bool) → (Fin s → Fin n → Bool) → (Fin s → (Fin n → ZMod p)) :=
    fun β0 β1 ℓ => aSc p i ℓ • (maskBits p χ (β1 ℓ) - maskBits p χ (β0 ℓ)) with hhh
  -- left side
  have hL : (𝔼 y : Fin n → ZMod p, cubeAvg (Ω := fun _ : Fin s => Fin n → Bool)
        (fun _ _ => (1 / 2 : ℝ) ^ n)
        (fun β => f (y + c + ∑ ℓ, aSc p i ℓ • maskBits p χ (β ℓ)))) =
      ∑ β0 : Fin s → Fin n → Bool, ∑ β1 : Fin s → Fin n → Bool,
        ((prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β0 : ℝ) : ℂ) *
        ((prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β1 : ℝ) : ℂ) *
          Φ (hh β0 β1) := by
    unfold cubeAvg wExp
    simp only [cubeProd_vertex]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun β0 _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun β1 _ => ?_
    rw [← Finset.mul_expect, mul_assoc]
    congr 1
    rw [← Finset.mul_expect]
    congr 1
    exact Fintype.expect_equiv (Equiv.addRight (c + ∑ ℓ, aSc p i ℓ • maskBits p χ (β0 ℓ)))
      _ _ fun y => by simp only [Equiv.coe_addRight, add_assoc]; rfl
  rw [hL]
  have hR : localCubeForm p s f (fun ℓ => bitDiffLaw p χ (aSc p i ℓ)) =
      ∑ h : Fin s → (Fin n → ZMod p),
        (∏ ℓ, ((bitDiffLaw p χ (aSc p i ℓ) (h ℓ) : ℝ) : ℂ)) * Φ h := by
    unfold localCubeForm
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_expect]
    rfl
  rw [hR]
  have hP := sum_pi_pushforward (R := ℂ) (ι := Fin s)
    (T := (Fin n → Bool) × (Fin n → Bool)) (A := Fin n → ZMod p)
    (fun _ _ => (((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ))
    (fun ℓ u => aSc p i ℓ • (maskBits p χ u.2 - maskBits p χ u.1)) Φ
  have hfib : ∀ ℓ : Fin s, ∀ h : Fin n → ZMod p,
      ∑ u ∈ Finset.univ.filter (fun u : (Fin n → Bool) × (Fin n → Bool) =>
        aSc p i ℓ • (maskBits p χ u.2 - maskBits p χ u.1) = h),
        (((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) =
      ((bitDiffLaw p χ (aSc p i ℓ) h : ℝ) : ℂ) := by
    intro ℓ h
    unfold bitDiffLaw
    rw [Complex.ofReal_sum]
  simp only [hfib] at hP
  rw [← hP]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => Fin n → Bool)
    (fun _ => Fin n → Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β0 _ => Finset.sum_congr rfl fun β1 _ => ?_
  simp only [prodWeight, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  push_cast
  rw [Finset.prod_mul_distrib]

end LocalCubeThm
end RestrictedAP
