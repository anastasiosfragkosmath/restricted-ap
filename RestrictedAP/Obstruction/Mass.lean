module

public import RestrictedAP.Obstruction.Tensor
public import RestrictedAP.Frozen.Definitions
import Mathlib.Analysis.CStarAlgebra.Classes
import Std.Internal.Order.Automation

/-!
# The face mass of a tensor-product input

Step 4 of Proposition 8.2: if `F(x) = ∏_ℓ q(x_ℓ)` with `‖q‖ = 1`, then every face restriction
has `‖F_{S,z}‖_{U^r}^{2^r} = b^{|S|}` with `b = ‖q‖_{U^r}^{2^r}`, and the Bernoulli face mass is
`(1 - θ + θ b)^n`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP.Obstruction

variable {p : ℕ} [NeZero p]

/-- The tensor product input `x ↦ ∏_ℓ q(x_ℓ)` on `𝔽_p^n`. -/
noncomputable def tensorInput (n : ℕ) (q : ZMod p → ℂ) : (Fin n → ZMod p) → ℂ :=
  fun x => ∏ ℓ : Fin n, q (x ℓ)

lemma faceRestrict_tensorInput {n : ℕ} (S : Finset (Fin n))
    (z : (Sᶜ : Finset (Fin n)) → ZMod p) (q : ZMod p → ℂ) :
    faceRestrict S z (tensorInput n q)
      = fun u => (∏ ℓ : (Sᶜ : Finset (Fin n)), q (z ℓ)) * ∏ ℓ : S, q (u ℓ) := by
  funext u
  unfold faceRestrict tensorInput
  rw [← Finset.prod_mul_prod_compl S, mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    have : (ℓ : Fin n) ∉ S := Finset.mem_compl.mp ℓ.2
    simp [this]
  · rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    simp

lemma gowersNorm_face_tensor_pow {n : ℕ} (r : ℕ) (hr : 1 ≤ r) (S : Finset (Fin n))
    (z : (Sᶜ : Finset (Fin n)) → ZMod p) (q : ZMod p → ℂ) (hq : ∀ y, ‖q y‖ = 1) :
    gowersNorm r (faceRestrict S z (tensorInput n q)) ^ (2 ^ r)
      = (gowersNorm r q ^ (2 ^ r)) ^ S.card := by
  have hc : ‖∏ ℓ : (Sᶜ : Finset (Fin n)), q (z ℓ)‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun ℓ _ => hq _
  have h1 := (gowersCubeAvg_eq_ofReal r hr (faceRestrict S z (tensorInput n q))).2
  have h2 := (gowersCubeAvg_eq_ofReal r hr q).2
  rw [faceRestrict_tensorInput, gowersCubeAvg_const_mul r hr _ _ hc,
    gowersCubeAvg_pi_prod, h2, Fintype.card_coe] at h1
  rw [faceRestrict_tensorInput]
  have h3 := h1.symm
  rw [← Complex.ofReal_pow] at h3
  exact_mod_cast h3

/-- **Step 4.** The Bernoulli face mass of a tensor-product input is `(1 - θ + θ b)^n`. -/
theorem faceGowersMass_tensorInput (n r : ℕ) (hr : 1 ≤ r) (θ : ℝ) (q : ZMod p → ℂ)
    (hq : ∀ y, ‖q y‖ = 1) :
    faceGowersMass p n r θ (tensorInput n q) = (1 - θ + θ * gowersNorm r q ^ (2 ^ r)) ^ n := by
  have hS : ∀ S : Finset (Fin n),
      (𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p,
        gowersNorm r (faceRestrict S z (tensorInput n q)) ^ (2 ^ r))
        = (gowersNorm r q ^ (2 ^ r)) ^ S.card := fun S => by
    simp_rw [gowersNorm_face_tensor_pow r hr S _ q hq]
    exact Finset.expect_const Finset.univ_nonempty _
  unfold faceGowersMass bernoulliMaskExpect
  simp_rw [hS]
  have := Finset.sum_pow_mul_eq_add_pow (θ * gowersNorm r q ^ (2 ^ r)) (1 - θ)
    (Finset.univ : Finset (Fin n))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  rw [add_comm, ← this]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_pow]
  ring

end RestrictedAP.Obstruction
