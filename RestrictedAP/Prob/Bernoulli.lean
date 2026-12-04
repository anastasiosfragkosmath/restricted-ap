module

public import RestrictedAP.Frozen.BernoulliMaskExpect

/-!
# Basic facts about Bernoulli mask expectations

Total mass, linearity, monotonicity and the product formula for `bernoulliMaskExpect`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

variable {n : ℕ} {θ : ℝ}

/-- Unfolding lemma for `bernoulliMaskExpect`. -/
theorem bernoulliMaskExpect_def (n : ℕ) (θ : ℝ) (F : Finset (Fin n) → ℝ) :
    bernoulliMaskExpect n θ F =
      ∑ S : Finset (Fin n), θ ^ S.card * (1 - θ) ^ (n - S.card) * F S := rfl

/-- The product formula: `𝔼 b^{|S|} = (1 - θ + θ b)^n`. -/
theorem bernoulliMaskExpect_pow_card (n : ℕ) (θ b : ℝ) :
    bernoulliMaskExpect n θ (fun S => b ^ S.card) = (1 - θ + θ * b) ^ n := by
  have h := Finset.sum_pow_mul_eq_add_pow (θ * b) (1 - θ) (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [add_comm (1 - θ) (θ * b), ← h, bernoulliMaskExpect_def]
  rw [← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [mul_pow]; ring

/-- Total mass of the Bernoulli law is `1`. -/
theorem bernoulliMaskExpect_one (n : ℕ) (θ : ℝ) :
    bernoulliMaskExpect n θ (fun _ => 1) = 1 := by
  have := bernoulliMaskExpect_pow_card n θ 1
  simpa using this

/-- Linearity: addition. -/
theorem bernoulliMaskExpect_add (n : ℕ) (θ : ℝ) (F G : Finset (Fin n) → ℝ) :
    bernoulliMaskExpect n θ (fun S => F S + G S) =
      bernoulliMaskExpect n θ F + bernoulliMaskExpect n θ G := by
  simp only [bernoulliMaskExpect_def, mul_add, Finset.sum_add_distrib]

/-- Linearity: scalar multiplication. -/
theorem bernoulliMaskExpect_const_mul (n : ℕ) (θ c : ℝ) (F : Finset (Fin n) → ℝ) :
    bernoulliMaskExpect n θ (fun S => c * F S) = c * bernoulliMaskExpect n θ F := by
  simp only [bernoulliMaskExpect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Linearity: subtraction. -/
theorem bernoulliMaskExpect_sub (n : ℕ) (θ : ℝ) (F G : Finset (Fin n) → ℝ) :
    bernoulliMaskExpect n θ (fun S => F S - G S) =
      bernoulliMaskExpect n θ F - bernoulliMaskExpect n θ G := by
  simp only [bernoulliMaskExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Monotonicity in the integrand, for `0 ≤ θ ≤ 1`. -/
theorem bernoulliMaskExpect_mono (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F G : Finset (Fin n) → ℝ}
    (h : ∀ S, F S ≤ G S) : bernoulliMaskExpect n θ F ≤ bernoulliMaskExpect n θ G := by
  refine Finset.sum_le_sum fun S _ => ?_
  have : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  exact mul_le_mul_of_nonneg_left (h S) (by positivity)

/-- Nonnegativity of the expectation of a nonnegative function. -/
theorem bernoulliMaskExpect_nonneg (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F : Finset (Fin n) → ℝ}
    (h : ∀ S, 0 ≤ F S) : 0 ≤ bernoulliMaskExpect n θ F := by
  have := bernoulliMaskExpect_mono hθ0 hθ1 (F := fun _ => 0) h
  simpa [bernoulliMaskExpect_def] using this

end RestrictedAP
