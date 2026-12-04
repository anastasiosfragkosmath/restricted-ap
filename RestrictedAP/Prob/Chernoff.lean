module

public import RestrictedAP.Prob.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 2.6: lower-tail Chernoff bound for Bernoulli masks
-/

@[expose] public section

namespace RestrictedAP

/-- Lemma 2.6 (`≤ μ/2` form), `μ = θ n`. -/
theorem bernoulliMaskExpect_card_le_half_le_exp (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    bernoulliMaskExpect n θ (fun S => if (S.card : ℝ) ≤ θ * n / 2 then 1 else 0) ≤
      Real.exp (-(θ * n) / 8) := by
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.exp (Real.log 2 * (θ * n / 2)) with hc
  have key : ∀ S : Finset (Fin n),
      (if (S.card : ℝ) ≤ θ * n / 2 then (1:ℝ) else 0) ≤ c * (1 / 2 : ℝ) ^ S.card := by
    intro S
    have e : c * (1 / 2 : ℝ) ^ S.card = Real.exp (Real.log 2 * (θ * n / 2 - S.card)) := by
      rw [hc, ← Real.exp_log (show (0:ℝ) < 1/2 by norm_num), ← Real.exp_nat_mul,
        ← Real.exp_add]
      congr 1
      rw [one_div, Real.log_inv]; ring
    rw [e]
    split_ifs with h
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonneg hl2'.le (by linarith))
    · exact (Real.exp_pos _).le
  have step1 := bernoulliMaskExpect_mono hθ0 hθ1 key
  rw [bernoulliMaskExpect_const_mul, bernoulliMaskExpect_pow_card] at step1
  refine step1.trans ?_
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 - θ + θ * (1 / 2)) ^ n ≤ Real.exp (-(θ / 2)) ^ n := by
    apply pow_le_pow_left₀
    · nlinarith
    · have := Real.add_one_le_exp (-(θ / 2)); linarith
  have h2 : Real.exp (-(θ / 2)) ^ n = Real.exp (-(θ * n) / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  calc c * (1 - θ + θ * (1 / 2)) ^ n ≤ c * Real.exp (-(θ * n) / 2) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hc0
    _ = Real.exp (Real.log 2 * (θ * n / 2) + -(θ * n) / 2) := by rw [hc, Real.exp_add]
    _ ≤ Real.exp (-(θ * n) / 8) := by
        apply Real.exp_le_exp.2
        have : 0 ≤ θ * n := mul_nonneg hθ0 hn
        nlinarith

/-- Lemma 2.6 (strict form used in Cor. 3.5 and Prop. 5.1): for `0 ≤ θ ≤ 1`,
`ℙ(|S| < θ n / 2) ≤ exp(-θ n / 8)`. -/
theorem bernoulliMaskExpect_card_lt_half_le_exp (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    bernoulliMaskExpect n θ (fun S => if (S.card : ℝ) < θ * n / 2 then 1 else 0) ≤
      Real.exp (-(θ * n) / 8) := by
  refine le_trans (bernoulliMaskExpect_mono hθ0 hθ1 ?_)
    (bernoulliMaskExpect_card_le_half_le_exp n hθ0 hθ1)
  intro S
  by_cases h : (S.card : ℝ) < θ * n / 2
  · simp [h, h.le]
  · by_cases h' : (S.card : ℝ) ≤ θ * n / 2 <;> simp [h, h']

end RestrictedAP
