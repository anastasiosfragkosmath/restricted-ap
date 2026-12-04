module

public import RestrictedAP.Iteration.Refined
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Common estimates for the density conversion steps (Proposition 6.1, Step 4)

Absorption of the thresholds `B` into the stopping bounds, and elementary inequalities used by
the polynomial, quasipolynomial and tower conversions.
-/

@[expose] public section

namespace RestrictedAP

variable {S : Set (ℕ × ℝ)} {B Δ : ℝ → ℝ} {σ κ : ℝ} {n : ℕ} {α : ℝ}

/-- For `0 < α ≤ 1`, `log (2/α) > 0`. -/
theorem log_two_div_pos {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) : 0 < Real.log (2 / α) := by
  apply Real.log_pos
  rw [lt_div_iff₀ hα]; linarith

/-- Threshold absorption: `1 ≤ b ≤ C₁ log (2/α)` gives `log b ≤ log C₁ + log (2/α)`. -/
theorem log_le_log_add_log_two_div {α b C₁ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hb1 : 1 ≤ b)
    (hb : b ≤ C₁ * Real.log (2 / α)) : Real.log b ≤ Real.log C₁ + Real.log (2 / α) := by
  have hL := log_two_div_pos hα hα1
  have hC : 0 < C₁ := by
    by_contra hC
    replace hC : C₁ ≤ 0 := not_lt.mp hC
    have : C₁ * Real.log (2 / α) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hL.le
    linarith
  calc Real.log b ≤ Real.log (C₁ * Real.log (2 / α)) := Real.log_le_log (by linarith) hb
    _ = Real.log C₁ + Real.log (Real.log (2 / α)) := Real.log_mul hC.ne' hL.ne'
    _ ≤ Real.log C₁ + Real.log (2 / α) := by
      have := Real.log_le_self hL.le
      linarith

/-- Threshold absorption for `log log (b / a)`, `0 < a < 1`. -/
theorem loglog_div_le {α b C₁ a : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a) (ha1 : a < 1)
    (hb1 : 1 ≤ b) (hb : b ≤ C₁ * Real.log (2 / α)) :
    Real.log (Real.log (b / a)) ≤ Real.log (C₁ / a) + Real.log (2 / α) := by
  have hX : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  have h1 : b / a ≤ C₁ / a * Real.log (2 / α) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hb ha.le
  have h2 := log_le_log_add_log_two_div hα hα1 hX h1
  have h3 : Real.log (Real.log (b / a)) ≤ Real.log (b / a) :=
    Real.log_le_self (Real.log_nonneg hX)
  linarith

/-- `log (2/α) ≤ log 2 + α^(1-K)/(K-1)`. -/
theorem log_two_div_le_rpow {α K : ℝ} (hα : 0 < α) (hK : 1 < K) :
    Real.log (2 / α) ≤ Real.log 2 + α ^ (1 - K) / (K - 1) := by
  have hK0 : 0 < K - 1 := by linarith
  have h1 : Real.log (1 / α) ≤ (1 / α) ^ (K - 1) / (K - 1) :=
    Real.log_le_rpow_div (by positivity) hK0
  have h2 : (1 / α) ^ (K - 1) = α ^ (1 - K) := by
    rw [one_div, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]; congr 1; ring
  rw [h2] at h1
  have : Real.log (2 / α) = Real.log 2 + Real.log (1 / α) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  linarith

/-- Inversion of a power bound: `y < D α^(-e)` gives `α ≤ D^(1/e) y^(-(1/e))`. -/
theorem le_of_lt_mul_rpow_neg {D e y α : ℝ} (he : 0 < e) (hD : 0 < D) (hα : 0 < α) (hy : 0 < y)
    (h : y < D * α ^ (-e)) : α ≤ D ^ (1 / e) * y ^ (-(1 / e)) := by
  have hw : 0 < α ^ e := Real.rpow_pos_of_pos hα e
  rw [Real.rpow_neg hα.le] at h
  have h1 : α ^ e < D / y := by
    rw [lt_div_iff₀ hy]
    rw [← div_eq_mul_inv, lt_div_iff₀ hw] at h
    linarith
  have h2 : α = (α ^ e) ^ (1 / e) := by
    rw [← Real.rpow_mul hα.le, mul_one_div_cancel he.ne', Real.rpow_one]
  calc α = (α ^ e) ^ (1 / e) := h2
    _ ≤ (D / y) ^ (1 / e) :=
        Real.rpow_le_rpow hw.le h1.le (by positivity)
    _ = D ^ (1 / e) * y ^ (-(1 / e)) := by
        rw [Real.div_rpow hD.le hy.le, Real.rpow_neg hy.le, div_eq_mul_inv]

/-- Variant of `le_of_lt_mul_rpow_neg` with exponent `1 - K`. -/
theorem le_of_lt_mul_rpow_one_sub {D K y α : ℝ} (hK : 1 < K) (hD : 0 < D) (hα : 0 < α)
    (hy : 0 < y) (h : y < D * α ^ (1 - K)) : α ≤ D ^ (1 / (K - 1)) * y ^ (-(1 / (K - 1))) := by
  have e : 1 - K = -(K - 1) := by ring
  rw [e] at h
  exact le_of_lt_mul_rpow_neg (by linarith) hD hα hy h

/-- Stopping bound with thresholds absorbed, `0 < κ < 1`. -/
theorem loglog_lt_absorbed (h : IterationHyp S B Δ σ κ) (hκ : κ < 1) {C₁ : ℝ}
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u))
    (hn : (n, α) ∈ S) (hα : 0 < α) (hn3 : 3 ≤ n) :
    Real.log (Real.log n) <
      (⌈1 / Δ α⌉₊ : ℕ) * Real.log (1 / κ) +
        (Real.log (C₁ / σ ^ (1 / (1 - κ))) + Real.log (2 / α)) := by
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hn
  have hB1 : 1 ≤ B α := (h.2.2.2.2.2.2.2 α hα hα1).2
  have hσ0 : 0 < σ := h.1
  have hk : 0 < 1 - κ := by linarith
  have ha0 : 0 < σ ^ (1 / (1 - κ)) := Real.rpow_pos_of_pos hσ0 _
  have ha1 : σ ^ (1 / (1 - κ)) < 1 := Real.rpow_lt_one hσ0.le h.2.1 (by positivity)
  have h1 := iteration_loglog_bound h hκ hn hα hn3
  have h2 := loglog_div_le hα hα1 ha0 ha1 hB1 (hB α hα hα1)
  linarith

/-- Stopping bound with thresholds absorbed, `κ = 1`. -/
theorem log_lt_absorbed (h : IterationHyp S B Δ σ κ) (hκ : κ = 1) {C₁ : ℝ}
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u))
    (hn : (n, α) ∈ S) (hα : 0 < α) (hn1 : 1 ≤ n) :
    Real.log n <
      (⌈1 / Δ α⌉₊ : ℕ) * Real.log (1 / σ) + (Real.log C₁ + Real.log (2 / α)) := by
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hn
  have hB1 : 1 ≤ B α := (h.2.2.2.2.2.2.2 α hα hα1).2
  have h1 := iteration_log_bound h hκ hn hα hn1
  have h2 := log_le_log_add_log_two_div hα hα1 hB1 (hB α hα hα1)
  linarith

/-- `log (1/σ) ≥ 0` for `0 < σ < 1`; and similarly for `κ`. -/
theorem log_one_div_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 ≤ Real.log (1 / x) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hx0]; linarith

/-- `⌈1/Δ⌉ ≤ 1/Δ + 1`. -/
theorem ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 :=
  (Nat.ceil_lt_add_one hx).le

/-- `log log n > 0` for `n ≥ 3`. -/
theorem loglog_pos_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 0 < Real.log (Real.log n) := by
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  apply Real.log_pos
  have : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 < n := by linarith
  rwa [Real.lt_log_iff_exp_lt (by linarith)]

end RestrictedAP
