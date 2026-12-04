module

public import RestrictedAP.Conversion.Common
import RestrictedAP.Conversion.Iterates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quasipolynomial inverse bounds: from the stopping bound to density bounds

Abstract form of Proposition 6.5 (`prop:conv-quasi`, source lines 1825-1876) together with
the absorption of the thresholds (Proposition 6.1, Step 4).  The threshold on `n` and the
constants `C, c` depend only on the data `σ, κ, A, C₁, C₂`, never on `α`.
-/

@[expose] public section

namespace RestrictedAP

open Filter

variable {S : Set (ℕ × ℝ)} {B Δ : ℝ → ℝ} {σ κ : ℝ}

/-- Inversion step: `x < D exp(C₂ L^A)` with `L = log (2/α)` and `log x ≥ 2 log D` gives
`α ≤ 2 exp(-(2C₂)^(-1/A) (log x)^(1/A))`. -/
theorem le_two_mul_exp_of_lt_mul_exp {A C₂ D x α : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C₂) (hD : 1 ≤ D)
    (hα : 0 < α) (hα1 : α ≤ 1) (hx : 0 < x)
    (hxD : x < D * Real.exp (C₂ * Real.log (2 / α) ^ A)) (hlog : 2 * Real.log D ≤ Real.log x) :
    α ≤ 2 * Real.exp (-((1 / (2 * C₂)) ^ (1 / A) * (Real.log x) ^ (1 / A))) := by
  have hL := log_two_div_pos hα hα1
  have hA0 : 0 < A := by linarith
  have hlD := Real.log_nonneg hD
  have h1 : Real.log x < Real.log D + C₂ * Real.log (2 / α) ^ A := by
    have := Real.log_lt_log hx hxD
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have hlx : 0 ≤ Real.log x := by linarith
  have h2 : Real.log x / (2 * C₂) < Real.log (2 / α) ^ A := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.rpow_nonneg hL.le A]
  have h3 : (Real.log x / (2 * C₂)) ^ (1 / A) < Real.log (2 / α) := by
    calc (Real.log x / (2 * C₂)) ^ (1 / A) < (Real.log (2 / α) ^ A) ^ (1 / A) :=
          Real.rpow_lt_rpow (by positivity) h2 (by positivity)
      _ = Real.log (2 / α) := by
          rw [one_div, Real.rpow_rpow_inv hL.le hA0.ne']
  have h4 : (Real.log x / (2 * C₂)) ^ (1 / A) =
      (1 / (2 * C₂)) ^ (1 / A) * (Real.log x) ^ (1 / A) := by
    rw [← Real.mul_rpow (by positivity) hlx]; congr 1; ring
  rw [h4] at h3
  have h5 : α = 2 * (Real.exp (Real.log (2 / α)))⁻¹ := by
    rw [Real.exp_log (by positivity)]; field_simp
  rw [h5]
  have : (Real.exp (Real.log (2 / α)))⁻¹ ≤
      Real.exp (-((1 / (2 * C₂)) ^ (1 / A) * (Real.log x) ^ (1 / A))) := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  linarith

/-- Absorption of constants in the quasipolynomial case: if `x < T P + (q + L)`,
`T ≤ 1/Δ + 1`, `exp(-(C₂ L^A)) ≤ Δ`, `A ≥ 1`, then `x < D exp(max C₂ 1 * L^A)`
with `D = 2P + |q| + 2`. -/
theorem lt_mul_exp_of_quasi {x T P q α Δα A C₂ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hA : 1 ≤ A)
    (hP : 0 ≤ P) (hT : T ≤ 1 / Δα + 1)
    (hΔ : Real.exp (-(C₂ * Real.log (2 / α) ^ A)) ≤ Δα)
    (hx : x < T * P + (q + Real.log (2 / α))) :
    x < (2 * P + |q| + 2) * Real.exp (max C₂ 1 * Real.log (2 / α) ^ A) := by
  have hL := log_two_div_pos hα hα1
  set L := Real.log (2 / α) with hLdef
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  set t := max C₂ 1 * L ^ A with ht
  have ht1 : L ^ A ≤ t := le_mul_of_one_le_left hLA.le (le_max_right _ _)
  have ht2 : C₂ * L ^ A ≤ t := mul_le_mul_of_nonneg_right (le_max_left _ _) hLA.le
  set E := Real.exp t with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hΔ' : Real.exp (-t) ≤ Δα :=
    le_trans (Real.exp_le_exp.2 (by linarith)) hΔ
  have hinv : 1 / Δα ≤ E := by
    calc 1 / Δα ≤ 1 / Real.exp (-t) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hΔ'
      _ = E := by rw [Real.exp_neg, one_div, inv_inv]
  have hTE : T ≤ 2 * E := by linarith
  have hLE : L ≤ 2 * E := by
    have h1 : L ≤ 1 + L ^ A := by
      by_cases hL1 : L ≤ 1
      · linarith
      · have := Real.self_le_rpow_of_one_le (le_of_lt (not_le.mp hL1)) hA
        linarith
    have h2 : t ≤ E := by have := Real.add_one_le_exp t; linarith
    linarith
  have hq : q ≤ |q| * E := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hE1)
  have h3 : T * P ≤ 2 * E * P := mul_le_mul_of_nonneg_right hTE hP
  have h4 : (2 * P + |q| + 2) * E = 2 * E * P + |q| * E + 2 * E := by ring
  linarith

/-- Proposition 6.5 with Step 4 of Proposition 6.1, case `0 < κ < 1`: for `n` large (independently
of `α`), `α ≤ C exp(-c (log log log n)^(1/A))`. -/
theorem quasipolynomial_density_bound_of_kappa_lt_one (h : IterationHyp S B Δ σ κ) (hκ : κ < 1)
    {A C₂ C₁ : ℝ} (hA : 1 ≤ A)
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → Real.exp (-(C₂ * Real.log (2 / u) ^ A)) ≤ Δ u)
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, (n, α) ∈ S → 0 < α →
      α ≤ C * Real.exp (-(c * (Real.log (Real.log (Real.log n))) ^ (1 / A))) := by
  have hP : 0 ≤ Real.log (1 / κ) := log_one_div_nonneg h.2.2.1 hκ.le
  set P := Real.log (1 / κ) with hPdef
  set q := Real.log (C₁ / σ ^ (1 / (1 - κ))) with hq
  set D := 2 * P + |q| + 2 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg q; linarith
  have hC : 1 ≤ max C₂ 1 := le_max_right _ _
  have hA0 : 0 < A := by linarith
  refine ⟨2, (1 / (2 * max C₂ 1)) ^ (1 / A), by norm_num, by positivity, ?_⟩
  filter_upwards [(tendsto_log_iterate_natCast 3).eventually_ge_atTop (2 * Real.log D),
    eventually_ge_atTop 3] with n hn1 hn3 α hn hα
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hn
  have hDα := (h.2.2.2.2.2.2.2 α hα hα1).1
  have hbound := loglog_lt_absorbed h hκ hB hn hα hn3
  have hceil := ceil_le_add_one (x := 1 / Δ α) (by positivity)
  have hlt := lt_mul_exp_of_quasi hα hα1 hA hP hceil (hΔ α hα hα1) hbound
  have hx := loglog_pos_of_three_le hn3
  have := le_two_mul_exp_of_lt_mul_exp hA hC hD1 hα hα1 hx hlt (by simpa using hn1)
  exact this

/-- Proposition 6.5 with Step 4 of Proposition 6.1, case `κ = 1`: for `n` large (independently of
`α`), `α ≤ C exp(-c (log log n)^(1/A))`. -/
theorem quasipolynomial_density_bound_of_kappa_eq_one (h : IterationHyp S B Δ σ κ) (hκ : κ = 1)
    {A C₂ C₁ : ℝ} (hA : 1 ≤ A)
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → Real.exp (-(C₂ * Real.log (2 / u) ^ A)) ≤ Δ u)
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, (n, α) ∈ S → 0 < α →
      α ≤ C * Real.exp (-(c * (Real.log (Real.log n)) ^ (1 / A))) := by
  have hP : 0 ≤ Real.log (1 / σ) := log_one_div_nonneg h.1 h.2.1.le
  set P := Real.log (1 / σ) with hPdef
  set q := Real.log C₁ with hq
  set D := 2 * P + |q| + 2 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg q; linarith
  have hC : 1 ≤ max C₂ 1 := le_max_right _ _
  have hA0 : 0 < A := by linarith
  refine ⟨2, (1 / (2 * max C₂ 1)) ^ (1 / A), by norm_num, by positivity, ?_⟩
  filter_upwards [(tendsto_log_iterate_natCast 2).eventually_ge_atTop (2 * Real.log D),
    eventually_ge_atTop 2] with n hn1 hn2 α hn hα
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hn
  have hDα := (h.2.2.2.2.2.2.2 α hα hα1).1
  have hbound := log_lt_absorbed h hκ hB hn hα (by omega)
  have hceil := ceil_le_add_one (x := 1 / Δ α) (by positivity)
  have hlt := lt_mul_exp_of_quasi hα hα1 hA hP hceil (hΔ α hα hα1) hbound
  have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact le_two_mul_exp_of_lt_mul_exp hA hC hD1 hα hα1 hx hlt (by simpa using hn1)

end RestrictedAP
