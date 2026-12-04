module

public import RestrictedAP.Conversion.Common
import RestrictedAP.Conversion.Iterates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-height tower inverse bounds: from the stopping bound to density bounds

Abstract form of Proposition 6.6 (`prop:conv-tower`, source lines 1877-1928) together with
the absorption of the thresholds (Proposition 6.1, Step 4).  The threshold on `n` and the
constants `C, c` depend only on the data `σ, κ, H, C₁, C₂`, never on `α`.
-/

@[expose] public section

namespace RestrictedAP

open Filter

variable {S : Set (ℕ × ℝ)} {B Δ : ℝ → ℝ} {σ κ : ℝ}

/-- Absorption of constants in the tower case (`H ≥ 1`): if `x < T P + (q + L)`, `T ≤ 1/Δ + 1`
and `(exp^[H] (C₂ α^(-C₂)))⁻¹ ≤ Δ`, then `x < D exp^[H] (max C₂ 1 * α^(-max C₂ 1))`,
`D = 2P + |q| + 2`. -/
theorem lt_mul_exp_iterate_of_tower {x T P q α Δα C₂ : ℝ} {H : ℕ} (hH : 1 ≤ H) (hα : 0 < α)
    (hα1 : α ≤ 1) (hP : 0 ≤ P) (hT : T ≤ 1 / Δα + 1)
    (hΔ : (Real.exp^[H] (C₂ * α ^ (-C₂)))⁻¹ ≤ Δα)
    (hx : x < T * P + (q + Real.log (2 / α))) :
    x < (2 * P + |q| + 2) *
      Real.exp^[H] (max C₂ 1 * α ^ (-max C₂ 1)) := by
  obtain ⟨g, rfl⟩ : ∃ g, H = g + 1 := ⟨H - 1, by omega⟩
  set C := max C₂ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC2 : C₂ ≤ C := le_max_left _ _
  have hαC : 1 ≤ α ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)
  have hαC' : 0 < α ^ (-C) := by linarith
  set y := C * α ^ (-C) with hy
  have hy0 : 0 ≤ y := by positivity
  set F := Real.exp^[g + 1] y with hF
  have hF1 : 1 ≤ F := by linarith [add_one_le_exp_iterate_succ g y]
  have hyF : y ≤ F := le_exp_iterate _ y
  -- monotonicity of the exponent
  have hmono : C₂ * α ^ (-C₂) ≤ y := by
    by_cases hC0 : C₂ ≤ 0
    · have : C₂ * α ^ (-C₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hα.le _)
      linarith
    · have hC0' : 0 < C₂ := not_le.mp hC0
      have : α ^ (-C₂) ≤ α ^ (-C) :=
        Real.rpow_le_rpow_of_exponent_ge hα hα1 (by linarith)
      exact mul_le_mul hC2 this (Real.rpow_nonneg hα.le _) (by linarith)
  have hFmono : Real.exp^[g + 1] (C₂ * α ^ (-C₂)) ≤ F :=
    (Real.exp_monotone.iterate (g + 1)) hmono
  have hFpos : 0 < Real.exp^[g + 1] (C₂ * α ^ (-C₂)) := by
    rw [Function.iterate_succ_apply']; exact Real.exp_pos _
  have hinv : 1 / Δα ≤ F := by
    have hΔpos : 0 < Δα := lt_of_lt_of_le (inv_pos.2 hFpos) hΔ
    calc 1 / Δα ≤ 1 / (Real.exp^[g + 1] (C₂ * α ^ (-C₂)))⁻¹ :=
          one_div_le_one_div_of_le (inv_pos.2 hFpos) hΔ
      _ = Real.exp^[g + 1] (C₂ * α ^ (-C₂)) := by rw [one_div, inv_inv]
      _ ≤ F := hFmono
  have hTF : T ≤ 2 * F := by linarith
  have hLF : Real.log (2 / α) ≤ 2 * F := by
    have h1 : 1 / α ≤ y := by
      have e : 1 / α = α ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      have : α ^ (-1 : ℝ) ≤ α ^ (-C) := Real.rpow_le_rpow_of_exponent_ge hα hα1 (by linarith)
      rw [e]
      calc α ^ (-1 : ℝ) ≤ α ^ (-C) := this
        _ ≤ y := le_mul_of_one_le_left hαC'.le hC1
    have h2 : Real.log (1 / α) ≤ 1 / α := Real.log_le_self (by positivity)
    have h3 : Real.log (2 / α) = Real.log 2 + Real.log (1 / α) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    linarith
  have hq : q ≤ |q| * F := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hF1)
  have h3 : T * P ≤ 2 * F * P := mul_le_mul_of_nonneg_right hTF hP
  have h4 : (2 * P + |q| + 2) * F = 2 * F * P + |q| * F + 2 * F := by ring
  linarith

private theorem iterate_log_log (j : ℕ) (x : ℝ) :
    Real.log^[j] (Real.log (Real.log x)) = Real.log^[j + 2] x := by
  rw [Function.iterate_add_apply]; rfl

private theorem iterate_log_one (j : ℕ) (x : ℝ) :
    Real.log^[j] (Real.log x) = Real.log^[j + 1] x := by
  rw [Function.iterate_add_apply]; rfl

/-- Inversion for the tower case: `x < D exp^[H](C α^(-C))` with the first `H` iterated
logarithms of `x` positive gives `α ≤ C' (log^[H] x)^(-1/C)`, where `C'` depends only on
`H, C, D`. -/
theorem le_of_lt_mul_exp_iterate {H : ℕ} (hH : 1 ≤ H) {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ x α : ℝ, 0 < α → α ≤ 1 → (∀ j ≤ H, 0 < Real.log^[j] x) →
      x < D * Real.exp^[H] (C * α ^ (-C)) →
      α ≤ (C + s) ^ (1 / C) * (Real.log^[H] x) ^ (-(1 / C)) := by
  obtain ⟨s, hs, hsh⟩ := mul_exp_iterate_le H hH D hD
  refine ⟨s, hs, fun x α hα hα1 hpos hx => ?_⟩
  have hαC : 1 ≤ α ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)
  have hy0 : 0 ≤ C * α ^ (-C) := by positivity
  have h1 : x < Real.exp^[H] (C * α ^ (-C) + s) := lt_of_lt_of_le hx (hsh _ hy0)
  have h2 := iterate_log_lt_of_lt_exp_iterate H x _ hpos h1
  have h3 : C * α ^ (-C) + s ≤ (C + s) * α ^ (-C) := by nlinarith
  exact le_of_lt_mul_rpow_neg (by linarith) (by linarith) hα (hpos H le_rfl) (lt_of_lt_of_le h2 h3)

/-- Proposition 6.6 with Step 4 of Proposition 6.1, case `0 < κ < 1`: with
`Δ u ≥ (exp^[H] (C₂ u^(-C₂)))⁻¹` and `B u ≤ C₁ log (2/u)`, for `n` large (independently of `α`),
`α ≤ C (log^[H+2] n)^(-c)`. -/
theorem tower_density_bound_of_kappa_lt_one (h : IterationHyp S B Δ σ κ) (hκ : κ < 1)
    {H : ℕ} (hH : 1 ≤ H) {C₂ C₁ : ℝ}
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → (Real.exp^[H] (C₂ * u ^ (-C₂)))⁻¹ ≤ Δ u)
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, (n, α) ∈ S → 0 < α →
      α ≤ C * (Real.log^[H + 2] (n : ℝ)) ^ (-c) := by
  have hP : 0 ≤ Real.log (1 / κ) := log_one_div_nonneg h.2.2.1 hκ.le
  set P := Real.log (1 / κ) with hPdef
  set q := Real.log (C₁ / σ ^ (1 / (1 - κ))) with hq
  set D := 2 * P + |q| + 2 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg q; linarith
  set C := max C₂ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨s, hs, hmain⟩ := le_of_lt_mul_exp_iterate hH hC1 hD1
  refine ⟨(C + s) ^ (1 / C), 1 / C, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_log_iterate_pos (H + 2), eventually_ge_atTop 3] with n hn hn3 α hS hα
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hS
  have hDα := (h.2.2.2.2.2.2.2 α hα hα1).1
  have hbound := loglog_lt_absorbed h hκ hB hS hα hn3
  have hceil := ceil_le_add_one (x := 1 / Δ α) (by positivity)
  have hlt := lt_mul_exp_iterate_of_tower hH hα hα1 hP hceil (hΔ α hα hα1) hbound
  have := hmain (Real.log (Real.log n)) α hα hα1 (fun j hj => by
    rw [iterate_log_log]; exact hn _ (by omega)) hlt
  rwa [iterate_log_log] at this

/-- Proposition 6.6 with Step 4 of Proposition 6.1, case `κ = 1`: for `n` large (independently of
`α`), `α ≤ C (log^[H+1] n)^(-c)`. -/
theorem tower_density_bound_of_kappa_eq_one (h : IterationHyp S B Δ σ κ) (hκ : κ = 1)
    {H : ℕ} (hH : 1 ≤ H) {C₂ C₁ : ℝ}
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → (Real.exp^[H] (C₂ * u ^ (-C₂)))⁻¹ ≤ Δ u)
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, (n, α) ∈ S → 0 < α →
      α ≤ C * (Real.log^[H + 1] (n : ℝ)) ^ (-c) := by
  have hP : 0 ≤ Real.log (1 / σ) := log_one_div_nonneg h.1 h.2.1.le
  set P := Real.log (1 / σ) with hPdef
  set q := Real.log C₁ with hq
  set D := 2 * P + |q| + 2 with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg q; linarith
  set C := max C₂ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨s, hs, hmain⟩ := le_of_lt_mul_exp_iterate hH hC1 hD1
  refine ⟨(C + s) ^ (1 / C), 1 / C, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_log_iterate_pos (H + 1), eventually_ge_atTop 2] with n hn hn2 α hS hα
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hS
  have hDα := (h.2.2.2.2.2.2.2 α hα hα1).1
  have hbound := log_lt_absorbed h hκ hB hS hα (by omega)
  have hceil := ceil_le_add_one (x := 1 / Δ α) (by positivity)
  have hlt := lt_mul_exp_iterate_of_tower hH hα hα1 hP hceil (hΔ α hα hα1) hbound
  have := hmain (Real.log n) α hα hα1 (fun j hj => by
    rw [iterate_log_one]; exact hn _ (by omega)) hlt
  rwa [iterate_log_one] at this

end RestrictedAP
