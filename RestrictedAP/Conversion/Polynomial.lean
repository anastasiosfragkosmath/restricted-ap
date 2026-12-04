module

public import RestrictedAP.Conversion.Common
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial inverse bounds: from the refined iteration count to density bounds

Abstract form of Proposition 6.3 (`prop:conv-poly`, source lines 1774-1810) together with
the absorption of the thresholds (Proposition 6.1, Step 4).  The constant `C` below depends only
on `σ, κ, c, K, C₁`, never on `n` or `α`.
-/

@[expose] public section

namespace RestrictedAP

variable {S : Set (ℕ × ℝ)} {B Δ : ℝ → ℝ} {σ κ : ℝ}

/-- Proposition 6.3, case `κ = 1`: if `Δ u ≥ c u^K` and `B u ≤ C₁ log (2/u)` on `(0, 1]`, then
every `(n, α) ∈ S` with `0 < α` and `n ≥ 2` has `α ≤ C (log n)^(-(1/(K-1)))`. -/
theorem polynomial_density_bound_of_kappa_eq_one (h : IterationHyp S B Δ σ κ) (hκ : κ = 1)
    {c K C₁ : ℝ} (hc : 0 < c) (hK : 1 < K)
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → c * u ^ K ≤ Δ u)
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u)) :
    ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), (n, α) ∈ S → 0 < α → 2 ≤ n →
      α ≤ C * (Real.log n) ^ (-(1 / (K - 1))) := by
  have hK0 : 0 < K - 1 := by linarith
  have hP : 0 ≤ Real.log (1 / σ) := log_one_div_nonneg h.1 h.2.1.le
  set P := Real.log (1 / σ) with hPdef
  set R := refinedConst c K + 1 with hR
  set D := |R| * P + |Real.log C₁| + Real.log 2 + 1 / (K - 1) + 1 with hD
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDpos : 0 < D := by
    have : 0 ≤ |R| * P := mul_nonneg (abs_nonneg _) hP
    have : 0 < 1 / (K - 1) := by positivity
    have := abs_nonneg (Real.log C₁)
    linarith
  refine ⟨D ^ (1 / (K - 1)), ?_⟩
  intro n α hn hα hn2
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hn
  obtain ⟨T, hT, hlog⟩ := refined_log_bound h hκ hc hK hΔ hn hα (by omega)
  have hB1 : 1 ≤ B α := (h.2.2.2.2.2.2.2 α hα hα1).2
  have hb := log_le_log_add_log_two_div hα hα1 hB1 (hB α hα hα1)
  have hL := log_two_div_le_rpow hα hK
  set E := α ^ (1 - K) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)
  have h1 : (T : ℝ) * P ≤ |R| * E * P :=
    mul_le_mul_of_nonneg_right (hT.trans (mul_le_mul_of_nonneg_right (le_abs_self R)
      (by linarith))) hP
  have h2 : Real.log C₁ ≤ |Real.log C₁| * E :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hE1)
  have h3 : Real.log 2 ≤ Real.log 2 * E := le_mul_of_one_le_right hl2.le hE1
  have h4 : E / (K - 1) = 1 / (K - 1) * E := by ring
  have h5 : D * E = |R| * P * E + |Real.log C₁| * E + Real.log 2 * E + 1 / (K - 1) * E + E := by
    rw [hD]; ring
  have hlt : Real.log n < D * E := by nlinarith
  have hn0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact le_of_lt_mul_rpow_one_sub hK hDpos hα hn0 hlt

/-- Proposition 6.3, case `0 < κ < 1`: for every `(n, α) ∈ S` with `0 < α` and `n ≥ 3`,
`α ≤ C (log log n)^(-(1/(K-1)))`. -/
theorem polynomial_density_bound_of_kappa_lt_one (h : IterationHyp S B Δ σ κ) (hκ : κ < 1)
    {c K C₁ : ℝ} (hc : 0 < c) (hK : 1 < K)
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → c * u ^ K ≤ Δ u)
    (hB : ∀ u : ℝ, 0 < u → u ≤ 1 → B u ≤ C₁ * Real.log (2 / u)) :
    ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), (n, α) ∈ S → 0 < α → 3 ≤ n →
      α ≤ C * (Real.log (Real.log n)) ^ (-(1 / (K - 1))) := by
  have hK0 : 0 < K - 1 := by linarith
  have hP : 0 ≤ Real.log (1 / κ) := log_one_div_nonneg h.2.2.1 hκ.le
  set P := Real.log (1 / κ) with hPdef
  set R := refinedConst c K + 1 with hR
  set q := Real.log (C₁ / σ ^ (1 / (1 - κ))) with hq
  set D := |R| * P + |q| + Real.log 2 + 1 / (K - 1) + 1 with hD
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDpos : 0 < D := by
    have : 0 ≤ |R| * P := mul_nonneg (abs_nonneg _) hP
    have : 0 < 1 / (K - 1) := by positivity
    have := abs_nonneg q
    linarith
  refine ⟨D ^ (1 / (K - 1)), ?_⟩
  intro n α hn hα hn3
  have hα1 : α ≤ 1 := by simpa using h.2.2.2.2.1 _ hn
  obtain ⟨T, hT, hlog⟩ := refined_loglog_bound h hκ hc hK hΔ hn hα hn3
  have hB1 : 1 ≤ B α := (h.2.2.2.2.2.2.2 α hα hα1).2
  have hk : 0 < 1 - κ := by linarith
  have ha0 : 0 < σ ^ (1 / (1 - κ)) := Real.rpow_pos_of_pos h.1 _
  have ha1 : σ ^ (1 / (1 - κ)) < 1 := Real.rpow_lt_one h.1.le h.2.1 (by positivity)
  have hb := loglog_div_le hα hα1 ha0 ha1 hB1 (hB α hα hα1)
  have hL := log_two_div_le_rpow hα hK
  set E := α ^ (1 - K) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)
  have h1 : (T : ℝ) * P ≤ |R| * E * P :=
    mul_le_mul_of_nonneg_right (hT.trans (mul_le_mul_of_nonneg_right (le_abs_self R)
      (by linarith))) hP
  have h2 : q ≤ |q| * E := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hE1)
  have h3 : Real.log 2 ≤ Real.log 2 * E := le_mul_of_one_le_right hl2.le hE1
  have h4 : E / (K - 1) = 1 / (K - 1) * E := by ring
  have h5 : D * E = |R| * P * E + |q| * E + Real.log 2 * E + 1 / (K - 1) * E + E := by
    rw [hD]; ring
  have hlt : Real.log (Real.log n) < D * E := by nlinarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : 0 < Real.log (Real.log n) := by
    apply Real.log_pos
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h3 : (3:ℝ) ≤ n := hn3'
    have : Real.exp 1 < n := by linarith
    rwa [Real.lt_log_iff_exp_lt (by linarith)]
  exact le_of_lt_mul_rpow_one_sub hK hDpos hα hn0 hlt

end RestrictedAP
