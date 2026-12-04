module

public import RestrictedAP.Iteration.Basic
public import RestrictedAP.Iteration.Count
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum

/-!
# Refined count of updates (Proposition 6.2, Steps 1-4, abstract form)

If the increment satisfies `Δ u ≥ c u ^ K` on `(0, 1]` with `c > 0`, `K > 1`, the number `T`
of consecutive admissible updates that can occur from density `α` is at most
`refinedConst c K * α ^ (1 - K)`, and the stopping bounds of Proposition 6.1 hold with a count
`T ≤ (refinedConst c K + 1) * α ^ (1 - K)`.
-/

@[expose] public section

namespace RestrictedAP

variable {S : Set (ℕ × ℝ)} {B Δ : ℝ → ℝ} {σ κ : ℝ} {n : ℕ} {α : ℝ} {t : ℕ}
  {m : ℕ → ℕ} {β : ℕ → ℝ}

/-- The explicit constant of the refined count (Proposition 6.2, Step 3):
`C₀(c, K) = 1 + 1/((K-1) log 2) + c⁻¹/(1 - 2^(1-K))`. -/
noncomputable def refinedConst (c K : ℝ) : ℝ :=
  1 + 1 / ((K - 1) * Real.log 2) + c⁻¹ / (1 - (2 : ℝ) ^ (1 - K))

/-- The dyadic sum is bounded by `C₀ α^(1-K)` (Steps 1-3 of Proposition 6.2). -/
theorem dyadic_sum_le {c K α : ℝ} (hc : 0 < c) (hK : 1 < K) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ L : ℕ, 1 < 2 ^ (L + 1) * α ∧
      ∑ i ∈ Finset.range (L + 1), (1 + c⁻¹ * (2 ^ i * α) ^ (1 - K)) ≤
        refinedConst c K * α ^ (1 - K) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < K - 1 := by linarith
  have hA1 : 1 ≤ α ^ (1 - K) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)
  have hApos : 0 < α ^ (1 - K) := Real.rpow_pos_of_pos hα _
  refine ⟨⌊Real.logb 2 (1 / α)⌋₊, ?_, ?_⟩
  · have h1 : Real.logb 2 (1 / α) < (⌊Real.logb 2 (1 / α)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : 1 / α < (2 : ℝ) ^ ((⌊Real.logb 2 (1 / α)⌋₊ : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp h1
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast] at h2
    rw [div_lt_iff₀ hα] at h2
    linarith
  · set L := ⌊Real.logb 2 (1 / α)⌋₊ with hL
    set r : ℝ := (2 : ℝ) ^ (1 - K) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ i : ℕ, (2 ^ i * α : ℝ) ^ (1 - K) = r ^ i * α ^ (1 - K) := by
      intro i
      have h2i : ((2 : ℝ) ^ i) ^ (1 - K) = (2 ^ (1 - K)) ^ i := by
        rw [← Real.rpow_natCast 2 i, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [Real.mul_rpow (by positivity) hα.le, h2i]
    simp only [hterm]
    have hgeom : ∑ i ∈ Finset.range (L + 1), r ^ i ≤ 1 / (1 - r) := by
      have := mul_neg_geom_sum r (L + 1)
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_pos hr0 (L + 1), mul_comm (∑ i ∈ Finset.range (L + 1), r ^ i) (1 - r)]
    have hL1 : (L : ℝ) ≤ α ^ (1 - K) / ((K - 1) * Real.log 2) := by
      have h0 : (L : ℝ) ≤ Real.logb 2 (1 / α) := Nat.floor_le (Real.logb_nonneg (by norm_num)
        (by rw [le_div_iff₀ hα]; linarith))
      have h1 : Real.log (1 / α) ≤ (1 / α) ^ (K - 1) / (K - 1) :=
        Real.log_le_rpow_div (by positivity) hK0
      have h2 : (1 / α) ^ (K - 1) = α ^ (1 - K) := by
        rw [one_div, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]; congr 1; ring
      rw [Real.logb] at h0
      refine h0.trans ?_
      rw [h2] at h1
      calc Real.log (1 / α) / Real.log 2 ≤ α ^ (1 - K) / (K - 1) / Real.log 2 := by gcongr
        _ = _ := by rw [div_div]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    unfold refinedConst
    have hg2 : c⁻¹ * ((∑ i ∈ Finset.range (L + 1), r ^ i) * α ^ (1 - K)) ≤
        c⁻¹ / (1 - r) * α ^ (1 - K) := by
      rw [div_eq_mul_one_div, mul_assoc]
      gcongr
    have hD : (L : ℝ) ≤ 1 / ((K - 1) * Real.log 2) * α ^ (1 - K) := by
      rw [one_div_mul_eq_div]; exact hL1
    have : ((L : ℝ) + 1) ≤ (1 + 1 / ((K - 1) * Real.log 2)) * α ^ (1 - K) := by
      nlinarith
    have e : (1 + 1 / ((K - 1) * Real.log 2) + c⁻¹ / (1 - r)) * α ^ (1 - K) =
        (1 + 1 / ((K - 1) * Real.log 2)) * α ^ (1 - K) + c⁻¹ / (1 - r) * α ^ (1 - K) := by ring
    rw [e]
    push_cast
    linarith

/-- Proposition 6.2, Steps 1-3: under `Δ u ≥ c u^K` on `(0,1]` (`c > 0`, `K > 1`), a chain of
`t` admissible updates from `(n, α) ∈ S` has `t ≤ refinedConst c K * α^(1-K)`. -/
theorem IsIterChain.length_le (h : IterationHyp S B Δ σ κ) {c K : ℝ} (hc : 0 < c) (hK : 1 < K)
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → c * u ^ K ≤ Δ u) (hα : 0 < α)
    (hch : IsIterChain S B Δ σ κ n α t m β) :
    (t : ℝ) ≤ refinedConst c K * α ^ (1 - K) := by
  have hdens := hch.density_ge h hα
  have hS1 := h.2.2.2.2.1
  have hα1 : α ≤ 1 := by
    have := hS1 _ (hch.2.2.1 0 (Nat.zero_le _))
    simpa [hch.2.1] using this
  obtain ⟨L, hL, hsum⟩ := dyadic_sum_le hc hK hα hα1
  refine le_trans ?_ hsum
  have hβ1 : ∀ j ≤ t, β j ≤ 1 := fun j hj => hS1 _ (hch.2.2.1 j hj)
  refine count_le_dyadic hc (by linarith) L α t β hα hL ?_ hβ1 (by simp [hch.2.1])
  intro j hj
  have hj1 := (hdens j hj.le).1
  have := (hch.2.2.2 j hj).2.2
  have h2 := hΔ (β j) (lt_of_lt_of_le hα hj1) (hβ1 j hj.le)
  linarith

/-- Proposition 6.2, Step 3: there is a count `T ≤ (C₀ + 1) α^(1-K)` of updates that cannot all
be admissible. -/
theorem refined_iteration_count (h : IterationHyp S B Δ σ κ) {c K : ℝ} (hc : 0 < c) (hK : 1 < K)
    (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → c * u ^ K ≤ Δ u) (hn : (n, α) ∈ S) (hα : 0 < α) :
    ∃ T : ℕ, (T : ℝ) ≤ (refinedConst c K + 1) * α ^ (1 - K) ∧
      ¬ ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α T m β := by
  have hα1 : α ≤ 1 := by
    have := h.2.2.2.2.1 _ hn
    simpa using this
  have hA1 : 1 ≤ α ^ (1 - K) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)
  refine ⟨⌊refinedConst c K * α ^ (1 - K)⌋₊ + 1, ?_, ?_⟩
  · push_cast
    have := Nat.floor_le (a := refinedConst c K * α ^ (1 - K)) (by
      have : 0 ≤ refinedConst c K := by
        unfold refinedConst
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hr1 : (2 : ℝ) ^ (1 - K) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (by linarith)
        have : 0 < 1 - (2 : ℝ) ^ (1 - K) := by linarith
        have : 0 < (K - 1) * Real.log 2 := mul_pos (by linarith) hl2
        positivity
      positivity)
    nlinarith
  · rintro ⟨m, β, hch⟩
    have h1 := hch.length_le h hc hK hΔ hα
    push_cast at h1
    have := Nat.lt_floor_add_one (refinedConst c K * α ^ (1 - K))
    linarith

/-- Proposition 6.2, Step 4 (`0 < κ < 1`): with `Δ u ≥ c u^K`, for `n ≥ 3`,
`log log n < T log(1/κ) + log log (B α / a)` for some `T ≤ (C₀ + 1) α^(1-K)`. -/
theorem refined_loglog_bound (h : IterationHyp S B Δ σ κ) (hκ : κ < 1) {c K : ℝ} (hc : 0 < c)
    (hK : 1 < K) (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → c * u ^ K ≤ Δ u) (hn : (n, α) ∈ S)
    (hα : 0 < α) (hn3 : 3 ≤ n) :
    ∃ T : ℕ, (T : ℝ) ≤ (refinedConst c K + 1) * α ^ (1 - K) ∧
      Real.log (Real.log n) <
        T * Real.log (1 / κ) + Real.log (Real.log (B α / σ ^ (1 / (1 - κ)))) := by
  obtain ⟨T, hT, hno⟩ := refined_iteration_count h hc hK hΔ hn hα
  exact ⟨T, hT, iteration_loglog_of_no_chain h hκ hn hα hn3 T hno⟩

/-- Proposition 6.2, Step 4 (`κ = 1`): with `Δ u ≥ c u^K`, for `n ≥ 1`,
`log n < T log(1/σ) + log (B α)` for some `T ≤ (C₀ + 1) α^(1-K)`. -/
theorem refined_log_bound (h : IterationHyp S B Δ σ κ) (hκ : κ = 1) {c K : ℝ} (hc : 0 < c)
    (hK : 1 < K) (hΔ : ∀ u : ℝ, 0 < u → u ≤ 1 → c * u ^ K ≤ Δ u) (hn : (n, α) ∈ S)
    (hα : 0 < α) (hn1 : 1 ≤ n) :
    ∃ T : ℕ, (T : ℝ) ≤ (refinedConst c K + 1) * α ^ (1 - K) ∧
      Real.log n < T * Real.log (1 / σ) + Real.log (B α) := by
  obtain ⟨T, hT, hno⟩ := refined_iteration_count h hc hK hΔ hn hα
  exact ⟨T, hT, iteration_log_of_no_chain h hκ hn hα hn1 T hno⟩

end RestrictedAP
