module

public import RestrictedAPInverse.Mil26E.DichotomyStep

/-!
# [Mil26] §3: the codimension bound of the step is polynomial
`Rcod_le_poly`: for fixed `p`, `c`, `C_z`, `A_z`, the codimension bound `Rcod p c C_z A_z r'` of `ext_step_domain` is at most
`K (r' + 1)^B` for constants `K, B` (the source's `r^{O(1)}`, with the `log p` of `log (2/η)`, `η = p^{-c (r'+1)^2}`, absorbed
in `K`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Poly

lemma Rcod_le_poly (p c : ℕ) [Fact p.Prime] (Cz Az : ℝ) (hCz : 0 < Cz) (hAz : 0 < Az) :
    ∃ K B : ℕ, ∀ r' : ℕ, Rcod p c Cz Az r' ≤ K * (r' + 1) ^ B := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set M : ℝ := 2 + c * p with hM
  have hM0 : 0 < M := by positivity
  set K₀ : ℕ := ⌈Cz * M ^ Az⌉₊ with hK₀
  set B₀ : ℕ := ⌈2 * Az⌉₊ with hB₀
  refine ⟨K₀ + 2, B₀ + 2, fun r' => ?_⟩
  set u : ℝ := ((r' : ℝ) + 1) with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hu0 : 0 < u := by linarith
  set N : ℕ := c * ((r' + 1) * (r' + 1)) with hN
  have hNr : (N : ℝ) = c * (u * u) := by rw [hN, hu]; push_cast; ring
  have hlog : Real.log (2 / etaOf p c r') = Real.log 2 + N * Real.log p := by
    unfold etaOf
    rw [← hN, div_inv_eq_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogp : Real.log p ≤ p := by
    have := Real.log_le_sub_one_of_pos hp0
    linarith
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hX0 : 0 ≤ 1 + Real.log (2 / etaOf p c r') := by
    rw [hlog]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ (N : ℝ) * Real.log p := by positivity
    linarith
  have hX : 1 + Real.log (2 / etaOf p c r') ≤ M * (u * u) := by
    rw [hlog, hNr, hM]
    have h1 : (c : ℝ) * (u * u) * Real.log p ≤ c * (u * u) * p :=
      mul_le_mul_of_nonneg_left hlogp (by positivity)
    have h2 : (1 : ℝ) ≤ u * u := by nlinarith
    nlinarith
  have hpow : (1 + Real.log (2 / etaOf p c r')) ^ Az ≤ M ^ Az * u ^ (B₀ : ℝ) := by
    calc (1 + Real.log (2 / etaOf p c r')) ^ Az ≤ (M * (u * u)) ^ Az :=
          Real.rpow_le_rpow hX0 hX hAz.le
      _ = M ^ Az * (u * u) ^ Az := Real.mul_rpow hM0.le (by positivity)
      _ = M ^ Az * u ^ (2 * Az) := by
          congr 1
          rw [show u * u = u ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_mul hu0.le]
      _ ≤ M ^ Az * u ^ (B₀ : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil _)
  have hceil : ⌈Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az⌉₊ ≤ K₀ * (r' + 1) ^ B₀ := by
    rw [Nat.ceil_le]
    push_cast
    rw [← hu, ← Real.rpow_natCast u B₀]
    have h1 : Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az ≤ Cz * (M ^ Az * u ^ (B₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow hCz.le
    have h2 : Cz * M ^ Az ≤ K₀ := Nat.le_ceil _
    have h3 : (0 : ℝ) ≤ u ^ (B₀ : ℝ) := by positivity
    calc Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az ≤ Cz * (M ^ Az * u ^ (B₀ : ℝ)) := h1
      _ = (Cz * M ^ Az) * u ^ (B₀ : ℝ) := by ring
      _ ≤ K₀ * u ^ (B₀ : ℝ) := mul_le_mul_of_nonneg_right h2 h3
  unfold Rcod
  have e1 : r' ≤ (r' + 1) ^ (B₀ + 2) :=
    (Nat.le_succ r').trans (Nat.le_self_pow (by omega) _)
  have e2 : r' * r' ≤ (r' + 1) ^ (B₀ + 2) := by
    calc r' * r' ≤ (r' + 1) * (r' + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      _ = (r' + 1) ^ 2 := by ring
      _ ≤ (r' + 1) ^ (B₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e3 : r' * ⌈Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az⌉₊ ≤ K₀ * (r' + 1) ^ (B₀ + 2) := by
    calc r' * ⌈Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az⌉₊ ≤ (r' + 1) * (K₀ * (r' + 1) ^ B₀) :=
          Nat.mul_le_mul (Nat.le_succ _) hceil
      _ = K₀ * (r' + 1) ^ (B₀ + 1) := by ring
      _ ≤ K₀ * (r' + 1) ^ (B₀ + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc r' + r' * r' + r' * ⌈Cz * (1 + Real.log (2 / etaOf p c r')) ^ Az⌉₊
      ≤ (r' + 1) ^ (B₀ + 2) + (r' + 1) ^ (B₀ + 2) + K₀ * (r' + 1) ^ (B₀ + 2) := by omega
    _ = (K₀ + 2) * (r' + 1) ^ (B₀ + 2) := by ring

end Poly

end RestrictedAPInverse.Mil26E
