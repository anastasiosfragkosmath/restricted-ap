module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real arithmetic for the size bounds of `Inner ⇒ Columns`-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Rank

/-- Size bound for the map `(α', β, Γ)` of `Inner ⇒ Columns`: with `Λ = r ℓ ≥ 1`, `ℓ₀ ≤ 4 r² ℓ`,
`s ≤ Ci (r ℓ₀)^Di` and `t < r + ℓ₀ + 1`, the codimension `r + s + r t` is at most `(7 + Ci 4^Di) Λ^e` whenever
`3 Di ≤ e` and `3 ≤ e`. -/
theorem columns_size_bound {Ci Di : ℝ} (hCi : 0 < Ci) (hDi : 0 < Di) {r s t e : ℕ} {ℓ ℓ₀ : ℝ} (hr : 1 ≤ r)
    (hℓ : 1 ≤ ℓ) (hℓ₀ : 0 ≤ ℓ₀) (hℓ₀' : ℓ₀ ≤ 4 * (r : ℝ) ^ 2 * ℓ) (hs : (s : ℝ) ≤ Ci * ((r : ℝ) * ℓ₀) ^ Di)
    (ht : (t : ℝ) < r + ℓ₀ + 1) (he : 3 * Di ≤ e) (he3 : 3 ≤ e) :
    (r : ℝ) + s + r * t ≤ (7 + Ci * 4 ^ Di) * ((r : ℝ) * ℓ) ^ e := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set Λ : ℝ := (r : ℝ) * ℓ with hΛ
  have hΛ1 : 1 ≤ Λ := by nlinarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hrΛ : (r : ℝ) ≤ Λ := by nlinarith
  have hΛe : Λ ^ e ≥ 1 := one_le_pow₀ hΛ1
  have h3e : Λ ^ 3 ≤ Λ ^ e := pow_le_pow_right₀ hΛ1 he3
  have h1e : Λ ≤ Λ ^ e := by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ e := pow_le_pow_right₀ hΛ1 (by omega)
  have hr3 : (r : ℝ) ^ 2 * Λ ≤ Λ ^ 3 := by
    have h : (r : ℝ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by linarith) hrΛ 2
    calc (r : ℝ) ^ 2 * Λ ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_right h hΛ0
      _ = Λ ^ 3 := by ring
  -- the inner part
  have hB : (r : ℝ) * ℓ₀ ≤ 4 * Λ ^ 3 := by
    have h1 : (r : ℝ) * ℓ₀ ≤ (r : ℝ) * (4 * (r : ℝ) ^ 2 * ℓ) := mul_le_mul_of_nonneg_left hℓ₀' (by linarith)
    have h2 : (r : ℝ) * (4 * (r : ℝ) ^ 2 * ℓ) = 4 * (r : ℝ) ^ 2 * Λ := by rw [hΛ]; ring
    have h3 := hr3
    nlinarith
  have hB0 : 0 ≤ (r : ℝ) * ℓ₀ := by positivity
  have hpow : ((r : ℝ) * ℓ₀) ^ Di ≤ 4 ^ Di * Λ ^ e := by
    calc ((r : ℝ) * ℓ₀) ^ Di ≤ (4 * Λ ^ 3) ^ Di := Real.rpow_le_rpow hB0 hB hDi.le
      _ = 4 ^ Di * (Λ ^ 3) ^ Di := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 4 ^ Di * Λ ^ e := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : ((Λ ^ 3 : ℝ)) ^ Di = Λ ^ (3 * Di) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0]
          norm_num
        rw [this]
        calc Λ ^ (3 * Di) ≤ Λ ^ (e : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1 he
          _ = Λ ^ e := Real.rpow_natCast Λ e
  have hs' : (s : ℝ) ≤ Ci * 4 ^ Di * Λ ^ e := by
    calc (s : ℝ) ≤ Ci * ((r : ℝ) * ℓ₀) ^ Di := hs
      _ ≤ Ci * (4 ^ Di * Λ ^ e) := mul_le_mul_of_nonneg_left hpow hCi.le
      _ = _ := by ring
  have ht' : (r : ℝ) * t ≤ 6 * Λ ^ 3 := by
    have h1 : (t : ℝ) ≤ 6 * (r : ℝ) ^ 2 * ℓ := by
      have h4 : (r : ℝ) ≤ (r : ℝ) ^ 2 * ℓ := by nlinarith
      have h5 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * ℓ := by nlinarith
      nlinarith
    have h2 : (r : ℝ) * t ≤ (r : ℝ) * (6 * (r : ℝ) ^ 2 * ℓ) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (r : ℝ) * (6 * (r : ℝ) ^ 2 * ℓ) = 6 * (r : ℝ) ^ 2 * Λ := by rw [hΛ]; ring
    have h6 := hr3
    nlinarith
  calc (r : ℝ) + s + r * t ≤ Λ ^ e + Ci * 4 ^ Di * Λ ^ e + 6 * Λ ^ e := by
        have : 6 * Λ ^ 3 ≤ 6 * Λ ^ e := by linarith
        linarith
    _ = (7 + Ci * 4 ^ Di) * Λ ^ e - 0 := by ring
    _ = _ := by ring

end RestrictedAPInverse.Rank
