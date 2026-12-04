module

public import RestrictedAP.InverseGlue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The four concrete inverse bounds

Monotonicity and positivity on `(0, 1]` of the inverse bounds
`t ↦ t ^ 2` (Theorem 1.1), `t ↦ exp (-(C₀ (log (2/t))^A))` (Theorem 1.2),
`t ↦ c min t (1/2) ^ B` (the `k = 4` row) and `t ↦ (exp^[h] (C₀ t^(-C₀)))⁻¹` (tower row).
Where the monotonicity needs a sign condition on a constant (`C₀ ≥ 0`), it is derived from
`HasInverseBound p s I` for `p` prime and `s ≥ 1` via `HasInverseBound.le_self`.
-/

public section

namespace RestrictedAP

/-! ### (a) the quadratic bound -/

/-- `t ↦ t ^ 2` is monotone on `(0, 1]`. -/
theorem sq_monotoneOn_Ioc : MonotoneOn (fun t : ℝ => t ^ 2) (Set.Ioc (0 : ℝ) 1) :=
  fun _ ha _ _ hab => pow_le_pow_left₀ ha.1.le hab 2

/-- `t ↦ t ^ 2` is positive on `(0, 1]`. -/
theorem sq_pos_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < t ^ 2 := fun _ ht => pow_pos ht.1 2

/-! ### (b) the quasipolynomial bound -/

/-- The quasipolynomial inverse bound is positive. -/
theorem quasiInverse_pos (C₀ A : ℝ) : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    0 < Real.exp (-(C₀ * Real.log (2 / t) ^ A)) := fun _ _ => Real.exp_pos _

/-- If `exp (-(C₀ (log (2/t))^A))` is an inverse bound (`p` prime, `s ≥ 1`) then `C₀ ≥ 0`;
otherwise the bound would exceed `1/2` at `t = 1/2`, contradicting `HasInverseBound.le_self`. -/
theorem nonneg_of_hasInverseBound_quasi {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) {C₀ A : ℝ}
    (h : HasInverseBound p s fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) : 0 ≤ C₀ := by
  by_contra hneg
  push Not at hneg
  have h1 := h.le_self hs (1 / 2) ⟨by norm_num, by norm_num⟩
  have hlog : 0 < Real.log (2 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log (2 / (1 / 2 : ℝ)) ^ A := Real.rpow_pos_of_pos hlog A
  have h3 : 1 < Real.exp (-(C₀ * Real.log (2 / (1 / 2 : ℝ)) ^ A)) :=
    Real.one_lt_exp_iff.mpr (by nlinarith)
  linarith

/-- The quasipolynomial inverse bound is monotone on `(0, 1]` once `C₀ ≥ 0` and `A ≥ 0`. -/
theorem quasiInverse_monotoneOn_of_nonneg {C₀ A : ℝ} (hC : 0 ≤ C₀) (hA : 0 ≤ A) :
    MonotoneOn (fun t : ℝ => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  simp only
  apply Real.exp_le_exp.mpr
  have h2 : 2 / b ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha.1 hab
  have hl : Real.log (2 / b) ≤ Real.log (2 / a) := Real.log_le_log (div_pos (by norm_num) hb.1) h2
  have hl0 : 0 ≤ Real.log (2 / b) :=
    Real.log_nonneg (by rw [le_div_iff₀ hb.1]; linarith [hb.2])
  have := Real.rpow_le_rpow hl0 hl hA
  nlinarith

/-- The quasipolynomial inverse bound (`1 ≤ A`) is monotone on `(0, 1]` as soon as it is an
inverse bound for some prime `p` and `s ≥ 1`. -/
theorem quasiInverse_monotoneOn {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) {C₀ A : ℝ} (hA : 1 ≤ A)
    (h : HasInverseBound p s fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) :
    MonotoneOn (fun t : ℝ => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) (Set.Ioc (0 : ℝ) 1) :=
  quasiInverse_monotoneOn_of_nonneg (nonneg_of_hasInverseBound_quasi hs h) (by linarith)

/-! ### (c) the power bound `c min t (1/2) ^ B` -/

/-- `c min t (1/2) ^ B` is monotone on `(0, 1]` for `c > 0`, `B ≥ 0`. -/
theorem powMin_monotoneOn {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    MonotoneOn (fun t : ℝ => c * min t (1 / 2) ^ B) (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b _ hab
  simp only
  gcongr
  exact le_min ha.1.le (by norm_num)

/-- `c min t (1/2) ^ B` is positive on `(0, 1]` for `c > 0`. -/
theorem powMin_pos {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < c * min t (1 / 2) ^ B := fun t ht =>
  mul_pos hc (Real.rpow_pos_of_pos (lt_min ht.1 (by norm_num)) B)

/-- If `c min t (1/2) ^ B` (`c > 0`, `B ≥ 0`) is an inverse bound for `p` prime, `s ≥ 1`,
then `B ≥ 1`: otherwise the bound exceeds `t` for small `t`. -/
theorem one_le_of_hasInverseBound_powMin {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) {c B : ℝ}
    (hc : 0 < c) (h : HasInverseBound p s fun t => c * min t (1 / 2) ^ B) : 1 ≤ B := by
  by_contra hB
  push Not at hB
  set r : ℝ := 1 - B with hr
  have hr0 : 0 < r := by linarith
  set t : ℝ := min (1 / 2) ((c / 2) ^ (1 / r)) with ht
  have hc2 : 0 < (c / 2) ^ (1 / r) := Real.rpow_pos_of_pos (by positivity) _
  have ht0 : 0 < t := lt_min (by norm_num) hc2
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htle : t ≤ 1 / 2 := min_le_left _ _
  have h1 := h.le_self hs t ⟨ht0, ht1⟩
  simp only [min_eq_left htle] at h1
  have htr : t ^ r ≤ c / 2 := by
    calc t ^ r ≤ ((c / 2) ^ (1 / r)) ^ r :=
          Real.rpow_le_rpow ht0.le (min_le_right _ _) hr0.le
      _ = c / 2 := by
          rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  have htB : t ^ B * t ^ r = t := by
    rw [← Real.rpow_add ht0]; simp [hr]
  have htr0 : 0 < t ^ r := Real.rpow_pos_of_pos ht0 r
  have htB0 : 0 < t ^ B := Real.rpow_pos_of_pos ht0 B
  -- c t^B ≤ t = t^B t^r ≤ (c/2) t^B, contradiction
  nlinarith

/-! ### (d) the tower bound -/

/-- The tower inverse bound is positive on `(0, 1]` (for `h ≥ 1`). -/
theorem towerInverse_pos {h : ℕ} (hh : 1 ≤ h) (C₀ : ℝ) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹ := by
  intro t _
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact inv_pos.mpr (Real.exp_pos _)

/-- The tower inverse bound is monotone on `(0, 1]` for every `C₀` and `h ≥ 1`. -/
theorem towerInverse_monotoneOn {h : ℕ} (hh : 1 ≤ h) (C₀ : ℝ) :
    MonotoneOn (fun t : ℝ => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hpos : ∀ x : ℝ, 0 < Real.exp^[h] x := by
    intro x
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact Real.exp_pos _
  simp only
  apply inv_anti₀ (hpos _)
  apply Real.exp_monotone.iterate h
  -- `t ↦ C₀ t ^ (-C₀)` is antitone on `(0, 1]`
  rcases le_or_gt 0 C₀ with hC | hC
  · have : b ^ (-C₀) ≤ a ^ (-C₀) :=
      Real.rpow_le_rpow_of_nonpos ha.1 hab (by linarith)
    exact mul_le_mul_of_nonneg_left this hC
  · have : a ^ (-C₀) ≤ b ^ (-C₀) := Real.rpow_le_rpow ha.1.le hab (by linarith)
    exact mul_le_mul_of_nonpos_left this hC.le

end RestrictedAP
