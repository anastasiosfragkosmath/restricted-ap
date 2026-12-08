module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Comparison of the quasipolynomial bound with the tower bound

For every fixed `h ≥ 1`, a bound `C * exp (-(c * (log log log n) ^ (1 / A)))` is eventually at most
`C * (log^{(h+2)} n) ^ (-1)`.
-/

@[expose] public section

open Filter

namespace RestrictedAP

lemma tendsto_log_iterate (k : ℕ) : Tendsto (Real.log^[k]) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact Real.tendsto_log_atTop.comp ih

lemma log_iterate_le_self (k : ℕ) : ∀ᶠ y : ℝ in atTop, Real.log^[k] y ≤ y := by
  induction k with
  | zero => exact Eventually.of_forall fun y => by simp
  | succ k ih =>
    have h1 : ∀ᶠ y : ℝ in atTop, 1 ≤ Real.log^[k] y :=
      (tendsto_log_iterate k).eventually_ge_atTop 1
    filter_upwards [ih, h1] with y hy h1y
    rw [Function.iterate_succ_apply']
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log^[k] y)
    linarith

/-- The iterated logarithm of height `h + 2` is eventually at most the one of height `3`. -/
theorem log_iterate_add_two_le (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ x : ℝ in atTop, Real.log^[h + 2] x ≤ Real.log^[3] x := by
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  have e : j + 1 + 2 = j + 3 := by omega
  have hT := (tendsto_log_iterate 3).eventually (log_iterate_le_self j)
  filter_upwards [hT] with x hx
  rw [e, Function.iterate_add_apply]
  exact hx

lemma self_le_exp_rpow (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, y ≤ Real.exp (c * y ^ (1 / A)) := by
  have hA0 : 0 < A := by linarith
  have h1 : Tendsto (fun y : ℝ => y ^ (1 / A)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have h2 := (tendsto_exp_mul_div_rpow_atTop A c hc).comp h1
  filter_upwards [h2.eventually_ge_atTop 1, eventually_gt_atTop 0] with y hy hy0
  simp only [Function.comp] at hy
  have hpos : 0 < (y ^ (1 / A)) ^ A := by positivity
  rw [← Real.rpow_mul hy0.le, one_div, inv_mul_cancel₀ hA0.ne', Real.rpow_one] at hy hpos
  rw [le_div_iff₀ hpos, one_mul] at hy
  simpa [one_div] using hy

theorem tower_of_quasipoly (r : ℕ → ℝ) {A C c : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c)
    (hr : ∀ᶠ n : ℕ in Filter.atTop,
      r n ≤ C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))))
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ C' c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in Filter.atTop, r n ≤ C' * (Real.log^[h + 2] (n : ℝ)) ^ (-c') := by
  refine ⟨C, 1, one_pos, ?_⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.log^[3] (n : ℝ)) atTop atTop :=
    (tendsto_log_iterate 3).comp hcast
  have hM : Tendsto (fun n : ℕ => Real.log^[h + 2] (n : ℝ)) atTop atTop :=
    (tendsto_log_iterate (h + 2)).comp hcast
  filter_upwards [hr, hL.eventually (self_le_exp_rpow A c hA hc), hM.eventually_gt_atTop 0,
    hcast.eventually (log_iterate_add_two_le h hh)] with n hn he hM0 hML
  have hL3 : Real.log^[3] (n : ℝ) = Real.log (Real.log (Real.log (n : ℝ))) := rfl
  rw [hL3] at he hML
  set L := Real.log (Real.log (Real.log (n : ℝ)))
  set M := Real.log^[h + 2] (n : ℝ)
  have hLpos : 0 < L := lt_of_lt_of_le hM0 hML
  have hexp : Real.exp (-(c * L ^ (1 / A))) ≤ M⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hM0 (hML.trans he)
  calc r n ≤ C * Real.exp (-(c * L ^ (1 / A))) := hn
    _ ≤ C * M⁻¹ := by gcongr
    _ = C * M ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]

end RestrictedAP
