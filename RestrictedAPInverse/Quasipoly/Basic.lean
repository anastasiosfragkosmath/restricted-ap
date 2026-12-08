module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quasipolynomial bounds

[Mil26] states its bounds as `exp(-log^{O(1)}(2c⁻¹))`; this is read as `exp(-C (log(2/c))^A)` with constants
`C, A` depending only on `p` and `k`. This file fixes that shape as `qpLower C A c` and proves the closure properties
needed later, so that the bookkeeping is not re-derived:

* `qpLower_mul`: products add the constants;
* `qpLower_anti`: a larger `C` gives a smaller bound;
* `qpLower_le_of_exponent_le`: the exponent `A` may be raised (the constant changes by `(log 2)^(A - A')`);
* `qpLower_le_pow`: polynomial bounds `c^m` are quasipolynomial;
* `qpLower_comp`: a quasipolynomial bound of a quasipolynomial bound is quasipolynomial;
* `qpLower_mono_c`: the bound increases with `c` (needed to apply `qpLower_comp` to a smaller argument).

The upper-bound shape for codimensions, `qpUpper C A c = C (log(2/c))^A`, has the matching lemmas `qpUpper_add`,
`qpUpper_mono`, `qpUpper_le_of_exponent_le`, `qpUpper_anti_c`.

Throughout, `0 < c ≤ 1`, so `log(2/c) ≥ log 2 > 0` (`log_two_le_log_two_div`).

This is shared API.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse

/-- The quasipolynomial lower bound `exp(-C (log(2/c))^A)` ([Mil26] L266 read in this form). -/
def qpLower (C A c : ℝ) : ℝ := Real.exp (-(C * Real.log (2 / c) ^ A))

lemma qpLower_pos (C A c : ℝ) : 0 < qpLower C A c := Real.exp_pos _

/-- For `0 < c ≤ 1`, `log 2 ≤ log(2/c)`. -/
lemma log_two_le_log_two_div {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : Real.log 2 ≤ Real.log (2 / c) :=
  Real.log_le_log (by norm_num) ((le_div_iff₀ hc).2 (by nlinarith))

lemma log_two_div_pos {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : 0 < Real.log (2 / c) :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_log_two_div hc hc1)

lemma qpLower_le_one {C A c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) : qpLower C A c ≤ 1 := by
  unfold qpLower
  rw [Real.exp_le_one_iff]
  have := Real.rpow_nonneg (log_two_div_pos hc hc1).le A
  nlinarith [mul_nonneg hC this]

/-- A larger constant gives a smaller bound. -/
lemma qpLower_anti {C C' A c : ℝ} (h : C ≤ C') (hc : 0 < c) (hc1 : c ≤ 1) :
    qpLower C' A c ≤ qpLower C A c := by
  unfold qpLower
  apply Real.exp_le_exp.2
  have := Real.rpow_nonneg (log_two_div_pos hc hc1).le A
  nlinarith

/-- Products of quasipolynomial bounds with the same exponent add the constants. -/
lemma qpLower_mul (C C' A c : ℝ) : qpLower C A c * qpLower C' A c = qpLower (C + C') A c := by
  unfold qpLower
  rw [← Real.exp_add]
  congr 1
  ring

/-- Raising the exponent: for `0 < c ≤ 1` and `A ≤ A'`, the bound with `(C (log 2)^(A - A'), A')` is at most the bound
with `(C, A)`, because `log(2/c) ≥ log 2`. -/
lemma qpLower_le_of_exponent_le {C A A' c : ℝ} (hC : 0 ≤ C) (hA : A ≤ A') (hc : 0 < c) (hc1 : c ≤ 1) :
    qpLower (C * Real.log 2 ^ (A - A')) A' c ≤ qpLower C A c := by
  unfold qpLower
  apply Real.exp_le_exp.2
  set L := Real.log (2 / c) with hLdef
  have hL : Real.log 2 ≤ L := log_two_le_log_two_div hc hc1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := lt_of_lt_of_le hl2 hL
  have h1 : L ^ A = L ^ (A - A') * L ^ A' := by
    rw [← Real.rpow_add hLpos]
    ring_nf
  have h2 : L ^ (A - A') ≤ Real.log 2 ^ (A - A') := Real.rpow_le_rpow_of_nonpos hl2 hL (by linarith)
  have h3 : 0 ≤ L ^ A' := Real.rpow_nonneg hLpos.le _
  have h4 : C * L ^ A ≤ C * Real.log 2 ^ (A - A') * L ^ A' := by
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hC
  linarith

/-- Polynomial bounds are quasipolynomial: `exp(-m log(2/c)) = (c/2)^m ≤ c^m`. -/
lemma qpLower_le_pow {c : ℝ} (hc : 0 < c) (m : ℕ) : qpLower m 1 c ≤ c ^ m := by
  unfold qpLower
  rw [Real.rpow_one]
  have hc2 : 0 < 2 / c := by positivity
  have h : Real.exp (-(m * Real.log (2 / c))) = (c / 2) ^ m := by
    rw [show -(m * Real.log (2 / c)) = Real.log (2 / c)⁻¹ * m by rw [Real.log_inv]; ring,
      Real.exp_mul, Real.exp_log (inv_pos.2 hc2), inv_div, Real.rpow_natCast]
  rw [h]
  exact pow_le_pow_left₀ (by positivity) (by linarith) m

/-- Composition: a quasipolynomial bound evaluated at a quasipolynomial bound is quasipolynomial, with exponent `A A'`.
Here `log(2/q) = log 2 + C' L^{A'} ≤ (C' + (log 2)^(1 - A')) L^{A'}` for `q = qpLower C' A' c` and `L = log(2/c)`. -/
lemma qpLower_comp {C A C' A' c : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hC' : 0 ≤ C') (hA' : 0 ≤ A')
    (hc : 0 < c) (hc1 : c ≤ 1) :
    qpLower (C * (C' + Real.log 2 ^ (1 - A')) ^ A) (A * A') c ≤ qpLower C A (qpLower C' A' c) := by
  set L := Real.log (2 / c) with hLdef
  have hL : Real.log 2 ≤ L := log_two_le_log_two_div hc hc1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := lt_of_lt_of_le hl2 hL
  set K := C' + Real.log 2 ^ (1 - A') with hKdef
  have hLA' : 0 ≤ L ^ A' := Real.rpow_nonneg hLpos.le _
  -- log(2/q) = log 2 + C' L^{A'}
  have hlog : Real.log (2 / qpLower C' A' c) = Real.log 2 + C' * L ^ A' := by
    unfold qpLower
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- log 2 ≤ (log 2)^(1 - A') L^{A'}
  have hlog2 : Real.log 2 ≤ Real.log 2 ^ (1 - A') * L ^ A' := by
    have e : Real.log 2 = Real.log 2 ^ (1 - A') * Real.log 2 ^ A' := by
      rw [← Real.rpow_add hl2]
      simp
    calc Real.log 2 = Real.log 2 ^ (1 - A') * Real.log 2 ^ A' := e
      _ ≤ Real.log 2 ^ (1 - A') * L ^ A' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl2.le hL hA') (Real.rpow_nonneg hl2.le _)
  have hbound : Real.log (2 / qpLower C' A' c) ≤ K * L ^ A' := by
    rw [hlog, hKdef]
    nlinarith
  have hlogq : 0 ≤ Real.log (2 / qpLower C' A' c) := by
    rw [hlog]
    nlinarith [mul_nonneg hC' hLA']
  have hK : 0 ≤ K := by
    rw [hKdef]
    exact add_nonneg hC' (Real.rpow_nonneg hl2.le _)
  have hpow : Real.log (2 / qpLower C' A' c) ^ A ≤ K ^ A * L ^ (A * A') := by
    calc Real.log (2 / qpLower C' A' c) ^ A ≤ (K * L ^ A') ^ A := Real.rpow_le_rpow hlogq hbound hA
      _ = K ^ A * L ^ (A * A') := by
        rw [Real.mul_rpow hK hLA', ← Real.rpow_mul hLpos.le, mul_comm A' A]
  unfold qpLower
  apply Real.exp_le_exp.2
  have : C * Real.log (2 / qpLower C' A' c) ^ A ≤ C * K ^ A * L ^ (A * A') := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hC
  rw [← hLdef]
  unfold qpLower at this
  linarith

/-- The bound increases with `c` on `(0, 1]`. -/
lemma qpLower_mono_c {C A c c' : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hc : 0 < c) (hcc : c ≤ c') (hc1 : c' ≤ 1) :
    qpLower C A c ≤ qpLower C A c' := by
  unfold qpLower
  apply Real.exp_le_exp.2
  have h1 : Real.log (2 / c') ≤ Real.log (2 / c) :=
    Real.log_le_log (by have := hc.trans_le hcc; positivity) (div_le_div_of_nonneg_left (by norm_num) hc hcc)
  have h0 : 0 ≤ Real.log (2 / c') := (log_two_div_pos (hc.trans_le hcc) hc1).le
  have := Real.rpow_le_rpow h0 h1 hA
  nlinarith

/-- The polylogarithmic upper bound `C (log(2/c))^A` (codimensions, ranks). -/
def qpUpper (C A c : ℝ) : ℝ := C * Real.log (2 / c) ^ A

lemma qpUpper_add (C C' A c : ℝ) : qpUpper C A c + qpUpper C' A c = qpUpper (C + C') A c := by
  unfold qpUpper
  ring

lemma qpUpper_mono {C C' A c : ℝ} (h : C ≤ C') (hc : 0 < c) (hc1 : c ≤ 1) : qpUpper C A c ≤ qpUpper C' A c := by
  unfold qpUpper
  have := Real.rpow_nonneg (log_two_div_pos hc hc1).le A
  nlinarith

/-- Raising the exponent of the upper bound (the constant changes by `(log 2)^(A - A')`). -/
lemma qpUpper_le_of_exponent_le {C A A' c : ℝ} (hC : 0 ≤ C) (hA : A ≤ A') (hc : 0 < c) (hc1 : c ≤ 1) :
    qpUpper C A c ≤ qpUpper (C * Real.log 2 ^ (A - A')) A' c := by
  have h := qpLower_le_of_exponent_le hC hA hc hc1
  unfold qpLower at h
  unfold qpUpper
  have := Real.exp_le_exp.1 h
  linarith

/-- The upper bound decreases with `c` on `(0, 1]`. -/
lemma qpUpper_anti_c {C A c c' : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hc : 0 < c) (hcc : c ≤ c') (hc1 : c' ≤ 1) :
    qpUpper C A c' ≤ qpUpper C A c := by
  have h := qpLower_mono_c hC hA hc hcc hc1
  unfold qpLower at h
  unfold qpUpper
  have := Real.exp_le_exp.1 h
  linarith

end RestrictedAPInverse
