module

public import RestrictedAPInverse.Mil26F.Phase3IiPosIter
public import RestrictedAPInverse.Mil26F.MLBogRegAnalysis

/-!
# [Mil26] §7, `mlbogregularization`, `m`-free: the quasipolynomial bookkeeping
The analogue of `MLBogRegAnalysis` for the `m`-free densities `regC0Pos` (`Phase3IiPosRound`): the lower bound of `regC0Pos`
and of `q = qpLower C E (regC0Pos …)` has the shape `exp(-(r + log(2η⁻¹))^{O(1)})`, with no `log(m+1)`.

* `regLowPos`: an explicit lower bound of `regC0Pos`, `η^{4(2+2^k)} / (8192 (D+1)⁴ k⁴ (p^{96(D+1)})^r)`;
* `log_regLowPos_le`: `log(2 / regLowPos) ≤ K (r + log(2/η))`;
* `q_ge_pos`: `exp(-(C K^E (r + log(2/η))^E)) ≤ qpLower C E (regC0Pos …)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section LowPos

variable {p : ℕ} [Fact p.Prime]

/-- An explicit lower bound of `regC0Pos` (free of `m`). -/
def regLowPos (p k r D : ℕ) (η : ℝ) : ℝ :=
  η ^ (4 * (2 + 2 ^ k)) /
    (8192 * ((D + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4 * ((p : ℝ) ^ (96 * (D + 1))) ^ r)

lemma regLowPos_pos (k r D : ℕ) (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) : 0 < regLowPos p k r D η := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hk
  have hD1 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  unfold regLowPos
  positivity

lemma regLowPos_le (k r n D : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    regLowPos p k r D η ≤ regC0Pos p k r n D η := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hn1.trans hnk
  have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  set B : ℝ := (p : ℝ) ^ (96 * (D + 1)) with hB
  have hB1 : 1 ≤ B := one_le_pow₀ hp
  have hBr : 1 ≤ B ^ r := one_le_pow₀ hB1
  set Kc : ℝ := 8192 * ((D + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4 with hKc
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hD4 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hD1
  have hKc0 : 0 < Kc := by rw [hKc]; positivity
  have hden : 0 < Kc * B ^ r := by positivity
  set a := 4 * (2 + 2 ^ k) with ha
  have h2n : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hnk
  have hηa : ∀ b : ℕ, b ≤ a → η ^ a ≤ η ^ b := fun b hb => pow_le_pow_of_le_one hη.le hη1 hb
  have hregLow : regLowPos p k r D η = η ^ a / (Kc * B ^ r) := by
    unfold regLowPos
    rw [hKc, hB, ha]
  rw [hregLow]
  unfold regC0Pos regCiiPos regCiii
  refine le_min ?_ ?_
  · -- regCiiPos
    have hc2 : ((η ^ (2 + 2 ^ n) / (4 * (k : ℝ) * (p : ℝ) ^ (20 * r))) ^ 4) / 2 =
        η ^ (4 * (2 + 2 ^ n)) / (512 * (k : ℝ) ^ 4 * ((p : ℝ) ^ 80) ^ r) := by
      have hk0 : (0 : ℝ) < k := by linarith
      field_simp
      ring
    rw [hc2]
    refine div_le_div₀ (by positivity)
      (hηa (4 * (2 + 2 ^ n)) (by rw [ha]; linarith [h2n, Nat.zero_le (2 ^ k)])) (by positivity) ?_
    have h1 : ((p : ℝ) ^ 80) ^ r ≤ B ^ r :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp (by omega)) r
    have h2 : (512 : ℝ) * (k : ℝ) ^ 4 ≤ Kc := by rw [hKc]; nlinarith
    exact mul_le_mul h2 h1 (by positivity) hKc0.le
  · -- regCiii
    have hc3 : ((η ^ (1 + 2 ^ n) / (8 * ((D + 1 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r))) ^ 4) / 2 =
        η ^ (4 * (1 + 2 ^ n)) / (2 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * B ^ r) := by
      have hD0 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by linarith
      rw [hB]
      field_simp
      ring
    rw [hc3]
    refine div_le_div₀ (by positivity)
      (hηa (4 * (1 + 2 ^ n)) (by rw [ha]; linarith [h2n, Nat.zero_le (2 ^ k)])) (by positivity) ?_
    have h1 : 2 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 ≤ Kc := by
      rw [hKc]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 4) (sub_nonneg.2 hk4)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The linear constant of the logarithm of `regLowPos`. -/
def regKP (p k D : ℕ) : ℝ :=
  Real.log (2 * (8192 * ((D + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4)) / Real.log 2 + (4 * (2 + 2 ^ k) : ℕ) +
    96 * ((D + 1 : ℕ) : ℝ) * Real.log p

lemma regKP_nonneg (k D : ℕ) (hk : 1 ≤ k) : 0 ≤ regKP p k D := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold regKP
  have h0 : 0 ≤ Real.log (2 * (8192 * ((D + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4)) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hD1
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    nlinarith
  have := Real.log_nonneg hp
  positivity

lemma log_regLowPos_le (k r D : ℕ) (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Real.log (2 / regLowPos p k r D η) ≤ regKP p k D * ((r : ℝ) + Real.log (2 / η)) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Kc : ℝ := 8192 * ((D + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4 with hKc
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hD4 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hD1
  have hKc16 : 16 ≤ Kc := by rw [hKc]; nlinarith
  have hKc0 : 0 < Kc := by linarith
  set B : ℝ := (p : ℝ) ^ (96 * (D + 1)) with hB
  have hB0 : 0 < B := by positivity
  set a : ℕ := 4 * (2 + 2 ^ k) with ha
  have hlogB : Real.log B = 96 * ((D + 1 : ℕ) : ℝ) * Real.log p := by
    rw [hB, Real.log_pow]
    push_cast
    ring
  have h2 : 2 / regLowPos p k r D η = 2 * Kc * B ^ r / η ^ a := by
    unfold regLowPos
    field_simp
    rw [hKc, hB, ha]
    ring
  have hlog : Real.log (2 / regLowPos p k r D η) =
      Real.log (2 * Kc) + r * Real.log B - a * Real.log η := by
    rw [h2, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow B r, Real.log_pow η a]
  have hu : Real.log (2 / η) = Real.log 2 - Real.log η := by
    rw [Real.log_div (by norm_num) hη.ne']
  have hlogη0 : 0 ≤ -Real.log η := by
    have := Real.log_nonpos hη.le hη1
    linarith
  have hu2 : Real.log 2 ≤ Real.log (2 / η) := by
    rw [hu]; linarith
  have hlog2Kc : 0 ≤ Real.log (2 * Kc) := Real.log_nonneg (by linarith)
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set u := Real.log (2 / η) with hudef
  have hc1 : Real.log (2 * Kc) ≤ Real.log (2 * Kc) / Real.log 2 * u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hu2 hlog2Kc
  have hK0 : 0 ≤ Real.log (2 * Kc) / Real.log 2 := div_nonneg hlog2Kc hl2.le
  unfold regKP
  rw [hlog, hlogB]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have h3 : -(a : ℝ) * Real.log η ≤ a * u := by nlinarith
  have hD0 : (0 : ℝ) ≤ 96 * ((D + 1 : ℕ) : ℝ) * Real.log p := by positivity
  have hu0 : 0 ≤ u := by linarith
  nlinarith [mul_nonneg hr hD0, mul_nonneg hK0 hu0, mul_nonneg ha0 hu0, mul_nonneg hD0 hu0,
    mul_nonneg hK0 hr, mul_nonneg ha0 hr]

lemma q_ge_pos (k r n D : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {C E : ℝ}
    (hC : 0 < C) (hE : 0 < E) :
    Real.exp (-(C * regKP p k D ^ E * ((r : ℝ) + Real.log (2 / η)) ^ E)) ≤
      qpLower C E (regC0Pos p k r n D η) := by
  have hk : 1 ≤ k := hn1.trans hnk
  have hlow := regLowPos_le (p := p) k r n D hn1 hnk hη hη1
  have hlowpos : 0 < regLowPos p k r D η := regLowPos_pos k r D hk hη
  have h0 : 0 < regC0Pos p k r n D η := hlowpos.trans_le hlow
  have hc1 : regC0Pos p k r n D η ≤ 1 :=
    (regC0Pos_le_regCiiPos k r n D η).trans (regCiiPos_le_one (by omega) r n hη hη1)
  have hl : Real.log (2 / regC0Pos p k r n D η) ≤ Real.log (2 / regLowPos p k r D η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hlowpos hlow)
  have hl2 := log_regLowPos_le (p := p) k r D hk hη hη1
  have hge : 0 ≤ Real.log (2 / regC0Pos p k r n D η) := (log_two_div_pos h0 hc1).le
  have hle : Real.log (2 / regC0Pos p k r n D η) ≤
      regKP p k D * ((r : ℝ) + Real.log (2 / η)) := hl.trans hl2
  have hK0 : 0 ≤ regKP p k D := regKP_nonneg k D hk
  unfold qpLower
  apply Real.exp_le_exp.2
  have h1 := Real.rpow_le_rpow hge hle hE.le
  have hL0 : 0 ≤ (r : ℝ) + Real.log (2 / η) := by
    have : 0 ≤ Real.log (2 / η) := (log_two_div_pos hη hη1).le
    positivity
  rw [Real.mul_rpow hK0 hL0] at h1
  have := mul_le_mul_of_nonneg_left h1 hC.le
  rw [← mul_assoc] at this
  linarith

end LowPos

end RestrictedAPInverse.Mil26F
