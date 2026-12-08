module

public import RestrictedAPInverse.Mil26F.Phase3IterMain
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# [Mil26] §7, `mlbogregularization`: the quasipolynomial bookkeeping

Converts the explicit constants of the iteration (`Phase3IterMain.reg_terminate`) into the printed shapes
`exp(-(r + log(2η⁻¹))^{O(1)})` (bound (i)) and `exp((2 r log(η⁻¹ m))^{O(1)})` (bound for `m'`), for `0 < η ≤ 1/2`
(the normalisation `η ≤ 1/2`).

* `regLow`: an explicit lower bound of `regC0`, `η^{4(1+2^k)} / (Kc · (p^{96(D+1)} (m+1)^{16})^r)`;
* `log_regLow_le`: `log(2 / regLow) ≤ K (r (1 + log(m+1)) + log(2/η))`;
* `q_ge_main`: `exp(-(C K^E L^E)) ≤ qpLower C E (regC0 …)` with `L = r (1 + log(m+1)) + log(2/η)`;
* `n_bound`: `n ≤ 1 + r (m+1)^{2r} / q` and `q ≥ exp(-C₁ L^E)` give `n ≤ exp((C₁ + 2) (2 r log(2η⁻¹(m+1)))^{max(E,1)})`.

The `log(m+1)` in `L` comes from the Lean (ii) case: `MLBogData.clsConst` carries `((m+1) p)^{16r}` (the classes of the
(ii) case are indexed by forms, not by positions), which is the only place `m` enters the bias bound (i).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section Low

variable {p : ℕ} [Fact p.Prime]

/-- An explicit lower bound of `regC0`. -/
def regLow (p k m r D : ℕ) (η : ℝ) : ℝ :=
  η ^ (4 * (1 + 2 ^ k)) /
    (16 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * k * ((p : ℝ) ^ (96 * (D + 1)) * ((m : ℝ) + 1) ^ 16) ^ r)

lemma regLow_le (k m r n D : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    regLow p k m r D η ≤ regC0 p k m r n D η := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hn1.trans hnk
  have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set B : ℝ := (p : ℝ) ^ (96 * (D + 1)) * ((m : ℝ) + 1) ^ 16 with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (one_le_pow₀ hm1)
  have hBr : 1 ≤ B ^ r := one_le_pow₀ hB1
  set Kc : ℝ := 16 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * k with hKc
  have hKc16 : 16 ≤ Kc := by
    have : 1 ≤ (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    rw [hKc]; nlinarith
  have hden : 0 < Kc * B ^ r := by positivity
  set a := 4 * (1 + 2 ^ k) with ha
  have h2n : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hnk
  have hηa : ∀ b : ℕ, b ≤ a → η ^ a ≤ η ^ b := fun b hb => pow_le_pow_of_le_one hη.le hη1 hb
  unfold regLow regC0 regCii regCiii
  refine le_min (le_min ?_ ?_) ?_
  · -- clsConst
    have hcls : MLBogData.clsConst p k m r n η =
        η ^ (2 ^ n + 2) / (8 * k * ((p : ℝ) ^ 20) ^ r * (((m : ℝ) + 1) ^ 16) ^ r) := by
      unfold MLBogData.clsConst
      have : (0 : ℝ) < p := by linarith
      have hk0 : (0 : ℝ) < k := by linarith
      have hM : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      generalize (m : ℝ) + 1 = M1 at hM ⊢
      field_simp
      ring
    rw [hcls]
    refine div_le_div₀ (by positivity)
      (hηa (2 ^ n + 2) (by rw [ha]; linarith [h2n, Nat.zero_le (2 ^ k)])) (by positivity) ?_
    have h1 : ((p : ℝ) ^ 20) ^ r ≤ ((p : ℝ) ^ (96 * (D + 1))) ^ r :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp (by omega)) r
    have h2 : (8 : ℝ) * k ≤ Kc := by
      have : 1 ≤ (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      rw [hKc]; nlinarith
    calc 8 * (k : ℝ) * ((p : ℝ) ^ 20) ^ r * (((m : ℝ) + 1) ^ 16) ^ r
        ≤ Kc * ((p : ℝ) ^ (96 * (D + 1))) ^ r * (((m : ℝ) + 1) ^ 16) ^ r := by gcongr
      _ = Kc * B ^ r := by rw [hB, mul_pow]; ring
  · -- η^(2^n)/2
    refine div_le_div₀ (by positivity)
      (hηa (2 ^ n) (by rw [ha]; linarith [h2n, Nat.zero_le (2 ^ k)])) (by norm_num) ?_
    nlinarith
  · -- regCiii
    have hc3 : ((η ^ (1 + 2 ^ n) / (8 * ((D + 1 + 0 : ℕ) : ℝ) * (p : ℝ) ^ (24 * (D + 1) * r))) ^ 4) / 2 =
        η ^ (4 * (1 + 2 ^ n)) / (2 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * ((p : ℝ) ^ (96 * (D + 1))) ^ r) := by
      have : (0 : ℝ) < p := by linarith
      have hD0 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by linarith
      simp only [Nat.add_zero]
      field_simp
      ring
    rw [hc3]
    refine div_le_div₀ (by positivity)
      (hηa (4 * (1 + 2 ^ n)) (by rw [ha]; linarith [h2n, Nat.zero_le (2 ^ k)])) (by positivity) ?_
    have h1 : 2 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 ≤ Kc := by
      rw [hKc]
      have : (1 : ℝ) ≤ (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    calc 2 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * ((p : ℝ) ^ (96 * (D + 1))) ^ r
        ≤ Kc * ((p : ℝ) ^ (96 * (D + 1))) ^ r := by gcongr
      _ ≤ Kc * B ^ r := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine pow_le_pow_left₀ (by positivity) ?_ r
        rw [hB]
        have := one_le_pow₀ (n := 16) hm1
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ p) (96 * (D + 1))]

/-- The linear constant of the logarithm of `regLow`. -/
def regK (p k D : ℕ) : ℝ :=
  Real.log (2 * (16 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * k)) / Real.log 2 + (4 * (1 + 2 ^ k) : ℕ) +
    96 * ((D + 1 : ℕ) : ℝ) * Real.log p + 16

lemma log_regLow_le (k m r D : ℕ) (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Real.log (2 / regLow p k m r D η) ≤
      regK p k D * ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Kc : ℝ := 16 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * k with hKc
  have hKc16 : 16 ≤ Kc := by
    have : 1 ≤ (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    rw [hKc]; nlinarith
  have hKc0 : 0 < Kc := by linarith
  set B : ℝ := (p : ℝ) ^ (96 * (D + 1)) * ((m : ℝ) + 1) ^ 16 with hB
  have hB0 : 0 < B := by positivity
  set a : ℕ := 4 * (1 + 2 ^ k) with ha
  have hlogB : Real.log B = 96 * ((D + 1 : ℕ) : ℝ) * Real.log p + 16 * Real.log ((m : ℝ) + 1) := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h2 : 2 / regLow p k m r D η = 2 * Kc * B ^ r / η ^ a := by
    unfold regLow
    field_simp
    rw [hKc, hB, ha]
    ring
  have hlog : Real.log (2 / regLow p k m r D η) =
      Real.log (2 * Kc) + r * Real.log B - a * Real.log η := by
    rw [h2, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hu : Real.log (2 / η) = Real.log 2 - Real.log η := by
    rw [Real.log_div (by norm_num) hη.ne']
  have hlogη : -Real.log η ≤ Real.log (2 / η) := by
    rw [hu]; linarith
  have hlogη0 : 0 ≤ -Real.log η := by
    have := Real.log_nonpos hη.le hη1
    linarith
  have hu2 : Real.log 2 ≤ Real.log (2 / η) := by
    rw [hu]; linarith
  have hlog2Kc : 0 ≤ Real.log (2 * Kc) := Real.log_nonneg (by linarith)
  have hlogm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm1
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set u := Real.log (2 / η) with hudef
  have hc1 : Real.log (2 * Kc) ≤ Real.log (2 * Kc) / Real.log 2 * u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hu2 hlog2Kc
  have hK0 : 0 ≤ Real.log (2 * Kc) / Real.log 2 := div_nonneg hlog2Kc hl2.le
  unfold regK
  rw [hlog, hlogB]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have h3 : -(a : ℝ) * Real.log η ≤ a * u := by nlinarith
  have hD0 : (0 : ℝ) ≤ 96 * ((D + 1 : ℕ) : ℝ) * Real.log p := by positivity
  have hu0 : 0 ≤ u := by linarith
  nlinarith [mul_nonneg hr hD0, mul_nonneg hr hlogm, mul_nonneg hK0 hu0, mul_nonneg ha0 hu0,
    mul_nonneg hD0 hu0, mul_nonneg hr hlogm]

lemma q_ge_main (k m r n D : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {C E : ℝ}
    (hC : 0 < C) (hE : 0 < E) :
    Real.exp (-(C * regK p k D ^ E *
      ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) ^ E)) ≤
      qpLower C E (regC0 p k m r n D η) := by
  have hk : 1 ≤ k := hn1.trans hnk
  have hlow := regLow_le (p := p) k m r n D hn1 hnk hη hη1
  have hhm : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hlowpos : 0 < regLow p k m r D η := by
    unfold regLow
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hk1 : (0 : ℝ) < k := by exact_mod_cast hk
    have hD1 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
    have : (0 : ℝ) < (p : ℝ) := by linarith
    positivity
  have h0 : 0 < regC0 p k m r n D η := hlowpos.trans_le hlow
  have hc1 : regC0 p k m r n D η ≤ 1 := regC0_le_one k m r n D hη hη1
  have hl : Real.log (2 / regC0 p k m r n D η) ≤ Real.log (2 / regLow p k m r D η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hlowpos hlow)
  have hl2 := log_regLow_le (p := p) k m r D hk hη hη1
  have hge : 0 ≤ Real.log (2 / regC0 p k m r n D η) := (log_two_div_pos h0 hc1).le
  have hle : Real.log (2 / regC0 p k m r n D η) ≤
      regK p k D * ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) := hl.trans hl2
  have hK0 : 0 ≤ regK p k D := by
    unfold regK
    have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 ≤ Real.log (2 * (16 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * k)) := by
      refine Real.log_nonneg ?_
      have : 1 ≤ (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have := Real.log_nonneg hp
    positivity
  unfold qpLower
  apply Real.exp_le_exp.2
  have h1 := Real.rpow_le_rpow hge hle hE.le
  have hL0 : 0 ≤ (r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η) := by
    have : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have : 0 ≤ Real.log (2 / η) := (log_two_div_pos hη hη1).le
    positivity
  rw [Real.mul_rpow hK0 hL0] at h1
  have := mul_le_mul_of_nonneg_left h1 hC.le
  rw [← mul_assoc] at this
  linarith

end Low

section Nbound

lemma n_bound {n r : ℕ} {m : ℕ} {η q C₁ E : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hq : 0 < q) (hC : 0 ≤ C₁)
    (hE : 0 < E)
    (hqlow : Real.exp (-(C₁ * ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) ^ E)) ≤ q)
    (hn : (n : ℝ) ≤ 1 + (r : ℝ) * (((m : ℝ) + 1) ^ (2 * r)) / q) :
    (n : ℝ) ≤ Real.exp ((C₁ + 2) * (2 * r * Real.log (2 / η * ((m : ℝ) + 1))) ^ max E 1) := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · subst hr0
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero] at hn
    have : (0 : ℝ) ^ max E 1 = 0 := Real.zero_rpow (by positivity)
    simp only [Nat.cast_zero, mul_zero, zero_mul, this, Real.exp_zero]
    simpa using hn
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set lm := Real.log ((m : ℝ) + 1) with hlm
  set lu := Real.log (2 / η) with hlu
  have hlm0 : 0 ≤ lm := Real.log_nonneg hm1
  have h4 : (4 : ℝ) ≤ 2 / η := by
    rw [le_div_iff₀ hη]; linarith
  have hlu4 : Real.log 4 ≤ lu := Real.log_le_log (by norm_num) h4
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    rw [h2]; linarith
  have hlu1 : 1 ≤ lu := hlog4.trans hlu4
  have hℓ : Real.log (2 / η * ((m : ℝ) + 1)) = lu + lm := by
    rw [Real.log_mul (by positivity) hm0.ne']
  rw [hℓ]
  set ℓ := lu + lm with hℓdef
  have hℓ1 : 1 ≤ ℓ := by linarith
  set M := 2 * (r : ℝ) * ℓ with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hLq : (r : ℝ) * (1 + lm) + lu ≤ M := by
    rw [hM, hℓdef]; nlinarith
  have hLq0 : 0 ≤ (r : ℝ) * (1 + lm) + lu := by positivity
  have hE1 : E ≤ max E 1 := le_max_left _ _
  have hE2 : (1 : ℝ) ≤ max E 1 := le_max_right _ _
  have hLE : ((r : ℝ) * (1 + lm) + lu) ^ E ≤ M ^ max E 1 :=
    (Real.rpow_le_rpow hLq0 hLq hE.le).trans (Real.rpow_le_rpow_of_exponent_le hM1 hE1)
  have hMM : M ≤ M ^ max E 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 hE2
    simpa using this
  -- bound `n`
  have hqinv : 1 / q ≤ Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E) := by
    rw [div_le_iff₀ hq]
    have : Real.exp (-(C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E)) *
        Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E),
      Real.exp_pos (-(C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E))]
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (2 * r) := one_le_pow₀ hm1
  have hE0 : 1 ≤ Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E) :=
    Real.one_le_exp (by positivity)
  have hX : (r : ℝ) * ((m : ℝ) + 1) ^ (2 * r) / q ≤
      (r : ℝ) * ((m : ℝ) + 1) ^ (2 * r) * Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hqinv (by positivity)
  have hrP : (1 : ℝ) ≤ (r : ℝ) * ((m : ℝ) + 1) ^ (2 * r) *
      Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E) := by
    have := one_le_mul_of_one_le_of_one_le hr hP1
    exact one_le_mul_of_one_le_of_one_le this hE0
  have hn2 : (n : ℝ) ≤ 2 * ((r : ℝ) * ((m : ℝ) + 1) ^ (2 * r) *
      Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E)) := by linarith
  refine hn2.trans ?_
  have hlogr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < r)
    linarith
  have e3 : ((m : ℝ) + 1) ^ (2 * r) = Real.exp (2 * r * lm) := by
    rw [hlm, show (2 * (r : ℝ) * Real.log ((m : ℝ) + 1)) = ((2 * r : ℕ) : ℝ) * Real.log ((m : ℝ) + 1) by
      push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos hm0 _)]
  have hr0 : (0 : ℝ) < r := by linarith
  have eq : 2 * ((r : ℝ) * ((m : ℝ) + 1) ^ (2 * r) * Real.exp (C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E)) =
      Real.exp (Real.log 2 + Real.log r + 2 * r * lm + C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hr0, ← e3]
    ring
  rw [eq]
  apply Real.exp_le_exp.2
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hrℓ : (r : ℝ) ≤ M / 2 := by rw [hM]; nlinarith
  have h2rl : 2 * (r : ℝ) * lm ≤ M := by rw [hM, hℓdef]; nlinarith
  have hMpos : (0 : ℝ) ≤ M ^ max E 1 := by positivity
  have hCM : C₁ * ((r : ℝ) * (1 + lm) + lu) ^ E ≤ C₁ * M ^ max E 1 :=
    mul_le_mul_of_nonneg_left hLE hC
  nlinarith

end Nbound

end RestrictedAPInverse.Mil26F
