module

public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [Mil26] Phase 1: bookkeeping of the constants
Supporting material for `Mil26.phase1mainres#assembly` ([Mil26] L1337-L1339): the quasipolynomial bounds needed to chain
Steps 1.1-1.3.

* `qpLower_le_of_log`: `exp(-K L^A) ≤ T` if `-log T ≤ K L^A`;
* `exp_neg_mul_log`: `exp(-(D log(2/c))) = (c/2)^D`;
* `chain_bound`: for the data of Step 1.2 (`m ≤ (2/c)^{D₂}`, `r ≤ k(C log(2/c₂) + 1) + 1`, `ℓ ≤ ⌊log₂ m⌋ + 1`) with
  `c₂ = (c/2)^D`, the quantities `c₂ p^{-(2kr+k+4)}` and `p^{-ℓ(kr+2)r^k}(c/2)^{D₁}` are at least `qpLower K (k+2) c`,
  with `K` depending only on `p, k, D, D₁, D₂, C`. This is where the product form `ℓ s r^k` of Step 1.2 is absorbed:
  with `m ≤ (2/c)^{O(1)}` every factor is polynomial in `log(2/c)`;
* `qp_chain`: the composition with the constants of Step 1.3, and the final choice of `K, A`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse

lemma qpLower_le_of_log {K A c T : ℝ} (hT : 0 < T) (h : -Real.log T ≤ K * Real.log (2 / c) ^ A) :
    qpLower K A c ≤ T := by
  unfold qpLower
  calc Real.exp (-(K * Real.log (2 / c) ^ A)) ≤ Real.exp (Real.log T) := Real.exp_le_exp.2 (by linarith)
    _ = T := Real.exp_log hT

lemma exp_neg_mul_log {c : ℝ} (hc : 0 < c) (D : ℝ) : Real.exp (-(D * Real.log (2 / c))) = (c / 2) ^ D := by
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_div (by norm_num) hc.ne', Real.log_div hc.ne' (by norm_num)]
  ring

lemma bound_aux (k : ℕ) {u a b R Λ : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR0 : 0 ≤ R)
    (hR : R ≤ a * u) (hΛ : Λ ≤ b * u) :
    Λ * (k * R + 2) * R ^ k ≤ b * (k * a + 2) * a ^ k * u ^ (k + 2) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : (k : ℝ) * R + 2 ≤ (k * a + 2) * u := by
    have : (k : ℝ) * R ≤ k * (a * u) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
    nlinarith
  have h2 : R ^ k ≤ (a * u) ^ k := pow_le_pow_left₀ hR0 hR k
  have h3 : 0 ≤ (k : ℝ) * R + 2 := by positivity
  calc Λ * (k * R + 2) * R ^ k ≤ (b * u) * ((k * a + 2) * u) * (a * u) ^ k := by
        refine mul_le_mul (mul_le_mul hΛ h1 h3 (by positivity)) h2 (by positivity) (by positivity)
    _ = b * (k * a + 2) * a ^ k * u ^ (k + 2) := by
        rw [mul_pow]; ring

/-- The constant of `chain_bound` at the level of `u = log(2/c)/log 2`. -/
def chainKu (k : ℕ) (a b D D₁ ℓ₀ lp : ℝ) : ℝ :=
  D * ℓ₀ + D₁ * ℓ₀ + ((2 * k * a + k + 4) + b * (k * a + 2) * a ^ k) * lp

lemma chainKu_nonneg (k : ℕ) {a b D D₁ ℓ₀ lp : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (hD₁ : 0 ≤ D₁)
    (hl : 0 ≤ ℓ₀) (hp : 0 ≤ lp) : 0 ≤ chainKu k a b D D₁ ℓ₀ lp := by
  unfold chainKu; positivity

lemma exps_bound (k r ℓ : ℕ) {u a b D D₁ ℓ₀ lp : ℝ} (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hD₁ : 0 ≤ D₁) (hl : 0 ≤ ℓ₀) (hp : 0 ≤ lp) (hru : (r : ℝ) ≤ a * u) (hℓu : (ℓ : ℝ) ≤ b * u) :
    D * (ℓ₀ * u) + ((2 * k * r + k + 4 : ℕ) : ℝ) * lp ≤ chainKu k a b D D₁ ℓ₀ lp * u ^ (k + 2) ∧
    D₁ * (ℓ₀ * u) + ((ℓ * (k * r + 2) * r ^ k : ℕ) : ℝ) * lp ≤ chainKu k a b D D₁ ℓ₀ lp * u ^ (k + 2) := by
  have hu0 : 0 ≤ u := by linarith
  have hu_le : u ≤ u ^ (k + 2) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (k + 2) := pow_le_pow_right₀ hu (by omega)
  have hupos : (0 : ℝ) ≤ u ^ (k + 2) := by positivity
  have hKu' : chainKu k a b D D₁ ℓ₀ lp * u ^ (k + 2) = D * ℓ₀ * u ^ (k + 2) + D₁ * ℓ₀ * u ^ (k + 2) +
      (2 * k * a + k + 4) * lp * u ^ (k + 2) + b * (k * a + 2) * a ^ k * lp * u ^ (k + 2) := by
    unfold chainKu; ring
  have hbd := bound_aux k hu ha hb (Nat.cast_nonneg r) hru hℓu
  have hE : ((2 * k * r + k + 4 : ℕ) : ℝ) ≤ (2 * k * a + k + 4) * u := by
    push_cast
    have e0 : (2 * (k : ℝ) * r) ≤ 2 * k * (a * u) :=
      mul_le_mul_of_nonneg_left hru (by positivity : (0 : ℝ) ≤ 2 * k)
    have e1 : (k : ℝ) ≤ k * u := le_mul_of_one_le_right (Nat.cast_nonneg k) hu
    have e3 : (2 * k * a + k + 4) * u = 2 * k * (a * u) + k * u + 4 * u := by ring
    linarith
  have h1 : D * (ℓ₀ * u) ≤ D * ℓ₀ * u ^ (k + 2) := by
    calc D * (ℓ₀ * u) = D * ℓ₀ * u := by ring
      _ ≤ D * ℓ₀ * u ^ (k + 2) := mul_le_mul_of_nonneg_left hu_le (by positivity)
  have h1' : D₁ * (ℓ₀ * u) ≤ D₁ * ℓ₀ * u ^ (k + 2) := by
    calc D₁ * (ℓ₀ * u) = D₁ * ℓ₀ * u := by ring
      _ ≤ D₁ * ℓ₀ * u ^ (k + 2) := mul_le_mul_of_nonneg_left hu_le (by positivity)
  have h2 : ((2 * k * r + k + 4 : ℕ) : ℝ) * lp ≤ (2 * k * a + k + 4) * lp * u ^ (k + 2) := by
    calc _ ≤ (2 * k * a + k + 4) * u * lp := mul_le_mul_of_nonneg_right hE hp
      _ = (2 * k * a + k + 4) * lp * u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu_le (by positivity)
  have h2' : ((ℓ * (k * r + 2) * r ^ k : ℕ) : ℝ) * lp ≤ b * (k * a + 2) * a ^ k * lp * u ^ (k + 2) := by
    have : ((ℓ * (k * r + 2) * r ^ k : ℕ) : ℝ) = (ℓ : ℝ) * (k * r + 2) * (r : ℝ) ^ k := by push_cast; ring
    rw [this]
    calc _ ≤ b * (k * a + 2) * a ^ k * u ^ (k + 2) * lp := mul_le_mul_of_nonneg_right hbd hp
      _ = _ := by ring
  have h3 : 0 ≤ D₁ * ℓ₀ * u ^ (k + 2) := by positivity
  have h4 : 0 ≤ b * (k * a + 2) * a ^ k * lp * u ^ (k + 2) := by positivity
  have h5 : 0 ≤ D * ℓ₀ * u ^ (k + 2) := by positivity
  have h6 : 0 ≤ (2 * k * a + k + 4) * lp * u ^ (k + 2) := by positivity
  constructor <;> linarith

theorem chain_bound (p k : ℕ) (hp : 2 ≤ p) (D₁ D₂ D C₂₁ : ℝ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD : 0 ≤ D)
    (hC : 0 ≤ C₂₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ (m r ℓ : ℕ), (m : ℝ) ≤ (2 / c) ^ D₂ →
      (r : ℝ) ≤ k * (C₂₁ * Real.log (2 * (Real.exp (-(D * Real.log (2 / c))))⁻¹) + 1) + 1 →
      ℓ ≤ Nat.log 2 m + 1 →
      qpLower K ((k + 2 : ℕ) : ℝ) c ≤ Real.exp (-(D * Real.log (2 / c))) * ((p : ℝ) ^ (2 * k * r + k + 4))⁻¹ ∧
      qpLower K ((k + 2 : ℕ) : ℝ) c ≤ ((p : ℝ) ^ (ℓ * (k * r + 2) * r ^ k))⁻¹ * Real.exp (-(D₁ * Real.log (2 / c))) := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a = k * C₂₁ * Real.log 2 * (1 + D) + (k + 1) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b = D₂ + 1 := ⟨_, by positivity, rfl⟩
  have hKu0 := chainKu_nonneg k ha0 hb0 hD hD₁ hl0.le hlp.le
  refine ⟨chainKu k a b D D₁ (Real.log 2) (Real.log p) / Real.log 2 ^ (k + 2), by positivity, ?_⟩
  intro c hc hc1 m r ℓ hm hr hℓ
  have hLℓ : Real.log 2 ≤ Real.log (2 / c) := log_two_le_log_two_div hc hc1
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log (2 / c) / Real.log 2 := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hl0]; linarith
  have hLu : Real.log (2 / c) = Real.log 2 * u := by rw [hu]; field_simp
  have hlog2 : Real.log (2 * (Real.exp (-(D * Real.log (2 / c))))⁻¹) = Real.log 2 + D * Real.log (2 / c) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_exp]; ring
  have hru : (r : ℝ) ≤ a * u := by
    rw [hlog2] at hr
    have h1 : (r : ℝ) ≤ k * C₂₁ * Real.log 2 + k * C₂₁ * D * Real.log (2 / c) + (k + 1) := by nlinarith
    have h2 : k * C₂₁ * Real.log 2 ≤ k * C₂₁ * Real.log 2 * u := by
      have : 0 ≤ k * C₂₁ * Real.log 2 := by positivity
      nlinarith
    have h3 : (k : ℝ) + 1 ≤ (k + 1) * u := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h4 : k * C₂₁ * D * Real.log (2 / c) = k * C₂₁ * Real.log 2 * D * u := by rw [hLu]; ring
    have : a * u = k * C₂₁ * Real.log 2 * (1 + D) * u + (k + 1) * u := by rw [ha]; ring
    nlinarith
  have hmL : Real.log m ≤ D₂ * Real.log (2 / c) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      exact mul_nonneg hD₂ (by linarith)
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hpos
      calc Real.log m ≤ Real.log ((2 / c) ^ D₂) := Real.log_le_log hmpos hm
        _ = D₂ * Real.log (2 / c) := by rw [Real.log_rpow (by positivity)]
  have hlogb : (Nat.log 2 m : ℝ) ≤ D₂ * u := by
    have h1 : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
      have := Real.natLog_le_logb m 2
      simpa using this
    have h2 : Real.logb 2 m ≤ D₂ * u := by
      rw [Real.logb, div_le_iff₀ hl0]
      calc Real.log m ≤ D₂ * Real.log (2 / c) := hmL
        _ = D₂ * u * Real.log 2 := by rw [hLu]; ring
    linarith
  have hℓu : (ℓ : ℝ) ≤ b * u := by
    have h1 : (ℓ : ℝ) ≤ Nat.log 2 m + 1 := by exact_mod_cast hℓ
    rw [hb]
    nlinarith
  obtain ⟨he1, he2⟩ := exps_bound k r ℓ hu1 ha0 hb0 hD hD₁ hl0.le hlp.le hru hℓu
  have hKL : (chainKu k a b D D₁ (Real.log 2) (Real.log p) / Real.log 2 ^ (k + 2)) *
      Real.log (2 / c) ^ ((k + 2 : ℕ) : ℝ) = chainKu k a b D D₁ (Real.log 2) (Real.log p) * u ^ (k + 2) := by
    rw [Real.rpow_natCast, hLu, mul_pow]
    field_simp
  constructor
  · refine qpLower_le_of_log (by positivity) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow, hKL, hLu]
    linarith
  · refine qpLower_le_of_log (by positivity) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow, hKL, hLu]
    linarith

lemma qpUpper_of_qpLower_le {K A c K' A' c' : ℝ} (h : qpLower K A c ≤ qpLower K' A' c') :
    qpUpper K' A' c' ≤ qpUpper K A c := by
  unfold qpLower at h
  unfold qpUpper
  have := Real.exp_le_exp.1 h
  linarith

/-- Step 1.3 and the final bookkeeping: if `q = qpLower K₅ A₅ c` and `C₁, C₂, C₃ ≥ 0`, there are `K, A ≥ 0` (depending only on
`K₅, A₅, C₁, C₂, C₃`) such that for every `0 < c ≤ 1`: `qpUpper C₁ C₂ q ≤ qpUpper K A c`, `qpLower K A c ≤ q` and
`qpLower K A c ≤ (q/2)^{C₃}`. -/
theorem qp_chain {K₅ A₅ C₁ C₂ C₃ : ℝ} (hK₅ : 0 ≤ K₅) (hA₅ : 0 ≤ A₅) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) :
    ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      qpUpper C₁ C₂ (qpLower K₅ A₅ c) ≤ qpUpper K A c ∧ qpLower K A c ≤ qpLower K₅ A₅ c ∧
      qpLower K A c ≤ (qpLower K₅ A₅ c / 2) ^ C₃ := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = C₁ * (K₅ + Real.log 2 ^ (1 - A₅)) ^ C₂ := ⟨_, rfl⟩
  obtain ⟨Aa, hAa⟩ : ∃ Aa : ℝ, Aa = C₂ * A₅ := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = C₃ * (K₅ + Real.log 2 ^ (1 - A₅)) := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by rw [hKa]; positivity
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hAa0 : 0 ≤ Aa := by rw [hAa]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max Aa A₅ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact le_trans hAa0 (le_max_left _ _)
  have hAa_le : Aa ≤ A := by rw [hA]; exact le_max_left _ _
  have hA₅_le : A₅ ≤ A := by rw [hA]; exact le_max_right _ _
  have hKa' : 0 ≤ Ka * Real.log 2 ^ (Aa - A) := by positivity
  have hK₅' : 0 ≤ K₅ * Real.log 2 ^ (A₅ - A) := by positivity
  have hKc' : 0 ≤ Kc * Real.log 2 ^ (A₅ - A) := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Ka * Real.log 2 ^ (Aa - A) + K₅ * Real.log 2 ^ (A₅ - A) +
      Kc * Real.log 2 ^ (A₅ - A) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K, A, hK0, hA0, ?_⟩
  intro c hc hc1
  have hq0 : 0 < qpLower K₅ A₅ c := qpLower_pos _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- (a)
    have h1 := qpLower_comp hC₁ hC₂ hK₅ hA₅ hc hc1
    rw [← hKa, ← hAa] at h1
    have h2 : qpUpper C₁ C₂ (qpLower K₅ A₅ c) ≤ qpUpper Ka Aa c := qpUpper_of_qpLower_le h1
    refine h2.trans ((qpUpper_le_of_exponent_le hKa0 hAa_le hc hc1).trans ?_)
    exact qpUpper_mono (by rw [hK]; linarith) hc hc1
  · have h1 := qpLower_le_of_exponent_le hK₅ hA₅_le hc hc1
    exact (qpLower_anti (by rw [hK]; linarith) hc hc1).trans h1
  · -- (c)
    have hq' : qpLower (K₅ + Real.log 2 ^ (1 - A₅)) A₅ c ≤ qpLower K₅ A₅ c / 2 := by
      have hL : Real.log 2 ≤ Real.log (2 / c) := log_two_le_log_two_div hc hc1
      have hLpos : 0 < Real.log (2 / c) := lt_of_lt_of_le hl0 hL
      have h1 : Real.log 2 ≤ Real.log 2 ^ (1 - A₅) * Real.log (2 / c) ^ A₅ := by
        have e : Real.log 2 = Real.log 2 ^ (1 - A₅) * Real.log 2 ^ A₅ := by
          rw [← Real.rpow_add hl0]; simp
        calc Real.log 2 = Real.log 2 ^ (1 - A₅) * Real.log 2 ^ A₅ := e
          _ ≤ Real.log 2 ^ (1 - A₅) * Real.log (2 / c) ^ A₅ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le hL hA₅) (Real.rpow_nonneg hl0.le _)
      unfold qpLower
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      calc Real.exp (-((K₅ + Real.log 2 ^ (1 - A₅)) * Real.log (2 / c) ^ A₅)) * 2
          = Real.exp (-((K₅ + Real.log 2 ^ (1 - A₅)) * Real.log (2 / c) ^ A₅) + Real.log 2) := by
            rw [Real.exp_add, ← h2]
        _ ≤ Real.exp (-(K₅ * Real.log (2 / c) ^ A₅)) := by
            apply Real.exp_le_exp.2
            nlinarith
    have hq'0 : 0 ≤ qpLower (K₅ + Real.log 2 ^ (1 - A₅)) A₅ c := (qpLower_pos _ _ _).le
    have h3 : qpLower Kc A₅ c ≤ (qpLower K₅ A₅ c / 2) ^ C₃ := by
      calc qpLower Kc A₅ c = (qpLower (K₅ + Real.log 2 ^ (1 - A₅)) A₅ c) ^ C₃ := by
            unfold qpLower
            rw [← Real.exp_mul, hKc]
            congr 1
            ring
        _ ≤ _ := Real.rpow_le_rpow hq'0 hq' hC₃
    have h4 := qpLower_le_of_exponent_le hKc0 hA₅_le hc hc1
    exact ((qpLower_anti (by rw [hK]; linarith) hc hc1).trans h4).trans h3

end RestrictedAPInverse.Mil26F
