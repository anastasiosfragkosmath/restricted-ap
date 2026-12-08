module

public import RestrictedAPInverse.Mil26F.MLBogStepProp

/-!
# [Mil26] `multbogstep`: polynomial bounds for the iteration
The sizes `r` of the rounds of `inductivemlbogstep_prop` grow polynomially: `Rpp ≤ CV (1 + log(2/η₀))^{AV}` with
`η₀ = exp(-(C₁ (r + log(2/η))^{e₁}))`, `η = ε p^{-C (2 D₀ r + 1)}`, hence `Rpp ≤ K (1 + r)^A` with `K, A` independent of `r`
(`rpp_bound`).  `pb_comp` composes such bounds (`y ≤ K₁ (1+x)^{A₁}`, `z ≤ K₂ (1+y)^{A₂}` give `z ≤ K (1+x)^A`), `pb_mono` weakens
the exponent.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBogR

open RestrictedAPInverse

lemma one_le_rpow_one_add {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) : 1 ≤ (1 + x) ^ A :=
  Real.one_le_rpow (by linarith) hA

/-- Weakening of the exponent. -/
lemma pb_mono {K A A' x y : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hA : A ≤ A') (h : y ≤ K * (1 + x) ^ A) :
    y ≤ K * (1 + x) ^ A' :=
  h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hA) hK)

/-- Composition of polynomial bounds. -/
lemma pb_comp {K₁ A₁ K₂ A₂ x y z : ℝ} (hK₁ : 0 ≤ K₁) (hA₁ : 0 ≤ A₁) (hK₂ : 0 ≤ K₂) (hA₂ : 0 ≤ A₂) (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hy : y ≤ K₁ * (1 + x) ^ A₁) (hz : z ≤ K₂ * (1 + y) ^ A₂) :
    z ≤ K₂ * (1 + K₁) ^ A₂ * (1 + x) ^ (A₁ * A₂) := by
  have h1 : 1 + y ≤ (1 + K₁) * (1 + x) ^ A₁ := by
    have := one_le_rpow_one_add hx hA₁
    nlinarith
  have h2 : (1 + y) ^ A₂ ≤ ((1 + K₁) * (1 + x) ^ A₁) ^ A₂ :=
    Real.rpow_le_rpow (by linarith) h1 hA₂
  rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)] at h2
  calc z ≤ K₂ * (1 + y) ^ A₂ := hz
    _ ≤ K₂ * ((1 + K₁) ^ A₂ * (1 + x) ^ (A₁ * A₂)) := mul_le_mul_of_nonneg_left h2 hK₂
    _ = _ := by ring

/-- Sum of polynomial bounds (with the larger exponent). -/
lemma pb_add {K A K' A' x y z : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (hx : 0 ≤ x) (hy : y ≤ K * (1 + x) ^ A)
    (hz : z ≤ K' * (1 + x) ^ A') : y + z ≤ (K + K') * (1 + x) ^ (max A A') := by
  have h1 := pb_mono hK hx (le_max_left A A') hy
  have h2 := pb_mono hK' hx (le_max_right A A') hz
  linarith

lemma log_two_div_propEta (p C : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (D r : ℕ) :
    Real.log (2 / propEta p C ε D r) = Real.log (2 / ε) + (C * (2 * D * r + 1) : ℕ) * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have : 2 / propEta p C ε D r = 2 / ε * (p : ℝ) ^ (C * (2 * D * r + 1)) := by
    unfold propEta
    field_simp
  rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]

lemma log_two_div_propEta0 (C₁ e₁ : ℝ) (r : ℕ) (η : ℝ) :
    Real.log (2 / propEta0 C₁ e₁ r η) = Real.log 2 + C₁ * ((r : ℝ) + Real.log (2 / η)) ^ e₁ := by
  unfold propEta0
  rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **`Rpp` is polynomial in `r`**, with constants independent of `r`. -/
lemma rpp_bound (p C : ℕ) [Fact p.Prime] {CV AV C₁ e₁ ε : ℝ} (hCV : 0 < CV) (hAV : 0 < AV) (hC₁ : 0 < C₁)
    (he₁ : 0 < e₁) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (D : ℕ) :
    ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ ∀ (r : ℕ) (R : ℝ),
      R ≤ CV * (1 + Real.log (2 / propEta0 C₁ e₁ r (propEta p C ε D r))) ^ AV → R ≤ K * (1 + (r : ℝ)) ^ A := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl2 : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := 1 + Real.log (2 / ε) + C * (2 * D + 1) * Real.log p with ha
  have ha0 : 0 ≤ a := by positivity
  set b : ℝ := 1 + Real.log 2 + C₁ * a ^ e₁ with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨CV * b ^ AV, e₁ * AV, by positivity, by positivity, fun r R hR => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hX : (r : ℝ) + Real.log (2 / propEta p C ε D r) ≤ a * (1 + r) := by
    rw [log_two_div_propEta p C hε]
    push_cast
    have h1 : 0 ≤ (r : ℝ) * (Real.log (2 / ε)) := by positivity
    have h2 : 0 ≤ (r : ℝ) * (C * (2 * D + 1) * Real.log p) := by positivity
    have h3 : 0 ≤ (C : ℝ) * Real.log p := by positivity
    have h4 : 0 ≤ (C : ℝ) * D * Real.log p * r := by positivity
    rw [ha]
    nlinarith
  have hXnn : 0 ≤ (r : ℝ) + Real.log (2 / propEta p C ε D r) := by
    rw [log_two_div_propEta p C hε]; push_cast; positivity
  have hpow : ((r : ℝ) + Real.log (2 / propEta p C ε D r)) ^ e₁ ≤ a ^ e₁ * (1 + (r : ℝ)) ^ e₁ := by
    rw [← Real.mul_rpow ha0 (by linarith)]
    exact Real.rpow_le_rpow hXnn hX he₁.le
  have h1r := one_le_rpow_one_add hr0 he₁.le
  have hbase : 1 + Real.log (2 / propEta0 C₁ e₁ r (propEta p C ε D r)) ≤ b * (1 + (r : ℝ)) ^ e₁ := by
    rw [log_two_div_propEta0, hb]
    have : 0 ≤ C₁ := hC₁.le
    nlinarith [mul_le_mul_of_nonneg_left hpow this]
  have hbase0 : 0 ≤ 1 + Real.log (2 / propEta0 C₁ e₁ r (propEta p C ε D r)) := by
    rw [log_two_div_propEta0]
    have : 0 ≤ C₁ * ((r : ℝ) + Real.log (2 / propEta p C ε D r)) ^ e₁ :=
      mul_nonneg hC₁.le (Real.rpow_nonneg hXnn _)
    linarith
  have h2 := Real.rpow_le_rpow hbase0 hbase hAV.le
  rw [Real.mul_rpow hb0 (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)] at h2
  calc R ≤ _ := hR
    _ ≤ CV * (b ^ AV * (1 + (r : ℝ)) ^ (e₁ * AV)) := mul_le_mul_of_nonneg_left h2 hCV.le
    _ = _ := by ring

end RestrictedAPInverse.Mil26F.MultBogR
