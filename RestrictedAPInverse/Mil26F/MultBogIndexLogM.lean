module

public import RestrictedAPInverse.Mil26F.MultBogRoundsPoly

/-!
# [Mil26] `multbogstep`: the growth of the number `M` of forms
The iteration of `inductivemlbogstep_prop` ([Mil26] L1432-L1436) produces `M = (4 D₀ + 1)(m + m')` forms from `m` forms, with
`m' ≤ exp(C₂ (2 r log(2 η⁻¹ (m+1)))^{e₂})`.  `logM_step`: `log (M + 1)` is polynomial in `r + log (m + 1)`, with constants
independent of `m, r, m'`.  This is the bound `m ≤ exp(r^{O(1)})` of the `2^k - 1` rounds, needed for the
pigeonhole on the index sets (`MultBogIdx.exists_index_sets`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBogR

open RestrictedAPInverse

/-- The constant `a = log (2/ε) + C (2 D₀ + 1) log p` in the bound of `log (2/η (m+1))`. -/
def logEtaConst (p C : ℕ) (ε : ℝ) (D₀ : ℕ) : ℝ := Real.log (2 / ε) + C * (2 * D₀ + 1) * Real.log p

lemma logEtaConst_nonneg (p C : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (D₀ : ℕ) :
    0 ≤ logEtaConst p C ε D₀ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl2 : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  unfold logEtaConst
  positivity

/-- `log (2/η (m+1)) ≤ (a + 1)(1 + r + log (m+1))`. -/
lemma logL_bound (p C : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (D₀ m r : ℕ) :
    0 ≤ Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1)) ∧
    Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1)) ≤
      (logEtaConst p C ε D₀ + 1) * (1 + ((r : ℝ) + Real.log ((m : ℝ) + 1))) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl2 : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have ha0 := logEtaConst_nonneg p C hε hε8 D₀
  set x : ℝ := (r : ℝ) + Real.log ((m : ℝ) + 1) with hx
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hlx : Real.log ((m : ℝ) + 1) ≤ x := by rw [hx]; linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hη := propEta_pos p C hε D₀ r
  have hL1 : Real.log (2 / propEta p C ε D₀ r) = Real.log (2 / ε) + (C * (2 * D₀ * r + 1) : ℕ) * Real.log p :=
    log_two_div_propEta p C hε D₀ r
  have hL2 : 0 ≤ Real.log (2 / propEta p C ε D₀ r) := by
    rw [hL1]; push_cast; positivity
  have hL3 : Real.log (2 / propEta p C ε D₀ r) ≤ logEtaConst p C ε D₀ * (1 + x) := by
    rw [hL1]
    unfold logEtaConst
    push_cast
    have h1 : 0 ≤ (C : ℝ) * Real.log p := by positivity
    have h2 : 0 ≤ (C : ℝ) * D₀ * Real.log p := by positivity
    have h3 : (C : ℝ) * (2 * D₀ * r + 1) * Real.log p ≤ C * (2 * D₀ + 1) * Real.log p * (1 + x) := by
      have e1 : (C : ℝ) * (2 * D₀ * r + 1) * Real.log p = 2 * (C * D₀ * Real.log p) * r + C * Real.log p := by ring
      have e2 : (C : ℝ) * (2 * D₀ + 1) * Real.log p * (1 + x) =
          (2 * (C * D₀ * Real.log p) + C * Real.log p) * (1 + x) := by ring
      rw [e1, e2]
      have hrx : (r : ℝ) ≤ x := by rw [hx]; linarith
      nlinarith [mul_nonneg h2 (sub_nonneg.2 hrx), mul_nonneg h1 hx0]
    have h4 : Real.log (2 / ε) ≤ Real.log (2 / ε) * (1 + x) := by nlinarith
    nlinarith
  have hLeq : Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1)) =
      Real.log (2 / propEta p C ε D₀ r) + Real.log ((m : ℝ) + 1) :=
    Real.log_mul (by positivity) hm1.ne'
  refine ⟨by rw [hLeq]; linarith, ?_⟩
  rw [hLeq]
  nlinarith

/-- `M + 1 ≤ (4 D₀ + 1)(m + 1) (2 m')`. -/
lemma M_succ_le (D₀ m m' : ℕ) (hm' : 0 < m') :
    ((((4 * D₀ + 1) * (m + m') : ℕ) : ℝ) + 1) ≤ (4 * D₀ + 1) * ((m : ℝ) + 1) * (2 * m') := by
  push_cast
  have h1 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
  have e : (4 * (D₀ : ℝ) + 1) * ((m : ℝ) + 1) * (2 * m') - ((4 * D₀ + 1) * (m + m') + 1) =
      (4 * D₀ + 1) * ((m + 1) * (2 * m') - (m + m')) - 1 := by ring
  have h4 : (m : ℝ) + m' + 1 ≤ ((m : ℝ) + 1) * (2 * m') := by nlinarith
  have h5 : (1 : ℝ) ≤ 4 * D₀ + 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 4 * D₀ + 1)]

/-- **One round: `log (M + 1)` is polynomial in `r + log (m + 1)`.** -/
lemma logM_step (p C : ℕ) [Fact p.Prime] {C₂ e₂ ε : ℝ} (hC₂ : 0 < C₂) (he₂ : 0 < e₂) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (D₀ : ℕ) :
    ∃ K A : ℝ, 0 ≤ K ∧ 1 ≤ A ∧ ∀ (m r m' : ℕ), 0 < m' →
      (m' : ℝ) ≤ Real.exp (C₂ * (2 * r * Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1))) ^ e₂) →
      Real.log ((((4 * D₀ + 1) * (m + m') : ℕ) : ℝ) + 1) ≤ K * (1 + ((r : ℝ) + Real.log ((m : ℝ) + 1))) ^ A := by
  have ha0 := logEtaConst_nonneg p C hε hε8 D₀
  set a : ℝ := logEtaConst p C ε D₀ with ha
  set c₀ : ℝ := Real.log (4 * D₀ + 1) + Real.log 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by
    have h1 : 0 ≤ Real.log (4 * (D₀ : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _; linarith)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨c₀ + 1 + C₂ * (2 * (a + 1)) ^ e₂, max 1 (2 * e₂), by positivity, le_max_left _ _, ?_⟩
  intro m r m' hm' hm'b
  set x : ℝ := (r : ℝ) + Real.log ((m : ℝ) + 1) with hx
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hlm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hrx : (r : ℝ) ≤ x := by rw [hx]; linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmpos : (0 : ℝ) < m' := by exact_mod_cast hm'
  obtain ⟨hL0, hL⟩ := logL_bound p C hε hε8 D₀ m r
  have h2rL : 2 * (r : ℝ) * Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1)) ≤ 2 * (a + 1) * (1 + x) ^ 2 := by
    have h1 : (r : ℝ) ≤ 1 + x := by linarith
    calc 2 * (r : ℝ) * Real.log _ ≤ 2 * (1 + x) * ((a + 1) * (1 + x)) :=
          mul_le_mul (by linarith) hL hL0 (by positivity)
      _ = 2 * (a + 1) * (1 + x) ^ 2 := by ring
  have h2rL0 : 0 ≤ 2 * (r : ℝ) * Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1)) := by positivity
  have hQ : C₂ * (2 * (r : ℝ) * Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1))) ^ e₂ ≤
      C₂ * (2 * (a + 1)) ^ e₂ * (1 + x) ^ (2 * e₂) := by
    have h1 := Real.rpow_le_rpow h2rL0 h2rL he₂.le
    have h3 : (2 * (a + 1) * (1 + x) ^ 2 : ℝ) ^ e₂ = (2 * (a + 1)) ^ e₂ * ((1 + x) ^ 2 : ℝ) ^ e₂ :=
      Real.mul_rpow (by positivity) (by positivity)
    have h2 : ((1 + x) ^ 2 : ℝ) ^ e₂ = (1 + x) ^ (2 * e₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h3, h2] at h1
    calc _ ≤ C₂ * ((2 * (a + 1)) ^ e₂ * (1 + x) ^ (2 * e₂)) := mul_le_mul_of_nonneg_left h1 hC₂.le
      _ = _ := by ring
  have hlogm' : Real.log (m' : ℝ) ≤ C₂ * (2 * (r : ℝ) * Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1))) ^ e₂ :=
    (Real.log_le_iff_le_exp hmpos).2 hm'b
  have hMle := M_succ_le D₀ m m' hm'
  have hMpos : (0 : ℝ) < ((((4 * D₀ + 1) * (m + m') : ℕ) : ℝ) + 1) := by positivity
  have hlog : Real.log ((((4 * D₀ + 1) * (m + m') : ℕ) : ℝ) + 1) ≤
      Real.log (4 * D₀ + 1) + Real.log ((m : ℝ) + 1) + Real.log 2 + Real.log m' := by
    refine (Real.log_le_log hMpos hMle).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
      Real.log_mul (by norm_num) hmpos.ne']
    ring
  have hone : (1 : ℝ) ≤ (1 + x) ^ (max 1 (2 * e₂)) := Real.one_le_rpow (by linarith) (by
    exact le_trans (by norm_num) (le_max_left _ _))
  have hp1' : (1 + x) ^ (1 : ℝ) ≤ (1 + x) ^ (max 1 (2 * e₂)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hp2 : (1 + x) ^ (2 * e₂) ≤ (1 + x) ^ (max 1 (2 * e₂)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  rw [Real.rpow_one] at hp1'
  have hq0 : 0 ≤ C₂ * (2 * (a + 1)) ^ e₂ := by positivity
  have s1 := mul_le_mul_of_nonneg_left hp2 hq0
  have s2 := mul_le_mul_of_nonneg_left hone hc₀0
  have s3 := mul_le_mul_of_nonneg_left hone (by norm_num : (0 : ℝ) ≤ 1)
  have step1 : Real.log ((((4 * D₀ + 1) * (m + m') : ℕ) : ℝ) + 1) ≤
      c₀ + x + C₂ * (2 * (a + 1)) ^ e₂ * (1 + x) ^ (2 * e₂) := by
    rw [hc₀]; linarith
  have step2 : c₀ + x + C₂ * (2 * (a + 1)) ^ e₂ * (1 + x) ^ (2 * e₂) ≤
      c₀ * (1 + x) ^ (max 1 (2 * e₂)) + (1 + x) ^ (max 1 (2 * e₂)) +
        C₂ * (2 * (a + 1)) ^ e₂ * (1 + x) ^ (max 1 (2 * e₂)) := by
    linarith
  refine step1.trans (step2.trans (le_of_eq ?_))
  ring

end RestrictedAPInverse.Mil26F.MultBogR
