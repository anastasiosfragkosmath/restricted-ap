module

public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# [Mil26] Phase 3: the polylogarithmic bookkeeping of the constants

Tools for turning the polynomial bounds of `multbogstep` (`Rb ≤ K (1 + r₂)^E`, `log (Mf + 1) ≤ K' (1 + r₂)^{E'}`, the
codimension of `U`, `r₂ ≤ qpUpper K₂ A₂ c`) into the bounds `s ≤ qpUpper K₃ A₃ c`, `qpLower K₃ A₃ c ≤ c₃` and the lower bound
for the number of respected quadruples of the conclusion of `Phase3Stmt`.  `consts` produces `K₃, A₃` from the constants of the
inputs, independent of `c` and of the instance.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.Ph3Qp

open RestrictedAPInverse

section Tools

variable {c : ℝ}

lemma qp_zero (C c : ℝ) : qpUpper C 0 c = C := by simp [qpUpper]

lemma ub_up {y K A A' : ℝ} (hK : 0 ≤ K) (hA : A ≤ A') (hc : 0 < c) (hc1 : c ≤ 1) (h : y ≤ qpUpper K A c) :
    y ≤ qpUpper (K * Real.log 2 ^ (A - A')) A' c :=
  h.trans (qpUpper_le_of_exponent_le hK hA hc hc1)

lemma ub_mul {y z K A K' A' : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : y ≤ qpUpper K A c) (h2 : z ≤ qpUpper K' A' c) : y * z ≤ qpUpper (K * K') (A + A') c := by
  have hL := log_two_div_pos hc hc1
  unfold qpUpper at h1 h2 ⊢
  calc y * z ≤ (K * Real.log (2 / c) ^ A) * (K' * Real.log (2 / c) ^ A') := mul_le_mul h1 h2 hz (hy.trans h1)
    _ = K * K' * Real.log (2 / c) ^ (A + A') := by rw [Real.rpow_add hL]; ring

lemma ub_mulc {y K A C : ℝ} (hC : 0 ≤ C) (h : y ≤ qpUpper K A c) : C * y ≤ qpUpper (C * K) A c := by
  unfold qpUpper at h ⊢
  calc C * y ≤ C * (K * Real.log (2 / c) ^ A) := mul_le_mul_of_nonneg_left h hC
    _ = C * K * Real.log (2 / c) ^ A := by ring

lemma ub_const {y C : ℝ} (h : y ≤ C) : y ≤ qpUpper C 0 c := by rw [qp_zero]; exact h

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma ub_add_ex {K A K' A' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∃ K'' A'' : ℝ, 0 ≤ K'' ∧ A ≤ A'' ∧ A' ≤ A'' ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ y z : ℝ,
      y ≤ qpUpper K A c → z ≤ qpUpper K' A' c → y + z ≤ qpUpper K'' A'' c := by
  have hl := log_two_pos'
  refine ⟨K * Real.log 2 ^ (A - max A A') + K' * Real.log 2 ^ (A' - max A A'), max A A', by positivity,
    le_max_left _ _, le_max_right _ _, ?_⟩
  intro c hc hc1 y z hy hz
  have h1 := ub_up hK (le_max_left A A') hc hc1 hy
  have h2 := ub_up hK' (le_max_right A A') hc hc1 hz
  have h4 : qpUpper (K * Real.log 2 ^ (A - max A A') + K' * Real.log 2 ^ (A' - max A A')) (max A A') c =
      qpUpper (K * Real.log 2 ^ (A - max A A')) (max A A') c +
        qpUpper (K' * Real.log 2 ^ (A' - max A A')) (max A A') c := by
    rw [← qpUpper_add]
  rw [h4]
  linarith

lemma ub_pow1_ex {K A E : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ K'' A'' : ℝ, 0 ≤ K'' ∧ 0 ≤ A'' ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ y : ℝ, 0 ≤ y → y ≤ qpUpper K A c →
      (1 + y) ^ E ≤ qpUpper K'' A'' c := by
  have hl := log_two_pos'
  refine ⟨(Real.log 2 ^ (0 - A) + K) ^ E, A * E, by positivity, by positivity, ?_⟩
  intro c hc hc1 y hy h
  have hL := log_two_div_pos hc hc1
  have h1 : (1 : ℝ) ≤ qpUpper (Real.log 2 ^ (0 - A)) A c := by
    have := ub_up (y := (1 : ℝ)) (K := 1) (A := 0) (A' := A) zero_le_one hA hc hc1 (by rw [qp_zero])
    simpa using this
  have h2 : 1 + y ≤ qpUpper (Real.log 2 ^ (0 - A) + K) A c := by
    have := qpUpper_add (Real.log 2 ^ (0 - A)) K A c
    linarith
  have h3 := Real.rpow_le_rpow (by positivity) h2 hE
  refine h3.trans (le_of_eq ?_)
  unfold qpUpper
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]

lemma ub_join3_ex {K₁ A₁ K₂ A₂ K₃ A₃ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hA₁ : 0 ≤ A₁) :
    ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ y : ℝ,
      (y ≤ qpUpper K₁ A₁ c ∨ y ≤ qpUpper K₂ A₂ c ∨ y ≤ qpUpper K₃ A₃ c) → y ≤ qpUpper K A c := by
  have hl := log_two_pos'
  set m : ℝ := max A₁ (max A₂ A₃) with hm
  have h1 : A₁ ≤ m := le_max_left _ _
  have h2 : A₂ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : A₃ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K₁ * Real.log 2 ^ (A₁ - m) + K₂ * Real.log 2 ^ (A₂ - m) + K₃ * Real.log 2 ^ (A₃ - m), m,
    by positivity, le_trans hA₁ h1, ?_⟩
  intro c hc hc1 y hy
  have p1 : 0 ≤ K₁ * Real.log 2 ^ (A₁ - m) := by positivity
  have p2 : 0 ≤ K₂ * Real.log 2 ^ (A₂ - m) := by positivity
  have p3 : 0 ≤ K₃ * Real.log 2 ^ (A₃ - m) := by positivity
  rcases hy with hy | hy | hy
  · exact (ub_up hK₁ h1 hc hc1 hy).trans (qpUpper_mono (by linarith) hc hc1)
  · exact (ub_up hK₂ h2 hc hc1 hy).trans (qpUpper_mono (by linarith) hc hc1)
  · exact (ub_up hK₃ h3 hc hc1 hy).trans (qpUpper_mono (by linarith) hc hc1)

end Tools

section Tails

/-- `(p^m)⁻¹ = exp(-(m log p))`. -/
lemma inv_pow_eq_exp (p : ℕ) [Fact p.Prime] (m : ℕ) : ((p : ℝ) ^ m)⁻¹ = Real.exp (-((m : ℝ) * Real.log p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hp]

/-- Tail (b): `qpLower ≤ (p^m)⁻¹` from `m log p ≤ qpUpper`. -/
lemma tail_b (p : ℕ) [Fact p.Prime] (k N Rb Rf : ℕ) {X : ℝ} (hRf : Rf ≤ Rb)
    (h : ((k : ℝ) * Real.log p * (N + 8)) * Rb + 2 * k * N * Real.log p ≤ X) :
    Real.exp (-X) ≤ ((p : ℝ) ^ (k * (N * Rb + ((4 * Rf + N) + (4 * Rf + N)))))⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hRf' : (Rf : ℝ) ≤ Rb := by exact_mod_cast hRf
  have hk : (0 : ℝ) ≤ k * Real.log p := by positivity
  rw [inv_pow_eq_exp]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have h1 : (k : ℝ) * Real.log p * Rf ≤ k * Real.log p * Rb := mul_le_mul_of_nonneg_left hRf' hk
  have e : ((k : ℝ) * ((N : ℝ) * Rb + (4 * Rf + N + (4 * Rf + N)))) * Real.log p =
      (k * Real.log p) * (N * Rb) + 8 * ((k * Real.log p) * Rf) + 2 * k * N * Real.log p := by ring
  have e2 : ((k : ℝ) * Real.log p * (N + 8)) * Rb = (k * Real.log p) * (N * Rb) + 8 * ((k * Real.log p) * Rb) := by
    ring
  rw [e]
  linarith

/-- Tail (c): the lower bound of the number of respected quadruples. -/
lemma tail_c (p : ℕ) [Fact p.Prime] (Rf Mf : ℕ) {X codim : ℝ}
    (h : 8 * ((Rf : ℝ) * Real.log ((Mf : ℝ) + 1)) + 3 * Real.log p * codim + Real.log (8 / 7) ≤ X) :
    Real.exp (-X) * ((Mf : ℝ) + 1) ^ (2 * (4 * Rf)) ≤ (7 / 8) * Real.exp (-(3 * (codim * Real.log p))) := by
  have hMpos : (0 : ℝ) < (Mf : ℝ) + 1 := by positivity
  have e1 : ((Mf : ℝ) + 1) ^ (2 * (4 * Rf)) =
      Real.exp (((2 * (4 * Rf) : ℕ) : ℝ) * Real.log ((Mf : ℝ) + 1)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hMpos]
  have e2 : (7 / 8 : ℝ) = Real.exp (-Real.log (8 / 7)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith

end Tails

section Consts

/-- **The constants of the conclusion of `Phase3Stmt`**: see the module docstring. -/
lemma consts (p : ℕ) [Fact p.Prime] (k N : ℕ) {K E K' E' K₁ A₁ K₂ A₂ : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hK' : 0 ≤ K') (hE' : 0 ≤ E') (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hA₂ : 0 ≤ A₂) :
    ∃ K₃ A₃ : ℝ, 0 ≤ K₃ ∧ 0 ≤ A₃ ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ (codim : ℝ) (r₂ Rb Rf Mf : ℕ), 0 ≤ codim →
      Rf ≤ Rb → codim ≤ qpUpper K₁ A₁ c → (r₂ : ℝ) ≤ qpUpper K₂ A₂ c → (Rb : ℝ) ≤ K * (1 + (r₂ : ℝ)) ^ E →
      Real.log ((Mf : ℝ) + 1) ≤ K' * (1 + (r₂ : ℝ)) ^ E' →
      (((4 * Rf + N) + (4 * Rf + N) : ℕ) : ℝ) ≤ qpUpper K₃ A₃ c ∧
      qpLower K₃ A₃ c ≤ ((p : ℝ) ^ (k * (N * Rb + ((4 * Rf + N) + (4 * Rf + N)))))⁻¹ ∧
      qpLower K₃ A₃ c * ((Mf : ℝ) + 1) ^ (2 * (4 * Rf)) ≤ (7 / 8) * Real.exp (-(3 * (codim * Real.log p))) := by
  have hl := log_two_pos'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hl87 : 0 ≤ Real.log (8 / 7) := Real.log_nonneg (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨Kp1, Ap1, hKp1, hAp1, hpw1⟩ := ub_pow1_ex hK₂ hA₂ hE
  obtain ⟨Kp2, Ap2, hKp2, hAp2, hpw2⟩ := ub_pow1_ex hK₂ hA₂ hE'
  obtain ⟨Ks, As, hKs, hs1, hs2, hs⟩ := ub_add_ex (K := 8 * (K * Kp1)) (A := Ap1) (K' := 2 * N) (A' := 0)
    (by positivity) (by positivity)
  obtain ⟨Kt, At, hKt, ht1, ht2, ht⟩ := ub_add_ex (K := (k * Real.log p * (N + 8)) * (K * Kp1)) (A := Ap1)
    (K' := 2 * k * N * Real.log p) (A' := 0) (by positivity) (by positivity)
  obtain ⟨Kc1, Ac1, hKc1, hc11, hc12, hc1'⟩ := ub_add_ex (K := 8 * ((K * Kp1) * (K' * Kp2))) (A := Ap1 + Ap2)
    (K' := 3 * Real.log p * K₁) (A' := A₁) (by positivity) (by positivity)
  obtain ⟨Kc, Ac, hKc, hc21, hc22, hc2'⟩ := ub_add_ex (K := Kc1) (A := Ac1) (K' := Real.log (8 / 7)) (A' := 0)
    hKc1 hl87
  obtain ⟨K₃, A₃, hK₃, hA₃, hjoin⟩ := ub_join3_ex (K₁ := Ks) (A₁ := As) (K₂ := Kt) (A₂ := At) (K₃ := Kc)
    (A₃ := Ac) hKs hKt hKc (le_trans hAp1 hs1)
  refine ⟨K₃, A₃, hK₃, hA₃, ?_⟩
  intro c hc hc1 codim r₂ Rb Rf Mf hcodim0 hRf hcodim hr₂ hRb hLM
  have hRbub : (Rb : ℝ) ≤ qpUpper (K * Kp1) Ap1 c := by
    have := hpw1 c hc hc1 r₂ (Nat.cast_nonneg _) hr₂
    calc (Rb : ℝ) ≤ K * (1 + (r₂ : ℝ)) ^ E := hRb
      _ ≤ K * qpUpper Kp1 Ap1 c := mul_le_mul_of_nonneg_left this hK
      _ = qpUpper (K * Kp1) Ap1 c := by unfold qpUpper; ring
  have hLMub : Real.log ((Mf : ℝ) + 1) ≤ qpUpper (K' * Kp2) Ap2 c := by
    have := hpw2 c hc hc1 r₂ (Nat.cast_nonneg _) hr₂
    calc Real.log ((Mf : ℝ) + 1) ≤ K' * (1 + (r₂ : ℝ)) ^ E' := hLM
      _ ≤ K' * qpUpper Kp2 Ap2 c := mul_le_mul_of_nonneg_left this hK'
      _ = qpUpper (K' * Kp2) Ap2 c := by unfold qpUpper; ring
  have hLM0 : 0 ≤ Real.log ((Mf : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ Mf := Nat.cast_nonneg _; linarith)
  have hRf' : (Rf : ℝ) ≤ Rb := by exact_mod_cast hRf
  have hRb0 : (0 : ℝ) ≤ Rb := Nat.cast_nonneg _
  have hRf0 : (0 : ℝ) ≤ Rf := Nat.cast_nonneg _
  have hRfub : (Rf : ℝ) ≤ qpUpper (K * Kp1) Ap1 c := hRf'.trans hRbub
  -- (a)
  have ha : (((4 * Rf + N) + (4 * Rf + N) : ℕ) : ℝ) ≤ qpUpper K₃ A₃ c := by
    have h1 := ub_mulc (by norm_num : (0 : ℝ) ≤ 8) hRfub
    have h2 := hs c hc hc1 _ _ h1 (ub_const (le_refl (2 * (N : ℝ))))
    refine hjoin c hc hc1 _ (Or.inl (le_trans (le_of_eq ?_) h2))
    push_cast; ring
  -- (b)
  have hb' : ((k : ℝ) * Real.log p * (N + 8)) * Rb + 2 * k * N * Real.log p ≤ qpUpper K₃ A₃ c := by
    have h1 := ub_mulc (show (0 : ℝ) ≤ (k : ℝ) * Real.log p * (N + 8) by positivity) hRbub
    have h2 := ht c hc hc1 _ _ h1 (ub_const (le_refl (2 * (k : ℝ) * N * Real.log p)))
    exact hjoin c hc hc1 _ (Or.inr (Or.inl h2))
  -- (c)
  have hcc : 8 * ((Rf : ℝ) * Real.log ((Mf : ℝ) + 1)) + 3 * Real.log p * codim + Real.log (8 / 7) ≤
      qpUpper K₃ A₃ c := by
    have h0 := ub_mul hc hc1 hRf0 hLM0 hRfub hLMub
    have h1 := ub_mulc (by norm_num : (0 : ℝ) ≤ 8) h0
    have h2 := ub_mulc (show (0 : ℝ) ≤ 3 * Real.log p by positivity) hcodim
    have h3 := hc1' c hc hc1 _ _ h1 h2
    have h4 := hc2' c hc hc1 _ _ h3 (ub_const (le_refl (Real.log (8 / 7))))
    exact hjoin c hc hc1 _ (Or.inr (Or.inr h4))
  refine ⟨ha, ?_, ?_⟩
  · exact le_trans (by unfold qpLower qpUpper at *; exact Real.exp_le_exp.2 (by linarith [hb'] : _))
      (tail_b p k N Rb Rf hRf hb')
  · exact (tail_c p Rf Mf hcc)

end Consts

end RestrictedAPInverse.Mil26F.Ph3Qp
