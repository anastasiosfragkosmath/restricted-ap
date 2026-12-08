module

public import RestrictedAPInverse.Quasipoly.Basic

/-!
# Closure properties of quasipolynomial lower bounds (bookkeeping for `GM.UkInverseTheorem`)

`GM.QLB q` says that `q : ℝ → ℝ` is bounded below on `(0, 1]` by a quasipolynomial function `δ ↦ exp(-C (log(2/δ))^A)`
(`qpLower C A δ`, `C ≥ 0`, `A ≥ 1`). It is closed under monotone comparison, products, natural powers and composition (the
composition through `RestrictedAPInverse.qpLower_comp`); constants and `δ ↦ δ` are in the class. These are the elementary
steps of the quasipolynomial bookkeeping of the induction on `k` ([GM] L4247-L4283, constants "depend on `k` and `p`").
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse
namespace GM

/-- `q` is bounded below by a quasipolynomial function `δ ↦ exp(-C (log(2/δ))^A)` on `(0, 1]`. -/
def QLB (q : ℝ → ℝ) : Prop :=
  ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → qpLower C A δ ≤ q δ

lemma QLB.mono {q q' : ℝ → ℝ} (h : QLB q) (hqq : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → q δ ≤ q' δ) : QLB q' := by
  obtain ⟨C, A, hC, hA, hq⟩ := h
  exact ⟨C, A, hC, hA, fun δ h0 h1 => (hq δ h0 h1).trans (hqq δ h0 h1)⟩

lemma QLB.qp (C A : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A) : QLB (qpLower C A) :=
  ⟨C, A, hC, hA, fun _ _ _ => le_rfl⟩

lemma QLB.const (κ : ℝ) (hκ : 0 < κ) : QLB (fun _ => κ) := by
  refine ⟨max 0 (-Real.log κ / Real.log 2), 1, le_max_left _ _, le_rfl, fun δ h0 h1 => ?_⟩
  unfold qpLower
  rw [Real.rpow_one]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 / δ) := log_two_le_log_two_div h0 h1
  have h2 : -(max 0 (-Real.log κ / Real.log 2) * Real.log (2 / δ)) ≤ Real.log κ := by
    have h3 : -Real.log κ / Real.log 2 ≤ max 0 (-Real.log κ / Real.log 2) := le_max_right _ _
    have h4 : -Real.log κ ≤ max 0 (-Real.log κ / Real.log 2) * Real.log 2 := by
      rw [div_le_iff₀ hl2] at h3; exact h3
    have h5 : max 0 (-Real.log κ / Real.log 2) * Real.log 2 ≤
        max 0 (-Real.log κ / Real.log 2) * Real.log (2 / δ) :=
      mul_le_mul_of_nonneg_left hL (le_max_left _ _)
    linarith
  calc Real.exp (-(max 0 (-Real.log κ / Real.log 2) * Real.log (2 / δ))) ≤ Real.exp (Real.log κ) :=
        Real.exp_le_exp.2 h2
    _ = κ := Real.exp_log hκ

lemma QLB.mul {q q' : ℝ → ℝ} (h : QLB q) (h' : QLB q') : QLB (fun δ => q δ * q' δ) := by
  obtain ⟨C, A, hC, hA, hq⟩ := h
  obtain ⟨C', A', hC', hA', hq'⟩ := h'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.log 2 ^ (A - max A A') + C' * Real.log 2 ^ (A' - max A A'), max A A', by positivity,
    le_trans hA (le_max_left _ _), fun δ h0 h1 => ?_⟩
  have e1 : qpLower (C * Real.log 2 ^ (A - max A A')) (max A A') δ ≤ q δ :=
    (qpLower_le_of_exponent_le hC (le_max_left _ _) h0 h1).trans (hq δ h0 h1)
  have e2 : qpLower (C' * Real.log 2 ^ (A' - max A A')) (max A A') δ ≤ q' δ :=
    (qpLower_le_of_exponent_le hC' (le_max_right _ _) h0 h1).trans (hq' δ h0 h1)
  rw [← qpLower_mul]
  exact mul_le_mul e1 e2 (qpLower_pos _ _ _).le ((qpLower_pos _ _ _).le.trans e1)

lemma QLB.pow {q : ℝ → ℝ} (h : QLB q) (N : ℕ) : QLB (fun δ => q δ ^ N) := by
  induction N with
  | zero => simpa using QLB.const 1 one_pos
  | succ N ih =>
    have := ih.mul h
    refine this.mono fun δ _ _ => le_of_eq ?_
    simp only [pow_succ]

lemma QLB.id : QLB (fun δ => δ) := by
  refine ⟨1, 1, zero_le_one, le_rfl, fun δ h0 h1 => ?_⟩
  have := qpLower_le_pow h0 1
  simpa using this

lemma QLB.comp {q q' : ℝ → ℝ} (h : QLB q) (h' : QLB q')
    (hrange : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < q' δ ∧ q' δ ≤ 1) :
    QLB (fun δ => q (q' δ)) := by
  obtain ⟨C, A, hC, hA, hq⟩ := h
  obtain ⟨C', A', hC', hA', hq'⟩ := h'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (C' + Real.log 2 ^ (1 - A')) ^ A, A * A', by positivity,
    by nlinarith, fun δ h0 h1 => ?_⟩
  obtain ⟨hp, hp1⟩ := hrange δ h0 h1
  have hq0 : 0 < qpLower C' A' δ := qpLower_pos _ _ _
  have hqle : qpLower C' A' δ ≤ q' δ := hq' δ h0 h1
  calc qpLower (C * (C' + Real.log 2 ^ (1 - A')) ^ A) (A * A') δ ≤ qpLower C A (qpLower C' A' δ) :=
        qpLower_comp hC (by linarith) hC' (by linarith) h0 h1
    _ ≤ qpLower C A (q' δ) := qpLower_mono_c hC (by linarith) hq0 hqle hp1
    _ ≤ q (q' δ) := hq _ hp hp1

end GM
end RestrictedAPInverse
