module

public import RestrictedAP.Frozen.Definitions
import Mathlib.Algebra.BigOperators.Field

/-!
# Lemma 2.7: mixture decomposition
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

private theorem choose_mid_pos {k : ℕ} : 0 < (k - 1).choose ((k - 1) / 2) :=
  Nat.choose_pos (Nat.div_le_self _ _)

/-- `2^s < k * binom(s, ⌊s/2⌋)` for `s = k - 1`, `k ≥ 3`. -/
theorem two_pow_pred_lt_mul_choose {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k - 1) < k * (k - 1).choose ((k - 1) / 2) := by
  have hsum : ∑ a ∈ Finset.range k, (k - 1).choose a = 2 ^ (k - 1) := by
    have := Nat.sum_range_choose (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  rw [← hsum]
  calc ∑ a ∈ Finset.range k, (k - 1).choose a
      < ∑ a ∈ Finset.range k, (k - 1).choose ((k - 1) / 2) := by
        refine Finset.sum_lt_sum (fun a _ => Nat.choose_le_middle _ _) ⟨0, by simp; omega, ?_⟩
        have h1 : (k - 1).choose 1 ≤ (k - 1).choose ((k - 1) / 2) := Nat.choose_le_middle _ _
        rw [Nat.choose_one_right] at h1
        simp; omega
    _ = k * (k - 1).choose ((k - 1) / 2) := by simp

/-- `0 < τ_k < 1` for `k ≥ 3`. -/
theorem tauK_pos {k : ℕ} (hk : 3 ≤ k) : 0 < tauK k := by
  unfold tauK
  have := choose_mid_pos (k := k)
  positivity

theorem tauK_lt_one {k : ℕ} (hk : 3 ≤ k) : tauK k < 1 := by
  unfold tauK
  have h := two_pow_pred_lt_mul_choose hk
  have h' : ((2:ℝ)) ^ (k - 1) < (k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℝ) := by
    exact_mod_cast h
  have hp : 0 < (k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℝ) := by
    have := choose_mid_pos (k := k)
    positivity
  rw [div_lt_one hp]; exact h'

/-- `0 < τ_k < 1` for `k ≥ 3` (Lemma 2.7, first part). -/
theorem tauK_mem_Ioo {k : ℕ} (hk : 3 ≤ k) : 0 < tauK k ∧ tauK k < 1 :=
  ⟨tauK_pos hk, tauK_lt_one hk⟩

/-- Lemma 2.7 (mixture decomposition): for `k ≥ 3`, `s = k - 1`, there is a probability vector
`ρ` on `{0, …, s}` with `1/k = τ_k · binom(s,a) 2^{-s} + (1 - τ_k) ρ(a)` for all `a ≤ s`. -/
theorem exists_mixture {k : ℕ} (hk : 3 ≤ k) :
    ∃ ρ : ℕ → ℝ, (∀ a ≤ k - 1, 0 ≤ ρ a) ∧ ∑ a ∈ Finset.range k, ρ a = 1 ∧
      ∀ a ≤ k - 1, 1 / (k : ℝ) =
        tauK k * (((k - 1).choose a : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) + (1 - tauK k) * ρ a := by
  have hτ0 := tauK_pos hk
  have hτ1 := tauK_lt_one hk
  have hk0 : (0:ℝ) < k := by positivity
  have hm : (0:ℝ) < ((k - 1).choose ((k - 1) / 2) : ℝ) := by exact_mod_cast choose_mid_pos (k := k)
  have h1τ : 0 < 1 - tauK k := sub_pos.2 hτ1
  refine ⟨fun a => (1 / (k:ℝ) - tauK k * (((k - 1).choose a : ℝ) * (1 / 2 : ℝ) ^ (k - 1))) /
    (1 - tauK k), ?_, ?_, ?_⟩
  · intro a ha
    apply div_nonneg _ h1τ.le
    have hle : ((k - 1).choose a : ℝ) ≤ ((k - 1).choose ((k - 1) / 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle _ _
    have e : tauK k * (((k - 1).choose a : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) ≤ 1 / (k : ℝ) := by
      have : tauK k * (((k - 1).choose a : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) =
          ((k - 1).choose a : ℝ) / (k * ((k - 1).choose ((k - 1) / 2) : ℝ)) := by
        unfold tauK
        rw [one_div, inv_pow]
        field_simp
      rw [this, div_le_div_iff₀ (by positivity) hk0]
      nlinarith
    linarith
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum : ∑ a ∈ Finset.range k, ((k - 1).choose a : ℝ) = 2 ^ (k - 1) := by
      have := Nat.sum_range_choose (k - 1)
      rw [show k - 1 + 1 = k by omega] at this
      exact_mod_cast this
    rw [hsum, ← mul_pow, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_one_div_cancel hk0.ne']
    exact div_self h1τ.ne'
  · intro a ha
    field_simp
    ring

end RestrictedAP
