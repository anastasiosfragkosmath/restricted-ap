module

public import RestrictedAP.Partition.Constants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The parameter dimension `h = ⌊ρ⌋ - d` of Theorem 4.5 (Steps 1, 2 and 5)
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP.Partition

theorem le_choose_add (h : ℕ) : ∀ d : ℕ, 1 ≤ d → h + 1 ≤ (h + d).choose d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [show h + (d + 1) = (h + d) + 1 by ring, Nat.choose_succ_succ]
    omega

/-- Steps 1, 2 and 5 of Theorem 4.5: choice of the parameter dimension. -/
theorem exists_param {p R e n : ℕ} (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hn : partitionThreshold p R (e + 1) ≤ n) :
    ∃ h : ℕ, partitionThreshold p R e ≤ h ∧ 1 ≤ h ∧
      (p - 1) * R * ((h + (e + 1)).choose (e + 1) - 1) + h ≤ n ∧
      partitionConst p R (e + 1) * (n : ℝ) ^ ((1 : ℝ) / ((e + 1).factorial : ℝ)) ≤
        partitionConst p R e * (h : ℝ) ^ ((1 : ℝ) / (e.factorial : ℝ)) := by
  set d := e + 1 with hd
  set M := max (2 * (e + 2)) (partitionThreshold p R e + (e + 2)) with hM
  have hN : partitionThreshold p R d = p * R * M ^ d := rfl
  have hq : (0 : ℝ) < (p : ℝ) * R := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hd0 : d ≠ 0 := by omega
  have hnR : (0 : ℝ) ≤ (n : ℝ) / ((p : ℝ) * R) := by positivity
  set ρ : ℝ := ((n : ℝ) / ((p : ℝ) * R)) ^ ((d : ℝ)⁻¹) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hMρ : (M : ℝ) ≤ ρ := by
    have h1 : (M : ℝ) ^ d ≤ (n : ℝ) / ((p : ℝ) * R) := by
      rw [le_div_iff₀ hq]
      have : p * R * M ^ d ≤ n := hN ▸ hn
      have : ((p * R * M ^ d : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this
      linarith
    calc (M : ℝ) = ((M : ℝ) ^ d) ^ ((d : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hd0).symm
      _ ≤ ρ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  set m := ⌊ρ⌋₊ with hm
  have hMm : M ≤ m := Nat.le_floor hMρ
  have hmρ : (m : ℝ) ≤ ρ := Nat.floor_le hρ0
  have hρm : ρ < m + 1 := Nat.lt_floor_add_one ρ
  have hmpow : p * R * m ^ d ≤ n := by
    have h1 : (m : ℝ) ^ d ≤ ρ ^ d := pow_le_pow_left₀ (by positivity) hmρ d
    have h2 : ρ ^ d = (n : ℝ) / ((p : ℝ) * R) := Real.rpow_inv_natCast_pow hnR hd0
    rw [h2, le_div_iff₀ hq] at h1
    have : ((p * R * m ^ d : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hM1 : 2 * (e + 2) ≤ M := le_max_left _ _
  have hM2 : partitionThreshold p R e + (e + 2) ≤ M := le_max_right _ _
  have hdm : d ≤ m := by omega
  refine ⟨m - d, by omega, by omega, ?_, ?_⟩
  · have hC1 : m ^ d ≥ (m).choose d := by
      have := Nat.choose_le_pow_div (α := ℝ) d m
      have h2 : ((m.choose d : ℕ) : ℝ) ≤ (m : ℝ) ^ d := by
        refine this.trans ?_
        rw [div_le_iff₀ (by exact_mod_cast d.factorial_pos)]
        have : (1 : ℝ) ≤ d.factorial := by exact_mod_cast d.factorial_pos
        nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) d]
      exact_mod_cast h2
    have hC2 : (m - d) + 1 ≤ (m - d + d).choose d := le_choose_add (m - d) d (by omega)
    rw [Nat.sub_add_cancel hdm] at hC2 ⊢
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    set C := m.choose d
    have : p' * R * (C - 1) + (m - d) ≤ (p' + 1) * R * C := by
      have h1 : C - 1 ≤ C := Nat.sub_le _ _
      have h2 : p' * R * (C - 1) ≤ p' * R * C := Nat.mul_le_mul_left _ h1
      have h3 : m - d ≤ C := by omega
      have h4 : C ≤ R * C := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    calc _ ≤ (p' + 1) * R * C := this
      _ ≤ (p' + 1) * R * m ^ d := Nat.mul_le_mul_left _ hC1
      _ ≤ n := hmpow
  · -- constants
    have hhρ : ρ / 2 ≤ ((m - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub hdm]
      have : (2 * (e + 2) : ℝ) ≤ M := by exact_mod_cast hM1
      have : (d : ℝ) = e + 1 := by simp [hd]
      linarith
    have hc0 : 0 ≤ partitionConst p R e := (partitionConst_pos p R e hq).le
    set a : ℝ := (1 : ℝ) / ((e + 1).factorial : ℝ) with ha
    set b : ℝ := (1 : ℝ) / (e.factorial : ℝ) with hb
    have hb0 : 0 ≤ b := by positivity
    have hab : (d : ℝ)⁻¹ * b = a := by
      rw [ha, hb, hd, Nat.factorial_succ]; push_cast
      have : (0 : ℝ) < e.factorial := by exact_mod_cast e.factorial_pos
      field_simp
    have h1 : (ρ / 2) ^ b ≤ (((m - d : ℕ) : ℝ)) ^ b := Real.rpow_le_rpow (by positivity) hhρ hb0
    have h2 : (ρ / 2) ^ b = ((n : ℝ) ^ a / ((p : ℝ) * R) ^ a) / (2 : ℝ) ^ b := by
      rw [Real.div_rpow hρ0 (by norm_num), hρ, ← Real.rpow_mul hnR, hab, Real.div_rpow (by positivity) hq.le]
    rw [partitionConst_succ p R e hq]
    have h3 : (2 : ℝ) ^ (-b) = ((2 : ℝ) ^ b)⁻¹ := Real.rpow_neg (by norm_num) _
    have h4 : ((p : ℝ) * R) ^ (-a) = (((p : ℝ) * R) ^ a)⁻¹ := Real.rpow_neg hq.le _
    rw [h3, h4]
    calc partitionConst p R e * ((2 : ℝ) ^ b)⁻¹ * (((p : ℝ) * R) ^ a)⁻¹ * (n : ℝ) ^ a
        = partitionConst p R e * ((n : ℝ) ^ a / ((p : ℝ) * R) ^ a / (2 : ℝ) ^ b) := by
          field_simp
      _ ≤ _ := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hc0

end RestrictedAP.Partition
