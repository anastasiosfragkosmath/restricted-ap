module

public import RestrictedAP.Frozen.PartitionConst
public import RestrictedAP.Frozen.PartitionThreshold

/-!
# Facts about the constants `c_{p,R,d}` and `N_{p,R,d}` of Theorem 4.5
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP.Partition

theorem partitionConst_zero (p R : ℕ) : partitionConst p R 0 = 1 := by
  simp [partitionConst]

theorem partitionConst_succ (p R e : ℕ) (hq : 0 < (p : ℝ) * R) :
    partitionConst p R (e + 1) = partitionConst p R e * (2 : ℝ) ^ (-((1 : ℝ) / (e.factorial : ℝ))) *
      ((p : ℝ) * R) ^ (-((1 : ℝ) / ((e + 1).factorial : ℝ))) := by
  unfold partitionConst
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.add_sub_cancel, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add hq]
  ring

theorem partitionConst_pos (p R d : ℕ) (hq : 0 < (p : ℝ) * R) : 0 < partitionConst p R d := by
  unfold partitionConst
  positivity

theorem sum_inv_factorial_le (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ) < 2 := by
  have key : ∀ d : ℕ, 1 ≤ d → ∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ) ≤
      2 - 1 / (d.factorial : ℝ) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast d.factorial_pos
      have h2 : ((d + 1).factorial : ℝ) = (d + 1) * d.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have h3 : (2 : ℝ) ≤ d + 1 := by exact_mod_cast (by omega : 2 ≤ d + 1)
      have h4 : 1 / ((d + 1).factorial : ℝ) ≤ 1 / (2 * d.factorial) := by
        rw [h2]; gcongr
      have h5 : 1 / (2 * (d.factorial : ℝ)) = 1 / d.factorial / 2 := by field_simp
      have h6 : (0 : ℝ) < 1 / ((d + 1).factorial : ℝ) := by positivity
      have h7 : 0 < 1 / (d.factorial : ℝ) := by positivity
      linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have := key d hd
    have : (0 : ℝ) < 1 / (d.factorial : ℝ) := by positivity
    linarith

theorem sum_inv_factorial_pred_succ (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 (d + 1), (1 : ℝ) / ((j - 1).factorial : ℝ) =
      1 + ∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel]
    ring

/-- The lower bound `c_{p,R,d} > 1 / (8 (pR)^2)`. -/
theorem one_div_lt_partitionConst {p R : ℕ} (hp : 2 ≤ p) (hR : 1 ≤ R) (d : ℕ) :
    1 / (8 * ((p : ℝ) * R) ^ 2) < partitionConst p R d := by
  have hq : (2 : ℝ) ≤ (p : ℝ) * R := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hq1 : (1 : ℝ) < (p : ℝ) * R := by linarith
  have hS2 := sum_inv_factorial_le d
  have hS1 : ∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / ((j - 1).factorial : ℝ) ≤ 3 := by
    rcases d with _ | d
    · simp
    · rw [sum_inv_factorial_pred_succ]
      linarith [sum_inv_factorial_le d]
  have e1 : (2 : ℝ) ^ (-(3 : ℝ)) ≤
      (2 : ℝ) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / ((j - 1).factorial : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 : ((p : ℝ) * R) ^ (-(2 : ℝ)) <
      ((p : ℝ) * R) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
  have e3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have e4 : ((p : ℝ) * R) ^ (-(2 : ℝ)) = 1 / ((p : ℝ) * R) ^ 2 := by
    rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp
  have : 1 / (8 * ((p : ℝ) * R) ^ 2) = (2 : ℝ) ^ (-(3 : ℝ)) * ((p : ℝ) * R) ^ (-(2 : ℝ)) := by
    rw [e3, e4]; field_simp
  rw [this]
  unfold partitionConst
  have : 0 < (2 : ℝ) ^ (-(3 : ℝ)) := by positivity
  have : 0 < ((p : ℝ) * R) ^ (-(2 : ℝ)) := by positivity
  calc (2 : ℝ) ^ (-(3 : ℝ)) * ((p : ℝ) * R) ^ (-(2 : ℝ))
      < (2 : ℝ) ^ (-(3 : ℝ)) * ((p : ℝ) * R) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ)) :=
        by gcongr
    _ ≤ _ := by gcongr

end RestrictedAP.Partition
