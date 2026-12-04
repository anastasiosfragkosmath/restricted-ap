module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Iterated exponentials and logarithms

Auxiliary facts for the fixed-height tower conversion (Proposition 6.6) and for taking
iterated logarithms of `n` "for `n` large".
-/

@[expose] public section

namespace RestrictedAP

open Filter

/-- Iterated logarithms of `n` tend to infinity. -/
theorem tendsto_log_iterate_natCast (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log^[j] (n : ℝ)) atTop atTop := by
  induction j with
  | zero => simpa using tendsto_natCast_atTop_atTop
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact Real.tendsto_log_atTop.comp ih

/-- For large `n`, the first `j` iterated logarithms of `n` are positive. -/
theorem eventually_log_iterate_pos (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ j, 0 < Real.log^[i] (n : ℝ) := by
  have : ∀ i ∈ Finset.range (j + 1), ∀ᶠ n : ℕ in atTop, 0 < Real.log^[i] (n : ℝ) :=
    fun i _ => (tendsto_log_iterate_natCast i).eventually_gt_atTop 0
  filter_upwards [(Filter.eventually_all_finset (Finset.range (j + 1))).2 this] with n hn i hi
  exact hn i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- `x + 1 ≤ exp^[j+1] x`. -/
theorem add_one_le_exp_iterate_succ (j : ℕ) (x : ℝ) : x + 1 ≤ Real.exp^[j + 1] x := by
  induction j with
  | zero => simpa using Real.add_one_le_exp x
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := Real.add_one_le_exp (Real.exp^[j + 1] x)
    linarith

/-- `exp^[j] x ≥ x`. -/
theorem le_exp_iterate (j : ℕ) (x : ℝ) : x ≤ Real.exp^[j] x := by
  cases j with
  | zero => simp
  | succ j => linarith [add_one_le_exp_iterate_succ j x]

/-- Multiplying an `h`-fold exponential by a constant is absorbed by a shift of its argument
(`h ≥ 1`, `D ≥ 1`, `x ≥ 0`). -/
theorem mul_exp_iterate_le (h : ℕ) (hh : 1 ≤ h) : ∀ D : ℝ, 1 ≤ D →
    ∃ s : ℝ, 0 ≤ s ∧ ∀ x : ℝ, 0 ≤ x → D * Real.exp^[h] x ≤ Real.exp^[h] (x + s) := by
  induction h, hh using Nat.le_induction with
  | base =>
    intro D hD
    refine ⟨Real.log D, Real.log_nonneg hD, fun x _ => ?_⟩
    simp only [Function.iterate_one]
    rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]
  | succ h hh ih =>
    intro D hD
    obtain ⟨s, hs, hx⟩ := ih (1 + Real.log D) (by linarith [Real.log_nonneg hD])
    refine ⟨s, hs, fun x hx0 => ?_⟩
    have hF : 1 ≤ Real.exp^[h] x := by
      obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
      linarith [add_one_le_exp_iterate_succ g x]
    have hlD := Real.log_nonneg hD
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc D * Real.exp (Real.exp^[h] x)
        = Real.exp (Real.log D + Real.exp^[h] x) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ Real.exp ((1 + Real.log D) * Real.exp^[h] x) := by
          apply Real.exp_le_exp.2
          nlinarith
      _ ≤ Real.exp (Real.exp^[h] (x + s)) := Real.exp_le_exp.2 (hx x hx0)

/-- Taking `h` logarithms inverts `h`-fold exponentials, provided the first `h` iterated
logarithms of `y` are positive. -/
theorem iterate_log_lt_of_lt_exp_iterate (h : ℕ) : ∀ (y z : ℝ),
    (∀ j ≤ h, 0 < Real.log^[j] y) → y < Real.exp^[h] z → Real.log^[h] y < z := by
  induction h with
  | zero => intro y z _ hy; simpa using hy
  | succ h ih =>
    intro y z hpos hy
    have hy0 : 0 < y := by simpa using hpos 0 (Nat.zero_le _)
    rw [Function.iterate_succ_apply'] at hy
    have h1 : Real.log y < Real.exp^[h] z := (Real.log_lt_iff_lt_exp hy0).2 hy
    have := ih (Real.log y) z (fun j hj => by
      have := hpos (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this) h1
    rwa [Function.iterate_succ_apply]

end RestrictedAP
