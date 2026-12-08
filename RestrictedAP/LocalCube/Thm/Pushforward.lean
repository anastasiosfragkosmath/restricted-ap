module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import RestrictedAP.Toolbox.BoxCS
public import RestrictedAP.Frozen.Definitions

/-!
# Pushforward of product weights (helpers for Theorem 3.1)

Finite-sum versions of the elementary probability facts used in the proof of the local cube
inequality: the pushforward of a product law under a coordinatewise map, Jensen for `‖·‖^M`
with probability weights, and the conversion between coordinatewise Boolean weights and
`Finset`-indexed Bernoulli weights.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP
namespace LocalCubeThm

/-- Pushforward of a product law under a coordinatewise map `g r : T → A`:
`∑_t ∏_r w r (t r) Φ(g ∘ t) = ∑_a ∏_r (∑_{u : g r u = a r} w r u) Φ(a)`. -/
theorem sum_pi_pushforward {R : Type*} [CommSemiring R] {ι T A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype T] [Fintype A] [DecidableEq A]
    (w : ι → T → R) (g : ι → T → A) (Φ : (ι → A) → R) :
    ∑ t : ι → T, (∏ r, w r (t r)) * Φ (fun r => g r (t r)) =
      ∑ a : ι → A, (∏ r, ∑ u ∈ Finset.univ.filter (fun u => g r u = a r), w r u) * Φ a := by
  have h1 : ∀ a : ι → A, (∏ r, ∑ u ∈ Finset.univ.filter (fun u => g r u = a r), w r u) =
      ∑ t : ι → T, if (fun r => g r (t r)) = a then ∏ r, w r (t r) else 0 := by
    intro a
    simp only [Finset.sum_filter]
    rw [Finset.prod_univ_sum (fun _ => Finset.univ), Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_ite_zero]
    simp only [funext_iff, Finset.mem_univ, forall_const]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Jensen for `‖·‖^M` with probability weights. -/
theorem norm_sum_pow_le {X : Type*} [Fintype X] (w : X → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (A : X → ℂ) (M : ℕ) :
    ‖∑ x, (w x : ℂ) * A x‖ ^ M ≤ ∑ x, w x * ‖A x‖ ^ M := by
  have h1 : ‖∑ x, (w x : ℂ) * A x‖ ≤ ∑ x, w x * ‖A x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 M).trans
    (pow_wsum_le w hw0 hw1 (fun x => ‖A x‖) (fun x => norm_nonneg _) M)

/-- Coordinatewise Boolean weights versus `Finset`-indexed Bernoulli weights. -/
theorem sum_bool_pi_eq_bernoulliMaskExpect (n : ℕ) (v : Bool → ℝ) (F : Finset (Fin n) → ℝ) :
    ∑ a : Fin n → Bool, (∏ r, v (a r)) * F (Finset.univ.filter fun r => a r = true) =
      ∑ S : Finset (Fin n), v true ^ S.card * v false ^ (n - S.card) * F S := by
  classical
  refine Finset.sum_bij' (fun a _ => Finset.univ.filter fun r => a r = true)
    (fun S _ => fun r => decide (r ∈ S)) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _; funext r; simp
  · intro S _; ext r; simp
  · intro a _
    congr 1
    have h1 : ∏ r, v (a r) = ∏ r, if a r = true then v true else v false := by
      refine Finset.prod_congr rfl fun r _ => ?_
      cases a r <;> simp
    rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h2 : (Finset.univ.filter fun r => ¬ a r = true).card =
        n - (Finset.univ.filter fun r => a r = true).card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun r => a r = true)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [h2]

/-- The sum of a product weight factorizes. -/
theorem sum_pi_prod_eq {R : Type*} [CommSemiring R] {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (v : ι → A → R) :
    ∑ a : ι → A, ∏ r, v r (a r) = ∏ r, ∑ u, v r u := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ), Fintype.piFinset_univ]

/-- Jensen for a double weighted sum. -/
theorem norm_sum_sum_pow_le {X Y : Type*} [Fintype X] [Fintype Y] (w : X → Y → ℝ)
    (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∑ x, ∑ y, w x y = 1) (A : X → Y → ℂ) (M : ℕ) :
    ‖∑ x, ∑ y, (w x y : ℂ) * A x y‖ ^ M ≤ ∑ x, ∑ y, w x y * ‖A x y‖ ^ M := by
  have h := norm_sum_pow_le (X := X × Y) (fun q => w q.1 q.2) (fun q => hw0 _ _)
    (by rw [Fintype.sum_prod_type]; exact hw1) (fun q => A q.1 q.2) M
  simpa only [Fintype.sum_prod_type] using h

/-- Jensen for the uniform average. -/
theorem norm_expect_pow_le {Y : Type*} [Fintype Y] [Nonempty Y] (A : Y → ℂ) (M : ℕ) :
    ‖𝔼 y, A y‖ ^ M ≤ 𝔼 y, ‖A y‖ ^ M := by
  have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h := norm_sum_pow_le (X := Y) (fun _ => (Fintype.card Y : ℝ)⁻¹)
    (fun _ => by positivity) (by simp [Finset.sum_const, hc.ne']) A M
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  simp only [Finset.card_univ]
  have e1 : (∑ y, A y) / (Fintype.card Y : ℂ) = ∑ y, ((Fintype.card Y : ℝ)⁻¹ : ℝ) * A y := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast; ring
  have e2 : (∑ y, ‖A y‖ ^ M) / (Fintype.card Y : ℝ) =
      ∑ y, (Fintype.card Y : ℝ)⁻¹ * ‖A y‖ ^ M := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e1, e2]
  exact h

end LocalCubeThm
end RestrictedAP
