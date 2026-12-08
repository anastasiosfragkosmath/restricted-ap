module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# [Mil26] `inductivemlbogstep`, averaging choice: the averaging lemmas

The two generic facts behind the choice of `x_{[2D₀]}, y_{[2D₀]}` by averaging ([Mil26] L1612-L1615: `D₀ + 1`
Markov events and a pigeonhole in place of random index sets):

* `avgSum_castLE`: the sum over `f : Fin n' → G` of a function of the first `n ≤ n'` coordinates is `|G|^{n'-n}` times the
  sum over `Fin n → G` (the marginal of the first `2d` of the `2D₀` chosen points is uniform);
* `exists_point_all_le`: if finitely many nonnegative statistics have total at most `B_i |Ω|` over a finite sample space,
  some point has `f_i ≤ (#events) B_i` simultaneously.
-/

@[expose] public noncomputable section

open Finset BigOperators

namespace RestrictedAPInverse.Mil26F

/-- Summing a function of the first `n` coordinates over `Fin n' → G`. -/
theorem avgSum_castLE {G : Type} [Fintype G] {n n' : ℕ} (h : n ≤ n') (g : (Fin n → G) → ℝ) :
    ∑ f : Fin n' → G, g (fun i => f (Fin.castLE h i)) =
      (Fintype.card G : ℝ) ^ (n' - n) * ∑ u : Fin n → G, g u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← (Fin.appendEquiv n k).sum_comp, Fintype.sum_prod_type]
  have : ∀ (u : Fin n → G) (v : Fin k → G),
      g (fun i => (Fin.appendEquiv n k (u, v)) (Fin.castLE h i)) = g u := by
    intro u v
    congr 1
    funext i
    have : Fin.castLE h i = Fin.castAdd k i := rfl
    simp [Fin.appendEquiv, this]
  simp only [this]
  rw [Finset.sum_comm]
  simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]

/-- Averaging: if each of finitely many nonnegative statistics has a small total over a finite sample space, some point is
simultaneously good. -/
theorem exists_point_all_le {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    (f : ι → Ω → ℝ) (B : ι → ℝ) (hf : ∀ i ω, 0 ≤ f i ω) (hB : ∀ i, 0 < B i)
    (hsum : ∀ i, ∑ ω, f i ω ≤ B i * Fintype.card Ω) :
    ∃ ω, ∀ i, f i ω ≤ Fintype.card ι * B i := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ ω, ∃ i, (Fintype.card ι : ℝ) * B i < f i ω := hcon
  have h2 : ∀ ω, (Fintype.card ι : ℝ) < ∑ i, f i ω / B i := by
    intro ω
    obtain ⟨i, hi⟩ := h1 ω
    have hi' : (Fintype.card ι : ℝ) < f i ω / B i := by
      rw [lt_div_iff₀ (hB i)]; linarith
    calc (Fintype.card ι : ℝ) < f i ω / B i := hi'
      _ ≤ ∑ j, f j ω / B j :=
        Finset.single_le_sum (f := fun j => f j ω / B j) (fun j _ => div_nonneg (hf j ω) (hB j).le)
          (Finset.mem_univ i)
  have h3 : (Fintype.card ι : ℝ) * Fintype.card Ω < ∑ ω, ∑ i, f i ω / B i := by
    have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset Ω)) Finset.univ_nonempty
      (fun ω _ => h2 ω)
    simpa [Finset.sum_const, mul_comm] using this
  have h4 : ∑ ω, ∑ i, f i ω / B i ≤ (Fintype.card ι : ℝ) * Fintype.card Ω := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ ω, f i ω / B i = ∑ i, (∑ ω, f i ω) / B i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
      _ ≤ ∑ _i : ι, (Fintype.card Ω : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [div_le_iff₀ (hB i)]; linarith [hsum i]
      _ = _ := by simp
  linarith

end RestrictedAPInverse.Mil26F
