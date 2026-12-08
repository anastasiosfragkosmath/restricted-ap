module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod

/-!
# Common neighbours in a dense bipartite graph

The counting step of the graph selection in `Mil26.rob-bog-ruzsa-step2` ([Mil26] L1843-L1846): a bipartite graph `E` on `T × T`
of density `δ` has `δ²|T|²/2` pairs `(x, x')` with at least `δ²|T|/2` common neighbours (Cauchy-Schwarz on the degrees).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Nbr

variable {V : Type*} [DecidableEq V]

/-- Indicator of a relation, as a real number. -/
def ind (E : V → V → Prop) [DecidableRel E] (x y : V) : ℝ := if E x y then 1 else 0

lemma ind_nonneg (E : V → V → Prop) [DecidableRel E] (x y : V) : 0 ≤ ind E x y := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (E : V → V → Prop) [DecidableRel E] (x y : V) : ind E x y ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma card_filter_prod_eq (T : Finset V) (E : V → V → Prop) [DecidableRel E] :
    (((T ×ˢ T).filter fun pr => E pr.1 pr.2).card : ℝ) = ∑ y ∈ T, ∑ x ∈ T, ind E x y := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [ind]

/-- Cauchy-Schwarz on the bipartite graph: a relation of density `δ` on `T × T` has, on average over pairs
`(x, x')`, at least `δ² |T|` common neighbours; at least `δ²|T|²/2` pairs have `δ²|T|/2` of them. -/
lemma common_nbr_pairs (T : Finset V) (E : V → V → Prop) [DecidableRel E] {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : δ * (T.card : ℝ) ^ 2 ≤ (((T ×ˢ T).filter fun pr => E pr.1 pr.2).card : ℝ)) :
    ∃ P ⊆ T ×ˢ T, δ ^ 2 / 2 * (T.card : ℝ) ^ 2 ≤ P.card ∧
      ∀ pr ∈ P, δ ^ 2 / 2 * (T.card : ℝ) ≤ ((T.filter fun y => E pr.1 y ∧ E pr.2 y).card : ℝ) := by
  classical
  set n : ℝ := (T.card : ℝ) with hn
  set deg : V → ℝ := fun y => ∑ x ∈ T, ind E x y with hdeg
  set cn : V × V → ℝ := fun pr => ∑ y ∈ T, ind E pr.1 y * ind E pr.2 y with hcn
  have hcn_card : ∀ pr : V × V,
      cn pr = ((T.filter fun y => E pr.1 y ∧ E pr.2 y).card : ℝ) := by
    intro pr
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ind]
    by_cases h1 : E pr.1 y <;> by_cases h2 : E pr.2 y <;> simp [h1, h2]
  have hcn_le : ∀ pr, cn pr ≤ n := by
    intro pr
    calc cn pr ≤ ∑ y ∈ T, (1 : ℝ) := Finset.sum_le_sum fun y _ => by
          have := ind_le_one E pr.1 y
          have := ind_le_one E pr.2 y
          have := ind_nonneg E pr.1 y
          have := ind_nonneg E pr.2 y
          nlinarith
      _ = n := by simp [hn]
  have hsum : ∑ pr ∈ T ×ˢ T, cn pr = ∑ y ∈ T, deg y ^ 2 := by
    rw [Finset.sum_product]
    simp only [hcn]
    calc ∑ x ∈ T, ∑ x' ∈ T, ∑ y ∈ T, ind E x y * ind E x' y
        = ∑ x ∈ T, ∑ y ∈ T, ∑ x' ∈ T, ind E x y * ind E x' y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ y ∈ T, ∑ x ∈ T, ∑ x' ∈ T, ind E x y * ind E x' y := Finset.sum_comm
      _ = ∑ y ∈ T, deg y ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hdeg, sq, Finset.sum_mul_sum]
  have hdegsum : ∑ y ∈ T, deg y = ∑ y ∈ T, ∑ x ∈ T, ind E x y := rfl
  have hE' : δ * n ^ 2 ≤ ∑ y ∈ T, deg y := by
    rw [hdegsum, ← card_filter_prod_eq]; exact hE
  have hCS : (∑ y ∈ T, deg y) ^ 2 ≤ n * ∑ y ∈ T, deg y ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := T) (f := deg)
    simpa [hn] using this
  have hnpos : 0 ≤ n := Nat.cast_nonneg _
  have hN : δ ^ 2 * n ^ 3 ≤ ∑ pr ∈ T ×ˢ T, cn pr := by
    rw [hsum]
    rcases hnpos.eq_or_lt with h0 | hpos
    · have : δ ^ 2 * n ^ 3 = 0 := by rw [← h0]; ring
      rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have h1 : (δ * n ^ 2) ^ 2 ≤ (∑ y ∈ T, deg y) ^ 2 := pow_le_pow_left₀ (by positivity) hE' 2
      have h2 : n * (δ ^ 2 * n ^ 3) ≤ n * ∑ y ∈ T, deg y ^ 2 := by
        calc n * (δ ^ 2 * n ^ 3) = (δ * n ^ 2) ^ 2 := by ring
          _ ≤ _ := h1.trans hCS
      exact le_of_mul_le_mul_left h2 hpos
  refine ⟨(T ×ˢ T).filter fun pr => δ ^ 2 / 2 * n ≤ cn pr, Finset.filter_subset _ _, ?_, ?_⟩
  · set P := (T ×ˢ T).filter fun pr => δ ^ 2 / 2 * n ≤ cn pr with hP
    have hcardTT : ((T ×ˢ T).card : ℝ) = n ^ 2 := by simp [hn, sq]
    have h1 : ∑ pr ∈ T ×ˢ T, cn pr ≤ ∑ pr ∈ T ×ˢ T, (if δ ^ 2 / 2 * n ≤ cn pr then n else δ ^ 2 / 2 * n) := by
      refine Finset.sum_le_sum fun pr _ => ?_
      split_ifs with h
      · exact hcn_le pr
      · exact (not_le.1 h).le
    have h2 : ∑ pr ∈ T ×ˢ T, (if δ ^ 2 / 2 * n ≤ cn pr then n else δ ^ 2 / 2 * n) ≤
        P.card * n + n ^ 2 * (δ ^ 2 / 2 * n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (T ×ˢ T) (fun pr => δ ^ 2 / 2 * n ≤ cn pr)]
      have e1 : ∑ pr ∈ (T ×ˢ T).filter (fun pr => δ ^ 2 / 2 * n ≤ cn pr),
          (if δ ^ 2 / 2 * n ≤ cn pr then n else δ ^ 2 / 2 * n) = P.card * n := by
        rw [Finset.sum_congr rfl (g := fun _ => n)]
        · simp [hP]
        · intro pr hpr
          simp [(Finset.mem_filter.1 hpr).2]
      have e2 : ∑ pr ∈ (T ×ˢ T).filter (fun pr => ¬ δ ^ 2 / 2 * n ≤ cn pr),
          (if δ ^ 2 / 2 * n ≤ cn pr then n else δ ^ 2 / 2 * n) ≤ n ^ 2 * (δ ^ 2 / 2 * n) := by
        rw [Finset.sum_congr rfl (g := fun _ => δ ^ 2 / 2 * n)]
        · rw [Finset.sum_const, nsmul_eq_mul]
          have : (((T ×ˢ T).filter (fun pr => ¬ δ ^ 2 / 2 * n ≤ cn pr)).card : ℝ) ≤ n ^ 2 := by
            rw [← hcardTT]; exact_mod_cast Finset.card_filter_le _ _
          exact mul_le_mul_of_nonneg_right this (by positivity)
        · intro pr hpr
          simp [(Finset.mem_filter.1 hpr).2]
      linarith
    have h3 : δ ^ 2 * n ^ 3 ≤ P.card * n + n ^ 2 * (δ ^ 2 / 2 * n) := hN.trans (h1.trans h2)
    rcases hnpos.eq_or_lt with h0 | hpos
    · have : δ ^ 2 / 2 * n ^ 2 = 0 := by rw [← h0]; ring
      rw [this]; exact Nat.cast_nonneg _
    · have : n * (δ ^ 2 / 2 * n ^ 2) ≤ n * P.card := by nlinarith
      exact le_of_mul_le_mul_left this hpos
  · intro pr hpr
    have h := (Finset.mem_filter.1 hpr).2
    rw [← hcn_card pr]
    exact h

end Nbr

end RestrictedAPInverse.Mil26F
