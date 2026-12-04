module

public import RestrictedAP.Comb.Toolbox
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Finding a nonzero binary common zero (Lemma 4.3, `lem:boolean`)
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP

variable {p b : ℕ}

/-- `1 - X_i` has total degree one (over a nontrivial ring). -/
theorem totalDegree_one_sub_X {K : Type*} [CommRing K] [Nontrivial K] {σ : Type*} (i : σ) :
    (1 - X i : MvPolynomial σ K).totalDegree = 1 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt] <;>
    simp

/-- The cube indicator `∏_{i ∈ s} (1 - X_i)`: total degree is `|s|`, and it is nonzero. -/
theorem totalDegree_prod_one_sub_X {K : Type*} [CommRing K] [IsDomain K] {σ : Type*}
    (s : Finset σ) :
    (∏ i ∈ s, (1 - X i : MvPolynomial σ K)) ≠ 0 ∧
      (∏ i ∈ s, (1 - X i : MvPolynomial σ K)).totalDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : (1 - X a : MvPolynomial σ K) ≠ 0 := by
      intro h
      have := totalDegree_one_sub_X (K := K) a
      rw [h] at this
      simp at this
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨mul_ne_zero hne ih.1, ?_⟩
    rw [totalDegree_mul_of_isDomain hne ih.1, ih.2, totalDegree_one_sub_X]
    ring

theorem isMultilinear_prod_one_sub_X {K : Type*} [CommRing K] [Nontrivial K] {σ : Type*}
    [DecidableEq σ] (s : Finset σ) :
    IsMultilinear (∏ i ∈ s, (1 - X i : MvPolynomial σ K)) := by
  intro j
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc ∑ i ∈ s, (1 - X i : MvPolynomial σ K).degreeOf j
      ≤ ∑ i ∈ s, if j = i then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
        · simp
        · rw [degreeOf_X]
  _ ≤ 1 := by
        rw [← Finset.sum_filter]
        simp only [Finset.filter_eq]
        split_ifs <;> simp

/-- Lemma 4.3 (`lem:boolean`): if `F_1,…,F_t ∈ 𝔽_p[X_1,…,X_b]` vanish at the zero point, have
`deg F_j ≤ d_j`, and `b > (p-1) ∑ d_j`, then they have a common zero in `{0,1}^b \\ {0}`. -/
theorem exists_boolean_common_zero [Fact p.Prime] {t : ℕ}
    (F : Fin t → MvPolynomial (Fin b) (ZMod p)) (d : Fin t → ℕ)
    (hF0 : ∀ j, eval 0 (F j) = 0) (hd : ∀ j, (F j).totalDegree ≤ d j)
    (hb : (p - 1) * ∑ j, d j < b) :
    ∃ x : Fin b → ZMod p, (∀ i, x i = 0 ∨ x i = 1) ∧ x ≠ 0 ∧ ∀ j, eval x (F j) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  set H : MvPolynomial (Fin b) (ZMod p) := ∏ j, (1 - F j ^ (p - 1)) with hH
  have hHeval : ∀ x : Fin b → ZMod p, eval x H = ∏ j, (1 - (eval x (F j)) ^ (p - 1)) := by
    intro x; simp [hH, map_prod]
  have hHdeg : H.totalDegree ≤ (p - 1) * ∑ j, d j := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hd j))
  obtain ⟨H', hH'ml, hH'deg, hH'eval⟩ := exists_multilinear_reduction H
  set Q : MvPolynomial (Fin b) (ZMod p) := ∏ i, (1 - X i) with hQ
  have hQml : IsMultilinear Q := isMultilinear_prod_one_sub_X _
  have hQdeg : Q.totalDegree = b := by
    rw [hQ, (totalDegree_prod_one_sub_X (K := ZMod p) _).2]; simp
  have hdiff : H' - Q = 0 := by
    refine IsMultilinear.eq_zero_of_eval_cube (hH'ml.sub hQml) fun x hx => ?_
    rw [map_sub, hH'eval x hx, sub_eq_zero]
    by_cases hx0 : x = 0
    · subst hx0
      rw [hHeval, hQ, map_prod]
      refine (Finset.prod_eq_one fun j _ => ?_).trans (Finset.prod_eq_one fun i _ => by simp).symm
      rw [hF0, zero_pow hp1, sub_zero]
    · obtain ⟨j, hj⟩ := hcon x hx hx0
      have hj' : eval x (F j) ≠ 0 := hj
      have h1 : eval x H = 0 := by
        rw [hHeval]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [ZMod.pow_card_sub_one_eq_one hj', sub_self]
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx0 (funext h)
      have hxi : x i = 1 := (hx i).resolve_left hi
      rw [h1, hQ, map_prod]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hxi]
  have hHQ : H' = Q := sub_eq_zero.mp hdiff
  rw [hHQ, hQdeg] at hH'deg
  omega

end RestrictedAP
