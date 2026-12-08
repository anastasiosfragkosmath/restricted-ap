module

public import RestrictedAPInverse.Mil26F.Phase3CS
public import RestrictedAPInverse.Mil26F.Basic

/-!
# [Mil26] §7, the biased structure claim, (iii) case: the constrained tuple family

The tuples `(a_[n], x_[n], y_[n])` with `Σ (-1)^i a_i = 0` ([Mil26] L1561-L1563; `n = 2d`), viewed as a tuple of triples
`q_i = (a_i, x_i, y_i)`. The uniform average over the family is written as `|G₀| · 1[altSum a = 0]` against the uniform
measure on all `|G₀|^{3n}` tuples (the family has `|G₀|^{3n-1}` elements).

`family_split` (the statement holds for every distinguished index `i₀`): for `n ≥ 2` and `F_i` bounded by
`1`, the family average of `∏_i F_i(q_i)` is `𝔼_{a,x,y} F_{i₀}(a,x,y) K(a)` for some `K` with `‖K‖ ≤ 1`. The proof splits off
the coordinate `i₀` (`Equiv.funSplitAt`) and shows that the proportion of the remaining tuples with the prescribed signed sum
is exactly `1/|G₀|` for every value of `a` (shifting one other coordinate, `card_rest`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Family

variable {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀]

lemma neg_one_pow_mul_self (j : ℕ) : ((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ j) = 1 := by
  rw [← mul_pow]; simp

lemma sgn_smul_smul (j : ℕ) (x : G₀) : ((-1 : ℤ) ^ j) • ((-1 : ℤ) ^ j) • x = x := by
  rw [smul_smul, neg_one_pow_mul_self, one_smul]

/-- The shift of the coordinate `j₀` of the first component of a tuple of triples by `δ`. -/
def shiftAt {J : Type*} [DecidableEq J] (j₀ : J) (δ : G₀) (r : J → G₀ × G₀ × G₀) : J → G₀ × G₀ × G₀ :=
  Function.update r j₀ ((r j₀).1 + δ, (r j₀).2)

lemma shiftAt_apply_ne {J : Type*} [DecidableEq J] (j₀ : J) (δ : G₀) (r : J → G₀ × G₀ × G₀) {j : J}
    (h : j ≠ j₀) : shiftAt j₀ δ r j = r j := by simp [shiftAt, h]

/-- The shift is a bijection. -/
def shiftEquiv {J : Type*} [DecidableEq J] (j₀ : J) (δ : G₀) :
    (J → G₀ × G₀ × G₀) ≃ (J → G₀ × G₀ × G₀) where
  toFun := shiftAt j₀ δ
  invFun := shiftAt j₀ (-δ)
  left_inv r := by
    funext j
    by_cases h : j = j₀
    · subst h; simp [shiftAt]
    · simp [shiftAt, h]
  right_inv r := by
    funext j
    by_cases h : j = j₀
    · subst h; simp [shiftAt]
    · simp [shiftAt, h]

variable {n : ℕ} (i0 : Fin n)

/-- The signed sum of the first components over the indices other than `i₀`. -/
def restSum (r : {j // j ≠ i0} → G₀ × G₀ × G₀) : G₀ := ∑ j, ((-1 : ℤ) ^ (j.1 : ℕ)) • (r j).1

lemma restSum_shift (j₀ : {j // j ≠ i0}) (δ : G₀) (r : {j // j ≠ i0} → G₀ × G₀ × G₀) :
    restSum i0 (shiftAt j₀ δ r) = restSum i0 r + ((-1 : ℤ) ^ (j₀.1 : ℕ)) • δ := by
  unfold restSum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ (fun j => ((-1 : ℤ) ^ (j.1 : ℕ)) • (r j).1) (Finset.mem_univ j₀)]
  have : ∑ j ∈ Finset.univ.erase j₀, ((-1 : ℤ) ^ (j.1 : ℕ)) • (shiftAt j₀ δ r j).1 =
      ∑ j ∈ Finset.univ.erase j₀, ((-1 : ℤ) ^ (j.1 : ℕ)) • (r j).1 :=
    Finset.sum_congr rfl fun j hj => by
      rw [shiftAt_apply_ne j₀ δ r (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp only [shiftAt, Function.update_self, smul_add]
  abel

lemma altSum_split (t : G₀ × G₀ × G₀) (r : {j // j ≠ i0} → G₀ × G₀ × G₀) :
    altSum (fun i => ((Equiv.funSplitAt i0 (G₀ × G₀ × G₀)).symm (t, r) i).1) =
      ((-1 : ℤ) ^ (i0 : ℕ)) • t.1 + restSum i0 r := by
  unfold altSum restSum
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i0]
  congr 1
  · simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]

open Classical in
/-- The number of `r` with `(-1)^{i₀} a + S(r) = 0` does not depend on `a`: it is `|R| / |G₀|`. -/
lemma card_rest (hn : 2 ≤ n) (a : G₀) :
    (Fintype.card G₀) * (Finset.univ.filter fun r : {j // j ≠ i0} → G₀ × G₀ × G₀ =>
      ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0).card =
      Fintype.card ({j // j ≠ i0} → G₀ × G₀ × G₀) := by
  classical
  set Q : G₀ → ℕ := fun a => (Finset.univ.filter fun r : {j // j ≠ i0} → G₀ × G₀ × G₀ =>
      ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0).card with hQ
  have hex : ∃ j₀ : {j // j ≠ i0}, True := by
    by_contra h
    push Not at h
    have hc : Fintype.card {j // j ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    have : 0 < Fintype.card {j // j ≠ i0} := by omega
    obtain ⟨j⟩ := Fintype.card_pos_iff.1 this
    exact (h j).elim
  obtain ⟨j₀, -⟩ := hex
  have hconst : ∀ a a', Q a = Q a' := by
    intro a a'
    refine Finset.card_equiv (shiftEquiv j₀ (((-1 : ℤ) ^ (j₀.1 : ℕ)) • ((-1 : ℤ) ^ (i0 : ℕ)) • (a - a'))) ?_
    intro r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show _ ↔ ((-1 : ℤ) ^ (i0 : ℕ)) • a' + restSum i0 (shiftAt j₀ _ r) = 0
    rw [restSum_shift, sgn_smul_smul]
    have : ((-1 : ℤ) ^ (i0 : ℕ)) • a' + (restSum i0 r + ((-1 : ℤ) ^ (i0 : ℕ)) • (a - a')) =
        ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r := by
      rw [smul_sub]; abel
    rw [this]
  have hsum : ∑ a, Q a = Fintype.card ({j // j ≠ i0} → G₀ × G₀ × G₀) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_eq_sum_card_fiberwise
      (f := fun r : {j // j ≠ i0} → G₀ × G₀ × G₀ => ((-1 : ℤ) ^ (i0 : ℕ)) • (-(restSum i0 r)))
      (fun _ _ => Finset.mem_univ _) |>.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hQ]
    congr 1
    refine Finset.filter_congr fun r _ => ?_
    constructor
    · intro h
      subst h
      rw [sgn_smul_smul]; abel
    · intro h
      have : ((-1 : ℤ) ^ (i0 : ℕ)) • a = -(restSum i0 r) := eq_neg_of_add_eq_zero_left h
      rw [← this, sgn_smul_smul]
  have : ∑ a, Q a = Fintype.card G₀ * Q a := by
    rw [Finset.sum_congr rfl (fun a' _ => hconst a' a)]
    simp
  rw [← hsum, this]

lemma funSplitAt_symm_self (t : G₀ × G₀ × G₀) (r : {j // j ≠ i0} → G₀ × G₀ × G₀) :
    (Equiv.funSplitAt i0 (G₀ × G₀ × G₀)).symm (t, r) i0 = t := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

lemma funSplitAt_symm_ne (t : G₀ × G₀ × G₀) (r : {j // j ≠ i0} → G₀ × G₀ × G₀) (j : {j // j ≠ i0}) :
    (Equiv.funSplitAt i0 (G₀ × G₀ × G₀)).symm (t, r) j = r j := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]

open Classical in
/-- **The constrained tuple family**. For `n ≥ 2`, a distinguished index `i₀` and
functions `F_i` of the triples `(a_i, x_i, y_i)` bounded by `1`, the average over the family
`{Σ (-1)^i a_i = 0}` of `∏_i F_i(a_i, x_i, y_i)` (written as `|G₀| · 1[Σ (-1)^i a_i = 0]` against the uniform measure
on all tuples of triples) equals `𝔼_{a,x,y} F_{i₀}(a,x,y) K(a)` with `‖K‖ ≤ 1`. -/
theorem family_split (hn : 2 ≤ n) (F : Fin n → G₀ × G₀ × G₀ → ℂ) (hF : ∀ i t, ‖F i t‖ ≤ 1) :
    ∃ K : G₀ → ℂ, (∀ a, ‖K a‖ ≤ 1) ∧
      𝔼 q : Fin n → G₀ × G₀ × G₀,
          (if altSum (fun i => (q i).1) = 0 then (Fintype.card G₀ : ℂ) else 0) * ∏ i, F i (q i) =
        𝔼 t : G₀ × G₀ × G₀, F i0 t * K t.1 := by
  set R := {j // j ≠ i0} → G₀ × G₀ × G₀ with hR
  refine ⟨fun a => (Fintype.card G₀ : ℂ) * 𝔼 r : R,
    (if ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0 then (1 : ℂ) else 0) * ∏ j : {j // j ≠ i0}, F j.1 (r j),
    ?_, ?_⟩
  · intro a
    have hN : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
    have h1 : ‖𝔼 r : R, (if ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0 then (1 : ℂ) else 0) *
        ∏ j : {j // j ≠ i0}, F j.1 (r j)‖ ≤
        𝔼 r : R, (if ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0 then (1 : ℝ) else 0) := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun r _ => ?_)
      by_cases hc : ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0
      · simp only [hc, ite_true, one_mul, norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hF _ _
      · simp [hc]
    have h2 : 𝔼 r : R, (if ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0 then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun r : R => ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0).card : ℝ) /
          Fintype.card R := by
      rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
      simp
    have h3 := card_rest i0 hn a
    have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    rw [norm_mul, Complex.norm_natCast]
    calc (Fintype.card G₀ : ℝ) * ‖𝔼 r : R, _‖ ≤ (Fintype.card G₀ : ℝ) *
          (((Finset.univ.filter fun r : R => ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0).card : ℝ) /
            Fintype.card R) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hN.le
      _ = 1 := by
          have h4 : (Fintype.card G₀ : ℝ) *
              ((Finset.univ.filter fun r : R => ((-1 : ℤ) ^ (i0 : ℕ)) • a + restSum i0 r = 0).card : ℝ) =
              Fintype.card R := by exact_mod_cast h3
          rw [← mul_div_assoc, h4, div_self hRpos.ne']
  · rw [← Fintype.expect_equiv (Equiv.funSplitAt i0 (G₀ × G₀ × G₀)).symm _ _ (fun _ => rfl), expect_pair]
    refine Finset.expect_congr rfl fun t _ => ?_
    show _ = F i0 t * ((Fintype.card G₀ : ℂ) * 𝔼 r : R, _)
    rw [Finset.mul_expect, Finset.mul_expect]
    refine Finset.expect_congr rfl fun r _ => ?_
    rw [altSum_split, Fintype.prod_eq_mul_prod_subtype_ne _ i0, funSplitAt_symm_self]
    simp only [funSplitAt_symm_ne]
    split_ifs <;> simp [mul_left_comm]

end Family

end RestrictedAPInverse.Mil26F
