module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic

/-!
# Toolbox: hockey stick, multilinear uniqueness, multilinear reduction on the cube

Lemmas 2.8-2.10 of the source (`lem:hockey`, `lem:multilinear`, `lem:boolean-reduce`).
A polynomial is *multilinear* if it has degree at most one in each variable (`degreeOf`).
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP

/-- Lemma 2.8 (hockey stick): `∑_{m=0}^{M} C(q+m, m) = C(q+M+1, M)`. -/
theorem hockey_stick (q M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), Nat.choose (q + m) m = Nat.choose (q + M + 1) M := by
  have h := Nat.sum_range_add_choose M q
  have h1 : ∀ m, Nat.choose (q + m) m = Nat.choose (m + q) q := fun m => by
    rw [add_comm q m]; exact Nat.choose_symm_add
  have h2 : Nat.choose (q + M + 1) M = Nat.choose (M + q + 1) (q + 1) := by
    have : q + M + 1 = M + q + 1 := by omega
    rw [this]
    exact (Nat.choose_symm_of_eq_add (by omega)).symm
  rw [h2, ← h]
  exact Finset.sum_congr rfl fun m _ => h1 m

/-- A polynomial is multilinear if it has degree at most one in each variable. -/
def IsMultilinear {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) : Prop :=
  ∀ i, P.degreeOf i ≤ 1

theorem isMultilinear_iff {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    IsMultilinear P ↔ ∀ m ∈ P.support, ∀ i, m i ≤ 1 := by
  unfold IsMultilinear
  refine ⟨fun h m hm i => degreeOf_le_iff.mp (h i) m hm, fun h i => ?_⟩
  exact degreeOf_le_iff.mpr fun m hm => h m hm i

theorem IsMultilinear.sub {σ R : Type*} [CommRing R] {P Q : MvPolynomial σ R}
    (hP : IsMultilinear P) (hQ : IsMultilinear Q) : IsMultilinear (P - Q) :=
  fun i => (degreeOf_sub_le i P Q).trans (max_le (hP i) (hQ i))

private theorem eval_indicator {b : ℕ} {R : Type*} [CommSemiring R] (T : Finset (Fin b))
    (m : Fin b →₀ ℕ) :
    (∏ i ∈ m.support, (if i ∈ T then (1 : R) else 0) ^ m i) =
      if m.support ⊆ T then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [h hi]
  · obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp h
    refine Finset.prod_eq_zero hi ?_
    have : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp [hiT, this]

/-- Lemma 2.9 (multilinear uniqueness): a multilinear polynomial over a field (indeed any
commutative ring) vanishing at every point of `{0,1}^b` is zero. -/
theorem IsMultilinear.eq_zero_of_eval_cube {b : ℕ} {K : Type*} [CommRing K]
    {P : MvPolynomial (Fin b) K} (hP : IsMultilinear P)
    (h : ∀ x : Fin b → K, (∀ i, x i = 0 ∨ x i = 1) → eval x P = 0) : P = 0 := by
  classical
  rw [isMultilinear_iff] at hP
  have key : ∀ n : ℕ, ∀ m : Fin b →₀ ℕ, m.support.card = n → (∀ i, m i ≤ 1) → P.coeff m = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hn hm
      by_cases hmem : m ∈ P.support
      swap
      · simpa using hmem
      have hev := h (fun i => if i ∈ m.support then (1 : K) else 0)
        (fun i => by by_cases hi : i ∈ m.support <;> simp [hi])
      rw [eval_eq] at hev
      rw [Finset.sum_eq_single m] at hev
      · rw [eval_indicator m.support m] at hev
        simpa using hev
      · intro m' hm' hne
        have hm'1 := hP m' hm'
        rw [eval_indicator m.support m']
        by_cases hsub : m'.support ⊆ m.support
        · exfalso
          have hlt : m'.support ⊂ m.support := by
            refine lt_of_le_of_ne hsub fun heq => hne ?_
            ext i
            have h1 := hm'1 i
            have h2 := hm i
            have : (m' i = 0 ↔ m i = 0) := by
              have := Finset.ext_iff.mp heq i
              simp only [Finsupp.mem_support_iff] at this
              omega
            omega
          have := ih _ (hn ▸ Finset.card_lt_card hlt) m' rfl hm'1
          exact (Finsupp.mem_support_iff.mp hm') this
        · simp [hsub]
      · intro hm'; exact absurd hmem hm'
  ext m
  by_cases hm : ∀ i, m i ≤ 1
  · simpa using key _ m rfl hm
  · have : m ∉ P.support := fun hms => hm (hP m hms)
    simpa using this

/-- The multilinear reduction of `H`: every exponent `m ≥ 1` is replaced by `1`. -/
noncomputable def multilinearReduction {σ R : Type*} [CommSemiring R] (H : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ H.support, monomial (Finsupp.mapRange (fun e => min e 1) (by simp) m) (H.coeff m)

theorem isMultilinear_multilinearReduction {σ R : Type*} [CommSemiring R] (H : MvPolynomial σ R) :
    IsMultilinear (multilinearReduction H) := by
  classical
  intro i
  unfold multilinearReduction
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m _ => ?_)
  refine degreeOf_le_iff.mpr fun m' hm' => ?_
  have := support_monomial_subset hm'
  rw [Finset.mem_singleton] at this
  subst this
  simp

/-- Evaluation of the reduction on the cube agrees with evaluation of `H`. -/
theorem eval_multilinearReduction {σ R : Type*} [CommSemiring R] (H : MvPolynomial σ R)
    (x : σ → R) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    eval x (multilinearReduction H) = eval x H := by
  classical
  unfold multilinearReduction
  conv_rhs => rw [H.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod_mapRange_index (by simp)]
  congr 1
  refine Finsupp.prod_congr fun i _ => ?_
  rcases hx i with h | h
  · rcases Nat.eq_zero_or_pos (m i) with h0 | h0
    · simp [h0]
    · rw [h, zero_pow (by omega), zero_pow (by omega)]
  · simp [h]

/-- Total degree does not increase under the reduction. -/
theorem totalDegree_multilinearReduction_le {σ R : Type*} [CommSemiring R]
    (H : MvPolynomial σ R) : (multilinearReduction H).totalDegree ≤ H.totalDegree := by
  classical
  unfold multilinearReduction
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_mapRange_index (by simp)]
  exact Finset.sum_le_sum fun i _ => min_le_left _ _

/-- Lemma 2.10 (multilinear reduction on the cube): every `H ∈ 𝔽_p[X_1,…,X_b]` has a multilinear
`H̃` with `deg H̃ ≤ deg H` agreeing with `H` on `{0,1}^b`. -/
theorem exists_multilinear_reduction {p b : ℕ} (H : MvPolynomial (Fin b) (ZMod p)) :
    ∃ H' : MvPolynomial (Fin b) (ZMod p), IsMultilinear H' ∧ H'.totalDegree ≤ H.totalDegree ∧
      ∀ x : Fin b → ZMod p, (∀ i, x i = 0 ∨ x i = 1) → eval x H' = eval x H :=
  ⟨multilinearReduction H, isMultilinear_multilinearReduction H,
    totalDegree_multilinearReduction_le H, eval_multilinearReduction H⟩

end RestrictedAP
