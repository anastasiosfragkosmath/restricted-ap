module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# [QPU4] Dependent random choice for bipartite graphs

[QPU4] `gowerspaths` (arXiv:2410.08966v2/main.tex L276-L278), as amended here
(`2^{-12} c^5 n^2` three-walks instead of the printed `c^4`).

A bipartite graph with vertex classes `A`, `B` (finsets of a type `V`) is a relation `R : V → V → Prop`; its
edges are the pairs `(a, b) ∈ A × B` with `R a b`. A *path of length 3* from `a ∈ A` to `b ∈ B` is a walk
`a, b₁, a₁, b` with `b₁ ∈ B`, `a₁ ∈ A`, `R a b₁`, `R a₁ b₁`, `R a₁ b` (repeated vertices allowed).

The proof follows Fox-Sudakov (arXiv 0909.3271, Lemmas 5.1 and 5.2): restrict to `A₁` (degree `≥ cn/2`),
pick `v ∈ B` by averaging so that `U = N(v) ∩ A₁` has few bad pairs (codegree `< c³ n/128`), then
`A'` = vertices of `U` with few bad partners and `B'` = vertices with many neighbours in `U`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- `deg R B a`: the number of `R`-neighbours of `a` in `B`. -/
def deg (B : Finset V) (a : V) : ℕ := #(B.filter fun v => R a v)

/-- `codeg R B a a'`: the number of common `R`-neighbours of `a`, `a'` in `B`. -/
def codeg (B : Finset V) (a a' : V) : ℕ := #(B.filter fun v => R a v ∧ R a' v)

/-- The number of walks `a, b₁, a₁, b` of length 3 from `a` to `b` with `b₁ ∈ B` and `a₁ ∈ A`
(arXiv:2410.08966v2/main.tex L276-L278, "paths of length 3"). -/
def walks3 (A B : Finset V) (a b : V) : ℕ :=
  #((A ×ˢ B).filter fun p => R a p.2 ∧ R p.1 p.2 ∧ R p.1 b)

lemma card_edges_eq_sum_deg (S B : Finset V) :
    #((S ×ˢ B).filter fun p => R p.1 p.2) = ∑ a ∈ S, deg R B a := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, card_filter]

lemma sum_nbrs_eq_sum_deg (S B : Finset V) :
    ∑ v ∈ B, #(S.filter fun a => R a v) = ∑ a ∈ S, deg R B a := by
  simp_rw [card_filter, deg, card_filter]
  exact sum_comm

lemma sum_sq_nbrs (S B : Finset V) :
    ∑ v ∈ B, (#(S.filter fun a => R a v)) ^ 2 =
      ∑ a ∈ S, ∑ a' ∈ S, codeg R B a a' := by
  have h : ∀ v, (#(S.filter fun a => R a v)) ^ 2 =
      ∑ a ∈ S, ∑ a' ∈ S, if R a v ∧ R a' v then 1 else 0 := by
    intro v
    rw [sq, card_filter, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    by_cases h1 : R a v <;> by_cases h2 : R a' v <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [codeg, card_filter]

lemma sum_bad_pairs (T : Finset (V × V)) (B : Finset V) :
    ∑ v ∈ B, #(T.filter fun p => R p.1 v ∧ R p.2 v) = ∑ p ∈ T, codeg R B p.1 p.2 := by
  simp_rw [card_filter, codeg, card_filter]
  exact sum_comm

lemma card_pairs_eq_sum (U : Finset V) (P : V × V → Prop) [DecidablePred P] :
    #((U ×ˢ U).filter P) = ∑ a ∈ U, #(U.filter fun a' => P (a, a')) := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]

/-- Step 1: a set `U ⊆ A` of degrees at least `cn/2`, of size at least `cn/4`, with few bad pairs. -/
lemma exists_U (A B : Finset V) (n : ℕ) (hA : #A = n) (hB : #B = n) (hn : 0 < n) (c : ℝ)
    (hc : 0 < c) (hE : c * (n : ℝ) ^ 2 ≤ #((A ×ˢ B).filter fun p => R p.1 p.2)) :
    ∃ U ⊆ A, c * n / 4 ≤ (#U : ℝ) ∧ (∀ a ∈ U, c * n / 2 ≤ (deg R B a : ℝ)) ∧
      (#((U ×ˢ U).filter fun p => (codeg R B p.1 p.2 : ℝ) < c ^ 3 / 128 * n) : ℝ) ≤
        c / 16 * (#U : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set A₁ := A.filter fun a => c * n / 2 ≤ (deg R B a : ℝ) with hA₁
  have hA₁A : A₁ ⊆ A := filter_subset _ _
  have hA₁n : (#A₁ : ℝ) ≤ n := by
    have := card_le_card hA₁A
    rw [hA] at this
    exact_mod_cast this
  -- e₁ ≥ c n² / 2
  have he : c * n ^ 2 / 2 ≤ ∑ a ∈ A₁, (deg R B a : ℝ) := by
    have h1 : (∑ a ∈ A, (deg R B a : ℝ)) = #((A ×ˢ B).filter fun p => R p.1 p.2) := by
      rw [card_edges_eq_sum_deg]; push_cast; rfl
    have h2 := sum_filter_add_sum_filter_not A (fun a => c * n / 2 ≤ (deg R B a : ℝ))
      (fun a => (deg R B a : ℝ))
    have h3 : ∑ a ∈ A.filter (fun a => ¬ c * n / 2 ≤ (deg R B a : ℝ)), (deg R B a : ℝ) ≤
        ∑ a ∈ A.filter (fun a => ¬ c * n / 2 ≤ (deg R B a : ℝ)), (c * n / 2) := by
      refine sum_le_sum fun a ha => ?_
      have := (mem_filter.1 ha).2
      linarith [not_le.1 this]
    have h4 : ∑ a ∈ A.filter (fun a => ¬ c * n / 2 ≤ (deg R B a : ℝ)), (c * n / 2) ≤
        n * (c * n / 2) := by
      rw [sum_const, nsmul_eq_mul]
      have : (#(A.filter (fun a => ¬ c * n / 2 ≤ (deg R B a : ℝ))) : ℝ) ≤ n := by
        have := card_filter_le A (fun a => ¬ c * n / 2 ≤ (deg R B a : ℝ))
        rw [hA] at this
        exact_mod_cast this
      have : 0 ≤ c * n / 2 := by positivity
      nlinarith
    nlinarith
  set e₁ := ∑ a ∈ A₁, (deg R B a : ℝ) with he₁
  -- second moment
  have hsq : c ^ 2 * (n : ℝ) ^ 3 / 4 ≤ ∑ v ∈ B, ((#(A₁.filter fun a => R a v) : ℝ)) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun v => (#(A₁.filter fun a => R a v) : ℝ))
    have hs : ∑ v ∈ B, (#(A₁.filter fun a => R a v) : ℝ) = e₁ := by
      have := sum_nbrs_eq_sum_deg R A₁ B
      have h' := congrArg (fun m : ℕ => (m : ℝ)) this
      simp only [Nat.cast_sum] at h'
      rw [he₁]
      exact h'
    simp only [hs, hB] at hcs
    have : (c * n ^ 2 / 2) ^ 2 ≤ e₁ ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) he
    nlinarith
  set τ : ℝ := c ^ 3 / 128 with hτ
  set Bad := (A₁ ×ˢ A₁).filter fun p => (codeg R B p.1 p.2 : ℝ) < τ * n with hBad
  have hZsum : ∑ v ∈ B, (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) ≤ τ * n ^ 3 := by
    have h1 : ∑ v ∈ B, (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) =
        ∑ p ∈ Bad, (codeg R B p.1 p.2 : ℝ) := by
      have := sum_bad_pairs R Bad B
      exact_mod_cast this
    rw [h1]
    have h2 : ∑ p ∈ Bad, (codeg R B p.1 p.2 : ℝ) ≤ ∑ p ∈ Bad, τ * n :=
      sum_le_sum fun p hp => (mem_filter.1 hp).2.le
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (#Bad : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := card_filter_le (A₁ ×ˢ A₁) (fun p => (codeg R B p.1 p.2 : ℝ) < τ * n)
      rw [card_product] at this
      have h4 : (#A₁ : ℝ) * #A₁ ≤ n * n := by
        have : (0 : ℝ) ≤ #A₁ := Nat.cast_nonneg _
        nlinarith
      have : (#Bad : ℝ) ≤ #A₁ * #A₁ := by exact_mod_cast this
      nlinarith
    have hτn : 0 ≤ τ * n := by positivity
    nlinarith
  -- choose v
  have hBne : B.Nonempty := by
    rw [← card_pos, hB]; exact hn
  obtain ⟨v, hvB, hv⟩ := exists_le_of_sum_le hBne (f := fun _ => c ^ 2 * (n : ℝ) ^ 2 / 8)
    (g := fun v => ((#(A₁.filter fun a => R a v) : ℝ)) ^ 2 -
      16 / c * (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ)) (by
      rw [sum_const, nsmul_eq_mul, hB, sum_sub_distrib, ← mul_sum]
      have h16 : 16 / c * (τ * (n : ℝ) ^ 3) = c ^ 2 * (n : ℝ) ^ 3 / 8 := by
        rw [hτ]; field_simp; ring
      have : 16 / c * ∑ v ∈ B, (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) ≤
          16 / c * (τ * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hZsum (by positivity)
      nlinarith)
  set U := A₁.filter fun a => R a v with hU
  have hUsub : U ⊆ A₁ := filter_subset _ _
  have hEq : (U ×ˢ U).filter (fun p => (codeg R B p.1 p.2 : ℝ) < c ^ 3 / 128 * n) =
      Bad.filter fun p => R p.1 v ∧ R p.2 v := by
    ext ⟨a, a'⟩
    simp only [mem_filter, mem_product, hU, hBad, hτ]
    tauto
  have hZ : (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) ≤ c / 16 * (#U : ℝ) ^ 2 := by
    have hZ0 : (0 : ℝ) ≤ #(Bad.filter fun p => R p.1 v ∧ R p.2 v) := Nat.cast_nonneg _
    have h1 : 16 / c * (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) ≤ (#U : ℝ) ^ 2 := by
      have : 0 ≤ c ^ 2 * (n : ℝ) ^ 2 / 8 := by positivity
      linarith
    have h2 : (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) =
        c / 16 * (16 / c * (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hX : c * n / 4 ≤ (#U : ℝ) := by
    have h1 : c ^ 2 * (n : ℝ) ^ 2 / 8 ≤ (#U : ℝ) ^ 2 := by
      have : 0 ≤ 16 / c * (#(Bad.filter fun p => R p.1 v ∧ R p.2 v) : ℝ) := by positivity
      linarith
    by_contra h
    push_neg at h
    have h0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    have : (#U : ℝ) ^ 2 < (c * n / 4) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (c * n)]
  refine ⟨U, hUsub.trans hA₁A, hX, fun a ha => (mem_filter.1 (hUsub ha)).2, ?_⟩
  rw [hEq]
  exact hZ

lemma walks3_ge_sum (A B : Finset V) (a b : V) (G : Finset V) (hGA : G ⊆ A)
    (hGb : ∀ a₁ ∈ G, R a₁ b) :
    ∑ a₁ ∈ G, codeg R B a a₁ ≤ walks3 R A B a b := by
  rw [walks3, card_filter, sum_product]
  calc ∑ a₁ ∈ G, codeg R B a a₁
      = ∑ a₁ ∈ G, ∑ b₁ ∈ B, (if R a b₁ ∧ R a₁ b₁ ∧ R a₁ b then 1 else 0) := by
        refine sum_congr rfl fun a₁ ha₁ => ?_
        rw [codeg, card_filter]
        refine sum_congr rfl fun b₁ _ => ?_
        have := hGb a₁ ha₁
        simp [this]
    _ ≤ ∑ a₁ ∈ A, ∑ b₁ ∈ B, (if R a b₁ ∧ R a₁ b₁ ∧ R a₁ b then 1 else 0) :=
        sum_le_sum_of_subset_of_nonneg hGA fun _ _ _ => Nat.zero_le _

/-- Step 2: from `U`, the sets `A'` and `B'`. -/
lemma exists_AB (A B U : Finset V) (n : ℕ) (hB : #B = n) (hn : 0 < n) (c : ℝ)
    (hc : 0 < c) (hUA : U ⊆ A)
    (hX : c * n / 4 ≤ (#U : ℝ)) (hdeg : ∀ a ∈ U, c * n / 2 ≤ (deg R B a : ℝ))
    (hZ : (#((U ×ˢ U).filter fun p => (codeg R B p.1 p.2 : ℝ) < c ^ 3 / 128 * n) : ℝ) ≤
      c / 16 * (#U : ℝ) ^ 2) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, c * n / 8 ≤ (#A' : ℝ) ∧ c * n / 4 ≤ (#B' : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        1 / 2 ^ 12 * c ^ 5 * (n : ℝ) ^ 2 ≤ (walks3 R A B a b : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set X : ℝ := (#U : ℝ) with hXdef
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  set bp : V → ℕ := fun a => #(U.filter fun a' => (codeg R B a a' : ℝ) < c ^ 3 / 128 * n) with hbp
  have hZsum : (#((U ×ˢ U).filter fun p => (codeg R B p.1 p.2 : ℝ) < c ^ 3 / 128 * n) : ℝ) =
      ∑ a ∈ U, (bp a : ℝ) := by
    have := card_pairs_eq_sum U (fun p : V × V => (codeg R B p.1 p.2 : ℝ) < c ^ 3 / 128 * n)
    have h' := congrArg (fun m : ℕ => (m : ℝ)) this
    simp only [Nat.cast_sum] at h'
    exact h'
  set A' := U.filter fun a => (bp a : ℝ) ≤ c / 8 * X with hA'
  -- size of A'
  have hA'size : X / 2 ≤ (#A' : ℝ) := by
    have hsplit := card_filter_add_card_filter_not (s := U) (fun a => (bp a : ℝ) ≤ c / 8 * X)
    have hnon : (#(U.filter fun a => ¬ (bp a : ℝ) ≤ c / 8 * X) : ℝ) * (c / 8 * X) ≤
        c / 16 * X ^ 2 := by
      have h1 : (#(U.filter fun a => ¬ (bp a : ℝ) ≤ c / 8 * X) : ℝ) * (c / 8 * X) =
          ∑ a ∈ U.filter (fun a => ¬ (bp a : ℝ) ≤ c / 8 * X), (c / 8 * X) := by
        rw [sum_const, nsmul_eq_mul]
      rw [h1]
      calc ∑ a ∈ U.filter (fun a => ¬ (bp a : ℝ) ≤ c / 8 * X), (c / 8 * X)
          ≤ ∑ a ∈ U.filter (fun a => ¬ (bp a : ℝ) ≤ c / 8 * X), (bp a : ℝ) :=
            sum_le_sum fun a ha => (not_le.1 (mem_filter.1 ha).2).le
        _ ≤ ∑ a ∈ U, (bp a : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        _ ≤ c / 16 * X ^ 2 := by rw [← hZsum]; exact hZ
    have hle : (#(U.filter fun a => ¬ (bp a : ℝ) ≤ c / 8 * X) : ℝ) ≤ X / 2 := by
      have hpos : 0 < c / 8 * X := by positivity
      refine le_of_mul_le_mul_right (a := c / 8 * X) ?_ hpos
      nlinarith
    have : (#A' : ℝ) + #(U.filter fun a => ¬ (bp a : ℝ) ≤ c / 8 * X) = X := by
      rw [hXdef]; exact_mod_cast hsplit
    linarith
  -- B'
  set B' := B.filter fun b => c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ) with hB'
  have hB'size : c * n / 4 ≤ (#B' : ℝ) := by
    have hY : (∑ b ∈ B, (#(U.filter fun a => R a b) : ℝ)) =
        ∑ a ∈ U, (deg R B a : ℝ) := by
      have := sum_nbrs_eq_sum_deg R U B
      have h' := congrArg (fun m : ℕ => (m : ℝ)) this
      simp only [Nat.cast_sum] at h'
      exact h'
    have hlow : X * (c * n / 2) ≤ ∑ a ∈ U, (deg R B a : ℝ) := by
      have := sum_le_sum (s := U) (f := fun _ => c * n / 2) (g := fun a => (deg R B a : ℝ)) hdeg
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hs := sum_filter_add_sum_filter_not B (fun b => c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ))
      (fun b => (#(U.filter fun a => R a b) : ℝ))
    have hY1 : ∑ b ∈ B.filter (fun b => c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ)),
        (#(U.filter fun a => R a b) : ℝ) ≤ #B' * X := by
      have : ∑ b ∈ B', (#(U.filter fun a => R a b) : ℝ) ≤ ∑ b ∈ B', X :=
        sum_le_sum fun b _ => by
          have := card_filter_le U (fun a => R a b)
          rw [hXdef]; exact_mod_cast this
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hY2 : ∑ b ∈ B.filter (fun b => ¬ c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ)),
        (#(U.filter fun a => R a b) : ℝ) ≤ n * (c / 4 * X) := by
      have h1 : ∑ b ∈ B.filter (fun b => ¬ c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ)),
          (#(U.filter fun a => R a b) : ℝ) ≤
          ∑ b ∈ B.filter (fun b => ¬ c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ)), (c / 4 * X) :=
        sum_le_sum fun b hb => (not_le.1 (mem_filter.1 hb).2).le
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#(B.filter fun b => ¬ c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ)) : ℝ) ≤ n := by
        have := card_filter_le B (fun b => ¬ c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ))
        rw [hB] at this
        exact_mod_cast this
      have : 0 ≤ c / 4 * X := by positivity
      nlinarith
    have : (c * n / 4) * X ≤ #B' * X := by nlinarith
    exact le_of_mul_le_mul_right this hXpos
  refine ⟨A', (filter_subset _ _).trans hUA, B', filter_subset _ _, by linarith, hB'size, ?_⟩
  intro a ha b hb
  have haU : a ∈ U := (mem_filter.1 ha).1
  have habp : (bp a : ℝ) ≤ c / 8 * X := (mem_filter.1 ha).2
  have hbY : c / 4 * X ≤ (#(U.filter fun a => R a b) : ℝ) := (mem_filter.1 hb).2
  set W := U.filter fun a' => R a' b with hW
  set Good := W.filter fun a' => ¬ (codeg R B a a' : ℝ) < c ^ 3 / 128 * n with hGood
  have hsplit := card_filter_add_card_filter_not (s := W)
    (fun a' => (codeg R B a a' : ℝ) < c ^ 3 / 128 * n)
  have hbad : #(W.filter fun a' => (codeg R B a a' : ℝ) < c ^ 3 / 128 * n) ≤ bp a := by
    apply card_le_card
    intro a' h'
    simp only [mem_filter, hW] at h' ⊢
    exact ⟨h'.1.1, h'.2⟩
  have hGsize : c / 8 * X ≤ (#Good : ℝ) := by
    have h1 : (#(W.filter fun a' => (codeg R B a a' : ℝ) < c ^ 3 / 128 * n) : ℝ) ≤ bp a := by
      exact_mod_cast hbad
    have h2 : (#(W.filter fun a' => (codeg R B a a' : ℝ) < c ^ 3 / 128 * n) : ℝ) + #Good = #W := by
      exact_mod_cast hsplit
    linarith
  have hGA : Good ⊆ A := fun a' h' =>
    hUA (mem_filter.1 (mem_filter.1 h').1).1
  have hGb : ∀ a₁ ∈ Good, R a₁ b := fun a₁ h' => (mem_filter.1 (mem_filter.1 h').1).2
  have hw := walks3_ge_sum R A B a b Good hGA hGb
  have hwR : (∑ a₁ ∈ Good, (codeg R B a a₁ : ℝ)) ≤ (walks3 R A B a b : ℝ) := by
    exact_mod_cast hw
  have hsumG : (#Good : ℝ) * (c ^ 3 / 128 * n) ≤ ∑ a₁ ∈ Good, (codeg R B a a₁ : ℝ) := by
    have : ∑ a₁ ∈ Good, (c ^ 3 / 128 * n) ≤ ∑ a₁ ∈ Good, (codeg R B a a₁ : ℝ) :=
      sum_le_sum fun a₁ h' => not_lt.1 (mem_filter.1 h').2
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hτ0 : 0 ≤ c ^ 3 / 128 * n := by positivity
  have h1 : c / 8 * X * (c ^ 3 / 128 * n) ≤ #Good * (c ^ 3 / 128 * n) :=
    mul_le_mul_of_nonneg_right hGsize hτ0
  have h2 : c / 8 * (c * n / 4) * (c ^ 3 / 128 * n) ≤ c / 8 * X * (c ^ 3 / 128 * n) := by
    apply mul_le_mul_of_nonneg_right _ hτ0
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  have h3 : 1 / 2 ^ 12 * c ^ 5 * (n : ℝ) ^ 2 = c / 8 * (c * n / 4) * (c ^ 3 / 128 * n) := by
    ring
  rw [h3]
  linarith

/-- **Dependent random choice, [QPU4] `gowerspaths`** (arXiv:2410.08966v2/main.tex L276-L278): dependent random
choice for bipartite graphs. If `G` is a bipartite graph with vertex classes `A`, `B` of size `n` and at least
`c n²` edges, there are `A' ⊆ A`, `B' ⊆ B` of size at least `c n / 8` with at least `2^{-12} c^5 n²` paths of
length 3 (walks, `walks3`) between any `a ∈ A'` and `b ∈ B'`. The hypothesis `0 < c` is implicit in the source. -/
theorem gowerspaths (A B : Finset V) (n : ℕ) (hA : #A = n) (hB : #B = n) (c : ℝ) (hc : 0 < c)
    (hE : c * (n : ℝ) ^ 2 ≤ #((A ×ˢ B).filter fun p => R p.1 p.2)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, c * n / 8 ≤ (#A' : ℝ) ∧ c * n / 8 ≤ (#B' : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        1 / 2 ^ 12 * c ^ 5 * (n : ℝ) ^ 2 ≤ (walks3 R A B a b : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, empty_subset _, ∅, empty_subset _, by simp, by simp, by simp⟩
  obtain ⟨U, hUA, hX, hdeg, hZ⟩ := exists_U R A B n hA hB hn c hc hE
  obtain ⟨A', hA', B', hB', h1, h2, h3⟩ := exists_AB R A B U n hB hn c hc hUA hX hdeg hZ
  exact ⟨A', hA', B', hB', h1, by linarith, h3⟩

end RestrictedAPInverse.Combinatorics
