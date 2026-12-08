module

public import RestrictedAPInverse.Multilinear.Variety
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset

/-!
# Multilinear parts of a multiaffine map ([LukaRank] L316)

A multiaffine `α : G_ι → H` is the sum `α = ∑_{I ⊆ ι} α_I` of its multilinear parts: `α_I` depends only on the
coordinates of `I`, is additive in each of them (and vanishes when one of them is `0`). They are given by Möbius inversion

  `α_I(x) = ∑_{S ⊆ I} (-1)^{|I∖S|} α(x_S, 0_{S^c})`   (`multilinPart`).

* `multilinPart_congr`: `α_I(x)` depends only on `x_I`;
* `multilinPart_add`: `α_I` is additive in every coordinate of `I` (needs `IsMultiaffine α`);
* `sum_multilinPart`: `∑_I α_I = α`;
* `multilinPart_unique_top`: if `α = ∑_I β_I` with every `β_I` depending only on, and additive in, the coordinates of `I`,
  then `β_{univ} = α_{univ}` (the top part is unique);
* `isFormOn_multilinPart`: for `H = F_p`, `α_I` is `IsFormOn p I`.
-/

@[expose] public section

open Finset

namespace RestrictedAPInverse

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*}
  [AddCommGroup H]

/-- The multilinear part `α_I(x) = ∑_{S ⊆ I} (-1)^{|I∖S|} α(x_S, 0_{S^c})`. -/
def multilinPart (α : (∀ i, G i) → H) (I : Finset ι) (x : ∀ i, G i) : H :=
  ∑ S ∈ I.powerset, ((-1 : ℤ) ^ (I.card - S.card)) • α (S.piecewise x 0)

lemma multilinPart_congr (α : (∀ i, G i) → H) (I : Finset ι) {x y : ∀ i, G i} (h : ∀ i ∈ I, x i = y i) :
    multilinPart α I x = multilinPart α I y := by
  unfold multilinPart
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ I := Finset.mem_powerset.1 hS
  congr 2
  funext j
  by_cases hj : j ∈ S
  · simp [Finset.piecewise_eq_of_mem _ _ _ hj, h j (hS' hj)]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hj]

lemma piecewise_update_notMem {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ∀ i, G i) (c : G i) :
    S.piecewise (Function.update x i c) 0 = S.piecewise x 0 := by
  funext j
  by_cases hj : j ∈ S
  · have : j ≠ i := fun h => hi (h ▸ hj)
    simp [Finset.piecewise_eq_of_mem _ _ _ hj, Function.update_of_ne this]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hj]

lemma multilinPart_insert (α : (∀ i, G i) → H) {I' : Finset ι} {i : ι} (hi : i ∉ I') (x : ∀ i, G i) :
    multilinPart α (insert i I') x = ∑ S ∈ I'.powerset, ((-1 : ℤ) ^ (I'.card - S.card)) •
      (α (Function.update (S.piecewise x 0) i (x i)) - α (S.piecewise x 0)) := by
  unfold multilinPart
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ I' := Finset.mem_powerset.1 hS
  have hiS : i ∉ S := fun h => hi (hS' h)
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiS, Finset.piecewise_insert,
    Nat.add_sub_add_right, Nat.succ_sub (Finset.card_le_card hS'), pow_succ, smul_sub]
  simp only [mul_neg, mul_one, neg_smul]
  abel

/-- `α_I` is additive in every coordinate of `I`. -/
lemma multilinPart_add {α : (∀ i, G i) → H} (hα : IsMultiaffine α) {I : Finset ι} {i : ι} (hiI : i ∈ I)
    (x : ∀ i, G i) (a b : G i) :
    multilinPart α I (Function.update x i (a + b)) =
      multilinPart α I (Function.update x i a) + multilinPart α I (Function.update x i b) := by
  obtain ⟨I', hi, rfl⟩ : ∃ I', i ∉ I' ∧ I = insert i I' :=
    ⟨I.erase i, by simp, (Finset.insert_erase hiI).symm⟩
  have key : ∀ c : G i, multilinPart α (insert i I') (Function.update x i c) =
      ∑ S ∈ I'.powerset, ((-1 : ℤ) ^ (I'.card - S.card)) •
        (α (Function.update (S.piecewise x 0) i c) - α (S.piecewise x 0)) := by
    intro c
    rw [multilinPart_insert α hi]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    rw [piecewise_update_notMem hiS]; simp
  rw [key, key, key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
  have h0 : Function.update (S.piecewise x 0) i 0 = S.piecewise x 0 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [Finset.piecewise_eq_of_notMem _ _ _ hiS]
    · simp [Function.update_of_ne hj]
  have := hα i (S.piecewise x 0) a b 0
  rw [sub_zero, h0] at this
  rw [← smul_add, this]
  congr 1
  abel

/-- **Möbius inversion**: `∑_{I ⊇ S} (-1)^{|I|-|S|} = [S = univ]`. -/
lemma sum_sign_superset (S : Finset ι) :
    ∑ I ∈ (Finset.univ : Finset (Finset ι)).filter (fun I => S ⊆ I), ((-1 : ℤ) ^ (I.card - S.card)) =
      if S = Finset.univ then 1 else 0 := by
  have h : ∑ I ∈ (Finset.univ : Finset (Finset ι)).filter (fun I => S ⊆ I), ((-1 : ℤ) ^ (I.card - S.card)) =
      ∑ K ∈ (Finset.univ \ S).powerset, ((-1 : ℤ) ^ K.card) := by
    refine Finset.sum_nbij' (fun I => I \ S) (fun K => K ∪ S) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_right
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      exact Finset.sdiff_union_of_subset hI
    · intro K hK
      simp only [Finset.mem_powerset] at hK
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
      · intro hj
        refine ⟨Or.inl hj, fun hjS => ?_⟩
        have := hK hj
        simp at this
        exact this hjS
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rw [Finset.card_sdiff_of_subset hI]
  rw [h, Finset.sum_powerset_neg_one_pow_card]
  simp [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]

/-- `∑_I α_I = α`. -/
theorem sum_multilinPart (α : (∀ i, G i) → H) (x : ∀ i, G i) :
    ∑ I : Finset ι, multilinPart α I x = α x := by
  unfold multilinPart
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun S => (Finset.univ : Finset (Finset ι)).filter
    (fun I => S ⊆ I)) (by intro I S; simp [Finset.mem_powerset])]
  have : ∀ S : Finset ι, ∑ I ∈ (Finset.univ : Finset (Finset ι)).filter (fun I => S ⊆ I),
      ((-1 : ℤ) ^ (I.card - S.card)) • α (S.piecewise x 0) =
      (if S = Finset.univ then (1 : ℤ) else 0) • α (S.piecewise x 0) := by
    intro S
    rw [← Finset.sum_smul, sum_sign_superset]
  simp only [this]
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hS; simp [hS]
  · simp

/-- For `H = F_p`: `α_I` is a form on `I`. -/
theorem isFormOn_multilinPart {p : ℕ} {α : (∀ i, G i) → ZMod p} (hα : IsMultiaffine α) (I : Finset ι) :
    IsFormOn p I (multilinPart α I) :=
  ⟨fun x y h => multilinPart_congr α I h, fun i hi x a b => multilinPart_add hα hi x a b⟩

/-- Uniqueness of the top part: if `α = ∑_I β_I` where each `β_I` depends only on the coordinates of `I` and is additive in
each of them, then `β_univ = α_univ`. -/
theorem multilinPart_unique_top (α : (∀ i, G i) → H) (β : Finset ι → (∀ i, G i) → H)
    (hign : ∀ I (x y : ∀ i, G i), (∀ i ∈ I, x i = y i) → β I x = β I y)
    (hadd : ∀ I, ∀ i ∈ I, ∀ (x : ∀ i, G i) (a b : G i),
      β I (Function.update x i (a + b)) = β I (Function.update x i a) + β I (Function.update x i b))
    (hdec : ∀ x, α x = ∑ I, β I x) (x : ∀ i, G i) :
    β Finset.univ x = multilinPart α Finset.univ x := by
  have hzero : ∀ I (j : ι), j ∈ I → ∀ y : ∀ i, G i, y j = 0 → β I y = 0 := by
    intro I j hj y hy
    have h := hadd I j hj y 0 0
    rw [add_zero] at h
    have hy' : Function.update y j 0 = y := by rw [← hy]; simp
    rw [hy'] at h
    have h2 : β I y + β I y = β I y + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  have hpw : ∀ J S : Finset ι, β J (S.piecewise x 0) = if J ⊆ S then β J x else 0 := by
    intro J S
    by_cases hJS : J ⊆ S
    · rw [if_pos hJS]
      refine hign J _ _ fun j hj => ?_
      simp [Finset.piecewise_eq_of_mem _ _ _ (hJS hj)]
    · rw [if_neg hJS]
      obtain ⟨j, hjJ, hjS⟩ := Finset.not_subset.1 hJS
      exact hzero J j hjJ _ (by simp [Finset.piecewise_eq_of_notMem _ _ _ hjS])
  unfold multilinPart
  simp only [hdec, hpw]
  simp only [Finset.smul_sum, Finset.powerset_univ]
  rw [Finset.sum_comm]
  have : ∀ J : Finset ι, ∑ S : Finset ι, ((-1 : ℤ) ^ ((Finset.univ : Finset ι).card - S.card)) •
      (if J ⊆ S then β J x else 0) = (if J = Finset.univ then (1 : ℤ) else 0) • β J x := by
    intro J
    simp only [smul_ite, smul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_smul]
    congr 1
    -- Möbius inversion on the complements
    have h : ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => J ⊆ S),
        ((-1 : ℤ) ^ ((Finset.univ : Finset ι).card - S.card)) = ∑ K ∈ (Finset.univ \ J).powerset, ((-1 : ℤ) ^ K.card) := by
      refine Finset.sum_nbij' (fun S => Finset.univ \ S) (fun K => Finset.univ \ K) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff le_rfl hS
      · intro K hK
        simp only [Finset.mem_powerset] at hK
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        by_contra hjK
        have hjK' : j ∈ K := by simpa using hjK
        have := hK hjK'
        simp at this
        exact this hj
      · intro S _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
      · intro K _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
      · intro S _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [h, Finset.sum_powerset_neg_one_pow_card]
    simp [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
  simp only [this]
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro J _ hJ; simp [hJ]
  · simp

end RestrictedAPInverse
