module

public import RestrictedKAP.PIT.GenThm14Bridge

/-!
# Freeness half of Theorem 1.4 at general arity: the elementary syzygy criterion

Reference: [G] = `thm14_general.tex` (Theorem 5.1), [Exp] = `pit26_expanded.tex`
(Proposition 6.9, the square-free syzygy criterion).

This file is the algebra, in the internal language of `GenThm14Elem.lean` (a family of generators
`g k`, supports `J k`, indexed by a type `κ`; ideals `Idl J g S A ⊤`).

Instead of the Koszul/Tor form of [Exp, Proposition 6.9] we use its elementary "regular sequence"
form, which is what the proof of [G, Theorem 5.1] actually produces:

* `Reg J g T k` : `g_k` is a nonzerodivisor modulo the generators `T ∖ {k}` in every square-free
  degree: `g_k b ∈ (T ∖ k)_I ⟹ b ∈ (T ∖ k)_{I ∖ J_k}`.  (This is what is left of "every syzygy is
  Koszul" when one generator is removed at a time.)
* `Indep J g Rp S T` : the square-free monomials in the generators of `S`, with coefficients in a
  class `Rp` of representatives, are independent modulo the ideal of `T`.
* `indep_all` : if every nonempty sublist `T` has a member `k` with `Reg J g T k`, then the
  monomials in all generators are independent (modulo `0`).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenFree
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14

section Alg

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type} [DecidableEq κ]
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- The full box. -/
abbrev tb (p : ℕ) {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] : Bx p G := fun _ => ⊤

theorem onS_top (A : Finset ι) (x : ∀ i, G i) : OnS A (tb p G) x :=
  fun _ _ => Submodule.mem_top

/-- A product of generators with pairwise disjoint supports is a form on the union. -/
theorem fo_prod {K : Finset κ} (hg : ∀ k ∈ K, IsFormOn p (J k) (g k))
    (hd : (K : Set κ).PairwiseDisjoint J) :
    IsFormOn p (K.biUnion J) (fun x => ∏ k ∈ K, g k x) := by
  induction K using Finset.induction_on with
  | empty => simpa using fo_const (p := p) (G := G) (1 : ZMod p)
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hd
    have h1 := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)) hd.1
    have hdis : Disjoint (J a) (s.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd.2 j (Finset.mem_coe.2 hj) (by rintro rfl; exact ha hj)
    refine fo_ext (fo_mul hdis (Finset.biUnion_insert).symm
      (hg a (Finset.mem_insert_self _ _)) h1) fun x => ?_
    rw [Finset.prod_insert ha]

/-- `K` is a square-free selection inside `I`. -/
def Sel (J : κ → Finset ι) (I : Finset ι) (K : Finset κ) : Prop :=
  (K : Set κ).PairwiseDisjoint J ∧ K.biUnion J ⊆ I

theorem sel_empty (I : Finset ι) : Sel J I ∅ := ⟨by simp, by simp⟩

theorem sel_insert {I : Finset ι} {K : Finset κ} {k : κ} (hk : k ∉ K) :
    Sel J I (insert k K) ↔ J k ⊆ I ∧ Sel J (I \ J k) K := by
  unfold Sel
  rw [Finset.coe_insert, Set.pairwiseDisjoint_insert, Finset.biUnion_insert,
    Finset.union_subset_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h3, h1, ?_⟩
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi
    refine Finset.mem_sdiff.2 ⟨h4 hi, fun hik => ?_⟩
    exact Finset.disjoint_left.1 (h2 j (Finset.mem_coe.2 hj) (by rintro rfl; exact hk hj))
      hik hij
  · rintro ⟨h3, h1, h4⟩
    refine ⟨⟨h1, fun j hj _ => ?_⟩, h3, fun i hi => (Finset.mem_sdiff.1 (h4 hi)).1⟩
    show Disjoint (J k) (J j)
    rw [Finset.disjoint_left]
    intro i hik hij
    exact (Finset.mem_sdiff.1 (h4 (Finset.mem_biUnion.2 ⟨j, Finset.mem_coe.1 hj, hij⟩))).2 hik

open Classical in
/-- The term of the selection `K` in degree `I`: `(∏_{k ∈ K} g_k) ε_K` if `K` is a square-free
selection inside `I`, and `0` otherwise. -/
def tm (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (I : Finset ι)
    (ε : Finset κ → (∀ i, G i) → ZMod p) (K : Finset κ) (x : ∀ i, G i) : ZMod p :=
  if Sel J I K then (∏ k ∈ K, g k x) * ε K x else 0

theorem tm_form (hg : ∀ k, IsFormOn p (J k) (g k)) {I : Finset ι}
    {ε : Finset κ → (∀ i, G i) → ZMod p} {K : Finset κ}
    (hε : Sel J I K → IsFormOn p (I \ K.biUnion J) (ε K)) : IsFormOn p I (tm J g I ε K) := by
  classical
  by_cases hs : Sel J I K
  · refine fo_ext (fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hs.2)
      (fo_prod (fun k _ => hg k) hs.1) (hε hs)) fun x => ?_
    unfold tm
    rw [if_pos hs]
  · refine fo_ext (fo_zero I) fun x => ?_
    unfold tm
    rw [if_neg hs]

/-- **`g_k` is a nonzerodivisor modulo `T ∖ {k}`**, in every square-free degree. -/
def Reg (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p) (T : Finset κ) (k : κ) : Prop :=
  ∀ I : Finset ι, J k ⊆ I → ∀ b : (∀ i, G i) → ZMod p, IsFormOn p (I \ J k) b →
    (fun x => g k x * b x) ∈ Idl J g (T.erase k) I (tb p G) →
    b ∈ Idl J g (T.erase k) (I \ J k) (tb p G)

/-- **Independence of the monomials in the generators of `S` modulo the ideal of `T`**, with
coefficients in the class `Rp`. -/
def Indep (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p)
    (Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop) (S T : Finset κ) : Prop :=
  ∀ (I : Finset ι) (ε : Finset κ → (∀ i, G i) → ZMod p),
    (∀ K, K ⊆ S → Sel J I K → Rp (I \ K.biUnion J) (ε K)) →
    (fun x => ∑ K ∈ S.powerset, tm J g I ε K x) ∈ Idl J g T I (tb p G) →
    ∀ K, K ⊆ S → Sel J I K → ∀ x, ε K x = 0

theorem indep_base [Fintype κ] {Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop}
    (hR1 : ∀ A f, Rp A f → f ∈ Idl J g Finset.univ A (tb p G) → ∀ x, f x = 0) :
    Indep J g Rp ∅ Finset.univ := by
  classical
  intro I ε hε hsum K hK hs x
  obtain rfl := Finset.subset_empty.1 hK
  have e : I \ (∅ : Finset κ).biUnion J = I := by simp
  have h1 := hε ∅ (Finset.Subset.refl _) hs
  rw [e] at h1
  refine hR1 I _ h1 (idl_congr hsum fun y _ => ?_) x
  rw [Finset.powerset_empty, Finset.sum_singleton]
  unfold tm
  rw [if_pos hs, Finset.prod_empty, one_mul]

theorem indep_step {Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop}
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hR2 : ∀ A f, Rp A f → IsFormOn p A f)
    {S T : Finset κ} {k : κ} (h : Indep J g Rp S T) (hkT : k ∈ T) (hkS : k ∉ S)
    (hreg : Reg J g T k) : Indep J g Rp (insert k S) (T.erase k) := by
  classical
  intro I ε hε hsum
  set ε' : Finset κ → (∀ i, G i) → ZMod p := fun K => ε (insert k K) with hε'
  have hsub : ∀ K, K ⊆ S → K ⊆ insert k S := fun K hK => hK.trans (Finset.subset_insert _ _)
  have hnot : ∀ K, K ⊆ S → k ∉ K := fun K hK hk => hkS (hK hk)
  have hins : ∀ K, K ⊆ S → ∀ x, tm J g I ε (insert k K) x =
      if J k ⊆ I then g k x * tm J g (I \ J k) ε' K x else 0 := by
    intro K hK x
    unfold tm
    by_cases hkI : J k ⊆ I
    · rw [if_pos hkI]
      by_cases hs : Sel J (I \ J k) K
      · rw [if_pos hs, if_pos ((sel_insert (hnot K hK)).2 ⟨hkI, hs⟩),
          Finset.prod_insert (hnot K hK)]
        simp only [hε']
        ring
      · rw [if_neg hs, if_neg (fun h' => hs ((sel_insert (hnot K hK)).1 h').2), mul_zero]
    · rw [if_neg hkI, if_neg (fun h' => hkI ((sel_insert (hnot K hK)).1 h').1)]
  have hsplit : ∀ x, ∑ K ∈ (insert k S).powerset, tm J g I ε K x =
      ∑ K ∈ S.powerset, tm J g I ε K x +
        (if J k ⊆ I then g k x * ∑ K ∈ S.powerset, tm J g (I \ J k) ε' K x else 0) := by
    intro x
    rw [Finset.sum_powerset_insert hkS]
    congr 1
    by_cases hkI : J k ⊆ I
    · rw [if_pos hkI, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K hK => by
        rw [hins K (Finset.mem_powerset.1 hK) x, if_pos hkI]
    · rw [if_neg hkI]
      exact Finset.sum_eq_zero fun K hK => by
        rw [hins K (Finset.mem_powerset.1 hK) x, if_neg hkI]
  have hε1 : ∀ K, K ⊆ S → Sel J I K → Rp (I \ K.biUnion J) (ε K) :=
    fun K hK hs => hε K (hsub K hK) hs
  have hbi : ∀ K : Finset κ, (I \ J k) \ K.biUnion J = I \ (insert k K).biUnion J := by
    intro K
    ext i
    simp only [Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union]
    tauto
  have hε2 : ∀ K, K ⊆ S → Sel J (I \ J k) K → J k ⊆ I →
      Rp ((I \ J k) \ K.biUnion J) (ε' K) := by
    intro K hK hs hkI
    rw [hbi K]
    exact hε _ (Finset.insert_subset_insert k hK) ((sel_insert (hnot K hK)).2 ⟨hkI, hs⟩)
  have hmono : ∀ {A : Finset ι} {α : (∀ i, G i) → ZMod p},
      α ∈ Idl J g (T.erase k) A (tb p G) → α ∈ Idl J g T A (tb p G) :=
    fun hα => idl_mono (fun k' hk' _ => Finset.mem_of_mem_erase hk') (fun i => le_rfl) hα
  have hmain : (∀ K, K ⊆ S → Sel J I K → ∀ x, ε K x = 0) ∧
      (J k ⊆ I → ∀ K, K ⊆ S → Sel J (I \ J k) K → ∀ x, ε' K x = 0) := by
    by_cases hkI : J k ⊆ I
    · have hSig : IsFormOn p (I \ J k)
          (fun x => ∑ K ∈ S.powerset, tm J g (I \ J k) ε' K x) :=
        fo_sum _ _ fun K hK => tm_form hg fun hs =>
          hR2 _ _ (hε2 K (Finset.mem_powerset.1 hK) hs hkI)
      have h1 : (fun x => ∑ K ∈ S.powerset, tm J g I ε K x) ∈ Idl J g T I (tb p G) := by
        have ha := hmono hsum
        have hb := idl_neg (idl_term (S := T) (Y := tb p G) (J := J) (g := g) hkT hkI hSig)
        refine idl_congr (idl_add ha hb) fun x _ => ?_
        have := hsplit x
        rw [if_pos hkI] at this
        beta_reduce
        rw [this]; ring
      have hA := h I ε hε1 h1
      refine ⟨hA, fun _ => ?_⟩
      have h2 : (fun x => g k x * ∑ K ∈ S.powerset, tm J g (I \ J k) ε' K x) ∈
          Idl J g (T.erase k) I (tb p G) := by
        refine idl_congr hsum fun x _ => ?_
        rw [hsplit x, if_pos hkI]
        have : ∑ K ∈ S.powerset, tm J g I ε K x = 0 := Finset.sum_eq_zero fun K hK => by
          unfold tm
          split_ifs with hs
          · rw [hA K (Finset.mem_powerset.1 hK) hs x, mul_zero]
          · rfl
        rw [this, zero_add]
      have h3 := hmono (hreg I hkI _ hSig h2)
      exact h (I \ J k) ε' (fun K hK hs => hε2 K hK hs hkI) h3
    · refine ⟨h I ε hε1 ?_, fun h' => absurd h' hkI⟩
      refine idl_congr (hmono hsum) fun x _ => ?_
      rw [hsplit x, if_neg hkI, add_zero]
  intro K hK hs x
  by_cases hkK : k ∈ K
  · have hK' : K.erase k ⊆ S := by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
      exact (Finset.mem_insert.1 (hK h2)).resolve_left h1
    have hs' : Sel J I (insert k (K.erase k)) := by rwa [Finset.insert_erase hkK]
    obtain ⟨hkI, hs''⟩ := (sel_insert (Finset.notMem_erase k K)).1 hs'
    have := hmain.2 hkI _ hK' hs'' x
    simpa only [hε', Finset.insert_erase hkK] using this
  · exact hmain.1 K (fun a ha => (Finset.mem_insert.1 (hK ha)).resolve_left
      (by rintro rfl; exact hkK ha)) hs x

/-- **The elementary syzygy criterion** (independence half of [Exp, Proposition 6.9]): if every
nonempty sublist contains a generator which is a nonzerodivisor modulo the others, the square-free
monomials with coefficients in `Rp` are independent. -/
theorem indep_all [Fintype κ] {Rp : Finset ι → ((∀ i, G i) → ZMod p) → Prop}
    (hg : ∀ k, IsFormOn p (J k) (g k))
    (hR1 : ∀ A f, Rp A f → f ∈ Idl J g Finset.univ A (tb p G) → ∀ x, f x = 0)
    (hR2 : ∀ A f, Rp A f → IsFormOn p A f)
    (hreg : ∀ T : Finset κ, T.Nonempty → ∃ k ∈ T, Reg J g T k) :
    Indep J g Rp Finset.univ ∅ := by
  have key : ∀ n, n ≤ Fintype.card κ → ∃ S T : Finset κ, T.card + n = Fintype.card κ ∧
      Disjoint S T ∧ S ∪ T = Finset.univ ∧ Indep J g Rp S T := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅, Finset.univ, by simp, by simp, by simp, indep_base hR1⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, T, hc, hd, hu, hI⟩ := ih (by omega)
      have hT : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨k, hkT, hk⟩ := hreg T hT
      have hkS : k ∉ S := fun h => Finset.disjoint_left.1 hd h hkT
      refine ⟨insert k S, T.erase k, ?_, ?_, ?_, indep_step hg hR2 hI hkT hkS hk⟩
      · rw [Finset.card_erase_of_mem hkT]
        have := Finset.card_pos.2 hT
        omega
      · rw [Finset.disjoint_left]
        intro a ha ha'
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha'
        rcases Finset.mem_insert.1 ha with h | h
        · exact h1 h
        · exact Finset.disjoint_left.1 hd h h2
      · ext a
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
          iff_true]
        have := Finset.mem_union.1 (hu ▸ Finset.mem_univ a)
        by_cases h : a = k <;> tauto
  obtain ⟨S, T, hc, hd, hu, hI⟩ := key _ le_rfl
  have hT : T = ∅ := Finset.card_eq_zero.1 (by omega)
  subst hT
  rw [Finset.union_empty] at hu
  rwa [hu] at hI

end Alg

end RestrictedKAP.PIT.GenFree
