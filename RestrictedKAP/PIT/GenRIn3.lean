module

public import RestrictedKAP.PIT.GenRIn2

/-!
# The reinsertion step: auxiliary lemmas for the one-sided presentation

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.3.

* `exists_un` : the linear maps of the unaries of a list.
* `idl_lift_ker` : a form which lies in the ideal of `T` on the common kernel of the unaries of
  `S` lies, on the whole spaces, in the ideal of `T` and these unaries ([G, Lemma 3.1]).
* `slope_add_unary` : adjoining unaries which vanish on a box `Z` to a list with slopes on `Z`
  gives a list with the same slopes on the whole spaces ([G, Lemma 3.2(b)]).
* `idl_split` : an element of the ideal of `O ∪ N` is a sum of elements of the ideals of `O`
  and `N`.
* `idl_sub_iff`, `reg_sub`, `idl_inter_S` : the results of `GenRIn2.lean` for
  a list with an active set `S` (restriction to the subtype `{k // k ∈ S}`).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenRIn
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree

section Aux

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

/-- The linear maps of the unaries of the active list `S`. -/
theorem exists_un (S : Finset κ) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) :
    ∃ un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p), ∀ i k (x : ∀ i, G i),
      un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0 := by
  classical
  have hunf : ∀ i k, k ∈ S ∧ J k = {i} → IsFormOn p {i} (g k) := fun i k hk =>
    hk.2 ▸ hg k hk.1
  refine ⟨fun i => LinearMap.pi fun k =>
    if hk : k ∈ S ∧ J k = {i} then slotL (hunf i k hk) else 0, fun i k x => ?_⟩
  simp only [LinearMap.pi_apply]
  by_cases hk : k ∈ S ∧ J k = {i}
  · rw [dif_pos hk, if_pos hk]
    exact slotL_eq _ x
  · rw [dif_neg hk, if_neg hk]
    rfl

/-- An element of the ideal of `O ∪ N` (disjoint) is a sum of elements of the ideals of `O` and
of `N`. -/
theorem idl_split {O N : Finset κ} (hON : Disjoint O N) {A : Finset ι}
    {Y : Bx p G} {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g (O ∪ N) A Y) :
    ∃ αO αN : (∀ i, G i) → ZMod p, αO ∈ Idl J g O A Y ∧ αN ∈ Idl J g N A Y ∧
      ∀ x, OnS A Y x → α x = αO x + αN x := by
  classical
  obtain ⟨ψ, hψ, hα⟩ := h
  refine ⟨fun x => ∑ k ∈ O.filter (fun k => J k ⊆ A), g k x * ψ k x,
    fun x => ∑ k ∈ N.filter (fun k => J k ⊆ A), g k x * ψ k x,
    ⟨ψ, fun k hk hkA => hψ k (Finset.mem_union_left _ hk) hkA, fun x _ => rfl⟩,
    ⟨ψ, fun k hk hkA => hψ k (Finset.mem_union_right _ hk) hkA, fun x _ => rfl⟩,
    fun x hx => ?_⟩
  rw [hα x hx, Finset.filter_union, Finset.sum_union]
  exact Finset.disjoint_filter_filter hON

variable [Fintype κ]

/-- Adjoining to a list `S'` with slopes on a box `Z` unaries vanishing on `Z` gives a list with
the same slopes on the whole spaces. -/
theorem slope_add_unary {S S' : Finset κ} (hS : S' ⊆ S) {Z : Bx p G}
    (hun : ∀ k ∈ S, k ∉ S' → (J k).card = 1 ∧ ∀ x, OnS (J k) Z x → g k x = 0)
    {A : Finset ι} (hA : 2 ≤ A.card) {L : ℝ} (h : Slope J g S' A Z L) :
    Slope J g S A (tb p G) L := by
  classical
  intro W hW hpos
  have hW' : ∀ c ∈ W, ∀ k, ¬ (k ∈ S' ∧ J k = A) → c k = 0 := by
    intro c hc k hk
    refine hW c hc k fun hk' => hk ⟨?_, hk'.2⟩
    by_contra hn
    have := (hun k hk'.1 hn).1
    rw [hk'.2] at this
    omega
  obtain ⟨c, hc, hr⟩ := h W hW' hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  obtain ⟨β, ε, hβ, hε, he⟩ := hrel
  refine ⟨β, ε, ?_, hε, fun x hx => ?_⟩
  · obtain ⟨ψ, hψ, hβx⟩ := hβ
    refine idl_of_finset ((S'.filter (fun k => J k ⊂ A)).filter (fun k => J k ⊆ A)) id ψ
      (fun k hk => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      exact ⟨h1, h2, hψ k (Finset.mem_filter.2 ⟨hS h3, h4⟩) h2⟩
    · rw [hβx x (onS_top _ _)]
      symm
      refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hS h3, h4⟩, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
        have hk'' : k ∉ S' := fun h5 =>
          hk' (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h5, h4⟩, h2⟩)
        simp only [id]
        rw [(hun k h3 hk'').2 x (hx.mono h2 fun _ => le_rfl), zero_mul]
  · rw [← he x (onS_top _ _)]
    refine Finset.sum_subset hS fun k _ hk' => ?_
    rw [hW' c hc k fun h => hk' h.1, zero_mul]

variable [∀ i, Fintype (G i)]

/-- **[G, Lemma 3.1]**: a form on `A` which lies in the ideal of `T` on the common kernel of the
unaries of `S` lies, on the whole spaces, in the ideal of any list containing `T` and `S`. -/
theorem idl_lift_ker {S T T' : Finset κ} (hgT : ∀ k ∈ T, IsFormOn p (J k) (g k))
    (un : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hun : ∀ i k (x : ∀ i, G i), un i (x i) k = if k ∈ S ∧ J k = {i} then g k x else 0)
    {A : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p A α) (hT : T ⊆ T')
    (hS : S ⊆ T') (h : α ∈ Idl J g T A (fun i => LinearMap.ker (un i))) :
    α ∈ Idl J g T' A (tb p G) := by
  classical
  obtain ⟨β, hβf, hβi, hβe⟩ := idl_form hgT h
  obtain ⟨γ, hγ, hfx⟩ := decomp_box un (tb p G) (fo_sub hα hβf) (fun x hx => by
    have hK : OnS A (fun i => LinearMap.ker (un i)) x := fun i hi => (hx i hi).2
    rw [hβe x hK, sub_self])
  refine idl_congr (idl_add (idl_mono (fun k hk _ => hT hk) (fun _ => le_rfl) (hβi (tb p G)))
    (idl_unary un hun (fun i _ k hk _ => hS hk) γ hγ)) fun x hx => ?_
  have := hfx x hx
  beta_reduce at this ⊢
  rw [← this]
  ring

end Aux

section Sub

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}
  {S : Finset κ}

/-- The supports of the list restricted to the active set. -/
abbrev Js (J : κ → Finset ι) (S : Finset κ) : {k // k ∈ S} → Finset ι := fun k => J k.1

/-- The generators of the list restricted to the active set. -/
abbrev gs (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) :
    {k // k ∈ S} → (∀ i, G i) → ZMod p := fun k => g k.1

theorem idl_sub_iff {T' : Finset {k // k ∈ S}} {A : Finset ι} {Y : Bx p G}
    {α : (∀ i, G i) → ZMod p} :
    α ∈ Idl (Js J S) (gs g S) T' A Y ↔
      α ∈ Idl J g (T'.map (Function.Embedding.subtype _)) A Y := by
  classical
  constructor
  · intro h
    exact idl_reindex Subtype.val (fun k hk _ =>
      ⟨Finset.mem_map_of_mem (Function.Embedding.subtype _) hk, rfl, rfl⟩) (fun _ => le_rfl) h
  · rintro ⟨ψ, hψ, hα⟩
    refine idl_of_finset (T'.filter (fun q => J q.1 ⊆ A)) id (fun q => ψ q.1)
      (fun q hq => ?_) (fun x hx => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact ⟨h1, h2, hψ q.1 (Finset.mem_map_of_mem (Function.Embedding.subtype _) h1) h2⟩
    · rw [hα x hx, Finset.sum_filter, Finset.sum_map, Finset.sum_filter]
      rfl

theorem map_subtype_of_subset {O : Finset κ} (hO : O ⊆ S) :
    (O.subtype (· ∈ S)).map (Function.Embedding.subtype _) = O := by
  rw [Finset.subtype_map]
  exact Finset.filter_true_of_mem fun k hk => hO hk

theorem idl_subtype_iff {O : Finset κ} (hO : O ⊆ S) {A : Finset ι} {Y : Bx p G}
    {α : (∀ i, G i) → ZMod p} :
    α ∈ Idl (Js J S) (gs g S) (O.subtype (· ∈ S)) A Y ↔ α ∈ Idl J g O A Y := by
  rw [idl_sub_iff, map_subtype_of_subset hO]

/-- The regular-sequence property passes to the restricted list. -/
theorem reg_sub (hreg : ∀ T, T ⊆ S → T.Nonempty → ∃ k ∈ T, Reg J g T k) :
    ∀ T' : Finset {k // k ∈ S}, T'.Nonempty → ∃ k' ∈ T', Reg (Js J S) (gs g S) T' k' := by
  classical
  intro T' hT'
  obtain ⟨k, hk, hR⟩ := hreg (T'.map (Function.Embedding.subtype _))
    (fun k hk => by
      obtain ⟨k', -, rfl⟩ := Finset.mem_map.1 hk
      exact k'.2) (hT'.map)
  obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hk
  refine ⟨k', hk', fun I hkI b hb hmem => ?_⟩
  have h1 := idl_sub_iff.1 hmem
  rw [Finset.map_erase] at h1
  have h2 := hR I hkI b hb h1
  rw [← Finset.map_erase] at h2
  exact idl_sub_iff.2 h2

/-- **`(O)_A ∩ (N)_A = ∑_{n ∈ N} g_n (O)_{A ∖ J_n}`** ([R, Lemma 3.3, Step 3(d)]) for disjoint
sublists `O`, `N` of a list with the regular-sequence property. -/
theorem idl_inter_S (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hne : ∀ k ∈ S, (J k).Nonempty)
    (hreg : ∀ T, T ⊆ S → T.Nonempty → ∃ k ∈ T, Reg J g T k) {O N : Finset κ} (hO : O ⊆ S)
    (hN : N ⊆ S) (hON : Disjoint O N) {A : Finset ι} {α : (∀ i, G i) → ZMod p}
    (h1 : α ∈ Idl J g O A (tb p G)) (h2 : α ∈ Idl J g N A (tb p G)) :
    ∃ d : {k // k ∈ S} → (∀ i, G i) → ZMod p,
      (∀ n : {k // k ∈ S}, n.1 ∈ N → J n.1 ⊆ A → d n ∈ Idl J g O (A \ J n.1) (tb p G)) ∧
      ∀ x, α x = ∑ n ∈ (N.subtype (· ∈ S)).filter (fun n => J n.1 ⊆ A), g n.1 x * d n x := by
  classical
  have hg' : ∀ k : {k // k ∈ S}, IsFormOn p (Js J S k) (gs g S k) := fun k => hg k.1 k.2
  have hne' : ∀ k : {k // k ∈ S}, (Js J S k).Nonempty := fun k => hne k.1 k.2
  obtain ⟨Rp, hR⟩ := exists_isReps hg'
  have hI := indep_of_reg hR hg' (reg_sub hreg)
  have hdis : Disjoint (O.subtype (· ∈ S)) (N.subtype (· ∈ S)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact Finset.disjoint_left.1 hON (Finset.mem_subtype.1 hk) (Finset.mem_subtype.1 hk')
  obtain ⟨d, hd, hx⟩ := idl_inter hR hI hg' hne' hdis ((idl_subtype_iff hO).2 h1)
    ((idl_subtype_iff hN).2 h2)
  exact ⟨d, fun n hn hnA => (idl_subtype_iff hO).1 (hd n (Finset.mem_subtype.2 hn) hnA), hx⟩

end Sub

end RestrictedKAP.PIT.GenRIn
