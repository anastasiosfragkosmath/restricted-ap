module

public import RestrictedKAP.PIT.RanRaw

/-!
# Capture in adjoining form from the ledger form

Formalization of Theorem 4.1 (parts (iii), (iv), (v)) and Corollary 4.3 of the note
`thm14_capture.tex` ("Capture in adjoining form from the ledger form").

* `CapAdjoin p q L C`: the *adjoining form* of the relative capture at arity `q`, with threshold
  `L` and constant `C`: a pencil of maximum relative rank `≤ r` modulo a list of proper factors
  with independent unaries and slopes `≥ L` lies in the ideal of the old list followed by `≤ C r`
  new proper factors.  This is the body of `CommonFactors.common_physical_factors_relative`.
* `CapAdjoinStmt p q`: `∃ L C, 0 < C ∧ CapAdjoin p q L C` -- literally the conclusion of
  `common_physical_factors_relative` at arity `q`.
* `short_sublist_of_wlen`: the core (Steps 1-5 of the proof of Theorem 4.1).  If the ideal of a
  list `B₁` of proper factors contains the generators of `B₀` (`GenLE`), `B₀` has independent
  unaries and slopes `≥ 2^(d+1) ω^(d-2)`, and `wlen ω B₁ ≤ wlen ω B₀ + B`, then there is a
  sublist `N` of `B₁` with `wlen ω N ≤ 2 B` such that every generator of `B₁` lies in the ideal of
  `B₀` followed by `N`.
* `capAdjoin_of_lcap`: `LCap p q L ω K` with `1 ≤ ω` gives
  `CapAdjoin p q (max L (2^(q+1) ω^(q-2))) (2 K)`.
* `capAdjoinStmt_of_lcapStmt`: `LCapStmt p q → CapAdjoinStmt p q`.

The proof does not use the strength of the ledger list `B₁` (only that its factors are proper),
nor `0 ≤ L`, nor `0 ≤ K`, nor `2 ≤ q`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.dupNamespace false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.CapAdjoin
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.Raw RestrictedAPInverse Module

/-! ### Two facts of linear algebra -/

section LinAlg

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- From a finite family one can select a subfamily which, together with a subspace `M`, spans
the same space, and which is independent modulo `M` (stated as a dimension count). -/
theorem exists_subfamily {ι : Type*} [DecidableEq ι] (M : Submodule K V) (v : ι → V)
    (t : Finset ι) :
    ∃ s : Finset ι, s ⊆ t ∧ (∀ i ∈ t, v i ∈ M ⊔ Submodule.span K (v '' (s : Set ι))) ∧
      s.card + finrank K M ≤ finrank K ↥(M ⊔ Submodule.span K (v '' (s : Set ι))) := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_rfl, by simp, ?_⟩
    rw [Finset.card_empty, zero_add]
    exact Submodule.finrank_mono le_sup_left
  | insert a t ha ih =>
    obtain ⟨s, hst, hmem, hcard⟩ := ih
    by_cases hv : v a ∈ M ⊔ Submodule.span K (v '' (s : Set ι))
    · refine ⟨s, hst.trans (Finset.subset_insert _ _), fun i hi => ?_, hcard⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hv
      · exact hmem i hi
    · have has : a ∉ s := fun h => ha (hst h)
      have hle : M ⊔ Submodule.span K (v '' (s : Set ι)) ≤
          M ⊔ Submodule.span K (v '' ((insert a s : Finset ι) : Set ι)) :=
        sup_le_sup_left (Submodule.span_mono (Set.image_mono (by
          intro i hi
          exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hi))))) _
      have hin : v a ∈ M ⊔ Submodule.span K (v '' ((insert a s : Finset ι) : Set ι)) :=
        Submodule.mem_sup_right (Submodule.subset_span
          ⟨a, Finset.mem_coe.2 (Finset.mem_insert_self a s), rfl⟩)
      have hlt : M ⊔ Submodule.span K (v '' (s : Set ι)) <
          M ⊔ Submodule.span K (v '' ((insert a s : Finset ι) : Set ι)) :=
        lt_of_le_of_ne hle (fun h => hv (h ▸ hin))
      have hfin := Submodule.finrank_lt_finrank_of_lt hlt
      refine ⟨insert a s, Finset.insert_subset_insert _ hst, fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hin
        · exact hle (hmem i hi)
      · rw [Finset.card_insert_of_notMem has]
        omega

/-- Rank-nullity for `P ⊔ range f` (only the inequality that is needed). -/
theorem finrank_add_le_sup_range_add_comap {D : Type*} [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] (P : Submodule K V) (f : D →ₗ[K] V) :
    finrank K P + finrank K D ≤
      finrank K ↥(P ⊔ LinearMap.range f) + finrank K ↥(P.comap f) := by
  let F : (P × D) →ₗ[K] V := P.subtype.coprod f
  have hr : LinearMap.range F = P ⊔ LinearMap.range f := by
    rw [LinearMap.range_coprod, Submodule.range_subtype]
  have hF : ∀ z : LinearMap.ker F, (z.1.1 : V) + f z.1.2 = 0 := fun z => by
    have hz : F z.1 = 0 := LinearMap.mem_ker.1 z.2
    exact (LinearMap.coprod_apply P.subtype f z.1).symm.trans hz
  have h1 := LinearMap.finrank_range_add_finrank_ker F
  rw [Module.finrank_prod] at h1
  let g : LinearMap.ker F →ₗ[K] ↥(P.comap f) :=
    LinearMap.codRestrict (P.comap f)
      ((LinearMap.snd K P D).comp (LinearMap.ker F).subtype) (fun z => by
        show f z.1.2 ∈ P
        have e : f z.1.2 = -(z.1.1 : V) := eq_neg_of_add_eq_zero_right (hF z)
        rw [e]
        exact P.neg_mem z.1.1.2)
  have hg : Function.Injective g := by
    intro z w hzw
    have h2 : z.1.2 = w.1.2 := congrArg Subtype.val hzw
    have hz := hF z
    have hw := hF w
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [h2] at hz
      exact add_right_cancel (hz.trans hw.symm)
    · exact h2
  have h3 := LinearMap.finrank_le_finrank_of_injective hg
  have h4 : finrank K (LinearMap.range F) = finrank K ↥(P ⊔ LinearMap.range f) := by rw [hr]
  omega

end LinAlg

/-! ### Strictly lower ideals -/

section Ideals

variable {p : ℕ} {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The *strictly lower ideal* `𝔩_A(S)` of a set of generators on the support `A`: the ideal on
`A` of the generators whose support is a strict subset of `A`. -/
def low (p : ℕ) (S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))) (A : Finset (Fin d)) :
    Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
  idl p {g | g ∈ S ∧ g.1 ⊂ A} A

variable {S S' : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p))}

theorem low_le_idl_of_forall {A : Finset (Fin d)} (h : ∀ g ∈ S, g.1 ⊂ A → g.2 ∈ idl p S' g.1) :
    low p S A ≤ idl p S' A :=
  idl_le_of_genLE (S := {g | g ∈ S ∧ g.1 ⊂ A})
    (fun g (hg : g ∈ S ∧ g.1 ⊂ A) => h g hg.1 hg.2) A

theorem idl_le_restrict {K A : Finset (Fin d)} (hK : K ⊂ A) :
    idl p S K ≤ idl p {g | g ∈ S ∧ g.1 ⊂ A} K :=
  Submodule.span_mono (by
    rintro f ⟨g, hg, hgK, r⟩
    exact ⟨g, ⟨hg, Finset.ssubset_of_subset_of_ssubset hgK hK⟩, hgK, r⟩)

theorem low_le_low (h : GenLE p S S') (A : Finset (Fin d)) : low p S A ≤ low p S' A :=
  idl_le_of_genLE (S := {g | g ∈ S ∧ g.1 ⊂ A})
    (fun g (hg : g ∈ S ∧ g.1 ⊂ A) => idl_le_restrict hg.2 (h g hg.1)) A

open Classical in
/-- `(B)_A = g(B_A) + 𝔩_A(B)` (Lemma 3.1(a) of the note; the inclusion that is needed). -/
theorem idl_gens_le {m : ℕ} (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (A : Finset (Fin d)) :
    idl p (gens J φ) A ≤ low p (gens J φ) A ⊔
      Submodule.span (ZMod p)
        (φ '' ((Finset.univ.filter fun j => J j = A : Finset (Fin m)) : Set (Fin m))) := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨g, ⟨j, rfl⟩, hgA, ψ, hψ, rfl⟩
  dsimp only at hgA hψ ⊢
  by_cases h : J j = A
  · apply Submodule.mem_sup_right
    have hc : ∀ x, ψ x = ψ 0 := fun x => hψ.1 x 0 (fun i hi => by simp [h] at hi)
    have e : (fun x => φ j x * ψ x) = ψ 0 • φ j := by
      funext x
      simp [hc x, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp [h], rfl⟩)
  · apply Submodule.mem_sup_left
    exact Submodule.subset_span
      ⟨(J j, φ j), ⟨⟨j, rfl⟩, Finset.ssubset_iff_subset_ne.2 ⟨hgA, h⟩⟩, hgA, ψ, hψ, rfl⟩

end Ideals

/-! ### Label spaces -/

section Labels

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- The labels of a list at the support `A`: coefficient vectors supported on `{j | J j = A}`. -/
def supp (p : ℕ) {m : ℕ} (J : Fin m → Finset (Fin d)) (A : Finset (Fin d)) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := {c | ∀ j, c j ≠ 0 → J j = A}
  zero_mem' := fun j h => absurd rfl h
  add_mem' := by
    intro a b ha hb j h
    by_contra hne
    have h1 : a j = 0 := by_contra fun h' => hne (ha j h')
    have h2 : b j = 0 := by_contra fun h' => hne (hb j h')
    exact h (by simp [h1, h2])
  smul_mem' := by
    intro c a ha j h
    exact ha j (fun h0 => h (by simp [h0]))

theorem mem_supp {m : ℕ} {J : Fin m → Finset (Fin d)} {A : Finset (Fin d)}
    {c : Fin m → ZMod p} : c ∈ supp p J A ↔ ∀ j, c j ≠ 0 → J j = A := Iff.rfl

open Classical in
theorem card_le_finrank_supp {m : ℕ} (J : Fin m → Finset (Fin d)) (A : Finset (Fin d)) :
    (Finset.univ.filter fun j => J j = A).card ≤ finrank (ZMod p) (supp p J A) := by
  let w : {j // J j = A} → supp p J A := fun k =>
    ⟨Pi.single k.1 1, fun j hj => by
      by_cases h : j = k.1
      · rw [h]; exact k.2
      · exact absurd (Pi.single_eq_of_ne h _) hj⟩
  have hli : LinearIndependent (ZMod p) w := by
    apply LinearIndependent.of_comp (supp p J A).subtype
    have h0 := (Pi.basisFun (ZMod p) (Fin m)).linearIndependent.comp
      (Subtype.val : {j // J j = A} → Fin m) Subtype.val_injective
    convert h0 using 1
    funext k
    simp [w]
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_subtype] at this

end Labels

/-! ### Weighted length by supports -/

open Classical in
theorem wlen_fiber {d m : ℕ} (ω : ℝ) (J : Fin m → Finset (Fin d)) :
    wlen ω J = ∑ A : Finset (Fin d),
      ω ^ (A.card - 1) * ((Finset.univ.filter fun j => J j = A).card : ℝ) := by
  unfold wlen
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := J)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ω ^ (A.card - 1)) (fun j hj => by
    rw [(Finset.mem_filter.1 hj).2])]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### The core: a short sublist -/

section Core

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Steps 1-5 of the proof of Theorem 4.1 of `thm14_capture.tex`.**  Let `B₀ = (J₀, φ₀)` be a
list of proper factors with independent unaries and slopes `≥ Lc ≥ 2^(d+1) ω^(d-2)`, and
`B₁ = (J₁, φ₁)` a list of proper factors whose ideal contains every generator of `B₀` on its own
support, with `wlen ω B₁ ≤ wlen ω B₀ + B`.  Then there is a sublist `N = B₁ ∘ e` of `B₁` with
`wlen ω N ≤ 2 B` such that every generator of `B₁` lies, on its own support, in the ideal of `B₀`
followed by `N`.  (`B₁` need not be strong.) -/
theorem short_sublist_of_wlen {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin d)}
    {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} (hP₀ : ProperFactors p J₀ φ₀)
    (hU₀ : UnaryIndependent p J₀ φ₀) {Lc : ℝ}
    (hsl : ∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ → HasSlope p J₀ φ₀ I Lc)
    {m₁ : ℕ} {J₁ : Fin m₁ → Finset (Fin d)} {φ₁ : Fin m₁ → (∀ i, G i) → ZMod p}
    (hP₁ : ProperFactors p J₁ φ₁) (hle : GenLE p (gens J₀ φ₀) (gens J₁ φ₁))
    {ω : ℝ} (hω : 1 ≤ ω) (hLc : 2 ^ (d + 1) * ω ^ (d - 2) ≤ Lc) {B : ℝ}
    (hw : wlen ω J₁ ≤ wlen ω J₀ + B) :
    ∃ (n : ℕ) (e : Fin n → Fin m₁), Function.Injective e ∧
      wlen ω (fun i => J₁ (e i)) ≤ 2 * B ∧
      GenLE p (gens J₁ φ₁)
        (gens (Fin.append J₀ fun i => J₁ (e i)) (Fin.append φ₀ fun i => φ₁ (e i))) := by
  set S₁ := gens J₁ φ₁ with hS₁
  let P : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p) := fun A => low p S₁ A
  let f : ∀ A : Finset (Fin d), supp p J₀ A →ₗ[ZMod p] ((∀ i, G i) → ZMod p) := fun A =>
    (Fintype.linearCombination (ZMod p) φ₀).comp (supp p J₀ A).subtype
  have hf : ∀ A (c : supp p J₀ A) x, f A c x = ∑ j, (c : Fin m₀ → ZMod p) j * φ₀ j x := by
    intro A c x
    simp [f, Fintype.linearCombination_apply, Finset.sum_apply]
  let M : Finset (Fin d) → Submodule (ZMod p) ((∀ i, G i) → ZMod p) := fun A =>
    P A ⊔ LinearMap.range (f A)
  let t : Finset (Fin d) → Finset (Fin m₁) := fun A => Finset.univ.filter fun j => J₁ j = A
  have hsel := fun A => exists_subfamily (M A) φ₁ (t A)
  choose NA hNt hNmem hNcard using hsel
  have hNJ : ∀ A, ∀ j ∈ NA A, J₁ j = A := fun A j hj => (Finset.mem_filter.1 (hNt A hj)).2
  let N : Finset (Fin m₁) := Finset.univ.biUnion NA
  let e : Fin N.card → Fin m₁ := fun i => (N.equivFin.symm i).1
  refine ⟨N.card, e, fun i i' h => N.equivFin.symm.injective (Subtype.ext h), ?_⟩
  set S' := gens (Fin.append J₀ fun i => J₁ (e i)) (Fin.append φ₀ fun i => φ₁ (e i)) with hS'
  have hS'0 : ∀ k, (J₀ k, φ₀ k) ∈ S' := fun k => ⟨Fin.castAdd _ k, by simp⟩
  have hS'1 : ∀ j ∈ N, (J₁ j, φ₁ j) ∈ S' := fun j hj =>
    ⟨Fin.natAdd _ (N.equivFin ⟨j, hj⟩), by simp [e]⟩
  have hrange : ∀ S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p)),
      (∀ k, φ₀ k ∈ idl p S (J₀ k)) → ∀ A, LinearMap.range (f A) ≤ idl p S A := by
    rintro S hS A _ ⟨c, rfl⟩
    show Fintype.linearCombination (ZMod p) φ₀ (c : Fin m₀ → ZMod p) ∈ _
    rw [Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h0 : (c : Fin m₀ → ZMod p) k = 0
    · rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · have hk : J₀ k = A := c.2 k h0
      exact Submodule.smul_mem _ _ (hk ▸ hS k)
  have hS0' : ∀ k, φ₀ k ∈ idl p S' (J₀ k) := fun k =>
    gen_mem (S := S') (g := (J₀ k, φ₀ k)) (hS'0 k)
  have hS1' : ∀ j ∈ N, φ₁ j ∈ idl p S' (J₁ j) := fun j hj =>
    gen_mem (S := S') (g := (J₁ j, φ₁ j)) (hS'1 j hj)
  -- every generator of `B₁` lies in the ideal of `B₀ ++ N`
  have hG : GenLE p S₁ S' := by
    have key : ∀ n, ∀ j, (J₁ j).card = n → φ₁ j ∈ idl p S' (J₁ j) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro j hj
        have h1 := hNmem (J₁ j) j (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        have h2 : M (J₁ j) ⊔ Submodule.span (ZMod p) (φ₁ '' (NA (J₁ j) : Set (Fin m₁))) ≤
            idl p S' (J₁ j) := by
          refine sup_le (sup_le ?_ ?_) ?_
          · refine low_le_idl_of_forall ?_
            rintro g ⟨j', rfl⟩ hlt
            exact ih _ (by rw [← hj]; exact Finset.card_lt_card hlt) j' rfl
          · exact hrange S' hS0' _
          · refine Submodule.span_le.2 ?_
            rintro _ ⟨j', hj', rfl⟩
            have hJ : J₁ j' = J₁ j := hNJ _ j' hj'
            have h3 : φ₁ j' ∈ idl p S' (J₁ j') :=
              hS1' j' (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hj'⟩)
            rwa [hJ] at h3
        exact h2 h1
    rintro g ⟨j, rfl⟩
    exact key _ j rfl
  refine ⟨?_, hG⟩
  -- the lost labels
  let ℒ : ∀ A : Finset (Fin d), Submodule (ZMod p) (supp p J₀ A) := fun A => (P A).comap (f A)
  have hcount : ∀ A, (NA A).card + (Finset.univ.filter fun k => J₀ k = A).card ≤
      (t A).card + finrank (ZMod p) (ℒ A) := by
    intro A
    have h1 := hNcard A
    have h2 := finrank_add_le_sup_range_add_comap (P A) (f A)
    have h3 := card_le_finrank_supp (p := p) J₀ A
    have h4 : M A ⊔ Submodule.span (ZMod p) (φ₁ '' (NA A : Set (Fin m₁))) ≤
        P A ⊔ Submodule.span (ZMod p) (φ₁ '' (t A : Set (Fin m₁))) := by
      refine sup_le (sup_le le_sup_left ?_)
        (le_sup_of_le_right (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (hNt A)))))
      exact (hrange S₁ (fun k => hle (J₀ k, φ₀ k) ⟨k, rfl⟩) A).trans (idl_gens_le J₁ φ₁ A)
    have h5 := Submodule.finrank_mono h4
    have h6 : finrank (ZMod p) ↥(P A ⊔ Submodule.span (ZMod p) (φ₁ '' (t A : Set (Fin m₁)))) ≤
        finrank (ZMod p) (P A) + (t A).card := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
      have e1 : (φ₁ '' (t A : Set (Fin m₁))) = (((t A).image φ₁ : Finset _) : Set _) := by simp
      rw [e1]
      exact (finrank_span_finset_le_card _).trans Finset.card_image_le
    change (NA A).card + finrank (ZMod p) (M A) ≤ _ at h1
    change _ ≤ finrank (ZMod p) (M A) + finrank (ZMod p) (ℒ A) at h2
    omega
  have hloss : ∀ A, finrank (ZMod p) (ℒ A) = 0 ∨
      (A ⊂ Finset.univ ∧ Lc * finrank (ZMod p) (ℒ A) < N.card) := by
    intro A
    by_cases h0 : finrank (ZMod p) (ℒ A) = 0
    · exact Or.inl h0
    right
    have hpos : 0 < finrank (ZMod p) (ℒ A) := Nat.pos_of_ne_zero h0
    obtain ⟨c, hc, hcne⟩ : ∃ c : supp p J₀ A, c ∈ ℒ A ∧ c ≠ 0 := by
      by_contra hall
      push Not at hall
      have hb : ℒ A = ⊥ := (Submodule.eq_bot_iff _).2 hall
      apply h0
      rw [hb]
      exact finrank_bot _ _
    obtain ⟨k, hk⟩ : ∃ k, (c : Fin m₀ → ZMod p) k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcne (Subtype.ext (funext hall))
    have hJk : J₀ k = A := c.2 k hk
    have hA1 : A.Nonempty := hJk ▸ (hP₀ k).1
    have hA2 : A ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro h
      have hne : (J₀ k)ᶜ.Nonempty := (hP₀ k).2.1
      rw [hJk, h] at hne
      simp at hne
    have hcard2 : 2 ≤ A.card := by
      by_contra hlt
      have h1 : A.card = 1 := by
        have := hA1.card_pos
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      have hbot : P A = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨g, ⟨⟨j, rfl⟩, hlt'⟩, -⟩
        exfalso
        have hne := (hP₁ j).1
        rw [hi] at hlt'
        have he : J₁ j = ∅ := Finset.ssubset_singleton_iff.1 hlt'
        rw [he] at hne
        exact Finset.not_nonempty_empty hne
      have hz : f A c = 0 := by
        have h' : f A c ∈ P A := hc
        rwa [hbot, Submodule.mem_bot] at h'
      have hc' : ∀ j, (c : Fin m₀ → ZMod p) j ≠ 0 → J₀ j = {i} := fun j hj => hi ▸ c.2 j hj
      exact hk (hU₀ i c.1 hc' (fun x => by rw [← hf A c x, hz]; rfl) k)
    refine ⟨hA2, ?_⟩
    let W : Submodule (ZMod p) (Fin m₀ → ZMod p) := (ℒ A).map (supp p J₀ A).subtype
    have hWfin : finrank (ZMod p) W = finrank (ZMod p) (ℒ A) :=
      Submodule.finrank_map_subtype_eq _ _
    obtain ⟨c', hc'W, hc'⟩ := hsl A hcard2 hA2 W
      (by rintro _ ⟨c, -, rfl⟩; exact c.2) (by rw [hWfin]; exact hpos)
    by_contra hnot
    rw [not_lt] at hnot
    refine hc' N.card (by rw [hWfin]; exact hnot) ?_
    obtain ⟨c0, hc0, rfl⟩ := hc'W
    have hmem : f A c0 ∈ low p S' A := low_le_low hG A hc0
    obtain ⟨ψ, hψ, hsum⟩ := inIdealOn_of_mem'
      (s := Finset.univ.filter fun j => Fin.append J₀ (fun i => J₁ (e i)) j ⊂ A)
      (J := Fin.append J₀ fun i => J₁ (e i)) (φ := Fin.append φ₀ fun i => φ₁ (e i))
      (by
        rintro g ⟨⟨j, rfl⟩, hlt⟩
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩) hmem
    obtain ⟨a, ha⟩ := hA1
    have hsing : ({a} : Finset (Fin d)) ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 ha, fun h => ?_⟩
      rw [← h, Finset.card_singleton] at hcard2
      omega
    refine ⟨fun x => ∑ i : Fin N.card,
      if J₁ (e i) ⊂ A then φ₁ (e i) x * ψ (Fin.natAdd m₀ i) x else 0, ?_, ?_⟩
    · refine ⟨N.card, le_rfl, fun i => if J₁ (e i) ⊂ A then J₁ (e i) else {a},
        fun i x => if J₁ (e i) ⊂ A then φ₁ (e i) x else 0,
        fun i x => if J₁ (e i) ⊂ A then ψ (Fin.natAdd m₀ i) x else 0, fun i => ?_, fun x => ?_⟩
      · by_cases h : J₁ (e i) ⊂ A
        · simp only [h, ↓reduceIte]
          have h4 := hψ (Fin.natAdd m₀ i)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h⟩)
          exact ⟨(hP₁ _).1, trivial, (hP₁ _).2.2, by simpa using h4⟩
        · simp only [h, ↓reduceIte]
          exact ⟨Finset.singleton_nonempty a, hsing, isFormOn_zero _, isFormOn_zero _⟩
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : J₁ (e i) ⊂ A <;> simp [h]
    · refine ⟨fun k => ψ (Fin.castAdd _ k), fun k hk => ?_, fun x => ?_⟩
      · have h4 := hψ (Fin.castAdd _ k)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hk).2⟩)
        simpa using h4
      · have h1 := hsum x
        rw [Finset.sum_filter, Fin.sum_univ_add] at h1
        simp only [Fin.append_left, Fin.append_right] at h1
        have h2 : (∑ j, ((supp p J₀ A).subtype c0) j * φ₀ j x) = f A c0 x := (hf A c0 x).symm
        show (∑ j, ((supp p J₀ A).subtype c0) j * φ₀ j x) - _ = _
        rw [h2, h1, Finset.sum_filter]
        ring
  -- the weighted count
  have eN : wlen ω (fun i => J₁ (e i)) =
      ∑ A : Finset (Fin d), ω ^ (A.card - 1) * ((NA A).card : ℝ) := by
    unfold wlen
    have h1 : ∑ i : Fin N.card, ω ^ ((J₁ (e i)).card - 1) = ∑ j ∈ N, ω ^ ((J₁ j).card - 1) := by
      rw [← Finset.sum_coe_sort N (fun j => ω ^ ((J₁ j).card - 1))]
      exact Equiv.sum_comp N.equivFin.symm (fun j : N => ω ^ ((J₁ j.1).card - 1))
    rw [h1, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => ω ^ (A.card - 1)) (fun j hj => by
        rw [hNJ A j hj])]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro A _ A' _ hne
      show Disjoint (NA A) (NA A')
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact hne ((hNJ A j hj).symm.trans (hNJ A' j hj'))
  have hn : (N.card : ℝ) ≤ wlen ω (fun i => J₁ (e i)) := le_wlen hω _
  rw [wlen_fiber ω J₁, wlen_fiber ω J₀] at hw
  have hω0 : (0 : ℝ) < ω := by linarith
  have hpowpos : (0 : ℝ) < 2 ^ (d + 1) := by positivity
  have hterm : ∀ A : Finset (Fin d),
      ω ^ (A.card - 1) * (finrank (ZMod p) (ℒ A) : ℝ) ≤ N.card / 2 ^ (d + 1) := by
    intro A
    rcases hloss A with h0 | ⟨hA, hlt⟩
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    · have hc : A.card < d := by simpa using Finset.card_lt_card hA
      have h1 : ω ^ (A.card - 1) ≤ ω ^ (d - 2) := pow_le_pow_right₀ hω (by omega)
      rw [le_div_iff₀ hpowpos]
      have hℓ : (0 : ℝ) ≤ finrank (ZMod p) (ℒ A) := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_right h1 hℓ
      have h3 := mul_le_mul_of_nonneg_right hLc hℓ
      have h4 := mul_le_mul_of_nonneg_left h2 hpowpos.le
      nlinarith
  have hsumℓ : ∑ A : Finset (Fin d), ω ^ (A.card - 1) * (finrank (ZMod p) (ℒ A) : ℝ) ≤
      N.card / 2 := by
    calc ∑ A : Finset (Fin d), ω ^ (A.card - 1) * (finrank (ZMod p) (ℒ A) : ℝ)
        ≤ ∑ _A : Finset (Fin d), (N.card : ℝ) / 2 ^ (d + 1) :=
          Finset.sum_le_sum fun A _ => hterm A
      _ = N.card / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [pow_succ]
        field_simp
  have hmain : wlen ω (fun i => J₁ (e i)) + ∑ A : Finset (Fin d),
        ω ^ (A.card - 1) * ((Finset.univ.filter fun k => J₀ k = A).card : ℝ) ≤
      ∑ A : Finset (Fin d), ω ^ (A.card - 1) * ((Finset.univ.filter fun j => J₁ j = A).card : ℝ) +
        ∑ A : Finset (Fin d), ω ^ (A.card - 1) * (finrank (ZMod p) (ℒ A) : ℝ) := by
    rw [eN, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast hcount A
  linarith

end Core

/-! ### The adjoining form -/

/-- **Relative capture at arity `q` in the adjoining form**, with threshold `L` and constant `C`
(Corollary 4.3 of `thm14_capture.tex`; [G, Hypothesis 7.1] with the sub-box expressed by unary
generators): for every list of proper factors with independent unaries and slopes `≥ L`, a pencil
of maximum relative rank `≤ r` lies in the ideal of the old list followed by `≤ C r` new proper
factors.  This is the body of `CommonFactors.common_physical_factors_relative`. -/
def CapAdjoin (p q : ℕ) [Fact p.Prime] (L C : ℝ) : Prop :=
  ∀ (G : Fin q → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
    ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin q)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
      ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ →
      (∀ I : Finset (Fin q), 2 ≤ I.card → I ⊂ Finset.univ → HasSlope p J₀ φ₀ I L) →
      ∀ r : ℕ, (∀ a, RelRankLE p J₀ φ₀ (T a) r) →
      ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin q)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
        (m₁ : ℝ) ≤ C * r ∧ ProperFactors p J₁ φ₁ ∧
        ∀ a, InIdealOf p (Fin.append J₀ J₁) (Fin.append φ₀ φ₁) (T a)

/-- The adjoining form with existential constants: literally the conclusion of
`CommonFactors.common_physical_factors_relative` at arity `q`. -/
def CapAdjoinStmt (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ L C : ℝ, 0 < C ∧ CapAdjoin p q L C

theorem capAdjoin_mono {p q : ℕ} [Fact p.Prime] {L L' C C' : ℝ} (hL : L ≤ L') (hC : C ≤ C')
    (h : CapAdjoin p q L C) : CapAdjoin p q L' C' := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hP hU hsl r hr
  obtain ⟨m₁, J₁, φ₁, hm, hP₁, hcap⟩ := h G Λ T hT m₀ J₀ φ₀ hP hU
    (fun I h2 hI => hasSlope_anti hL (hsl I h2 hI)) r hr
  exact ⟨m₁, J₁, φ₁, hm.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)), hP₁, hcap⟩

/-- **Theorem 4.1 of `thm14_capture.tex`, parts (iii)-(v), in the Lean vocabulary.**  Assume
`LCap p q L ω K` with `1 ≤ ω`.  For a list `B₀` of proper factors with independent unaries and
slopes `≥ max L (2^(q+1) ω^(q-2))` and a pencil of maximum relative rank `≤ r` modulo `B₀`, there
is a list `B₁`, strong at `L`, whose ideal contains the generators of `B₀` and the pencil, and a
sublist `N = B₁ ∘ e` of `B₁` (the new generators) with `wlen ω N ≤ 2 K r` (in particular at most
`2 K r` new generators), such that every generator of `B₁` lies in the ideal of `B₀` followed by
`N`; in particular the pencil does. -/
theorem capture_survivors_of_lcap {p q : ℕ} [Fact p.Prime] {L ω K : ℝ} (hω : 1 ≤ ω)
    (h : LCap p q L ω K)
    (G : Fin q → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ → (∀ i, G i) → ZMod p) (hT : IsTensorPencil p T)
    (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin q)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hP : ProperFactors p J₀ φ₀) (hU : UnaryIndependent p J₀ φ₀)
    (hsl : ∀ I : Finset (Fin q), 2 ≤ I.card → I ⊂ Finset.univ →
      HasSlope p J₀ φ₀ I (max L (2 ^ (q + 1) * ω ^ (q - 2))))
    (r : ℕ) (hr : ∀ a, RelRankLE p J₀ φ₀ (T a) r) :
    ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin q)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p)
      (n : ℕ) (e : Fin n → Fin m₁),
      StrongList p L J₁ φ₁ ∧ GenLE p (gens J₀ φ₀) (gens J₁ φ₁) ∧
      (∀ a, InIdealOf p J₁ φ₁ (T a)) ∧ Function.Injective e ∧
      (n : ℝ) ≤ wlen ω (fun i => J₁ (e i)) ∧ wlen ω (fun i => J₁ (e i)) ≤ 2 * K * r ∧
      GenLE p (gens J₁ φ₁)
        (gens (Fin.append J₀ fun i => J₁ (e i)) (Fin.append φ₀ fun i => φ₁ (e i))) ∧
      ∀ a, InIdealOf p (Fin.append J₀ fun i => J₁ (e i)) (Fin.append φ₀ fun i => φ₁ (e i))
        (T a) := by
  have hs : StrongList p L J₀ φ₀ :=
    ⟨hP, hU, fun I h2 hI => hasSlope_anti (le_max_left _ _) (hsl I h2 hI)⟩
  obtain ⟨m₁, J₁, φ₁, hs₁, hle, hw, hcap⟩ := h G Λ T hT m₀ J₀ φ₀ hs r hr
  obtain ⟨n, e, he, hwl, hG⟩ :=
    short_sublist_of_wlen hP hU hsl hs₁.1 hle hω (le_max_right _ _) hw
  refine ⟨m₁, J₁, φ₁, n, e, hs₁, hle, hcap, he, le_wlen hω _, by linarith, hG, fun a => ?_⟩
  exact (inIdealOn_univ_iff p _ _ _).1 (inIdealOn_of_mem (idl_le_of_genLE hG _
    (mem_idl_of_inIdealOn (fun j _ => ⟨Finset.subset_univ _, ⟨j, rfl⟩⟩)
      ((inIdealOn_univ_iff p _ _ _).2 (hcap a)))))

/-- **Corollary 4.3 of `thm14_capture.tex`**: the ledger form `LCap p q L ω K` (one triple, with
`1 ≤ ω`) gives the adjoining form at the same arity, with threshold `max L (2^(q+1) ω^(q-2))` and
constant `2 K`. -/
theorem capAdjoin_of_lcap {p q : ℕ} [Fact p.Prime] {L ω K : ℝ} (hω : 1 ≤ ω)
    (h : LCap p q L ω K) : CapAdjoin p q (max L (2 ^ (q + 1) * ω ^ (q - 2))) (2 * K) := by
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hP hU hsl r hr
  obtain ⟨m₁, J₁, φ₁, n, e, hs₁, -, -, -, hn, hwl, -, hcap⟩ :=
    capture_survivors_of_lcap hω h G Λ T hT m₀ J₀ φ₀ hP hU hsl r hr
  exact ⟨n, _, _, hn.trans hwl, fun i => hs₁.1 (e i), hcap⟩

/-- `LCapStmt p q` gives the adjoining form at arity `q`, i.e. the conclusion of
`common_physical_factors_relative` at arity `q`.  With `(L₀, A, C)` the constants of `LCapStmt`
and `ω₀ = A L₀ + 1`: threshold `max L₀ (2^(q+1) ω₀^(q-2))`, constant `max 1 (2 C ω₀^(q-2))`. -/
theorem capAdjoinStmt_of_lcapStmt {p q : ℕ} [Fact p.Prime] (h : LCapStmt p q) :
    CapAdjoinStmt p q := by
  obtain ⟨L₀, A, C, hL, hA, hC, h⟩ := h
  have hω : (1 : ℝ) ≤ A * L₀ + 1 := by nlinarith [mul_nonneg hA hL]
  exact ⟨_, max 1 (2 * (C * (A * L₀ + 1) ^ (q - 2))), lt_max_of_lt_left one_pos,
    capAdjoin_mono le_rfl (le_max_right _ _) (capAdjoin_of_lcap hω (h L₀ _ le_rfl le_rfl))⟩

end RestrictedKAP.PIT.CapAdjoin
