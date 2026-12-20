module

public import RestrictedKAP.PIT.Coordinates
public import RestrictedKAP.PIT.RanThree2Bridge

/-!
# Theorem 1.4 at general arity: forms and boxes on an arbitrary finite set of slots

Reference: [G] = `thm14_general.tex` (folder `PIT26-expanded`).  This file is the calculus of
global forms (`IsFormOn`) on an arbitrary type `ι` of slots (the existing calculus is for
`Fin d`), boxes, and the decomposition of a form vanishing on a box ([G, Lemma 3.1]).
No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (exists_pinv exists_cutmap cdim)

section Forms

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

theorem fo_zero (I : Finset ι) : IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

theorem fo_const (c : ZMod p) : IsFormOn p (∅ : Finset ι) (fun _ : (∀ i, G i) => c) :=
  ⟨fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem fo_add {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x + g x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h, hg.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi, hg.2 i hi]; ring⟩

theorem fo_smul {I : Finset ι} {f : (∀ i, G i) → ZMod p} (c : ZMod p) (hf : IsFormOn p I f) :
    IsFormOn p I (fun x => c * f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi]; ring⟩

theorem fo_neg {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) :
    IsFormOn p I (fun x => - f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi]; ring⟩

theorem fo_sub {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x - g x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h, hg.1 x y h], fun i hi x a b => by
    beta_reduce; rw [hf.2 i hi, hg.2 i hi]; ring⟩

theorem fo_sum {I : Finset ι} {α : Type} (s : Finset α) (f : α → (∀ i, G i) → ZMod p)
    (h : ∀ a ∈ s, IsFormOn p I (f a)) : IsFormOn p I (fun x => ∑ a ∈ s, f a x) := by
  refine ⟨fun x y hxy => Finset.sum_congr rfl fun a ha => (h a ha).1 x y hxy,
    fun i hi x a b => ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c hc => (h c hc).2 i hi x a b

theorem fo_congr {I I' : Finset ι} {f : (∀ i, G i) → ZMod p} (h : I = I')
    (hf : IsFormOn p I f) : IsFormOn p I' f := h ▸ hf

theorem fo_ext {I : Finset ι} {f f' : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (h : ∀ x, f' x = f x) : IsFormOn p I f' := by
  have : f' = f := funext h
  rw [this]; exact hf

theorem fo_mul {A B C : Finset ι} (hAB : Disjoint A B) (hC : A ∪ B = C)
    {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p A f) (hg : IsFormOn p B g) :
    IsFormOn p C (fun x => f x * g x) := by
  subst hC
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · beta_reduce
    rw [hf.1 x y fun i hi => h i (Finset.mem_union_left _ hi),
      hg.1 x y fun i hi => h i (Finset.mem_union_right _ hi)]
  · rcases Finset.mem_union.1 hi with hA | hB
    · have hiB : i ∉ B := Finset.disjoint_left.1 hAB hA
      have e : ∀ c, g (Function.update x i c) = g x := fun c =>
        hg.1 _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hiB hj) _ _
      beta_reduce
      rw [hf.2 i hA, e, e, e]; ring
    · have hiA : i ∉ A := Finset.disjoint_right.1 hAB hB
      have e : ∀ c, f (Function.update x i c) = f x := fun c =>
        hf.1 _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hiA hj) _ _
      beta_reduce
      rw [hg.2 i hB, e, e, e]; ring

/-- A form on `I` does not see a slot outside `I`. -/
theorem fo_update_out {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι}
    (hi : i ∉ I) (x : ∀ i, G i) (a : G i) : f (Function.update x i a) = f x :=
  hf.1 _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hi hj) _ _

end Forms

section Lin

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

theorem lin_of_form {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    {i : ι} (hi : i ∈ I) (x : ∀ i, G i) :
    IsLinearMap (ZMod p) (fun y => f (Function.update x i y)) :=
  ⟨hf.2 i hi x, fun c a => by simpa using hf.map_update_smul hi x c a⟩

/-- The functional of a form on `{u}`. -/
def slotL {f : (∀ i, G i) → ZMod p} {u : ι} (hf : IsFormOn p {u} f) : G u →ₗ[ZMod p] ZMod p :=
  (lin_of_form hf (Finset.mem_singleton_self u) 0).mk' _

theorem slotL_eq {f : (∀ i, G i) → ZMod p} {u : ι} (hf : IsFormOn p {u} f) (x : ∀ i, G i) :
    slotL hf (x u) = f x := by
  show f (Function.update 0 u (x u)) = f x
  refine hf.1 _ _ (fun i hi => ?_)
  obtain rfl := Finset.mem_singleton.1 hi
  simp

theorem fo_slot (u : ι) (φ : G u →ₗ[ZMod p] ZMod p) :
    IsFormOn p {u} (fun x : ∀ i, G i => φ (x u)) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · show φ (x u) = φ (y u)
    rw [h u (Finset.mem_singleton_self u)]
  · obtain rfl := Finset.mem_singleton.1 hi
    simp

theorem fo_fix {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (i : ι) (a : G i) : IsFormOn p (I \ {i}) (fun x => f (Function.update x i a)) := by
  refine ⟨fun x y h => hf.1 _ _ (fun j hj => ?_), fun j hj x u v => ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (Finset.mem_sdiff.2 ⟨hj, by simpa using hji⟩)
  · obtain ⟨hjI, hji⟩ := Finset.mem_sdiff.1 hj
    have hji : j ≠ i := by simpa using hji
    have e : ∀ w, Function.update (Function.update x j w) i a =
        Function.update (Function.update x i a) j w := fun w =>
      Function.update_comm hji _ _ _
    simp only [e]
    exact hf.2 j hjI _ _ _

theorem fo_compSlot {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (i : ι) (M : G i →ₗ[ZMod p] G i) :
    IsFormOn p I (fun x => f (Function.update x i (M (x i)))) := by
  refine ⟨fun x y h => ?_, fun j hj x u v => ?_⟩
  · by_cases hi : i ∈ I
    · beta_reduce
      rw [h i hi]
      refine hf.1 _ _ (fun j hj => ?_)
      rcases eq_or_ne j i with rfl | hji
      · simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact h j hj
    · refine hf.1 _ _ (fun j hj => ?_)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j hj
  · beta_reduce
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Function.update_idem, map_add]
      exact hf.2 j hj _ _ _
    · have e : ∀ w, Function.update (Function.update x j w) i (M (Function.update x j w i)) =
          Function.update (Function.update x i (M (x i))) j w := fun w => by
        rw [Function.update_of_ne (Ne.symm hji)]
        exact Function.update_comm hji _ _ _
      simp only [e]
      exact hf.2 j hj _ _ _

/-- **Vanishing on the common kernel of functionals ⟹ ideal of the functionals**
(general slots; copy of `RanSteps.Three.decomp`). -/
theorem decomp {I : Finset ι} {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (ℓ : ∀ i, G i →ₗ[ZMod p] (κ i → ZMod p)) :
    ∀ A : Finset ι, A ⊆ I → ∀ f : (∀ i, G i) → ZMod p, IsFormOn p I f →
      (∀ x, (∀ i ∈ A, ℓ i (x i) = 0) → f x = 0) →
      ∃ g : ∀ i, κ i → (∀ i, G i) → ZMod p, (∀ i ∈ A, ∀ k, IsFormOn p (I \ {i}) (g i k)) ∧
        ∀ x, f x = ∑ i ∈ A, ∑ k, ℓ i (x i) k * g i k x := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _ f hf hv
    exact ⟨fun _ _ _ => 0, by simp, fun x => by simpa using hv x (by simp)⟩
  | insert i A hi ih =>
    intro hA f hf hv
    have hiI : i ∈ I := hA (Finset.mem_insert_self _ _)
    obtain ⟨r, hr⟩ := exists_pinv (ℓ i)
    set π : G i →ₗ[ZMod p] G i := LinearMap.id - r ∘ₗ ℓ i with hπ
    have hπk : ∀ y, ℓ i (π y) = 0 := fun y => by simp [hπ, hr]
    obtain ⟨g', hg', hf'⟩ := ih (fun j hj => hA (Finset.mem_insert_of_mem hj))
      (fun x => f (Function.update x i (π (x i)))) (fo_compSlot hf i π) (fun x hx => by
        apply hv
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [hπk]
        · have : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne this]
          exact hx j hj)
    refine ⟨Function.update g' i
      (fun k x => f (Function.update x i (r (fun j => if k = j then 1 else 0)))), ?_, ?_⟩
    · intro j hj k
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact fo_fix hf _ _
      · have : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne this]
        exact hg' j hj k
    · intro x
      rw [Finset.sum_insert hi, Function.update_self]
      have h2 : ∑ j ∈ A, ∑ k, ℓ j (x j) k * Function.update g' i
          (fun k x => f (Function.update x i (r (fun j => if k = j then 1 else 0)))) j k x =
          ∑ j ∈ A, ∑ k, ℓ j (x j) k * g' j k x :=
        Finset.sum_congr rfl (fun j hj => by
          have hji : j ≠ i := by rintro rfl; exact hi hj
          rw [Function.update_of_ne hji])
      rw [h2, ← hf' x]
      have hl := lin_of_form hf hiI x
      have e1 : x i = π (x i) + r (ℓ i (x i)) := by simp [hπ]
      have e2 := LinearMap.pi_apply_eq_sum_univ r (ℓ i (x i))
      have e3 : f x = hl.mk' _ (x i) := by simp
      have e4 : hl.mk' _ (x i) = hl.mk' _ (π (x i)) + hl.mk' _ (r (ℓ i (x i))) := by
        rw [← map_add, ← e1]
      rw [e3, e4, e2, map_sum]
      simp only [map_smul, smul_eq_mul, IsLinearMap.mk'_apply]
      ring

end Lin

/-! ### Boxes -/

section Boxes

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- A box: a family of subspaces of the slots. -/
abbrev Bx (p : ℕ) {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] : Type :=
  ∀ i, Submodule (ZMod p) (G i)

/-- A point whose coordinates in `A` lie in the box. -/
def OnS (A : Finset ι) (Y : Bx p G) (x : ∀ i, G i) : Prop := ∀ i ∈ A, x i ∈ Y i

theorem OnS.mono {A A' : Finset ι} {Y Y' : Bx p G} {x : ∀ i, G i} (h : OnS A Y x)
    (hA : A' ⊆ A) (hY : ∀ i, Y i ≤ Y' i) : OnS A' Y' x := fun i hi => hY i (h i (hA hi))

variable [∀ i, Fintype (G i)]

/-- A functional vector with kernel exactly `Y`. -/
theorem exists_kermap {E : Type} [AddCommGroup E] [Module (ZMod p) E] [Fintype E]
    (Y : Submodule (ZMod p) E) :
    ∃ (n : ℕ) (ν : E →ₗ[ZMod p] (Fin n → ZMod p)), ∀ y, ν y = 0 ↔ y ∈ Y := by
  refine ⟨finrank (ZMod p) (E ⧸ Y),
    ((Module.finBasis (ZMod p) (E ⧸ Y)).equivFun : _ →ₗ[ZMod p] _) ∘ₗ Y.mkQ, fun y => ?_⟩
  constructor
  · intro h
    have h0 : Y.mkQ y = 0 := by
      apply (Module.finBasis (ZMod p) (E ⧸ Y)).equivFun.injective
      simpa using h
    simpa using h0
  · intro h
    have h0 : Y.mkQ y = 0 := by simpa using h
    simp [h0]

/-- **[G, Lemma 3.1], with arbitrary cutting functionals.**  A form on `I` vanishing at the
points of the box `Y` (in the slots of `I`) killed by the functionals `ℓ i` is, on `Y`, in the
ideal of these functionals. -/
theorem decomp_box {I : Finset ι} {κ : ι → Type} [∀ i, Fintype (κ i)]
    (ℓ : ∀ i, G i →ₗ[ZMod p] (κ i → ZMod p)) (Y : Bx p G) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f)
    (hv : ∀ x, (∀ i ∈ I, x i ∈ Y i ∧ ℓ i (x i) = 0) → f x = 0) :
    ∃ g : ∀ i, κ i → (∀ i, G i) → ZMod p, (∀ i ∈ I, ∀ k, IsFormOn p (I \ {i}) (g i k)) ∧
      ∀ x, OnS I Y x → f x = ∑ i ∈ I, ∑ k, ℓ i (x i) k * g i k x := by
  classical
  choose n ν hν using fun i => exists_kermap (Y i)
  set L : ∀ i, G i →ₗ[ZMod p] (Fin (n i) ⊕ κ i → ZMod p) := fun i =>
    LinearMap.pi (Sum.elim (fun j => LinearMap.proj j ∘ₗ ν i) (fun k => LinearMap.proj k ∘ₗ ℓ i))
    with hL
  have hLl : ∀ i (y : G i) j, L i y (Sum.inl j) = ν i y j := fun _ _ _ => rfl
  have hLr : ∀ i (y : G i) k, L i y (Sum.inr k) = ℓ i y k := fun _ _ _ => rfl
  obtain ⟨g, hg, hfx⟩ := decomp L I (Finset.Subset.refl _) f hf (fun x hx => hv x fun i hi => by
    have h := hx i hi
    refine ⟨(hν i _).1 ?_, ?_⟩
    · funext j
      have := congrFun h (Sum.inl j)
      rwa [hLl] at this
    · funext k
      have := congrFun h (Sum.inr k)
      rwa [hLr] at this)
  refine ⟨fun i k => g i (Sum.inr k), fun i hi k => hg i hi _, fun x hx => ?_⟩
  rw [hfx x]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Fintype.sum_sum_type]
  have h0 : ν i (x i) = 0 := (hν i _).2 (hx i hi)
  simp only [hLl, hLr, h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

/-- **[G, Lemma 3.1], for a sub-box**: cutting functionals of the sub-box `Y ⊓ Y'` of `Y`,
`cdim (Y i) (Y' i)` of them in slot `i`, such that every form on `I` vanishing on `Y ⊓ Y'` is,
on `Y`, in their ideal. -/
theorem exists_cut (Y Y' : Bx p G) :
    ∃ (n : ι → ℕ) (μ : ∀ i, G i →ₗ[ZMod p] (Fin (n i) → ZMod p)),
      (∀ i, n i = cdim (Y i) (Y' i)) ∧
      (∀ i, ∀ y ∈ Y i, y ∈ Y' i → True) ∧
      ∀ (I : Finset ι) (f : (∀ i, G i) → ZMod p), IsFormOn p I f →
        (∀ x, (∀ i ∈ I, x i ∈ Y i ∧ x i ∈ Y' i) → f x = 0) →
        ∃ g : ∀ i, Fin (n i) → (∀ i, G i) → ZMod p,
          (∀ i ∈ I, ∀ k, IsFormOn p (I \ {i}) (g i k)) ∧
          ∀ x, OnS I Y x → f x = ∑ i ∈ I, ∑ k, μ i (x i) k * g i k x := by
  choose n μ hn hμ using fun i => exists_cutmap (Y i) (Y' i)
  refine ⟨n, μ, hn, fun _ _ _ _ => trivial, fun I f hf hv => ?_⟩
  exact decomp_box μ Y hf fun x hx => hv x fun i hi => ⟨(hx i hi).1, hμ i _ (hx i hi).1 (hx i hi).2⟩

end Boxes

/-! ### Partition rank on a set of slots -/

section PR

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

theorem prOn_of_fintype {σ : Type} [Fintype σ] (I : Finset ι) {E : (∀ i, G i) → ZMod p}
    (S : σ → Finset ι) (β γ : σ → (∀ i, G i) → ZMod p)
    (h : ∀ q, S q ⊆ I ∧ (S q).Nonempty ∧ (I \ S q).Nonempty ∧ IsFormOn p (S q) (β q) ∧
      IsFormOn p (I \ S q) (γ q))
    (hE : ∀ x, E x = ∑ q, β q x * γ q x) {k : ℕ} (hk : Fintype.card σ ≤ k) :
    PartitionRankOnLE p I E k :=
  ⟨Fintype.card σ, hk, fun j => S ((Fintype.equivFin σ).symm j),
    fun j => β ((Fintype.equivFin σ).symm j), fun j => γ ((Fintype.equivFin σ).symm j),
    fun j => h _, fun x => by
      rw [hE]
      exact (Equiv.sum_comp (Fintype.equivFin σ).symm (fun q => β q x * γ q x)).symm⟩

theorem prOn_mono {I : Finset ι} {E : (∀ i, G i) → ZMod p} {r r' : ℕ}
    (h : PartitionRankOnLE p I E r) (hr : r ≤ r') : PartitionRankOnLE p I E r' := by
  obtain ⟨r0, h0, rest⟩ := h
  exact ⟨r0, h0.trans hr, rest⟩

theorem prOn_add {I : Finset ι} {E E' : (∀ i, G i) → ZMod p} {r r' : ℕ}
    (h : PartitionRankOnLE p I E r) (h' : PartitionRankOnLE p I E' r') :
    PartitionRankOnLE p I (fun x => E x + E' x) (r + r') := by
  obtain ⟨r0, h0, A, β, γ, hA, hE⟩ := h
  obtain ⟨r0', h0', A', β', γ', hA', hE'⟩ := h'
  refine prOn_of_fintype (σ := Fin r0 ⊕ Fin r0') I (Sum.elim A A') (Sum.elim β β')
    (Sum.elim γ γ') ?_ (fun x => ?_) (by simp; omega)
  · rintro (q | q)
    · exact hA q
    · exact hA' q
  · rw [Fintype.sum_sum_type, hE, hE']
    rfl

theorem prOn_neg {I : Finset ι} {E : (∀ i, G i) → ZMod p} {r : ℕ}
    (h : PartitionRankOnLE p I E r) : PartitionRankOnLE p I (fun x => - E x) r := by
  obtain ⟨r0, h0, A, β, γ, hA, hE⟩ := h
  refine ⟨r0, h0, A, fun s x => - β s x, γ, fun s => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hA s
    exact ⟨h1, h2, h3, fo_neg h4, h5⟩
  · beta_reduce; rw [hE]; simp [Finset.sum_neg_distrib]

theorem prOn_zero (I : Finset ι) :
    PartitionRankOnLE p I (fun _ : (∀ i, G i) => (0 : ZMod p)) 0 :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun x => by simp⟩

theorem prOn_ext {I : Finset ι} {E E' : (∀ i, G i) → ZMod p} {r : ℕ}
    (h : PartitionRankOnLE p I E r) (he : ∀ x, E' x = E x) : PartitionRankOnLE p I E' r := by
  have : E' = E := funext he
  rw [this]; exact h

/-- A form of partition rank `≤ r` on `I` is a form on `I`. -/
theorem prOn_form {I : Finset ι} {E : (∀ i, G i) → ZMod p} {r : ℕ}
    (h : PartitionRankOnLE p I E r) : IsFormOn p I E := by
  obtain ⟨r0, h0, A, β, γ, hA, hE⟩ := h
  refine fo_ext (fo_sum Finset.univ (fun s x => β s x * γ s x) fun s _ => ?_) hE
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA s
  exact fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h1) h4 h5

end PR

end RestrictedKAP.PIT.Gen14
