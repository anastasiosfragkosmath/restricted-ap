module

public import RestrictedAPInverse.Rank.Basic
public import RestrictedAPInverse.Multilinear.Variety
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# [LukaLowCodim] infrastructure: systems of forms, fibres, subgroups
A *multilinear variety* of [LukaLowCodim] (`arXiv:2512.14529v1/ml-vars.tex` L192-L195) is the common zero set of a finite
collection of multilinear forms, each on a subset of the coordinates. Here such a collection is a finite *set* `Φ` of
functions `G_ι → F_p` (`IsSys`: each is a form on a nonempty subset `I ⊆ S` of the active coordinates `S`), its
codimension is `Φ.ncard`, and the variety is `zeroOf Φ`. Unions of systems are unions of sets, so the codimension
bookkeeping of the proofs is `Set.ncard_union_le`. The coordinates outside `S` are inert: a variety defined by forms on
subsets of `S` does not depend on them, and the product `G_S` of the source is `slab S x₀` (the points agreeing with a
base point `x₀` outside `S`, `Rank.slab`).

* `exists_fibre_subgroup`: the fibre of `zeroOf Φ` in one coordinate is a subgroup of index at most `p^{|Φ|}`;
* index and cardinality estimates for finite intersections of subgroups.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RestrictedAPInverse.LowCodim

section Defs

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

/-- The common zero set of a set of functions. -/
def zeroOf (Φ : Set ((∀ i, G i) → ZMod p)) : Set (∀ i, G i) := {x | ∀ f ∈ Φ, f x = 0}

lemma mem_zeroOf {Φ : Set ((∀ i, G i) → ZMod p)} {x : ∀ i, G i} : x ∈ zeroOf Φ ↔ ∀ f ∈ Φ, f x = 0 := Iff.rfl

lemma zeroOf_union (Φ Ψ : Set ((∀ i, G i) → ZMod p)) : zeroOf (Φ ∪ Ψ) = zeroOf Φ ∩ zeroOf Ψ := by
  ext x
  simp only [mem_zeroOf, Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
  · rintro ⟨h1, h2⟩ f (hf | hf)
    exacts [h1 f hf, h2 f hf]

lemma zeroOf_anti {Φ Ψ : Set ((∀ i, G i) → ZMod p)} (h : Φ ⊆ Ψ) : zeroOf Ψ ⊆ zeroOf Φ :=
  fun _ hx f hf => hx f (h hf)

/-- `Φ` is a finite set of forms on subsets of `S` (coordinates ignored by a form are inert; constants allowed). -/
def IsFormSet (p : ℕ) (S : Finset ι) (Φ : Set ((∀ i, G i) → ZMod p)) : Prop :=
  Φ.Finite ∧ ∀ f ∈ Φ, ∃ I ⊆ S, IsFormOn p I f

/-- `Φ` is a *system*: a finite set of forms, each on a nonempty subset of `S`. Its variety `zeroOf Φ` is a multilinear
variety of codimension at most `Φ.ncard` in the sense of [LukaLowCodim] L192-L195 (homogeneous reading, so `0 ∈ V`). -/
def IsSys (p : ℕ) (S : Finset ι) (Φ : Set ((∀ i, G i) → ZMod p)) : Prop :=
  Φ.Finite ∧ ∀ f ∈ Φ, ∃ I ⊆ S, I.Nonempty ∧ IsFormOn p I f

lemma IsSys.isFormSet {S : Finset ι} {Φ : Set ((∀ i, G i) → ZMod p)} (h : IsSys p S Φ) : IsFormSet p S Φ :=
  ⟨h.1, fun f hf => by obtain ⟨I, hI, -, hf⟩ := h.2 f hf; exact ⟨I, hI, hf⟩⟩

lemma IsSys.union {S : Finset ι} {Φ Ψ : Set ((∀ i, G i) → ZMod p)} (h : IsSys p S Φ) (h' : IsSys p S Ψ) :
    IsSys p S (Φ ∪ Ψ) :=
  ⟨h.1.union h'.1, fun f hf => hf.elim (h.2 f) (h'.2 f)⟩

lemma IsSys.mono_support {S T : Finset ι} (hST : S ⊆ T) {Φ : Set ((∀ i, G i) → ZMod p)} (h : IsSys p S Φ) :
    IsSys p T Φ :=
  ⟨h.1, fun f hf => by obtain ⟨I, hI, hne, hf⟩ := h.2 f hf; exact ⟨I, hI.trans hST, hne, hf⟩⟩

/-- A system of homogeneous forms vanishes at `0`. -/
lemma IsSys.zero_mem {S : Finset ι} {Φ : Set ((∀ i, G i) → ZMod p)} (h : IsSys p S Φ) :
    (0 : ∀ i, G i) ∈ zeroOf Φ := by
  intro f hf
  obtain ⟨I, -, ⟨i, hi⟩, hf⟩ := h.2 f hf
  have h0 := hf.map_update_zero hi (0 : ∀ i, G i)
  have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  rwa [e] at h0

/-- A form on `I` is, in a coordinate `j`, either additive (`j ∈ I`) or independent of it (`j ∉ I`). -/
def AddOrConst (j : ι) (Φ : (∀ i, G i) → ZMod p) : Prop :=
  (∀ (y : ∀ i, G i) (a b : G j),
      Φ (Function.update y j (a + b)) = Φ (Function.update y j a) + Φ (Function.update y j b)) ∨
    ∀ (y : ∀ i, G i) (a : G j), Φ (Function.update y j a) = Φ y

lemma IsFormOn.addOrConst {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (j : ι) :
    AddOrConst j f := by
  by_cases hj : j ∈ I
  · exact Or.inl fun y a b => hf.2 j hj y a b
  · exact Or.inr fun y a => hf.1 _ _ fun i hi => by
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [Function.update_of_ne this]

end Defs

section Fibres

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

open Classical in
/-- The fibre `V_w = {z ∈ G_i : w[i := z] ∈ V}` of `V` in the direction `i`. -/
def fibre (i : ι) (V : Set (∀ i, G i)) (w : ∀ i, G i) : Finset (G i) :=
  Finset.univ.filter fun z => Function.update w i z ∈ V

lemma mem_fibre {i : ι} {V : Set (∀ i, G i)} {w : ∀ i, G i} {z : G i} :
    z ∈ fibre i V w ↔ Function.update w i z ∈ V := by
  unfold fibre; simp

lemma fibre_update (i : ι) (V : Set (∀ i, G i)) (w : ∀ i, G i) (t : G i) :
    fibre i V (Function.update w i t) = fibre i V w := by
  ext z; simp [mem_fibre]

/-- The fibre of the variety of a finite set of forms, at a point of the variety, is a subgroup of index at most
`p^{|Φ|}` (the kernel of an additive map to `F_p^Φ`). -/
lemma exists_fibre_subgroup {Φ : Set ((∀ i, G i) → ZMod p)} (hfin : Φ.Finite)
    (hΦ : ∀ f ∈ Φ, ∃ I, IsFormOn p I f) {x : ∀ i, G i} (hx : x ∈ zeroOf Φ) (i : ι) :
    ∃ H : AddSubgroup (G i), (∀ z, z ∈ H ↔ Function.update x i z ∈ zeroOf Φ) ∧ H.index ≤ p ^ Φ.ncard := by
  haveI : Fintype Φ := hfin.fintype
  let h : G i →+ (Φ → ZMod p) := AddMonoidHom.mk' (fun z f => f.1 (Function.update x i z)) (by
    intro a b
    funext f
    obtain ⟨I, hI⟩ := hΦ f.1 f.2
    by_cases hi : i ∈ I
    · exact hI.2 i hi x a b
    · have hf0 : f.1 x = 0 := hx f.1 f.2
      have e := fun c : G i => Rank.isFormOn_update_notMem hI hi x c
      show f.1 (Function.update x i (a + b)) = f.1 (Function.update x i a) + f.1 (Function.update x i b)
      rw [e, e, e, hf0, add_zero])
  refine ⟨h.ker, fun z => ?_, ?_⟩
  · simp only [AddMonoidHom.mem_ker, mem_zeroOf]
    constructor
    · intro hz f hf; exact congrFun hz ⟨f, hf⟩
    · intro hz; funext f; exact hz f.1 f.2
  · rw [AddSubgroup.index_ker]
    calc Nat.card h.range ≤ Nat.card (Φ → ZMod p) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = p ^ Φ.ncard := by
          rw [Nat.card_fun, Nat.card_zmod]; rfl

end Fibres

section Subgroups

variable {A : Type*} [AddCommGroup A] [Fintype A]

open Classical in
lemma card_filter_mem (H : AddSubgroup A) : (Finset.univ.filter fun z => z ∈ H).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_mul_index_real (H : AddSubgroup A) :
    (Nat.card H : ℝ) * H.index = Fintype.card A := by
  have := H.card_mul_index
  rw [Nat.card_eq_fintype_card (α := A)] at this
  exact_mod_cast this

lemma card_finset_eq_of_mem_iff {S : Finset A} {H : AddSubgroup A} (h : ∀ z, z ∈ H ↔ z ∈ S) :
    S.card = Nat.card H := by
  classical
  rw [← card_filter_mem]
  congr 2
  ext z
  simp [h]

lemma card_finset_mul_index_real {S : Finset A} {H : AddSubgroup A} (h : ∀ z, z ∈ H ↔ z ∈ S) :
    (S.card : ℝ) * H.index = Fintype.card A := by
  rw [card_finset_eq_of_mem_iff h]
  exact card_mul_index_real H

/-- Index of a finite intersection of subgroups is at most the product of the indices. -/
lemma index_biInf_le {α : Type*} (E : Finset α) (H : α → AddSubgroup A) :
    (⨅ a ∈ E, H a).index ≤ ∏ a ∈ E, (H a).index := by
  have h1 := AddSubgroup.index_iInf_le (fun a : E => H a)
  have h2 : (⨅ a : E, H a) = ⨅ a ∈ E, H a := by
    ext x; simp
  rw [h2] at h1
  rwa [Finset.prod_coe_sort E (fun a => (H a).index)] at h1

/-- An intersection of `n` subgroups of density at least `d` has density at least `d^n`. -/
lemma density_biInf {α : Type*} (E : Finset α) (H : α → AddSubgroup A) {d : ℝ} (hd : 0 < d)
    (h : ∀ a ∈ E, d * Fintype.card A ≤ Nat.card (H a)) :
    d ^ E.card * Fintype.card A ≤ Nat.card (⨅ a ∈ E, H a : AddSubgroup A) := by
  have hN : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hidx : ∀ a ∈ E, ((H a).index : ℝ) ≤ 1 / d := by
    intro a ha
    have h1 := card_mul_index_real (H a)
    have h2 := h a ha
    rw [le_div_iff₀ hd]
    have hi0 : (0 : ℝ) ≤ (H a).index := Nat.cast_nonneg _
    have : ((H a).index : ℝ) * d * Fintype.card A ≤ 1 * Fintype.card A := by
      nlinarith
    exact le_of_mul_le_mul_right this hN
  set K : AddSubgroup A := ⨅ a ∈ E, H a with hK
  have hI : (K.index : ℝ) ≤ (1 / d) ^ E.card := by
    calc (K.index : ℝ) ≤ ((∏ a ∈ E, (H a).index : ℕ) : ℝ) := by exact_mod_cast index_biInf_le E H
      _ = ∏ a ∈ E, ((H a).index : ℝ) := by push_cast; rfl
      _ ≤ ∏ a ∈ E, (1 / d) := Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _) hidx
      _ = (1 / d) ^ E.card := by rw [Finset.prod_const]
  have h1 := card_mul_index_real K
  have hc : (0 : ℝ) ≤ Nat.card K := Nat.cast_nonneg _
  have hdn : 0 < d ^ E.card := pow_pos hd _
  have : d ^ E.card * (K.index : ℝ) ≤ 1 := by
    calc d ^ E.card * (K.index : ℝ) ≤ d ^ E.card * (1 / d) ^ E.card :=
          mul_le_mul_of_nonneg_left hI hdn.le
      _ = 1 := by rw [← mul_pow, mul_one_div_cancel hd.ne', one_pow]
  calc d ^ E.card * Fintype.card A = d ^ E.card * ((Nat.card K : ℝ) * K.index) := by rw [h1]
    _ = (Nat.card K : ℝ) * (d ^ E.card * K.index) := by ring
    _ ≤ (Nat.card K : ℝ) * 1 := mul_le_mul_of_nonneg_left this hc
    _ = Nat.card K := mul_one _

end Subgroups

end RestrictedAPInverse.LowCodim
