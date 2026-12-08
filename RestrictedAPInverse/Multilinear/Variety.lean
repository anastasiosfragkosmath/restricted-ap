module

public import RestrictedAPInverse.Multilinear.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Module.ZMod

/-!
# Mixed-linear maps, multilinear varieties and MM-maps
[Mil26] L449-L452: a map `β : G_ι → F_p^r` is *mixed-linear* if each component `β_j` is a global multilinear form on the
coordinates of a subset `I_j`; `{β = 0}` is a *multilinear variety of codimension at most `r`*; `β` is
`𝒫`-dependent if every `I_j ∈ 𝒫`. [Mil26] L452 (end of "Main definitions"): a multilinear map on a multilinear variety of
codimension at most `r` is an *MM-r-map*.

Representation. A component is a function `G_ι → F_p` together with the predicate `IsFormOn I f`: `f` ignores the
coordinates outside `I` and is additive in each coordinate of `I` (over `F_p` this is multilinearity). This avoids
dependent types for sub-products: intersections of varieties are `MixedLinearMap.append`, without casts. The bridges
to and from Mathlib multilinear forms on the sub-product `G_I` are `isFormOn_restrict` and `IsFormOn.toMultilinearMap`
(with the round trip `IsFormOn.toMultilinearMap_restrict`); over `F_p` additivity gives linearity
(`IsFormOn.map_update_smul`).

Slices and sub-varieties ([Mil26] L465): `MixedLinearMap.slice I x` is `V_{x_I}` (`mem_zeroSet_slice`), and
`IsMultilinearOn.slice` shows that slice maps are multilinear in the remaining coordinates; `subZeroSet I` is `V^{(I)}`.
`IsHomogeneous` (all coordinate sets nonempty) is the reading under which `0 ∈ V` (`zero_mem_zeroSet`).
-/

@[expose] public section

namespace RestrictedAPInverse

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*}
  [AddCommGroup H]

/-- `f : G_ι → F_p` is a global multilinear form in the coordinates of `I` ([Mil26] L449): it depends only on the
coordinates in `I` and is additive in each of them. -/
def IsFormOn (p : ℕ) (I : Finset ι) (f : (∀ i, G i) → ZMod p) : Prop :=
  (∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → f x = f y) ∧
    ∀ i ∈ I, ∀ (x : ∀ j, G j) (a b : G i),
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)

omit [∀ i, AddCommGroup (G i)] in
/-- Restricting to `I` commutes with changing a coordinate of `I`. -/
lemma restrict_update_of_mem (I : Finset ι) (x : ∀ i, G i) {i : ι} (hi : i ∈ I) (a : G i) :
    I.restrict (Function.update x i a) = Function.update (I.restrict x) ⟨i, hi⟩ a :=
  Function.update_comp_eq_of_injective' x Subtype.val_injective ⟨i, hi⟩ a

omit [∀ i, AddCommGroup (G i)] in
/-- Restricting to `I` ignores a change of a coordinate outside `I`. -/
lemma restrict_update_of_not_mem (I : Finset ι) (x : ∀ i, G i) {i : ι} (hi : i ∉ I) (a : G i) :
    I.restrict (Function.update x i a) = I.restrict x := by
  funext j
  exact Function.update_of_ne (fun h => hi (by rw [← h]; exact j.2)) a x

/-- Bridge: a Mathlib multilinear form on the sub-product `G_I`, composed with the restriction, is a form on `I`. -/
lemma isFormOn_restrict [∀ i, Module (ZMod p) (G i)] (I : Finset ι)
    (β : MultilinearMap (RingHom.id (ZMod p)) (fun i : I => G i) (ZMod p)) :
    IsFormOn p I (fun x => β (I.restrict x)) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · exact congrArg β (funext fun j => h j j.2)
  · simp only [restrict_update_of_mem I x hi]
    exact β.map_update_add (I.restrict x) ⟨i, hi⟩ a b

namespace IsFormOn

variable {I : Finset ι} {f : (∀ i, G i) → ZMod p}

lemma map_update_zero (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I) (x : ∀ j, G j) :
    f (Function.update x i 0) = 0 := by
  have h := hf.2 i hi x 0 0
  rw [add_zero] at h
  simpa using h

lemma map_update_nsmul (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I) (x : ∀ j, G j) (a : G i) (n : ℕ) :
    f (Function.update x i (n • a)) = n • f (Function.update x i a) := by
  induction n with
  | zero => simp [hf.map_update_zero hi]
  | succ n ih => rw [succ_nsmul, hf.2 i hi x, ih, succ_nsmul]

/-- Over `F_p`, additivity in a coordinate gives `F_p`-linearity in it. -/
lemma map_update_smul [NeZero p] [∀ i, Module (ZMod p) (G i)] (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I)
    (x : ∀ j, G j) (c : ZMod p) (a : G i) :
    f (Function.update x i (c • a)) = c * f (Function.update x i a) := by
  have hc : (c.val : ZMod p) • a = c.val • a := Nat.cast_smul_eq_nsmul (ZMod p) c.val a
  rw [← ZMod.natCast_zmod_val c, hc, hf.map_update_nsmul hi, nsmul_eq_mul]

end IsFormOn

omit [∀ i, AddCommGroup (G i)] in
/-- Extension by zero from the sub-product `G_I` to `G_ι`. -/
def extendByZero [∀ i, Zero (G i)] (I : Finset ι) (y : (i : I) → G i) : ∀ i, G i :=
  fun i => if h : i ∈ I then y ⟨i, h⟩ else 0

lemma extendByZero_update (I : Finset ι) (y : (i : I) → G i) (i : I) (a : G i) :
    extendByZero I (Function.update y i a) = Function.update (extendByZero I y) (i : ι) a := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [extendByZero, i.2]
  · rw [Function.update_of_ne hji]
    unfold extendByZero
    split_ifs with hj
    · exact Function.update_of_ne (a := (⟨j, hj⟩ : I)) (fun h => hji (congrArg Subtype.val h)) a y
    · rfl

/-- Bridge back: a form on `I` defines a Mathlib multilinear form on the sub-product `G_I` (extension by zero). -/
def IsFormOn.toMultilinearMap [NeZero p] [∀ i, Module (ZMod p) (G i)] {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) : MultilinearMap (RingHom.id (ZMod p)) (fun i : I => G i) (ZMod p) :=
  MultilinearMap.mk' (fun y => f (extendByZero I y))
    (fun y i a b => by simp only [extendByZero_update]; exact hf.2 i i.2 _ a b)
    (fun y i c a => by
      simp only [extendByZero_update, RingHom.id_apply, smul_eq_mul]
      exact hf.map_update_smul i.2 _ c a)

/-- The round trip: the multilinear form of `IsFormOn.toMultilinearMap`, evaluated at the restriction, is `f`. -/
lemma IsFormOn.toMultilinearMap_restrict [NeZero p] [∀ i, Module (ZMod p) (G i)] {I : Finset ι}
    {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (x : ∀ i, G i) :
    hf.toMultilinearMap (I.restrict x) = f x := by
  show f (extendByZero I (I.restrict x)) = f x
  exact hf.1 _ _ fun i hi => by simp [extendByZero, hi]

/-- [Mil26] L449-L452: a mixed-linear map `β : G_ι → F_p^r`, given by its components `comp j` and their coordinate sets
`supp j`. -/
structure MixedLinearMap (p : ℕ) (G : ι → Type*) [∀ i, AddCommGroup (G i)] (r : ℕ) where
  /-- The coordinate set `I_j` of the `j`-th component. -/
  supp : Fin r → Finset ι
  /-- The `j`-th component `β_j`, as a function of the full point. -/
  comp : Fin r → (∀ i, G i) → ZMod p
  /-- Each component is a global multilinear form on the coordinates of its set. -/
  isFormOn : ∀ j, IsFormOn p (supp j) (comp j)

namespace MixedLinearMap

variable {r s : ℕ}

/-- The multilinear variety `{β = 0}` (codimension at most `r`). -/
def zeroSet (β : MixedLinearMap p G r) : Set (∀ i, G i) := {x | ∀ j, β.comp j x = 0}

/-- [Mil26] L450: `β` is `𝒫`-dependent if every coordinate set lies in `𝒫`. -/
def IsDependent (β : MixedLinearMap p G r) (P : Set (Finset ι)) : Prop := ∀ j, β.supp j ∈ P

/-- The mixed-linear map with no components; its variety is the whole product. -/
def empty : MixedLinearMap p G 0 where
  supp := Fin.elim0
  comp := Fin.elim0
  isFormOn := fun j => Fin.elim0 j

@[simp] lemma zeroSet_empty : (empty : MixedLinearMap p G 0).zeroSet = Set.univ := by
  ext x
  simp [zeroSet, empty]

/-- Concatenation of mixed-linear maps; its variety is the intersection (`zeroSet_append`). -/
def append (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) : MixedLinearMap p G (r + s) where
  supp := Fin.append β.supp γ.supp
  comp := Fin.append β.comp γ.comp
  isFormOn := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.append_left] using β.isFormOn j
    · simpa only [Fin.append_right] using γ.isFormOn j

@[simp] lemma zeroSet_append (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) :
    (β.append γ).zeroSet = β.zeroSet ∩ γ.zeroSet := by
  ext x
  simp only [zeroSet, append, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j => by simpa using h (Fin.castAdd s j), fun j => by simpa using h (Fin.natAdd r j)⟩
  · rintro ⟨h₁, h₂⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h₁ j
    · simpa using h₂ j

/-- All coordinate sets are nonempty: the reading of [Mil26] L449 ("multilinear on a subset of coordinates") under
which every multilinear variety contains `0` (`zero_mem_zeroSet`). Components with an empty coordinate set are
constants; they are allowed in the structure so that slices stay mixed-linear maps. -/
def IsHomogeneous (β : MixedLinearMap p G r) : Prop := ∀ j, (β.supp j).Nonempty

lemma zero_mem_zeroSet {β : MixedLinearMap p G r} (hβ : β.IsHomogeneous) : (0 : ∀ i, G i) ∈ β.zeroSet := by
  intro j
  obtain ⟨i, hi⟩ := hβ j
  have h0 := (β.isFormOn j).map_update_zero hi 0
  have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  rwa [e] at h0

/-- [Mil26] L465: the variety `V^{(I)}` defined by the components whose coordinate set lies in `I`, as a set of full
points (it does not depend on the coordinates outside `I`). -/
def subZeroSet (β : MixedLinearMap p G r) (I : Finset ι) : Set (∀ i, G i) :=
  {x | ∀ j, β.supp j ⊆ I → β.comp j x = 0}

lemma zeroSet_subset_subZeroSet (β : MixedLinearMap p G r) (I : Finset ι) : β.zeroSet ⊆ β.subZeroSet I :=
  fun _ hx j _ => hx j

/-- [Mil26] L465: the slice `V_{x_I} = {y_{ι∖I} : (x_I, y_{ι∖I}) ∈ V}`, as a mixed-linear map in the remaining
coordinates (`mem_zeroSet_slice`). -/
def slice (β : MixedLinearMap p G r) (I : Finset ι) (x : ∀ i, G i) : MixedLinearMap p G r where
  supp j := β.supp j \ I
  comp j y := β.comp j (I.piecewise x y)
  isFormOn j := by
    refine ⟨fun y y' h => (β.isFormOn j).1 _ _ fun i hi => ?_, fun i hi y a b => ?_⟩
    · by_cases hiI : i ∈ I
      · simp [Finset.piecewise_eq_of_mem _ _ _ hiI]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hiI]
        exact h i (Finset.mem_sdiff.2 ⟨hi, hiI⟩)
    · have hiI : i ∉ I := (Finset.mem_sdiff.1 hi).2
      simp only [← Finset.update_piecewise_of_notMem I x y hiI]
      exact (β.isFormOn j).2 i (Finset.mem_sdiff.1 hi).1 (I.piecewise x y) a b

lemma mem_zeroSet_slice (β : MixedLinearMap p G r) (I : Finset ι) (x y : ∀ i, G i) :
    y ∈ (β.slice I x).zeroSet ↔ I.piecewise x y ∈ β.zeroSet :=
  Iff.rfl

lemma IsDependent.append {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} {P : Set (Finset ι)}
    (hβ : β.IsDependent P) (hγ : γ.IsDependent P) : (β.append γ).IsDependent P := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

end MixedLinearMap

/-- Slicing preserves multilinearity: if `φ` is multilinear on `{β = 0}`, then the slice map `y ↦ φ(x_I, y_{ι∖I})` is
multilinear on the slice variety in the coordinates outside `I` ([Mil26] L465, slice restriction of maps). -/
lemma IsMultilinearOn.slice {r : ℕ} {β : MixedLinearMap p G r} {φ : (∀ i, G i) → H}
    (hφ : IsMultilinearOn β.zeroSet φ) (I : Finset ι) (x : ∀ i, G i) :
    IsMultilinearOnCoords {i | i ∉ I} (β.slice I x).zeroSet (fun y => φ (I.piecewise x y)) := by
  intro i hi y a b ha hb hab
  have hiI : i ∉ I := hi
  simp only [MixedLinearMap.mem_zeroSet_slice, ← Finset.update_piecewise_of_notMem I x y hiI] at ha hb hab ⊢
  exact hφ i (I.piecewise x y) a b ha hb hab

/-- [Mil26] L452: an MM-`r`-map, a map that is multilinear on a multilinear variety of codimension at most `r`.
Only its values on `dom.zeroSet` carry meaning. -/
structure MMMap (p : ℕ) (G : ι → Type*) [∀ i, AddCommGroup (G i)] (H : Type*) [AddCommGroup H] (r : ℕ) where
  /-- The mixed-linear map defining the domain variety. -/
  dom : MixedLinearMap p G r
  /-- The map; its values outside `dom.zeroSet` are irrelevant. -/
  toFun : (∀ i, G i) → H
  /-- Multilinearity on the domain variety ([Mil26] L447). -/
  isMultilinearOn : IsMultilinearOn dom.zeroSet toFun

end RestrictedAPInverse
