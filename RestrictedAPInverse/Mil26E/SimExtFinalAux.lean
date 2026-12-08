module

public import RestrictedAPInverse.Mil26E.SimExtProp

/-!
# [Mil26] §4: auxiliary API for the simultaneous extension theorem
Building blocks for `sim-ext-final-ver` (iteration over the components of `α`): the zero and form maps
(`zeroML`, `formsML`), the quasirandomness predicate used in the iteration (`QGood`) and the bookkeeping of components
lying in a submodule (`CompsIn`), used to transport quasirandomness to enlarged varieties.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section FinalAux

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The mixed-linear map with `n` zero components on the coordinate set `I`. -/
def zeroML (I : Finset ι) (n : ℕ) : MixedLinearMap p G n where
  supp _ := I
  comp _ := fun _ => 0
  isFormOn _ := ⟨fun _ _ _ => rfl, fun i _ x a b => by simp⟩

/-- The mixed-linear map whose components are the given forms on `I`. -/
def formsML (I : Finset ι) {n : ℕ} (α : Fin n → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l)) :
    MixedLinearMap p G n where
  supp _ := I
  comp := α
  isFormOn := hα

lemma zeroSet_zeroML (I : Finset ι) (n : ℕ) : (zeroML (p := p) (G := G) I n).zeroSet = Set.univ := by
  ext x; simp [MixedLinearMap.zeroSet, zeroML]

lemma zeroSet_formsML (I : Finset ι) {n : ℕ} (α : Fin n → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l)) :
    (formsML I α hα).zeroSet = {x | ∀ l, α l x = 0} := by
  ext x; simp [MixedLinearMap.zeroSet, formsML]

lemma isHomogeneous_zeroML {I : Finset ι} (hI : I.Nonempty) (n : ℕ) :
    (zeroML (p := p) (G := G) I n).IsHomogeneous := fun _ => hI

lemma isHomogeneous_formsML {I : Finset ι} (hI : I.Nonempty) {n : ℕ} (α : Fin n → (∀ i, G i) → ZMod p)
    (hα : ∀ l, IsFormOn p I (α l)) : (formsML I α hα).IsHomogeneous := fun _ => hI

lemma subZeroSet_append_final {r s : ℕ} (B : MixedLinearMap p G r) (C : MixedLinearMap p G s) (J : Finset ι)
    (x : ∀ i, G i) : x ∈ (B.append C).subZeroSet J ↔ x ∈ B.subZeroSet J ∧ x ∈ C.subZeroSet J := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simpa [MixedLinearMap.append] using h (Fin.castAdd s j) (by simpa [MixedLinearMap.append] using hj)
    · simpa [MixedLinearMap.append] using h (Fin.natAdd r j) (by simpa [MixedLinearMap.append] using hj)
  · rintro ⟨h1, h2⟩ j
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · simpa [MixedLinearMap.append] using h1 j (by simpa [MixedLinearMap.append] using hj)
    · simpa [MixedLinearMap.append] using h2 j (by simpa [MixedLinearMap.append] using hj)

lemma mem_subZeroSet_forms {I J : Finset ι} (hIJ : Disjoint I J) (hI : I.Nonempty) {n : ℕ}
    (α : Fin n → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l)) (x : ∀ i, G i) :
    x ∈ (formsML I α hα).subZeroSet J := by
  intro j hj
  exfalso
  obtain ⟨i, hi⟩ := hI
  exact Finset.disjoint_left.1 hIJ hi (hj hi)

lemma mem_subZeroSet_zeroML {I J : Finset ι} {n : ℕ} (x : ∀ i, G i) :
    x ∈ (zeroML (p := p) (G := G) I n).subZeroSet J := fun _ _ => rfl

/-- The quasirandomness used by the iteration: every combination of `α, β` with a nonzero `α`-part and every `f` of the
space `T` give a small bias. -/
def QGood (p : ℕ) (η : ℝ) {r₁ r₂ : ℕ} (α : Fin r₁ → (∀ i, G i) → ZMod p) (β : Fin r₂ → (∀ i, G i) → ZMod p)
    (T : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) : Prop :=
  ∀ μ₁ : Fin r₁ → ZMod p, μ₁ ≠ 0 → ∀ μ₂ : Fin r₂ → ZMod p, ∀ f ∈ T,
    ‖𝔼 x, ep p ((∑ l, μ₁ l * α l x) + (∑ l, μ₂ l * β l x) + f x)‖ < η

/-- Components lie in a submodule. -/
def CompsIn {s : ℕ} (S : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) (B : MixedLinearMap p G s) : Prop :=
  ∀ j, B.comp j ∈ S

lemma compsIn_append {r s : ℕ} {S : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {B : MixedLinearMap p G r}
    {C : MixedLinearMap p G s} (hB : CompsIn S B) (hC : CompsIn S C) : CompsIn S (B.append C) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hB j
  · simpa [MixedLinearMap.append] using hC j

lemma compsIn_slice_append {r s : ℕ} {S : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {B : MixedLinearMap p G r}
    {C : MixedLinearMap p G s} {J : Finset ι} {x : ∀ i, G i} (hB : CompsIn S (B.slice J x))
    (hC : CompsIn S (C.slice J x)) : CompsIn S ((B.append C).slice J x) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append, MixedLinearMap.slice] using hB j
  · simpa [MixedLinearMap.append, MixedLinearMap.slice] using hC j

lemma compsIn_pairMap {s : ℕ} {S : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {B : MixedLinearMap p G s} {d : ι}
    {a b : G d} (ha : CompsIn S (B.slice {d} (Function.update 0 d a)))
    (hb : CompsIn S (B.slice {d} (Function.update 0 d b))) : CompsIn S (pairMap B d a b) :=
  compsIn_append ha hb

lemma compsIn_zeroML {S : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} (I : Finset ι) (n : ℕ) (J : Finset ι)
    (x : ∀ i, G i) : CompsIn S ((zeroML (p := p) (G := G) I n).slice J x) := fun _ => S.zero_mem

lemma compsIn_forms {S : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {I : Finset ι} {d : ι} (hd : d ∉ I) {n : ℕ}
    (α : Fin n → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l)) (x : ∀ i, G i)
    (h : ∀ l, α l ∈ S) : CompsIn S ((formsML I α hα).slice {d} x) := by
  intro l
  have : ((formsML I α hα).slice {d} x).comp l = α l := by
    funext y
    refine (hα l).1 _ _ fun i hi => ?_
    have hid : i ≠ d := fun h => hd (h ▸ hi)
    show ({d} : Finset ι).piecewise x y i = y i
    simp [Finset.piecewise, hid]
  rw [this]; exact h l

end FinalAux

end RestrictedAPInverse.Mil26E
