module

public import RestrictedAPInverse.Mil26F.Basic
public import RestrictedAPInverse.Rank.Basic
public import Mathlib.Data.Finset.Option

/-!
# [Mil26] Phase 2 (`changecategorystep`): the extra coordinate `G_{k+1} = H`

In the proof of `changecategorystep` ([Mil26] L1378: "we write `G_{k+1}` for `H`") the maps `φ_x : G_{[k]} → H` are replaced by
the multilinear forms `φ̃_x(y_{[k]}, h) = φ_x(y_{[k]}) · h` on `G_{[k]} × H`. This file gives the vocabulary:

* `ExtSp G H : Option ι → Type`, the family `G_{[k]}` with `H` at `none`; `extPt y h` is the point `(y, h)` and `restrExt` its
  `G_{[k]}`-part (`extEquiv` is the product decomposition);
* `IsFormOnD p J γ`: `γ(y_J, h)` is a form of the coordinates `J ⊆ [k]` and of `h` (the printed `γ(y_{[k+1] ∖ I})` with
  `J = [k] ∖ I`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Ext

variable {ι : Type} [DecidableEq ι] (G : ι → Type) (H : Type)

/-- The family `G_{[k]}` together with the extra coordinate `H = G_{k+1}` (`none`). -/
@[reducible] def ExtSp : Option ι → Type
  | none => H
  | some i => G i

variable {G H}

instance instExtSpAddCommGroup [∀ i, AddCommGroup (G i)] [AddCommGroup H] (o : Option ι) :
    AddCommGroup (ExtSp G H o) :=
  match o with
  | none => inferInstanceAs (AddCommGroup H)
  | some i => inferInstanceAs (AddCommGroup (G i))

instance instExtSpModule {p : ℕ} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [AddCommGroup H]
    [Module (ZMod p) H] (o : Option ι) : Module (ZMod p) (ExtSp G H o) :=
  match o with
  | none => inferInstanceAs (Module (ZMod p) H)
  | some i => inferInstanceAs (Module (ZMod p) (G i))

instance instExtSpFintype [∀ i, Fintype (G i)] [Fintype H] (o : Option ι) : Fintype (ExtSp G H o) :=
  match o with
  | none => inferInstanceAs (Fintype H)
  | some i => inferInstanceAs (Fintype (G i))

/-- The point `(y, h)` of the product `G_{[k]} × H`, as a point of the product over `Option ι`. -/
def extPt (y : ∀ i, G i) (h : H) : ∀ o, ExtSp G H o :=
  fun o => match o with
  | none => h
  | some i => y i

/-- The `G_{[k]}`-part of a point of the product over `Option ι`. -/
def restrExt (z : ∀ o, ExtSp G H o) : ∀ i, G i := fun i => z (some i)

@[simp] lemma extPt_none (y : ∀ i, G i) (h : H) : extPt y h none = h := rfl
@[simp] lemma extPt_some (y : ∀ i, G i) (h : H) (i : ι) : extPt y h (some i) = y i := rfl
@[simp] lemma restrExt_apply (z : ∀ o, ExtSp G H o) (i : ι) : restrExt z i = z (some i) := rfl

lemma extPt_restrExt (z : ∀ o, ExtSp G H o) : extPt (restrExt z) (z none) = z := by
  funext o
  cases o <;> rfl

@[simp] lemma restrExt_extPt (y : ∀ i, G i) (h : H) : restrExt (extPt y h) = y := rfl

/-- `G_{[k]} × H` as the product over `Option ι`. -/
def extEquiv : (H × ∀ i, G i) ≃ ∀ o, ExtSp G H o where
  toFun q := extPt q.2 q.1
  invFun z := (z none, restrExt z)
  left_inv _ := rfl
  right_inv z := extPt_restrExt z

lemma extPt_update_some (y : ∀ i, G i) (h : H) (i : ι) (a : G i) :
    extPt (Function.update y i a) h = Function.update (extPt y h) (some i) a := by
  funext o
  cases o with
  | none => simp
  | some j =>
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (fun h' => hj (Option.some.inj h'))]

lemma extPt_update_none (y : ∀ i, G i) (h h' : H) :
    extPt y h' = Function.update (extPt y h) none h' := by
  funext o
  cases o with
  | none => simp
  | some j => simp

lemma restrExt_update_some (z : ∀ o, ExtSp G H o) (i : ι) (a : G i) :
    restrExt (Function.update z (some i) a) = Function.update (restrExt z) i a := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, Function.update_of_ne (fun h' => hj (Option.some.inj h'))]

lemma restrExt_update_none (z : ∀ o, ExtSp G H o) (a : H) :
    restrExt (Function.update z none a) = restrExt z := by
  funext j
  simp

lemma update_none_eq (z : ∀ o, ExtSp G H o) (a : H) :
    Function.update z none a = extPt (restrExt z) a := by
  rw [extPt_update_none (restrExt z) (z none) a, extPt_restrExt]

lemma update_some_eq (z : ∀ o, ExtSp G H o) (i : ι) (a : G i) :
    Function.update z (some i) a = extPt (Function.update (restrExt z) i a) (z none) := by
  rw [extPt_update_some, extPt_restrExt]

end Ext

section Forms

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

/-- A form `γ(y_J, h)` of the coordinates `J ⊆ [k]` and of the extra coordinate `h ∈ H = G_{k+1}`: it depends only on the
coordinates of `J` and on `h`, and is additive in each of them (the printed `γ(y_{[k+1] ∖ I})`, `J = [k] ∖ I`). -/
def IsFormOnD (p : ℕ) (J : Finset ι) (f : (∀ i, G i) → H → ZMod p) : Prop :=
  (∀ y y' : ∀ i, G i, (∀ i ∈ J, y i = y' i) → ∀ h, f y h = f y' h) ∧
    (∀ i ∈ J, ∀ (y : ∀ i, G i) (a b : G i) (h : H),
      f (Function.update y i (a + b)) h = f (Function.update y i a) h + f (Function.update y i b) h) ∧
    ∀ (y : ∀ i, G i) (h h' : H), f y (h + h') = f y h + f y h'

/-- A form on `I ⊆ [k]` (a function of `y` alone) is a form on the product over `Option ι` (coordinate set `I` mapped by
`some`). -/
lemma isFormOn_ext_of_form {I : Finset ι} {β : (∀ i, G i) → ZMod p} (hβ : IsFormOn p I β) :
    IsFormOn p (I.image Option.some) (fun z : ∀ o, ExtSp G H o => β (restrExt z)) := by
  refine ⟨fun x y h => hβ.1 _ _ fun i hi => ?_, fun o ho x a b => ?_⟩
  · exact h (some i) (Finset.mem_image.2 ⟨i, hi, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ho
    show β (restrExt (Function.update x (some i) (a + b))) = β (restrExt (Function.update x (some i) a)) +
      β (restrExt (Function.update x (some i) b))
    rw [restrExt_update_some, restrExt_update_some, restrExt_update_some]
    exact hβ.2 i hi _ a b

/-- Fixing `h`, a form `γ(y_J, h)` is a form on `J`. -/
lemma IsFormOnD.fix_h {J : Finset ι} {f : (∀ i, G i) → H → ZMod p} (hf : IsFormOnD p J f) (h : H) :
    IsFormOn p J (fun y => f y h) :=
  ⟨fun y y' hy => hf.1 y y' hy h, fun i hi y a b => hf.2.1 i hi y a b h⟩

/-- Slicing a form `γ(y_J, h)`: fixing `y` outside `S`, `z ↦ γ(S.piecewise z a, h)` is a form on `J ∩ S`. -/
lemma IsFormOnD.slice_left {J : Finset ι} {f : (∀ i, G i) → H → ZMod p} (hf : IsFormOnD p J f) (S : Finset ι)
    (a : ∀ i, G i) (h : H) : IsFormOn p (J ∩ S) (fun x => f (S.piecewise x a) h) := by
  refine ⟨fun x x' hx => hf.1 _ _ (fun i hi => ?_) h, fun i hi x u v => ?_⟩
  · by_cases hiS : i ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hiS]
      exact hx i (Finset.mem_inter.2 ⟨hi, hiS⟩)
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hiS]
  · have hiJ : i ∈ J := (Finset.mem_inter.1 hi).1
    have hiS : i ∈ S := (Finset.mem_inter.1 hi).2
    simp only [← Finset.update_piecewise_of_mem S x a hiS]
    exact hf.2.1 i hiJ _ u v h

end Forms

end RestrictedAPInverse.Mil26F
