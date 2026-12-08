module

public import RestrictedAPInverse.Rank.Transport

/-!
# Forms: products, substitution of points, scaling
Tools for the strong-inverse induction step of [LukaRank] L394-L488.

* `isFormOn_mul_disjoint`: a form on `I` times a form on a disjoint `I'` is a form on `I ∪ I'`;
* `isFormOn_piecewise_right`: for a form `f` on `I` and a point `y`, `x ↦ f(S.piecewise y x)` is a form on `I ∖ S`
  (the substitution `β(y_{S ∩ I}, x_{I ∖ S})` of [LukaRank] L430);
* `isFormOn_piecewise_left`: `x ↦ f(S.piecewise x a)` is a form on `I ∩ S` (the restriction of a form to the slab `G_S`);
* `IsFormOn.map_update_sub`: additivity in the form `f(a - b) = f(a) - f(b)` ([LukaRank] L453).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Forms2

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

lemma isFormOn_mul_disjoint {I I' : Finset ι} (hd : Disjoint I I') {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) (hg : IsFormOn p I' g) : IsFormOn p (I ∪ I') (fun x => f x * g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · beta_reduce
    rw [hf.1 x y fun i hi => h i (Finset.mem_union_left _ hi), hg.1 x y fun i hi => h i (Finset.mem_union_right _ hi)]
  · beta_reduce
    rcases Finset.mem_union.1 hi with hiI | hiI'
    · have hiI'' : i ∉ I' := fun h => Finset.disjoint_left.1 hd hiI h
      rw [hf.2 i hiI, isFormOn_update_notMem hg hiI'', isFormOn_update_notMem hg hiI'', isFormOn_update_notMem hg hiI'']
      ring
    · have hiI'' : i ∉ I := fun h => Finset.disjoint_left.1 hd h hiI'
      rw [hg.2 i hiI', isFormOn_update_notMem hf hiI'', isFormOn_update_notMem hf hiI'', isFormOn_update_notMem hf hiI'']
      ring

lemma isFormOn_piecewise_right {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (S : Finset ι)
    (y : ∀ i, G i) : IsFormOn p (I \ S) (fun x => f (S.piecewise y x)) := by
  refine ⟨fun x x' h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
  · by_cases hiS : i ∈ S
    · simp [Finset.piecewise_eq_of_mem _ _ _ hiS]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hiS]
      exact h i (Finset.mem_sdiff.2 ⟨hi, hiS⟩)
  · have hiI : i ∈ I := (Finset.mem_sdiff.1 hi).1
    have hiS : i ∉ S := (Finset.mem_sdiff.1 hi).2
    simp only [← Finset.update_piecewise_of_notMem S y x hiS]
    exact hf.2 i hiI _ a b

lemma isFormOn_piecewise_left {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (S : Finset ι)
    (a : ∀ i, G i) : IsFormOn p (I ∩ S) (fun x => f (S.piecewise x a)) := by
  refine ⟨fun x x' h => hf.1 _ _ fun i hi => ?_, fun i hi x u v => ?_⟩
  · by_cases hiS : i ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hiS]
      exact h i (Finset.mem_inter.2 ⟨hi, hiS⟩)
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hiS]
  · have hiI : i ∈ I := (Finset.mem_inter.1 hi).1
    have hiS : i ∈ S := (Finset.mem_inter.1 hi).2
    simp only [← Finset.update_piecewise_of_mem S x a hiS]
    exact hf.2 i hiI _ u v

lemma IsFormOn.map_update_sub {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I)
    (x : ∀ j, G j) (a b : G i) :
    f (Function.update x i (a - b)) = f (Function.update x i a) - f (Function.update x i b) := by
  have h := hf.2 i hi x (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma isFormOn_sub_form {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (hg : IsFormOn p I g) :
    IsFormOn p I (fun x => f x - g x) := isFormOn_sub hf hg

end Forms2

end RestrictedAPInverse.Rank
