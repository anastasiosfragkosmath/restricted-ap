module

public import RestrictedAPInverse.Mil26E.SimExtGlueSpec
public import RestrictedAPInverse.Mil26E.SimExtGlueCount

/-!
# [Mil26] §4: set-up for the gluing
* `subMap γ S`: the mixed-linear map with variety `γ.subZeroSet S` (the variety `U^{(I^c)} × G_I` for `S = I^c`);
  `zeroSet_W`: the domain `V ∩ (U^{(I^c)} × G_I)` of the glued map is the variety of `β.append (subMap γ Iᶜ)`;
* `alphaMap`: `{α = 0}` as the variety of a one-component mixed-linear map (`I` nonempty);
* `pairGood_update`: the pair-quasirandomness at a base point does not depend on its `d`-coordinate (this is the
  invariance of the exceptional set of `pair_slices_quasirandom` under the `d`-coordinate used in `glue_count_dir`);
* `vsC_mono`, `isQuasirandomWrt_congr_comp`, `isHomogeneous_append`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Setup

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The mixed-linear map whose components are those of `γ` supported in `S` (the others are replaced by the zero form on
the same coordinate set); its variety is `γ.subZeroSet S` (`[Mil26] L465`, `U^{(S)} × G_{S^c}`). -/
def subMap {r : ℕ} (γ : MixedLinearMap p G r) (S : Finset ι) : MixedLinearMap p G r where
  supp := γ.supp
  comp j := if γ.supp j ⊆ S then γ.comp j else fun _ => 0
  isFormOn j := by
    by_cases h : γ.supp j ⊆ S
    · simp only [h, ite_true]; exact γ.isFormOn j
    · simp only [h, ite_false]
      exact ⟨fun _ _ _ => rfl, fun i _ x a b => by simp⟩

lemma zeroSet_subMap {r : ℕ} (γ : MixedLinearMap p G r) (S : Finset ι) :
    (subMap γ S).zeroSet = γ.subZeroSet S := by
  ext x
  simp only [MixedLinearMap.zeroSet, MixedLinearMap.subZeroSet, Set.mem_ofPred_eq, subMap]
  refine forall_congr' fun j => ?_
  by_cases h : γ.supp j ⊆ S <;> simp [h]

lemma isHomogeneous_subMap {r : ℕ} {γ : MixedLinearMap p G r} (hγ : γ.IsHomogeneous) (S : Finset ι) :
    (subMap γ S).IsHomogeneous := fun j => hγ j

lemma isHomogeneous_append {r s : ℕ} {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s}
    (hβ : β.IsHomogeneous) (hγ : γ.IsHomogeneous) : (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

/-- The one-component mixed-linear map `α` (a form on `I ≠ ∅`). -/
def alphaMap (I : Finset ι) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p I α) : MixedLinearMap p G 1 where
  supp _ := I
  comp _ := α
  isFormOn _ := hα

lemma zeroSet_alphaMap (I : Finset ι) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p I α) :
    (alphaMap I α hα).zeroSet = {x | α x = 0} := by
  ext x
  simp [MixedLinearMap.zeroSet, alphaMap]

lemma isHomogeneous_alphaMap {I : Finset ι} (hI : I.Nonempty) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p I α) :
    (alphaMap I α hα).IsHomogeneous := fun _ => hI

lemma zeroSet_W {r : ℕ} (β γ : MixedLinearMap p G r) (I : Finset ι) :
    (β.append (subMap γ Iᶜ)).zeroSet = β.zeroSet ∩ γ.subZeroSet Iᶜ := by
  rw [MixedLinearMap.zeroSet_append, zeroSet_subMap]

lemma vsC_mono {m n : ℕ} (h : m ≤ n) : vsC m ≤ vsC n := by
  unfold vsC
  have := connC_mono h
  have h1 : 2 * m ^ 2 ≤ 2 * n ^ 2 := by nlinarith
  have h2 : (2 * m ^ 2 + m + 1) * 2 ^ (2 * m + 3) ≤ (2 * n ^ 2 + n + 1) * 2 ^ (2 * n + 3) :=
    Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

/-- Quasirandomness depends on the mixed-linear map only through its components. -/
lemma isQuasirandomWrt_congr_comp {m : ℕ} {α : (∀ i, G i) → ZMod p} {η : ℝ} {B B' : MixedLinearMap p G m}
    (h : ∀ j x, B.comp j x = B'.comp j x) : IsQuasirandomWrt p η α B ↔ IsQuasirandomWrt p η α B' := by
  unfold IsQuasirandomWrt
  simp only [h]

/-- The pair-quasirandomness at a base point does not depend on the `d`-coordinate of the base point (`d ∉ J`). -/
lemma pairGood_update {s : ℕ} (B : MixedLinearMap p G s) (α : (∀ i, G i) → ZMod p) {J : Finset ι} {d : ι}
    (hd : d ∉ J) (θ : ℝ) (y : ∀ i, G i) (t : G d) (a b : G d) :
    IsQuasirandomWrt p θ (fun z => α (J.piecewise (Function.update y d t) z))
        ((pairMap B d a b).slice J (Function.update y d t)) ↔
      IsQuasirandomWrt p θ (fun z => α (J.piecewise y z)) ((pairMap B d a b).slice J y) := by
  have hpw : ∀ z, J.piecewise (Function.update y d t) z = J.piecewise y z := by
    intro z
    funext i
    by_cases hi : i ∈ J
    · have : i ≠ d := fun h => hd (h ▸ hi)
      simp [Finset.piecewise_eq_of_mem _ _ _ hi, Function.update_of_ne this]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]
  have e1 : (fun z => α (J.piecewise (Function.update y d t) z)) = fun z => α (J.piecewise y z) := by
    funext z; rw [hpw z]
  rw [e1]
  exact isQuasirandomWrt_congr_comp fun j x => by simp only [MixedLinearMap.slice, hpw]

end Setup

end RestrictedAPInverse.Mil26E
