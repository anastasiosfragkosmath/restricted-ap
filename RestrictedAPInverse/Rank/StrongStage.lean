module

public import RestrictedAPInverse.Rank.SplitPoints

/-!
# The data of the induction on up-sets
`Stage α E 𝓕 n m` is the conclusion of `LukaRank.strongInverseInductionStep` ([LukaRank] L394-L397), phrased for the full
form `α` (`α(x) = A(x') · x_k`) instead of `A`: there are `≤ n` forms `ρ_i` on `∅ ≠ J_i ⊆ E` with points `y_i`, and `≤ m` forms
`β_u` on `∅ ≠ I_u ⊆ E`, `I_u ∉ 𝓕`, such that `α - ∑ ρ_i(x) α(J_i.piecewise y_i x)` vanishes on `{β = 0}`. (In terms of
`A`, `A^𝓕(x) = A(x) - ∑ ρ_i(x_{J_i}) A(y_i, x_{rest})`; the last coordinate `x_k` is carried along in `α`, and `α` is additive in
it.) `E = [k-1]` is the set of the first `k` coordinates.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Stage

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- `sbias` of a form on `J` does not depend on the base point of the slab. -/
lemma sbias_base {J : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p J f) (a b : ∀ i, G i) :
    sbias p J a f = sbias p J b f := by
  unfold sbias
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hmem : ∀ (a b : ∀ i, G i), ∀ x ∈ slab J a, J.piecewise x b ∈ slab J b := fun a b x _ =>
    mem_slab.2 fun i hi => by simp [Finset.piecewise_eq_of_notMem _ _ _ hi]
  have hinv : ∀ (a b : ∀ i, G i), ∀ x ∈ slab J a, J.piecewise (J.piecewise x b) a = x := by
    intro a b x hx
    funext i
    by_cases hi : i ∈ J
    · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hi, mem_slab.1 hx i hi]
  have hc : (slab J a).card = (slab J b).card :=
    Finset.card_nbij' (fun x => J.piecewise x b) (fun x => J.piecewise x a) (fun x hx => hmem a b x hx)
      (fun x hx => hmem b a x hx) (fun x hx => hinv a b x hx) (fun x hx => hinv b a x hx)
  have hs : ∑ x ∈ slab J a, ep p (f x) = ∑ x ∈ slab J b, ep p (f x) :=
    Finset.sum_nbij' (fun x => J.piecewise x b) (fun x => J.piecewise x a) (fun x hx => hmem a b x hx)
      (fun x hx => hmem b a x hx) (fun x hx => hinv a b x hx) (fun x hx => hinv b a x hx) (fun x hx => by
        have : f (J.piecewise x b) = f x := hf.1 _ _ fun i hi => by simp [Finset.piecewise_eq_of_mem _ _ _ hi]
        rw [this])
  rw [hs, hc]

/-- The form `x ↦ ρ(x) α(J.piecewise y x)` is a form on all of `G_ι` when `ρ` is a form on `J`. -/
lemma isFormOn_term {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α) {J : Finset ι}
    {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p J ρ) (y : ∀ i, G i) :
    IsFormOn p Finset.univ (fun x => ρ x * α (J.piecewise y x)) := by
  have h1 := isFormOn_piecewise_right hα J y
  have h2 := isFormOn_mul_disjoint (I := J) (I' := Finset.univ \ J) Finset.disjoint_sdiff hρ h1
  rwa [Finset.union_sdiff_of_subset (Finset.subset_univ J)] at h2

/-- `A'` of a stage is a form on `G_ι`. -/
lemma isFormOn_reduced {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α) {ν : Type} [Fintype ν]
    (J : ν → Finset ι) (ρ : ν → (∀ i, G i) → ZMod p) (hρ : ∀ i, IsFormOn p (J i) (ρ i)) (y : ν → ∀ i, G i) :
    IsFormOn p Finset.univ (fun x => α x - ∑ i, ρ i x * α ((J i).piecewise (y i) x)) :=
  isFormOn_sub hα (isFormOn_sum _ _ fun i _ => isFormOn_term hα (hρ i) (y i))

/-- The data of the induction at the up-set `𝓕` ([LukaRank] L394-L397); see the module docstring. -/
def Stage (α : (∀ i, G i) → ZMod p) (E : Finset ι) (𝓕 : Finset (Finset ι)) (n m : ℕ) : Prop :=
  ∃ (ν κ : Type) (_ : Fintype ν) (_ : Fintype κ), Fintype.card ν ≤ n ∧ Fintype.card κ ≤ m ∧
    ∃ (J : ν → Finset ι) (ρ : ν → (∀ i, G i) → ZMod p) (y : ν → ∀ i, G i) (I : κ → Finset ι)
      (β : κ → (∀ i, G i) → ZMod p),
      (∀ i, (J i).Nonempty ∧ J i ⊆ E ∧ IsFormOn p (J i) (ρ i)) ∧
      (∀ u, (I u).Nonempty ∧ I u ⊆ E ∧ I u ∉ 𝓕 ∧ IsFormOn p (I u) (β u)) ∧
      ∀ x, (∀ u, β u x = 0) → α x - ∑ i, ρ i x * α ((J i).piecewise (y i) x) = 0

end Stage

end RestrictedAPInverse.Rank
