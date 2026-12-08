module

public import RestrictedAPInverse.Mil26F.Basic
public import RestrictedAPInverse.Multilinear.Variety
public import RestrictedAPInverse.Mil26F.ApplyPass

/-!
# [Mil26] §8: the displays `PET:eqn3` and `PET:eqn4`

Displays (arXiv:2609.33733v2/multihom2.tex): `PET:eqn3` (L2008) is `PetEqn3`, `PET:eqn4` (L2014) is
`PetEqn4`. (`PET:eqn1`, `PET:eqn2` are `PetEqn1`, `PetEqn2` in `ApplyPass.lean`.) Displays are realised as predicates (one
point `x` at a time, the source quantifies over `x`), so that `combine-equalities` can take them as hypotheses.

Conventions: tuples are indexed from `0` and alternating sums are `altSum`/`altMap` of `Basic.lean`; the zero set of a
difference with an MM-map is taken inside the domain of the MM-map.

`PetEqn4` follows the repaired form : the slices at the `y_i` are `tailSlice β (y_i)`, the slice of the
variety `{β = 0} ⊆ G_{[0,k]}` at `y_i ∈ G_0` *without* the components that involve only the coordinate `0`, because the `y_i ∈ X₃`
need not lie in `(U⁽⁴⁾)^{({0})}` (else the slice is empty and the printed display is vacuous). `tailSlice` is always
homogeneous when `k ≥ 1` (`tailSlice_isHomogeneous`), and for `z ∈ (U⁽⁴⁾)^{({0})}` its zero set is the slice
`U_z` (`mem_tailSlice_zeroSet_iff`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace RestrictedAPInverse.Mil26F

section Slice

variable {p : ℕ} {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {r : ℕ}

open Classical in
/-- The slice at the first coordinate, as a mixed-linear map on `G_{[k]}`, *without* the components that involve only the
coordinate `0` (the variety `V'_z` of the repaired Phase 4 conclusion): component `j` is
`w ↦ β_j(z, w)` if its coordinate set meets `[k]`, and the zero form otherwise. -/
def tailSlice (β : MixedLinearMap p G r) (z : G 0) : MixedLinearMap p (fun i : Fin k => G i.succ) r where
  supp j := if ∃ i : Fin k, i.succ ∈ β.supp j then Finset.univ.filter (fun i : Fin k => i.succ ∈ β.supp j)
    else Finset.univ
  comp j w := if ∃ i : Fin k, i.succ ∈ β.supp j then β.comp j (Fin.cons z w) else 0
  isFormOn j := by
    by_cases h : ∃ i : Fin k, i.succ ∈ β.supp j
    · simp only [h, ite_true]
      refine ⟨fun x y hxy => (β.isFormOn j).1 _ _ fun i hi => ?_, fun i hi x a b => ?_⟩
      · refine Fin.cases ?_ (fun l hl => ?_) i hi
        · simp
        · simpa using hxy l (by simpa using hl)
      · have hi' : i.succ ∈ β.supp j := by simpa using hi
        show β.comp j (Fin.cons z (Function.update x i (a + b))) =
          β.comp j (Fin.cons z (Function.update x i a)) + β.comp j (Fin.cons z (Function.update x i b))
        rw [Fin.cons_update, Fin.cons_update, Fin.cons_update]
        exact (β.isFormOn j).2 i.succ hi' _ a b
    · simp only [h, ite_false]
      exact ⟨fun _ _ _ => rfl, fun i _ x a b => by simp⟩

lemma tailSlice_isHomogeneous (hk : 1 ≤ k) (β : MixedLinearMap p G r) (z : G 0) :
    (tailSlice (k := k) β z).IsHomogeneous := by
  intro j
  by_cases h : ∃ i : Fin k, i.succ ∈ β.supp j
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    have h' : ∃ i : Fin k, i.succ ∈ β.supp j := ⟨i, hi⟩
    simp [tailSlice, h', hi]
  · have : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    simpa [tailSlice, h] using this

open Classical in
/-- For `z` in the projection variety `V^{({0})}`, the zero set of `tailSlice` is the slice `{w : (z, w) ∈ V}`. -/
lemma mem_tailSlice_zeroSet_iff (β : MixedLinearMap p G r) (z : G 0)
    (hz : (Fin.cons z 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1)))) (w : ∀ i : Fin k, G i.succ) :
    w ∈ (tailSlice β z).zeroSet ↔ (Fin.cons z w : ∀ i, G i) ∈ β.zeroSet := by
  constructor
  · intro h j
    by_cases hj : ∃ i : Fin k, i.succ ∈ β.supp j
    · have := h j
      simpa [tailSlice, hj] using this
    · have hsub : β.supp j ⊆ {0} := by
        intro i hi
        refine Fin.cases ?_ (fun l hl => absurd ⟨l, hl⟩ hj) i hi
        · simp
      have e : β.comp j (Fin.cons z w) = β.comp j (Fin.cons z 0) := by
        refine (β.isFormOn j).1 _ _ fun i hi => ?_
        have h0 : i = 0 := by simpa using hsub hi
        subst h0
        simp
      rw [e]
      exact hz j hsub
  · intro h j
    by_cases hj : ∃ i : Fin k, i.succ ∈ β.supp j
    · simpa [tailSlice, hj] using h j
    · simp [tailSlice, hj]

end Slice

section PET

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]
  [Module (ZMod p) G₀] {s : ℕ}

open Classical in
/-- **The display `PET:eqn3`** ([Mil26] L2008): for `x ∈ X₃` there are at least `exp(-s₃)|U₁|^{2d-1}` tuples `y_{[2d]}` in `U₁`
with `∑ (-1)^i y_i = x` (indices from `0`, `altSum`) and `|Z(φ⁽³⁾_x - ∑ (-1)^i φ⁽¹⁾_{y_i})| ≥ c₃ |G_{[k]}|`, the zero set being
taken in the domain of the MM-`s₃`-map `φ⁽³⁾_x`. This is the display for one `x`; the source quantifies over `x ∈ X₃`. -/
def PetEqn3 (dd : ℕ) (c3 s3 : ℝ) (U1 : Submodule (ZMod p) G₀)
    (φ1 : G₀ → (∀ i, G i) → H) (φ3 : G₀ → MMMap p G H s) (x : G₀) : Prop :=
  Real.exp (-s3) * (Nat.card U1 : ℝ) ^ (2 * dd - 1) ≤
    ((Finset.univ.filter fun y : Fin (2 * dd) → G₀ => (∀ i, y i ∈ U1) ∧ altSum y = x ∧
      c3 * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun w : ∀ i, G i =>
        w ∈ (φ3 x).dom.zeroSet ∧ (φ3 x).toFun w - altMap φ1 y w = 0).card : ℝ)).card : ℝ)

end PET

section PET4

variable {p : ℕ} {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type}
  [AddCommGroup H] {r s : ℕ}

open Classical in
/-- **The display `PET:eqn4`** ([Mil26] L2014), in the repaired form: for `x ∈ (U⁽⁴⁾)^{({0})}`, at least
`exp(-s₄)|G_0|^{15}` tuples `y_{[16]}` in `X₃` with `∑ (-1)^i y_i = x` and `Ψ_x = ∑ (-1)^i φ⁽³⁾_{y_i}` on
`U^{[k]} ∩ U_x ∩ ∩_i U_{y_i}`, where the slices at the `y_i` are `tailSlice` (the components involving only the coordinate `0`
are dropped, since `y_i` need not lie in `(U⁽⁴⁾)^{({0})}`) and the identity is read inside the domains of the `φ⁽³⁾_{y_i}`.
`β` is the homogeneous mixed-linear map of the variety `U⁽⁴⁾ ⊆ G_{[0,k]}` (`r` components). The hypothesis
`x ∈ (U⁽⁴⁾)^{({0})}` is `Fin.cons x 0 ∈ β.subZeroSet {0}`; the display is for one such `x`. -/
def PetEqn4 (s4 : ℝ) (β : MixedLinearMap p G r) (Ψ : (∀ i, G i) → H) (X3 : Finset (G 0))
    (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s) (x : G 0) : Prop :=
  Real.exp (-s4) * (Fintype.card (G 0) : ℝ) ^ 15 ≤
    ((Finset.univ.filter fun y : Fin 16 → G 0 => (∀ j, y j ∈ X3) ∧ altSum y = x ∧
      ∀ w : ∀ i : Fin k, G i.succ, w ∈ (tailSlice β x).zeroSet →
        (∀ j, w ∈ (tailSlice β (y j)).zeroSet ∧ w ∈ (φ3 (y j)).dom.zeroSet) →
          Ψ (Fin.cons x w) = altMap (fun z w => (φ3 z).toFun w) y w).card : ℝ)

end PET4

end RestrictedAPInverse.Mil26F
