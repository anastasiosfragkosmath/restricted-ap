module

public import RestrictedAPInverse.Extension.ZeCancel3

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 4: the grid closure `hD`
`GridData`: on the nine points `{x, z', u} × {y, w, v}` (in the coordinates `c1, c2`) `ρ` takes the values
`1, 0, 0 / 0, 1, 0 / 0, 0, 1` and every `β_j` vanishes. `hD_of_grid`: then every pair of combinations
`(a_x x + a_z z' + a_u u, b_x y + b_z w + b_u v)` with `a_x b_x + a_z b_z + a_u b_u = 0` lies in `D = {pt2 ∈ B⁰}`: the form `ρ`
is bilinear in `(c1, c2)` so its value is the diagonal sum; a component `β_j` is either bilinear, linear or constant in
`(c1, c2)` and vanishes on the grid.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

section Grid

variable {S : Finset ι} {f : (∀ i, G i) → ZMod p}

lemma form_lin3 (hf : IsFormOn p S f) {c : ι} (hc : c ∈ S) (P : ∀ i, G i) (a1 a2 a3 : ZMod p) (X1 X2 X3 : G c) :
    f (Function.update P c (a1 • X1 + a2 • X2 + a3 • X3)) =
      a1 * f (Function.update P c X1) + a2 * f (Function.update P c X2) + a3 * f (Function.update P c X3) := by
  rw [hf.2 c hc P (a1 • X1 + a2 • X2) (a3 • X3), hf.2 c hc P (a1 • X1) (a2 • X2),
    hf.map_update_smul hc P a1 X1, hf.map_update_smul hc P a2 X2, hf.map_update_smul hc P a3 X3]

lemma pt2_lin1 (hf : IsFormOn p S f) {c1 c2 : ι} (hc : c1 ≠ c2) (hc1 : c1 ∈ S) (W : ∀ i, G i)
    (a1 a2 a3 : ZMod p) (X1 X2 X3 : G c1) (Y : G c2) :
    f (pt2 W c1 c2 (a1 • X1 + a2 • X2 + a3 • X3) Y) =
      a1 * f (pt2 W c1 c2 X1 Y) + a2 * f (pt2 W c1 c2 X2 Y) + a3 * f (pt2 W c1 c2 X3 Y) := by
  simp only [pt2_comm W hc]
  exact form_lin3 hf hc1 _ a1 a2 a3 X1 X2 X3

lemma pt2_lin2 (hf : IsFormOn p S f) {c1 c2 : ι} (hc2 : c2 ∈ S) (W : ∀ i, G i) (X : G c1)
    (b1 b2 b3 : ZMod p) (Y1 Y2 Y3 : G c2) :
    f (pt2 W c1 c2 X (b1 • Y1 + b2 • Y2 + b3 • Y3)) =
      b1 * f (pt2 W c1 c2 X Y1) + b2 * f (pt2 W c1 c2 X Y2) + b3 * f (pt2 W c1 c2 X Y3) :=
  form_lin3 hf hc2 (Function.update W c1 X) b1 b2 b3 Y1 Y2 Y3

lemma pt2_const1 (hf : IsFormOn p S f) {c1 c2 : ι} (hc : c1 ≠ c2) (hc1 : c1 ∉ S) (W : ∀ i, G i)
    (X X' : G c1) (Y : G c2) : f (pt2 W c1 c2 X Y) = f (pt2 W c1 c2 X' Y) := by
  simp only [pt2_comm W hc]
  rw [isFormOn_update_notMem hf hc1, isFormOn_update_notMem hf hc1]

lemma pt2_const2 (hf : IsFormOn p S f) {c1 c2 : ι} (hc2 : c2 ∉ S) (W : ∀ i, G i)
    (X : G c1) (Y Y' : G c2) : f (pt2 W c1 c2 X Y) = f (pt2 W c1 c2 X Y') := by
  unfold pt2
  rw [isFormOn_update_notMem hf hc2, isFormOn_update_notMem hf hc2]

/-- A form that vanishes on the grid vanishes on all grid combinations. -/
lemma form_comb_zero (hf : IsFormOn p S f) {c1 c2 : ι} (hc : c1 ≠ c2) (W : ∀ i, G i) (x z' u : G c1)
    (y w v : G c2)
    (hg : ∀ X ∈ ({x, z', u} : Set (G c1)), ∀ Y ∈ ({y, w, v} : Set (G c2)), f (pt2 W c1 c2 X Y) = 0)
    (ax az au bx bz bu : ZMod p) :
    f (pt2 W c1 c2 (ax • x + az • z' + au • u) (bx • y + bz • w + bu • v)) = 0 := by
  have h2 : ∀ X ∈ ({x, z', u} : Set (G c1)), f (pt2 W c1 c2 X (bx • y + bz • w + bu • v)) = 0 := by
    intro X hX
    by_cases hc2 : c2 ∈ S
    · rw [pt2_lin2 hf hc2 W X bx bz bu y w v, hg X hX y (by simp), hg X hX w (by simp), hg X hX v (by simp)]
      ring
    · rw [pt2_const2 hf hc2 W X _ y]; exact hg X hX y (by simp)
  by_cases hc1 : c1 ∈ S
  · rw [pt2_lin1 hf hc hc1 W ax az au x z' u, h2 x (by simp), h2 z' (by simp), h2 u (by simp)]
    ring
  · rw [pt2_const1 hf hc hc1 W _ x]; exact h2 x (by simp)

end Grid

/-- The values on the nine grid points. -/
structure GridData (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) (W : ∀ i, G i) (c1 c2 : ι)
    (x z' u : G c1) (y w v : G c2) : Prop where
  r11 : ρ (pt2 W c1 c2 x y) = 1
  r12 : ρ (pt2 W c1 c2 x w) = 0
  r13 : ρ (pt2 W c1 c2 x v) = 0
  r21 : ρ (pt2 W c1 c2 z' y) = 0
  r22 : ρ (pt2 W c1 c2 z' w) = 1
  r23 : ρ (pt2 W c1 c2 z' v) = 0
  r31 : ρ (pt2 W c1 c2 u y) = 0
  r32 : ρ (pt2 W c1 c2 u w) = 0
  r33 : ρ (pt2 W c1 c2 u v) = 1
  hb : ∀ j, ∀ X ∈ ({x, z', u} : Set (G c1)), ∀ Y ∈ ({y, w, v} : Set (G c2)), β.comp j (pt2 W c1 c2 X Y) = 0

/-- **The grid closure** (amended `splittingEqnLemma`, hypothesis `hD`): with the nine grid values of `GridData`, every
combination `(a_x x + a_z z' + a_u u, b_x y + b_z w + b_u v)` with `a_x b_x + a_z b_z + a_u b_u = 0` lies in `D`. -/
lemma hD_of_grid (hρ : IsFormOn p Finset.univ ρ) {W : ∀ i, G i} {c1 c2 : ι} (hc : c1 ≠ c2) {x z' u : G c1}
    {y w v : G c2} (hg : GridData ρ β W c1 c2 x z' u y w v) :
    ∀ ax az au bx bz bu : ZMod p, ax * bx + az * bz + au * bu = 0 →
      (ax • x + az • z' + au • u, bx • y + bz • w + bu • v) ∈ Dset ρ β W c1 c2 := by
  intro ax az au bx bz bu hsum
  refine ⟨fun j => form_comb_zero (β.isFormOn j) hc W x z' u y w v (hg.hb j) ax az au bx bz bu, ?_⟩
  show ρ (pt2 W c1 c2 (ax • x + az • z' + au • u) (bx • y + bz • w + bu • v)) = 0
  rw [pt2_lin1 hρ hc (Finset.mem_univ _) W ax az au x z' u, pt2_lin2 hρ (Finset.mem_univ _) W x bx bz bu y w v,
    pt2_lin2 hρ (Finset.mem_univ _) W z' bx bz bu y w v, pt2_lin2 hρ (Finset.mem_univ _) W u bx bz bu y w v,
    hg.r11, hg.r12, hg.r13, hg.r21, hg.r22, hg.r23, hg.r31, hg.r32, hg.r33]
  linear_combination hsum

end RestrictedAPInverse.Extension
