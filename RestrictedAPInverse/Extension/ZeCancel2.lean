module

public import RestrictedAPInverse.Extension.ZeCancel1
public import RestrictedAPInverse.Extension.Splitting

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 2: the splitting lemma on `θ(a, b) = φ(pt a b)`
`pt2 W c1 c2 a b` is the point `W` with the coordinates `c1, c2` replaced by `a, b`; `θ a b = φ(pt2 W c1 c2 a b)` on
`D = {(a, b) : pt2 a b ∈ B⁰}`. `splitData_of_hD` shows that `θ` is additive and homogeneous in each variable on `D`
(`SplitData`, the abstract-domain form of the splitting lemma) once the grid closure `hD` is known.
`split_abstract` is the computation of the printed proof (L492-L506), with `eqSplitOrth` applied at `l = δ`; its
conclusion `Θ_δ = Ψ`, with `Ψ` independent of `δ`, gives `theta_invariance`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H}

/-- The point `W` with the coordinates `c1, c2` replaced by `a, b`. -/
def pt2 (W : ∀ i, G i) (c1 c2 : ι) (a : G c1) (b : G c2) : ∀ i, G i :=
  Function.update (Function.update W c1 a) c2 b

lemma pt2_comm (W : ∀ i, G i) {c1 c2 : ι} (hc : c1 ≠ c2) (a : G c1) (b : G c2) :
    pt2 W c1 c2 a b = Function.update (Function.update W c2 b) c1 a :=
  Function.update_comm hc _ _ _

/-- The pairs `(a, b)` with `pt2 W c1 c2 a b ∈ B⁰`. -/
def Dset (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) (W : ∀ i, G i) (c1 c2 : ι) :
    Set (G c1 × G c2) :=
  {q | pt2 W c1 c2 q.1 q.2 ∈ B0 ρ β}

/-- `θ a b = φ(pt2 a b)`. -/
def theta (φ : (∀ i, G i) → H) (W : ∀ i, G i) (c1 c2 : ι) (a : G c1) (b : G c2) : H :=
  φ (pt2 W c1 c2 a b)

/-- `θ` is additive and homogeneous in each variable on `D`; with the grid closure this is `SplitData`. -/
lemma splitData_of_hD (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {W : ∀ i, G i} {c1 c2 : ι}
    (hc : c1 ≠ c2) (x z u : G c1) (y w v : G c2)
    (hD : ∀ ax az au bx bz bu : ZMod p, ax * bx + az * bz + au * bu = 0 →
      (ax • x + az • z + au • u, bx • y + bz • w + bu • v) ∈ Dset ρ β W c1 c2) :
    SplitData p (Dset ρ β W c1 c2) (theta φ W c1 c2) x z u y w v where
  hadd₁ := by
    intro a a' b hab ha'b hsum
    have h := hφ c1 (Function.update W c2 b) a a' (by rw [← pt2_comm W hc]; exact hab)
      (by rw [← pt2_comm W hc]; exact ha'b) (by rw [← pt2_comm W hc]; exact hsum)
    simp only [theta, pt2_comm W hc]
    exact h
  hadd₂ := by
    intro a b b' hab hab' hsum
    exact hφ c2 (Function.update W c1 a) b b' hab hab' hsum
  hhom₁ := by
    intro c a b hab
    have hx : pt2 W c1 c2 a b ∈ B0 ρ β := hab
    have h := isMultilinearOn_map_update_smul hφ (B0_closed hρ β) hx c1 c
    have e1 : (pt2 W c1 c2 a b) c1 = a := by simp [pt2, Function.update_of_ne hc]
    have e2 : Function.update (pt2 W c1 c2 a b) c1 (c • a) = pt2 W c1 c2 (c • a) b := by
      rw [pt2_comm W hc, pt2_comm W hc]; simp
    rw [e1, e2] at h
    exact h
  hhom₂ := by
    intro c a b hab
    have hx : pt2 W c1 c2 a b ∈ B0 ρ β := hab
    have h := isMultilinearOn_map_update_smul hφ (B0_closed hρ β) hx c2 c
    have e1 : (pt2 W c1 c2 a b) c2 = b := by simp [pt2]
    have e2 : Function.update (pt2 W c1 c2 a b) c2 (c • b) = pt2 W c1 c2 a (c • b) := by
      simp [pt2]
    rw [e1, e2] at h
    exact h
  hD := hD

/-- The computation of the printed proof of `zeCancelation` (L492-L506): for `l ≠ 0` and `l' = l⁻¹`,
`φ(x - l z, y + l' w) - l φ(-z, y) - l' φ(x, w) = Ψ`, where `Ψ = φ(x-u, y+v) - φ(z-u, w+v) - φ(x, v) + φ(u, y) + φ(z, v) - φ(u, w)`
does not depend on `l`. The hypotheses of `SplitData` are used through `eqSplitOrth` (at `l`) and the homogeneity in each
variable. -/
lemma split_abstract {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
    {D : Set (X × Y)} {θ : X → Y → H} {x z u : X} {y w v : Y} (h : SplitData p D θ x z u y w v) {l : ZMod p}
    (hl : l ≠ 0) :
    θ (x - l • z) (y + l⁻¹ • w) - l • θ (-z) y - l⁻¹ • θ x w =
      θ (x - u) (y + v) - θ (z - u) (w + v) - θ x v + θ u y + θ z v - θ u w := by
  have hA := eqSplitOrth h l
  have hmem1 : (x - l • z, l • y + w) ∈ D := by
    have := h.hD 1 (-l) 0 l 1 0 (by ring)
    convert this using 2 <;> module
  have hmem2 : (-z, y) ∈ D := by
    have := h.hD 0 (-1) 0 1 0 0 (by ring)
    convert this using 2 <;> module
  have hh2 := h.hhom₂ l⁻¹ _ _ hmem1
  have e : l⁻¹ • (l • y + w) = y + l⁻¹ • w := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul, add_comm]
  rw [e] at hh2
  have hz := h.hhom₁ (-1) (-z) y hmem2
  rw [neg_smul, one_smul, neg_neg] at hz
  rw [hh2, hA, hz]
  match_scalars <;> field_simp <;> ring

/-- The expression `θ(z + l E1, z' + l⁻¹ E2) - l θ(E1, z') - l⁻¹ θ(z, E2)` does not depend on `l ≠ 0`. -/
lemma theta_invariance {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
    {D : Set (X × Y)} {θ : X → Y → H} {x z u : X} {y w v : Y} (h : SplitData p D θ x z u y w v) {l : ZMod p}
    (hl : l ≠ 0) :
    θ (x - l • z) (y + l⁻¹ • w) - l • θ (-z) y - l⁻¹ • θ x w =
      θ (x - (1 : ZMod p) • z) (y + (1 : ZMod p)⁻¹ • w) - (1 : ZMod p) • θ (-z) y - (1 : ZMod p)⁻¹ • θ x w := by
  rw [split_abstract h hl, split_abstract h (one_ne_zero : (1 : ZMod p) ≠ 0)]

end RestrictedAPInverse.Extension
