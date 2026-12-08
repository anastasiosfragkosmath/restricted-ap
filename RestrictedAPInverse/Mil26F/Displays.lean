module

public import RestrictedAPInverse.Mil26F.Basic
public import RestrictedAPInverse.Multilinear.Rank

/-!
# [Mil26] sections 5-6: displays realised as predicates

Displays (arXiv:2609.33733v2/multihom2.tex):

* `eq:biasedsystemeqn` (L1451-L1453): `BiasedSystemHyp`;
* `eq:diraddquadsmultbogaux` (L1476-L1478): `DirAddQuadsBound`;
* `eq:functionalrespcon-br2` (L1825): `FunctionalRespCon`.

A display has no proof; it is realised as the proposition it displays, so that the statements using it can take it as a
hypothesis. `bias` is complex-valued (`Multilinear.Rank`); for a multilinear form it is a nonnegative real, and the inequality
`≥ c` is read on its real part, as for `arank`. Systems of forms are functions `G₀ → G_{[k]} → F_p`; the restricted form
`θ^{(i)}_x` is `θ^{(i)} x`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26F

open Finset

section Bias

variable {p : ℕ} {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] {ι : Type*} [DecidableEq ι] [Fintype ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **The display `eq:biasedsystemeqn`** ([Mil26] L1451-L1453): the bias hypothesis of `biasedsystemmm`. For at least
`c|G₀|³` triples `(x, y, a)`, the additive quadruple `(x + a, x, y + a, y)` lies in `X₁ × X₂ × X₃ × X₄` and
`bias(α¹_{x+a} + α²_x + α³_{y+a} + α⁴_y + θ¹_x + θ²_y + θ³_a + γ) ≥ c`. -/
def BiasedSystemHyp (p : ℕ) (c : ℝ) (X₁ X₂ X₃ X₄ : Finset G₀)
    (α₁ α₂ α₃ α₄ θ₁ θ₂ θ₃ : G₀ → (∀ i, G i) → ZMod p) (γ : (∀ i, G i) → ZMod p) : Prop :=
  c * (Fintype.card G₀ : ℝ) ^ 3 ≤
    ((Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
      (t.1 + t.2.2 ∈ X₁ ∧ t.1 ∈ X₂ ∧ t.2.1 + t.2.2 ∈ X₃ ∧ t.2.1 ∈ X₄) ∧
        c ≤ (bias p fun z : ∀ i, G i =>
          α₁ (t.1 + t.2.2) z + α₂ t.1 z + α₃ (t.2.1 + t.2.2) z + α₄ t.2.1 z +
            θ₁ t.1 z + θ₂ t.2.1 z + θ₃ t.2.2 z + γ z).re).card : ℝ)

open Classical in
/-- **The display `eq:diraddquadsmultbogaux`** ([Mil26] L1476-L1478): the single-family biased quadruple inequality
`c⁸ ≤ 𝔼_{x,y,a} 1_X(x+a) 1_X(x) 1_X(y+a) 1_X(y) · bias(α_{x+a} + α_x + α_{y+a} + α_y)` (all signs `+` and `X₁` four times, as
printed; the right-hand side is read on its real part). -/
def DirAddQuadsBound (p : ℕ) (c : ℝ) (X : Finset G₀) (α : G₀ → (∀ i, G i) → ZMod p) : Prop :=
  c ^ 8 ≤ (𝔼 t : G₀ × G₀ × G₀,
    if t.1 + t.2.2 ∈ X ∧ t.1 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧ t.2.1 ∈ X then
      bias p (fun z : ∀ i, G i => α (t.1 + t.2.2) z + α t.1 z + α (t.2.1 + t.2.2) z + α t.2.1 z)
    else 0).re

end Bias

section Resp

variable {p : ℕ} {G₀ : Type*} [AddCommGroup G₀] {ι : Type*} [DecidableEq ι] [Fintype ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

/-- **The display `eq:functionalrespcon-br2`** ([Mil26] L1825): for a system `(φ_x : V_x → H)` of MM-`r`-maps, a multilinear
variety `W` (`W.zeroSet`) and a map `ψ_j`, the tuple `x_{[n]}` satisfies `(∑ (-1)^i φ_{x_i} - ψ_j)|_{W ∩ V_{x_1} ∩ … ∩ V_{x_n}} = 0`.
The printed hypothesis is: for every additive `8d`-tuple in `X` this holds for some `j ∈ [m]`. -/
def FunctionalRespCon {r t : ℕ} (W : MixedLinearMap p G t) (φ : G₀ → MMMap p G H r) (ψ : (∀ i, G i) → H)
    {n : ℕ} (x : Fin n → G₀) : Prop :=
  ∀ y : ∀ i, G i, y ∈ W.zeroSet → (∀ i : Fin n, y ∈ (φ (x i)).dom.zeroSet) →
    ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • (φ (x i)).toFun y - ψ y = 0

end Resp

end RestrictedAPInverse.Mil26F
