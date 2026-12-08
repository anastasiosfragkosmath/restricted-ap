module

public import RestrictedAPInverse.Multilinear.Variety
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Real.Basic

/-!
# [Mil26] §4: display `agreeing-triangles-cond`

The agreement condition (arXiv:2609.33733v2/multihom2.tex L1041, display `agreeing-triangles-cond`) in the hypotheses of
`Mil26.linsystextns`: a hypothesis display, stated as a `Prop` (`AgreeingPair`, the display; `AgreeingPairs`, its use
"for `c|G_0|²` pairs in `X`", read as "at least `c|G_0|²` ordered pairs `(a, b) ∈ X × X`").
-/

@[expose] public noncomputable section

open Finset

namespace RestrictedAPInverse.Mil26E

section Agreeing

variable {ι : Type*} {G : ι → Type*} {G₀ : Type*} {H : Type*}

/-- **`Mil26.eq.agreeing-triangles-cond`** (L1041): `φ_a = φ_b` on `W ∩ V_a ∩ V_b`, for the maps `φ_a : W ∩ V_a → H` (given
as maps on all of `G_{[k]}`, only their values on `W ∩ V_a` carry meaning). -/
def AgreeingPair (W : Set (∀ i, G i)) (V : G₀ → Set (∀ i, G i)) (φ : G₀ → (∀ i, G i) → H) (a b : G₀) : Prop :=
  ∀ x, x ∈ W → x ∈ V a → x ∈ V b → φ a x = φ b x

lemma AgreeingPair.symm {W : Set (∀ i, G i)} {V : G₀ → Set (∀ i, G i)} {φ : G₀ → (∀ i, G i) → H} {a b : G₀}
    (h : AgreeingPair W V φ a b) : AgreeingPair W V φ b a :=
  fun x hW hb ha => (h x hW ha hb).symm

open Classical in
/-- The hypothesis of `Mil26.linsystextns` on the agreement: at least `c|G_0|²` pairs `(a, b) ∈ X × X` satisfy
`AgreeingPair`. -/
def AgreeingPairs [Fintype G₀] (X : Finset G₀) (c : ℝ) (W : Set (∀ i, G i)) (V : G₀ → Set (∀ i, G i))
    (φ : G₀ → (∀ i, G i) → H) : Prop :=
  c * (Fintype.card G₀ : ℝ) ^ 2 ≤ ((X ×ˢ X).filter fun q : G₀ × G₀ => AgreeingPair W V φ q.1 q.2).card

end Agreeing

end RestrictedAPInverse.Mil26E
