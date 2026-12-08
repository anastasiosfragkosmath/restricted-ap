module

public import RestrictedAPInverse.Multilinear.Variety
public import RestrictedAPInverse.Multilinear.Basic
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card

/-!
# [Mil26] sections 4-8: common vocabulary

Namespace `RestrictedAPInverse.Mil26F` (the namespace `RestrictedAPInverse.Mil26` holds the frozen exports).

* `altSum`, `IsAdditiveTuple`: an additive `2d`-tuple `x_{[2d]}` of [Mil26] L1220-L1221, `∑ (-1)^i x_i = 0`. The tuple is
  indexed by `Fin n` starting at `0`, so the printed sign `(-1)^i` (`i ∈ [2d]`) is `(-1)^(i+1)` here: every statement
  below is invariant under a global sign change, so the convention is immaterial.
* `Mil26.def-c-respected` (`IsCRespected`, [Mil26] L1220-L1222): the tuple is `c`-respected for a system of global
  multilinear maps if `|Z(∑ (-1)^i φ_{x_i})| ≥ c |G_{[k]}|`.
* `Mil26.def-variety-respected` (`IsVarietyRespected`, [Mil26] L1342): the tuple is variety-respected for a system of
  MM-`r`-maps if `∑ (-1)^i φ_{x_i}(y) = 0` for every `y ∈ ∩ V_{x_i}`.

A "system of global multilinear maps" `(φ_x : G_{[k]} → H)_{x ∈ X}` is a function `φ : G_0 → G_{[k]} → H` together with the
hypothesis `IsMultilinearOn Set.univ (φ x)` for `x ∈ X`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26F

open Finset

section Defs

variable {G₀ : Type*} [AddCommGroup G₀] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  {H : Type*} [AddCommGroup H] {p : ℕ}

/-- The alternating sum `∑_i (-1)^i x_i` of a tuple (indices from `0`). -/
def altSum {n : ℕ} (x : Fin n → G₀) : G₀ := ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • x i

/-- [Mil26] L1220-L1221: `x_{[n]}` is an additive tuple, `∑ (-1)^i x_i = 0`. -/
def IsAdditiveTuple {n : ℕ} (x : Fin n → G₀) : Prop := altSum x = 0

/-- The alternating sum of a system of maps at a point: `∑_i (-1)^i φ_{x_i}(y)`. -/
def altMap {n : ℕ} (φ : G₀ → (∀ i, G i) → H) (x : Fin n → G₀) (y : ∀ i, G i) : H :=
  ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • φ (x i) y

open Classical in
/-- **`Mil26.def-c-respected`** ([Mil26] L1220-L1222): the tuple `x_{[n]}` is `c`-respected for the system
`(φ_x : G_{[k]} → H)` of global multilinear maps if `|Z(∑ (-1)^i φ_{x_i})| ≥ c |G_{[k]}|`. -/
def IsCRespected [∀ i, Fintype (G i)] (φ : G₀ → (∀ i, G i) → H) (c : ℝ) {n : ℕ} (x : Fin n → G₀) : Prop :=
  c * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun y => altMap φ x y = 0).card : ℝ)

/-- **`Mil26.def-variety-respected`** ([Mil26] L1342): the additive tuple `x_{[n]}` is variety-respected for the system
`(φ_x : V_x → H)` of MM-`r`-maps if `∑ (-1)^i φ_{x_i}(y) = 0` whenever `y ∈ ∩ V_{x_i}`. -/
def IsVarietyRespected {r : ℕ} (φ : G₀ → MMMap p G H r) {n : ℕ} (x : Fin n → G₀) : Prop :=
  ∀ y : ∀ i, G i, (∀ j : Fin n, y ∈ (φ (x j)).dom.zeroSet) →
    ∑ j : Fin n, ((-1 : ℤ) ^ (j : ℕ)) • (φ (x j)).toFun y = 0

end Defs

end RestrictedAPInverse.Mil26F
