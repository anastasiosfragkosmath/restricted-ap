module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.IsCombDirections`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The directions `v_1, …, v_h ∈ 𝔽_p^n` of an *affine combinatorial embedding*
(Definition 4.1, lines 995-1003): each `v_j` lies in `{0,1}^n` and is nonzero, and the supports of
distinct `v_j` are disjoint. -/
def IsCombDirections {p n h : ℕ} (v : Fin h → Fin n → ZMod p) : Prop :=
  (∀ j i, v j i = 0 ∨ v j i = 1) ∧ (∀ j, v j ≠ 0) ∧
    ∀ j j', j ≠ j' → ∀ i, v j i = 0 ∨ v j' i = 0

end RestrictedAP
