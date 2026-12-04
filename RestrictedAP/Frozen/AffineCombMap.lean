module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.affineCombMap`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The map `φ(t) = a + ∑_j t_j v_j` of Definition 4.1 (lines 995-1003). When
`IsCombDirections v` holds it is an *affine combinatorial embedding* `𝔽_p^h → 𝔽_p^n`, and its
image is an *affine combinatorial subspace* of dimension `h`. -/
def affineCombMap {p n h : ℕ} (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (t : Fin h → ZMod p) : Fin n → ZMod p :=
  a + ∑ j, t j • v j

end RestrictedAP
