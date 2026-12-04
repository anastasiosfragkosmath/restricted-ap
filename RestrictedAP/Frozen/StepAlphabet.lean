module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.stepAlphabet`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The step alphabet `D_k = {0, 1, …, k-1} ⊆ 𝔽_p` (line 88), as the image of the natural
numbers `0, …, k-1` in `ZMod p`. -/
def stepAlphabet (p k : ℕ) : Finset (ZMod p) :=
  (Finset.range k).image fun a : ℕ => (a : ZMod p)

end RestrictedAP
