module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.partitionConst`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The constant `c_{p,R,d} = 2^{-∑_{j=1}^d 1/(j-1)!} (pR)^{-∑_{j=1}^d 1/j!}` of Theorem 4.5
(lines 1236-1239). -/
def partitionConst (p R d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / ((j - 1).factorial : ℝ)) *
    ((p : ℝ) * R) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ))

end RestrictedAP
