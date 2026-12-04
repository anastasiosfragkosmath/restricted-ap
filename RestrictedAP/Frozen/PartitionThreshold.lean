module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.partitionThreshold`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The threshold `N_{p,R,d}` of Theorem 4.5 (lines 1240-1244): `N_{p,R,0} = 1` and
`N_{p,R,d} = pR · (max {2(d+1), N_{p,R,d-1} + d + 1})^d` for `d ≥ 1`. -/
def partitionThreshold (p R : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => p * R * (max (2 * (d + 2)) (partitionThreshold p R d + (d + 2))) ^ (d + 1)

end RestrictedAP
