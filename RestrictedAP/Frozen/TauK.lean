module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.tauK`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- `τ_k = 2^s / (k · binom(s, ⌊s/2⌋))` with `s = k - 1` (line 221). -/
def tauK (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k - 1) / ((k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℝ))

end RestrictedAP
