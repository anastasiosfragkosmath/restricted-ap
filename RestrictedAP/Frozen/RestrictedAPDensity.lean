module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.IsRestrictedAPFree

/-!
# Frozen: `RestrictedAP.restrictedAPDensity`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

open Classical in
/-- `r_{p,k}(n)` (line 102): the largest density `|A| / p^n` of a restricted-`k`-AP-free set
`A ⊆ 𝔽_p^n`. The maximum of `|A|` over the (finite, nonempty: `∅` is free) family of free sets
is taken with `Finset.sup`. -/
def restrictedAPDensity (p k n : ℕ) [NeZero p] : ℝ :=
  ((((Finset.univ : Finset (Finset (Fin n → ZMod p))).filter
      (IsRestrictedAPFree p k n)).sup Finset.card : ℕ) : ℝ) / (p : ℝ) ^ n

end RestrictedAP
