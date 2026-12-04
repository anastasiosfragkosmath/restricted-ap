module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.bernoulliMaskExpect`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The expectation `𝔼_{S ∼ Bern(θ)} F(S)` over a Bernoulli mask of retention `θ` on `[n]`
(lines 214-216): each element is included independently with probability `θ`, so `S` has
probability `θ^{|S|} (1-θ)^{n-|S|}`. -/
def bernoulliMaskExpect (n : ℕ) (θ : ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), θ ^ S.card * (1 - θ) ^ (n - S.card) * F S

end RestrictedAP
