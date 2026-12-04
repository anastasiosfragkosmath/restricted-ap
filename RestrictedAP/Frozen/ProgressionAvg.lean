module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.progressionAvg`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The multilinear progression average with step alphabet `D`,
`𝔼_{x ∈ 𝔽_p^n} 𝔼_{d ∈ D^n} ∏_{j=0}^{k-1} f_j(x + j d)`, with `x` and `d` independent and uniform
(line 598; lines 2291 and 2399 for a general alphabet). -/
def progressionAvg (p k n : ℕ) [NeZero p] (D : Finset (ZMod p))
    (f : Fin k → (Fin n → ZMod p) → ℂ) : ℂ :=
  𝔼 x : Fin n → ZMod p, 𝔼 d ∈ Fintype.piFinset (fun _ : Fin n => D),
    ∏ j : Fin k, f j (x + ((j : ℕ) : ZMod p) • d)

end RestrictedAP
