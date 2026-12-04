module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.gowersCubeAvg`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The defining average of `‖f‖_{U^s}^{2^s}` on a finite abelian group `G` (lines 194-201):
`𝔼_{x, h_1, …, h_s ∈ G} ∏_{ω ∈ {0,1}^s} 𝒞^{|ω|} f(x + ω·h)`, with `ω·h = ∑_j ω_j h_j`,
`|ω| = ∑_j ω_j` and `𝒞` complex conjugation. -/
def gowersCubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Fin 2,
    (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (x + ∑ j, (ω j : ℕ) • h j))

end RestrictedAP
