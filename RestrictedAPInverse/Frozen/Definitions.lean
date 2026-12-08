module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen definitions

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse

/-- `e_p(t) = exp(2πi t / p)` for `t ∈ 𝔽_p`, computed with the lift `t.val ∈ {0, …, p-1}`. -/
def ep (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℂ) / (p : ℂ)))

/-- The defining average of `‖f‖_{U^s}^{2^s}` on a finite abelian group `G`:
`𝔼_{x, h_1, …, h_s ∈ G} ∏_{ω ∈ {0,1}^s} 𝒞^{|ω|} f(x + ω·h)`. -/
def gowersCubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Fin 2,
    (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (x + ∑ j, (ω j : ℕ) • h j))

/-- The Gowers norm `‖f‖_{U^s} = (‖f‖_{U^s}^{2^s})^{1/2^s}`. -/
def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖gowersCubeAvg s f‖ ^ ((1 : ℝ) / 2 ^ s)

end RestrictedAPInverse
