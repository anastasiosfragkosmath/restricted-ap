module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.GowersCubeAvg

/-!
# Frozen: `RestrictedAP.gowersNorm`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The Gowers norm `‖f‖_{U^s} = (‖f‖_{U^s}^{2^s})^{1/2^s}` (lines 194-204). The source notes
that the defining average `gowersCubeAvg s f` is a nonnegative real number for `s ≥ 1`
(Lemma 2.1), so it equals its complex modulus, which is used here; this is proved in
`RestrictedAP.gowersCubeAvg_eq_ofReal`. On the trivial group (an empty face) this is `|f(0)|`,
the source's convention (lines 205-207). The value at `s = 0` (`|𝔼 f|`) is outside the source,
which defines the norm for `s ≥ 2` (and `s = 1`); no statement uses `s ≤ 1`. -/
def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖gowersCubeAvg s f‖ ^ ((1 : ℝ) / 2 ^ s)

end RestrictedAP
