module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import RestrictedAP.Proof.FourAPBoundPolynomialUnconditional

/-!
# Frozen: `RestrictedAP.restricted_four_ap_bound_polynomial_unconditional`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Sharper four-term bound, unconditional** (table row 3; Remark 7.2, lines 2203-2205). There
is an absolute `B₀ > 0` (from the polynomial `U^3` inverse theorem of Gowers–Green–Manners–Tao,
now proved, with exponent `B = B₀ p³`) such that for every prime `p ≥ 5`,
`r_{p,4}(n) ≤ C_p (log log n)^{-1/(31 + 4 B₀ p³)}` for all sufficiently large `n`. -/
theorem restricted_four_ap_bound_polynomial_unconditional :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p 4 n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * (B₀ * (p : ℝ) ^ 3))) :=
  by exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial_unconditional

end RestrictedAP
