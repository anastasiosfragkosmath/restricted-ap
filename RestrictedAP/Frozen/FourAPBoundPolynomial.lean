module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.RestrictedAPDensity
public import RestrictedAP.Frozen.HasInverseBound
import RestrictedAP.Proof.FourAPBoundPolynomial

/-!
# Frozen: `RestrictedAP.restricted_four_ap_bound_polynomial`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Sharper four-term bound (table row 3; Remark 7.2 `rem:other-rows`, lines 2203-2205;
Corollary 6.4).** Let `p ≥ 5` be prime and suppose a polynomial `U^3` inverse theorem
(Gowers–Green–Manners–Tao, Corollary 1.2, lines 1951-1962) holds in the form
`I_{p,3}(t) = c min{t, 1/2}^B` with `c > 0`, `B ≥ 0`. Then
`r_{p,4}(n) ≤ C_p (log log n)^{-1/(31 + 4B)}` for all sufficiently large `n`. -/
theorem restricted_four_ap_bound_polynomial (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p) (c B : ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hinv : HasInverseBound p 3 fun t => c * min t (1 / 2) ^ B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) :=
  by exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial

end RestrictedAP
