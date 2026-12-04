module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.RestrictedAPDensity
import RestrictedAP.Proof.ThreeAPBound

/-!
# Frozen: `RestrictedAP.restricted_three_ap_bound`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Theorem 1.1 (three-term bound, `thm:main-k3`, lines 104-110).** For every prime `p ≥ 3`
there is a constant `C_p` such that `r_{p,3}(n) ≤ C_p (log n)^{-1/17}` for all `n ≥ 2`. -/
theorem restricted_three_ap_bound (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) :=
  by exact RestrictedAP.Proof.restricted_three_ap_bound

end RestrictedAP
