module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import RestrictedAP.Proof.KAPBoundQuasipolyUnconditional

/-!
# Frozen: `RestrictedAP.restricted_kap_bound_quasipoly_unconditional`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Theorem 1.2, unconditional** (`thm:main-general`, lines 112-123). Let `p` be prime and
`4 ≤ k ≤ p`. There are an exponent `A ≥ 1` (that of Milićević's quasipolynomial `U^{k-1}` inverse
theorem, now proved) and `C, c > 0` with `r_{p,k}(n) ≤ C exp[-c (log log log n)^{1/A}]` for all
sufficiently large `n`. -/
theorem restricted_kap_bound_quasipoly_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_quasipoly_unconditional

end RestrictedAP
