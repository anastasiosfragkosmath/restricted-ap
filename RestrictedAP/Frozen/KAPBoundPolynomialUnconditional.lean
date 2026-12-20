module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import RestrictedAP.Proof.KAPBoundPolynomialUnconditional

/-!
# Frozen: `RestrictedAP.restricted_kap_bound_polynomial_unconditional`

The statement as proposed for the revision of December 17, 2026, for the author's approval; it is
the only declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Theorem 1.2 of the revision of December 17, 2026, rows `4 ≤ k ≤ p`** (`thm:main`, lines
111-131 of the revision). Let `p` be prime and `4 ≤ k ≤ p`. There are `B ≥ 0` (the exponent
`C_{p,k-1}` of the polynomial `U^{k-1}` inverse theorem of hexagon 2612.01742, proved in this
repository) and `C` with `r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}` for all sufficiently large `n`,
where `K = k (2^{k-1} + B)`. -/
theorem restricted_kap_bound_polynomial_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / ((k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B) - 1))) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_polynomial_unconditional

end RestrictedAP
