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
import RestrictedAP.Proof.KAPBoundQuasipoly

/-!
# Frozen: `RestrictedAP.restricted_kap_bound_quasipoly`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Theorem 1.2 (all lengths, `thm:main-general`, lines 112-123).** Let `p` be prime,
`4 ≤ k ≤ p`, and suppose the quasipolynomial `U^{k-1}` inverse theorem
(`eq:external-quasipolynomial-inverse`, lines 1968-1975; Milićević 2026, Theorem 2) holds with
exponent `A ≥ 1` and constant `C₀`: correlation at least `exp[-C₀ (log(2/t))^A]` with a classical
polynomial phase of degree at most `k - 2`, in every dimension. Then there are `C, c > 0` with
`r_{p,k}(n) ≤ C exp[-c (log log log n)^{1/A}]` for all sufficiently large `n`.

The external theorem enters only through the hypothesis `hinv`, as in the source (lines 125-129,
2462-2466). -/
theorem restricted_kap_bound_quasipoly (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (A C₀ : ℝ) (hA : 1 ≤ A)
    (hinv : HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_quasipoly

end RestrictedAP
