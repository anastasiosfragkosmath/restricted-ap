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
import RestrictedAP.Proof.KAPBoundTower

/-!
# Frozen: `RestrictedAP.restricted_kap_bound_tower`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Fixed-height fallback (table row 4; Remark 7.2 `rem:other-rows`, lines 2206-2210;
Proposition 6.6).** Let `p` be prime, `4 ≤ k ≤ p`, and suppose a fixed-height tower inverse
theorem for `U^{k-1}` (`eq:external-tower-inverse`, lines 2130-2138; Gowers–Milićević, Theorem 8)
holds: `I(t)^{-1} ≤ exp^{(h)}(C₀ t^{-C₀})` with a fixed `h ≥ 1`. Then there are `C` and `c > 0`
with `r_{p,k}(n) ≤ C (log^{(h+2)} n)^{-c}` for all sufficiently large `n`. -/
theorem restricted_kap_bound_tower (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k) (hkp : k ≤ p)
    (h : ℕ) (hh : 1 ≤ h) (C₀ : ℝ)
    (hinv : HasInverseBound p (k - 1) fun t => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_tower

end RestrictedAP
