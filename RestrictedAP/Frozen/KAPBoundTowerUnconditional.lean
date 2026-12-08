module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import RestrictedAP.Proof.KAPBoundTowerUnconditional

/-!
# Frozen: `RestrictedAP.restricted_kap_bound_tower_unconditional`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Fixed-height bound, unconditional** (table row 4; Remark 7.2, lines 2206-2210). Let `p` be
prime, `4 ≤ k ≤ p` and `h ≥ 1`. There are `C` and `c > 0` with `r_{p,k}(n) ≤ C (log^{(h+2)} n)^{-c}`
for all sufficiently large `n`. (It follows from the unconditional Theorem 1.2; the tower inverse
theorem of Gowers–Milićević is not needed.) -/
theorem restricted_kap_bound_tower_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_tower_unconditional

end RestrictedAP
