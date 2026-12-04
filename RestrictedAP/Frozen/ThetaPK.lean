module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.TauK
public import RestrictedAP.Frozen.QP

/-!
# Frozen: `RestrictedAP.thetaPK`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The retention `θ_{p,k} = τ_k q_p^s` with `s = k - 1` (line 223). -/
def thetaPK (p k : ℕ) : ℝ :=
  tauK k * qP p ^ (k - 1)

end RestrictedAP
