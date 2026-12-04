module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.GowersNorm
public import RestrictedAP.Frozen.FaceRestrict
public import RestrictedAP.Frozen.BernoulliMaskExpect

/-!
# Frozen: `RestrictedAP.faceGowersMass`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The local face mass `𝔼_{S ∼ Bern(θ)} 𝔼_{z ∈ 𝔽_p^{S̄}} ‖f_{S,z}‖_{U^s(𝔽_p^S)}^{2^s}`, the
right side of the local cube inequality (line 610) and of the obstruction (lines 2295-2296). -/
def faceGowersMass (p n s : ℕ) [NeZero p] (θ : ℝ) (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  bernoulliMaskExpect n θ fun S =>
    𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gowersNorm s (faceRestrict S z f) ^ (2 ^ s)

end RestrictedAP
