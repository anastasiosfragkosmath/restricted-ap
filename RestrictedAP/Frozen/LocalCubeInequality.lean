module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.StepAlphabet
public import RestrictedAP.Frozen.FaceGowersMass
public import RestrictedAP.Frozen.ProgressionAvg
public import RestrictedAP.Frozen.ThetaPK
import RestrictedAP.Proof.LocalCubeInequality

/-!
# Frozen: `RestrictedAP.local_cube_inequality`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Theorem 3.1 (general local cube inequality, `thm:general-local-cube`, lines 605-615).**
Let `p` be prime and `3 ≤ k ≤ p`, `s = k - 1`, `M = 2^s`. For every specified index
`i ∈ {0, …, s}` and all `1`-bounded `f_0, …, f_s : 𝔽_p^n → ℂ`,
`|Λ_{k,n}(f_0, …, f_s)|^M ≤ 𝔼_{S ∼ Bern(θ_{p,k})} 𝔼_{z ∈ 𝔽_p^{S̄}} ‖(f_i)_{S,z}‖_{U^s(𝔽_p^S)}^M`.
-/
theorem local_cube_inequality (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p)
    (n : ℕ) (i : Fin k) (f : Fin k → (Fin n → ZMod p) → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1) :
    ‖progressionAvg p k n (stepAlphabet p k) f‖ ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (f i) :=
  by exact RestrictedAP.Proof.local_cube_inequality

end RestrictedAP
