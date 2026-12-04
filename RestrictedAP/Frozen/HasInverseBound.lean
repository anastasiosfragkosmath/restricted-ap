module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Ep
public import RestrictedAP.Frozen.GowersNorm

/-!
# Frozen: `RestrictedAP.HasInverseBound`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- `I` is a *dimension-independent inverse bound* for the `U^s` norm over `𝔽_p`
(lines 1380-1384, and Corollary 3.5): every `1`-bounded `h` on every `𝔽_p^m` with `m ≥ 1` and
`‖h‖_{U^s} > t`, where `0 < t ≤ 1`, has correlation at least `I(t)` with a classical polynomial
phase of degree at most `s - 1`, that is
`|𝔼_{u ∈ 𝔽_p^m} h(u) e_p(-P(u))| ≥ I(t)` for some polynomial `P` over `𝔽_p` of total degree
at most `s - 1`. -/
def HasInverseBound (p s : ℕ) [NeZero p] (I : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ h : (Fin m → ZMod p) → ℂ, (∀ u, ‖h u‖ ≤ 1) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t < gowersNorm s h →
      ∃ P : MvPolynomial (Fin m) (ZMod p), P.totalDegree ≤ s - 1 ∧
        I t ≤ ‖𝔼 u, h u * ep p (-MvPolynomial.eval u P)‖

end RestrictedAP
