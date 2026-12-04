module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.StepAlphabet

/-!
# Frozen: `RestrictedAP.IsRestrictedAPFree`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- A set `A ⊆ 𝔽_p^n` is *restricted-`k`-AP-free* (lines 100-101) if it contains no nontrivial
restricted progression `x, x + d, …, x + (k-1)d` with `x ∈ 𝔽_p^n`, `d ∈ D_k^n` (every coordinate
of `d` in `D_k`) and `d ≠ 0`. -/
def IsRestrictedAPFree (p k n : ℕ) (A : Finset (Fin n → ZMod p)) : Prop :=
  ∀ x d : Fin n → ZMod p, (∀ i, d i ∈ stepAlphabet p k) → d ≠ 0 →
    ¬ ∀ j : Fin k, x + ((j : ℕ) : ZMod p) • d ∈ A

end RestrictedAP
