module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import RestrictedAP.Proof.PolynomialInverseTheorem

/-!
# Frozen: `RestrictedAP.polynomial_inverse_theorem`

The statement as proposed for the revision of December 17, 2026, for the author's approval; it is
the only declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Polynomial inverse theorem** (hexagon 2612.01742, Theorem 1.1, lines 57-67 of its source).
Let `s ≥ 3` and let `p > s - 1` be prime. There are `0 < c ≤ 1` and `C ≥ 0` such that, for every
`n`, every `1`-bounded `f : 𝔽_pⁿ → ℂ` and every `0 < δ ≤ 1` with `‖f‖_{U^s} ≥ δ`, some classical
polynomial `P` of total degree at most `s - 1` has `|𝔼ₓ f(x) e_p(-P(x))| ≥ c δ^C`. -/
theorem polynomial_inverse_theorem (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
          ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ s - 1 ∧
            c * δ ^ C ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x P)‖ :=
  by exact RestrictedAP.Proof.polynomial_inverse_theorem

end RestrictedAP
