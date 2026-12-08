module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAPInverse.Frozen.Definitions
import RestrictedAPInverse.Proof.U3InverseOdd

/-!
# Frozen: `RestrictedAPInverse.u3_inverse_odd`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse

/-- **Gowers–Green–Manners–Tao, Corollary 1.2** (the `U³(𝔽_pⁿ)` inverse theorem in odd
characteristic). There are absolute constants `c, C > 0` such that for every odd prime `p`, every
`n`, every `1`-bounded `f : 𝔽_pⁿ → ℂ` and every `0 < η ≤ 1/2` with `‖f‖_{U³} ≥ η`, some
polynomial `φ` over `𝔽_p` of total degree at most `2` satisfies
`|𝔼_{x ∈ 𝔽_pⁿ} f(x) e_p(-φ(x))| ≥ c η^{C p³}`. -/
theorem u3_inverse_odd :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → η ≤ gowersNorm 3 f →
            ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 2 ∧
              c * η ^ (C * (p : ℝ) ^ 3) ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x φ)‖ :=
  by exact RestrictedAPInverse.Proof.u3_inverse_odd

end RestrictedAPInverse
