module

public import RestrictedAPInverse.Frozen.Definitions
import RestrictedAPInverse.Proof.UkInverseQuasipolyLeFive

/-!
# Frozen: `RestrictedAPInverse.uk_inverse_quasipoly_le_five`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: Milićević, arXiv 2609.33733v2, `arXiv:2609.33733v2/multihom2.tex` L265-267 (Theorem
`inverseUniformityMain`), restricted to `k ≤ 5`, with the conventions of L257 (Gowers norm), L441
(`ω(λ) = exp(2πiλ/p)`) and L443 (`p` and `k` are fixed and suppressed from the asymptotic notation, so the
constants depend on `p` and `k` only). The bound `exp(-log^{O(1)}(2c⁻¹))` is read as `exp(-C (log(2/c))^A)`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse

/-- **[Mil26] Theorem 2 for `k ≤ 5`** (quasipolynomial inverse theorem for `U^k(𝔽_pⁿ)` in high characteristic,
restricted to `k ≤ 5`). For `1 ≤ k ≤ 5` and `k ≤ p` there are constants `C > 0` and `A ≥ 1`, depending
only on `p` and `k`, such that every function `f : 𝔽_pⁿ → ℂ` with `|f| ≤ 1` and `‖f‖_{U^k} ≥ c > 0` correlates with
a polynomial phase of degree at most `k - 1`: `|𝔼_x f(x) e_p(g(x))| ≥ exp(-C (log(2/c))^A)`. -/
theorem uk_inverse_quasipoly_le_five :
    ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ 5 → k ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ :=
  by exact RestrictedAPInverse.Proof.uk_inverse_quasipoly_le_five

end RestrictedAPInverse
