module

public import RestrictedAPInverse.Mil26F.FrozenWiring
import RestrictedAPInverse.Mil26F.Phase3HoldsMain
import RestrictedAPInverse.Mil26F.Phase4MainStmt

/-!
# Proof of `RestrictedAPInverse.uk_inverse_quasipoly`

The proof of the frozen statement `RestrictedAPInverse.Frozen.UkInverseQuasipoly` is the theorem
`RestrictedAPInverse.Proof.uk_inverse_quasipoly` of this module:
`RestrictedAPInverse.Mil26F.uk_inverse_quasipoly_of_phases` ([GM]'s inverse theorem `GM.uk_inverse_of_structure` with
[Mil26] Theorem 4 at the lower arities) applied to `phase3Stmt_holds` and `phase4Stmt_holds`. The frozen body is the bare
assembly `by exact RestrictedAPInverse.Proof.uk_inverse_quasipoly`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof

/-- **[Mil26] Theorem 2**, with the type of the frozen statement. -/
theorem uk_inverse_quasipoly :
    ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ :=
  RestrictedAPInverse.Mil26F.uk_inverse_quasipoly_of_phases
    (fun p _ k hk => RestrictedAPInverse.Mil26F.phase3Stmt_holds p k hk)
    (fun p _ k hk => RestrictedAPInverse.Mil26F.phase4Stmt_holds p k hk)

end RestrictedAPInverse.Proof
