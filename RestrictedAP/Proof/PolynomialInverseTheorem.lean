module

public import RestrictedAP.Frozen.Definitions
public import RestrictedKAP.PIT.RanFinalProved

/-!
# Proof of `RestrictedAP.polynomial_inverse_theorem`

Theorem 1.1 of hexagon 2612.01742: `RestrictedKAP.PIT.polynomial_inverse_theorem`
(`RestrictedKAP/PIT/RanFinalProved.lean`), whose conclusion `RestrictedKAP.PIT.InverseHolds p s c C`
unfolds to the frozen statement. It is proved by induction on `s` from the `U^3` inverse theorem of
Gowers–Green–Manners–Tao (`RestrictedAPInverse.u3_inverse_odd`) and the induction step of [PIT26].
The data are implicit and the hypotheses `by assumption` auto-parameters, so that the frozen body is
`by exact RestrictedAP.Proof.polynomial_inverse_theorem`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem polynomial_inverse_theorem_explicit (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
          ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ s - 1 ∧
            c * δ ^ C ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x P)‖ :=
  RestrictedKAP.PIT.polynomial_inverse_theorem s hs p hps

/-- The form used by the frozen theorem `RestrictedAP.polynomial_inverse_theorem`. -/
theorem polynomial_inverse_theorem {s : ℕ} (hs : 3 ≤ s := by assumption) {p : ℕ} [Fact p.Prime]
    (hps : s - 1 < p := by assumption) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
          ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ s - 1 ∧
            c * δ ^ C ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x P)‖ :=
  polynomial_inverse_theorem_explicit s hs p hps

end RestrictedAP.Proof
