module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
import RestrictedAPInverse.AlmostPeriodic.Rbr

/-!
# Proof of `RestrictedAPInverse.Mil26.rbrlemma`

The proof of the frozen statement `RestrictedAPInverse.Frozen.Mil26.Rbrlemma` is the theorem
`RestrictedAPInverse.Proof.Mil26.rbrlemma` of this module:
`RestrictedAPInverse.AlmostPeriodic.robust_bogolyubov_ruzsa` (Croot–Sisask L^p almost-periodicity, the form of
[SchSis], the rank-0 Bohr route with Chang's lemma for F_p^n, and the derivation of the [Mil26] form). The prime is an implicit argument so
that the frozen body is the bare assembly `by exact RestrictedAPInverse.Proof.Mil26.rbrlemma`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.Mil26

open Classical in
/-- **[Mil26] robust Bogolyubov–Ruzsa lemma** (`rbrlemma`), with the type of the frozen statement. -/
theorem rbrlemma {p : ℕ} [Fact p.Prime] :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] (A : Finset G) (α : ℝ),
        0 < α → α * Fintype.card G ≤ A.card →
          ∃ U : Submodule (ZMod p) G, (Module.finrank (ZMod p) (G ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ α ∧
            ∀ u ∈ U, α ^ C₃ * (Fintype.card G : ℝ) ^ 3 ≤
              ((Finset.univ.filter fun a : G × G × G × G =>
                  a.1 ∈ A ∧ a.2.1 ∈ A ∧ a.2.2.1 ∈ A ∧ a.2.2.2 ∈ A ∧ a.1 + a.2.1 - a.2.2.1 - a.2.2.2 = u).card : ℝ) :=
  RestrictedAPInverse.AlmostPeriodic.robust_bogolyubov_ruzsa p

end RestrictedAPInverse.Proof.Mil26
