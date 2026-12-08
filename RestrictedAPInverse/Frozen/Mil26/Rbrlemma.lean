module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Proof.Mil26.Rbrlemma

/-!
# Frozen: `RestrictedAPInverse.Mil26.rbrlemma`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: Milićević, arXiv 2609.33733v2, `arXiv:2609.33733v2/multihom2.tex` L492-494 (Theorem `rbrlemma`, after
Schoen–Sisask), with the convention of L443.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26

open Classical in
/-- **[Mil26] robust Bogolyubov–Ruzsa lemma** (`rbrlemma`, `arXiv:2609.33733v2/multihom2.tex` L492-L494), with the
`O(log^{O(1)} α⁻¹)` and `α^{O(1)}` read as `C₁ (log(2/α))^{C₂}` and `α^{C₃}` (CONVENTIONS, R10); constants depend only on
`p` (L443). Density `α` is read as `|A| ≥ α |G|` (both bounds are monotone in `α`). The codimension of `U` is the
dimension of `G ⧸ U`. -/
theorem rbrlemma (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] (A : Finset G) (α : ℝ),
        0 < α → α * Fintype.card G ≤ A.card →
          ∃ U : Submodule (ZMod p) G, (Module.finrank (ZMod p) (G ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ α ∧
            ∀ u ∈ U, α ^ C₃ * (Fintype.card G : ℝ) ^ 3 ≤
              ((Finset.univ.filter fun a : G × G × G × G =>
                  a.1 ∈ A ∧ a.2.1 ∈ A ∧ a.2.2.1 ∈ A ∧ a.2.2.2 ∈ A ∧ a.1 + a.2.1 - a.2.2.1 - a.2.2.2 = u).card : ℝ) :=
  by exact RestrictedAPInverse.Proof.Mil26.rbrlemma

end RestrictedAPInverse.Mil26
