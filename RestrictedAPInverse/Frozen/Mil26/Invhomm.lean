module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Proof.Mil26.Invhomm

/-!
# Frozen: `RestrictedAPInverse.Mil26.invhomm`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: Milićević, arXiv 2609.33733v2, `arXiv:2609.33733v2/multihom2.tex` L498-504 (Theorem `invhomm`), with the convention
of L443.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26

open Classical in
/-- **[Mil26] structure theorem for approximate homomorphisms** (`invhomm`, `arXiv:2609.33733v2/multihom2.tex` L498-L504).
`c^{O(1)}` is `c^C` with `C` depending only on `p` (L443). Agreement points are counted in `A` (the printed "`x ∈ G`" is
read as `x ∈ A`, since `φ` is only defined on `A`). A global affine map is one with
`Φ(a + b - c) = Φ(a) + Φ(b) - Φ(c)` ([GM] L266). -/
theorem invhomm (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G H : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset G) (φ : G → H) (c : ℝ), 0 < c →
        c * (Fintype.card G : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) →
          ∃ Φ : G → H, (∀ a b c : G, Φ (a + b - c) = Φ a + Φ b - Φ c) ∧
            c ^ C * Fintype.card G ≤ ((A.filter fun x => φ x = Φ x).card : ℝ) :=
  by exact RestrictedAPInverse.Proof.Mil26.invhomm

end RestrictedAPInverse.Mil26
