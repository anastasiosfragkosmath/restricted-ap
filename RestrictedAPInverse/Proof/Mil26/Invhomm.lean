module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
import RestrictedAPInverse.Marton.ApproxHom

/-!
# Proof of `RestrictedAPInverse.Mil26.invhomm`

The proof of the frozen statement `RestrictedAPInverse.Frozen.Mil26.Invhomm` is the theorem
`RestrictedAPInverse.Proof.Mil26.invhomm` of this module: `RestrictedAPInverse.Marton.approxHom_structure`
(BSG, Plünnecke, `torsion_PFR` on `G × H`, a linear shear, and a majority-vote argument for `c` near 1). The
prime is an implicit argument so that the frozen body is the bare assembly `by exact RestrictedAPInverse.Proof.Mil26.invhomm`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.Mil26

open Classical in
/-- **[Mil26] structure theorem for approximate homomorphisms** (`invhomm`), with the type of the frozen statement. -/
theorem invhomm {p : ℕ} [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G H : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (A : Finset G) (φ : G → H) (c : ℝ), 0 < c →
        c * (Fintype.card G : ℝ) ^ 3 ≤
          ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.1 + t.2.2 ∈ A ∧ t.2.1 + t.2.2 ∈ A ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) →
          ∃ Φ : G → H, (∀ a b c : G, Φ (a + b - c) = Φ a + Φ b - Φ c) ∧
            c ^ C * Fintype.card G ≤ ((A.filter fun x => φ x = Φ x).card : ℝ) :=
  RestrictedAPInverse.Marton.approxHom_structure p

end RestrictedAPInverse.Proof.Mil26
