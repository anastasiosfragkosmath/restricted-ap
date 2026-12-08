module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Proof.MLExt.MainThm

/-!
# Frozen: `RestrictedAPInverse.MLExt.mainThm`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: [MultilinearExtensions] `arXiv:1906.04807v1/main.tex` L205-208 (Theorem `mainThm`), with the definition of a
multilinear variety at L205 and the remark on constants at L208.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.MLExt

/-- **[MultilinearExtensions] Theorem 1.4** (`mainThm`, `arXiv:1906.04807v1/main.tex` L205-L208), for `F = F_p`: a
multilinear map on a multilinear variety of codimension `d` agrees with a global multilinear map on a multilinear
variety of codimension at most `C_k d^{D_k}` contained in the domain. Constants depend only on `k` (L208). Both varieties
are homogeneous (every defining form depends on a nonempty set of coordinates, so the variety contains `0`): the source's
varieties are defined by multilinear forms on the products `∏_{j ∈ I_i} G_j` of the coordinates they use; allowing a
nonzero constant form would make the conclusion trivial (an empty variety) and, on the hypothesis side, false
(statement audit T1). -/
theorem mainThm (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (d : ℕ) (β : MixedLinearMap p G d), β.IsHomogeneous → ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ →
          ∃ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ ∧
            ∃ (d' : ℕ) (γ : MixedLinearMap p G d'), γ.IsHomogeneous ∧ (d' : ℝ) ≤ C * (d : ℝ) ^ D ∧
              γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Φ x = φ x} :=
  by exact RestrictedAPInverse.Proof.MLExt.mainThm

end RestrictedAPInverse.MLExt
