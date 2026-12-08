module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Extension.MainThm

/-!
# Proof of `RestrictedAPInverse.MLExt.mainThm`

The proof of the frozen statement `RestrictedAPInverse.Frozen.MLExt.MainThm` is the theorem
`RestrictedAPInverse.Proof.MLExt.mainThm` of this module: `RestrictedAPInverse.Extension.main_thm`
([MultilinearExtensions] Theorem 1.4: the induction step on a maximal set of the down-set, by the extension theorem 3.1
on slices and the strong inverse theorem, iterated by induction on the down-set). Its statement is that of the frozen
statement with `k` implicit, so that the frozen body is the bare assembly `by exact RestrictedAPInverse.Proof.MLExt.mainThm`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.MLExt

open RestrictedAPInverse

/-- **[MultilinearExtensions] Theorem 1.4** (`mainThm`), with the frozen statement. -/
theorem mainThm {k : ℕ} :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (d : ℕ) (β : MixedLinearMap p G d), β.IsHomogeneous → ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ →
          ∃ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ ∧
            ∃ (d' : ℕ) (γ : MixedLinearMap p G d'), γ.IsHomogeneous ∧ (d' : ℝ) ≤ C * (d : ℝ) ^ D ∧
              γ.zeroSet ⊆ {x | x ∈ β.zeroSet ∧ Φ x = φ x} :=
  RestrictedAPInverse.Extension.main_thm k

end RestrictedAPInverse.Proof.MLExt
