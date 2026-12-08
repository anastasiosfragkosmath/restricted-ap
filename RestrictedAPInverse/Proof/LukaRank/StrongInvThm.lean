module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Rank.Coupled

/-!
# Proof of `RestrictedAPInverse.LukaRank.strongInvThm`

The proof of the frozen statement `RestrictedAPInverse.Frozen.LukaRank.StrongInvThm` is the theorem
`RestrictedAPInverse.Proof.LukaRank.strongInvThm` of this module: `RestrictedAPInverse.Rank.strong_inv_thm`
([LukaRank] Theorems 1-4 by the coupled induction, with repaired intermediate constants). Its
statement is that of the frozen statement with `k` implicit, so that the frozen body is the bare assembly
`by exact RestrictedAPInverse.Proof.LukaRank.strongInvThm`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.LukaRank

open RestrictedAPInverse

/-- **[LukaRank] Strong(k)** (`strongInvThm`), with the frozen statement. -/
theorem strongInvThm {k : ℕ} :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
          ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
            ∃ (I : Fin r → Finset (Fin (k + 1))) (β γ : Fin r → (∀ i, G i) → ZMod p),
              (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j) ∧
                IsFormOn p (I j)ᶜ (γ j)) ∧
              ∀ x, α x = ∑ j, β j x * γ j x :=
  RestrictedAPInverse.Rank.strong_inv_thm k

end RestrictedAPInverse.Proof.LukaRank
