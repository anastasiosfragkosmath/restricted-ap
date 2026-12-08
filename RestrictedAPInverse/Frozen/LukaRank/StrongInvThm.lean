module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Proof.LukaRank.StrongInvThm

/-!
# Frozen: `RestrictedAPInverse.LukaRank.strongInvThm`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: Milićević, the partition-rank paper [LukaRank], `arXiv:1902.09830v2/main.tex` L239-241 (Theorem
`strongInvThm`, **Strong**(k)).
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.LukaRank

/-- **[LukaRank] Strong(k)** (`strongInvThm`, `arXiv:1902.09830v2/main.tex` L239-L241), for `F = F_p` (the only field
[Mil26] uses), with `k + 1` variables so that `[k-1]` of the source is `univ.erase (Fin.last k)`. The constants depend
only on `k`, not on `p` (the source's constants are independent of the field). `E χ(α) ≥ c` is `c ≤ (bias p α).re`
(the bias of a multilinear form is a nonnegative real). -/
theorem strongInvThm (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
          ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
            ∃ (I : Fin r → Finset (Fin (k + 1))) (β γ : Fin r → (∀ i, G i) → ZMod p),
              (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j) ∧
                IsFormOn p (I j)ᶜ (γ j)) ∧
              ∀ x, α x = ∑ j, β j x * γ j x :=
  by exact RestrictedAPInverse.Proof.LukaRank.strongInvThm

end RestrictedAPInverse.LukaRank
