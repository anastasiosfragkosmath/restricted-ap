module

public import RestrictedAPInverse.Combinatorics.AbsgRichAux

/-!
# [QPU4genab] Claim `absBSGarithrich`: definitions

The graph `Π` has the edges `{x, x'}` with `P x x'` or `P x' x`. Walks of length 6 in `Π` are tuples
`z : Fin 7 → G`; each step is oriented forward (`P (z i) (z (i+1))`) or backward.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The undirected graph on `G` with the edges `{x, x'}` for `P x x'` or `P x' x` (`x ≠ x'`). -/
def PiGraph (P : G → G → Prop) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (P x y ∨ P y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma card_walks_eq_chain (H : SimpleGraph G) (n : ℕ) (u v : G) :
    #(H.finsetWalkLength n u v) = #(chainSet H.Adj n u v) := by
  rw [← relMat_pow_apply, card_walks_eq_pow]
  have : H.adjMatrix ℕ = relMat H.Adj := by
    ext u v
    simp [SimpleGraph.adjMatrix_apply, relMat]
  rw [this]

/-- The orientation-`ε` walk tuples from `B₁` to `B₂`. -/
noncomputable def oriWalks (P : G → G → Prop) (B₁ B₂ : Finset G) (ε : Fin 6 → Bool) : Finset (Fin 7 → G) :=
  univ.filter fun z => z 0 ∈ B₁ ∧ z (Fin.last 6) ∈ B₂ ∧
    ∀ i : Fin 6, if ε i then P (z i.castSucc) (z i.succ) else P (z i.succ) (z i.castSucc)

/-- Consecutive differences. -/
def difSeq (z : Fin 7 → G) : Fin 6 → G := fun i => z i.castSucc - z i.succ

end RestrictedAPInverse.Combinatorics
