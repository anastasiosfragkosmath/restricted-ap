module

public import RestrictedAPInverse.Mil26F.FrozenWiring
import RestrictedAPInverse.Mil26F.Phase3HoldsMain
import RestrictedAPInverse.Mil26F.Phase4MainStmt

/-!
# Proof of `RestrictedAPInverse.Mil26.strFmult_le_three`

The proof of the frozen statement `RestrictedAPInverse.Frozen.Mil26.StrFmultLeThree` is the theorem
`RestrictedAPInverse.Proof.Mil26.strFmult_le_three` of this module:
`RestrictedAPInverse.Mil26F.strFmult_le_three_of_phases`, which needs Phases 3 and 4 only for the steps to arities 2 and 3,
applied to `phase3Stmt_holds` and `phase4Stmt_holds`. The data `p`, `k` are implicit and the hypothesis `k ≤ 3` is an
autoParam (`by assumption`), so that the frozen body is the bare assembly
`by exact RestrictedAPInverse.Proof.Mil26.strFmult_le_three`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.Mil26

open Classical in
/-- **[Mil26] Theorem 4 for `k ≤ 3`**, with the type of the frozen statement. -/
theorem strFmult_le_three {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k ≤ 3 := by assumption) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  RestrictedAPInverse.Mil26F.strFmult_le_three_of_phases p
    (fun k hk _ => RestrictedAPInverse.Mil26F.phase3Stmt_holds p k hk)
    (fun k hk _ => RestrictedAPInverse.Mil26F.phase4Stmt_holds p k hk) k hk

end RestrictedAPInverse.Proof.Mil26
