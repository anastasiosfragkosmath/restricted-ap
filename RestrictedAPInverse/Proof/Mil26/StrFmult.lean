module

public import RestrictedAPInverse.Mil26F.FrozenWiring
import RestrictedAPInverse.Mil26F.Phase3HoldsMain
import RestrictedAPInverse.Mil26F.Phase4MainStmt

/-!
# Proof of `RestrictedAPInverse.Mil26.strFmult`

The proof of the frozen statement `RestrictedAPInverse.Frozen.Mil26.StrFmult` is the theorem
`RestrictedAPInverse.Proof.Mil26.strFmult` of this module: `RestrictedAPInverse.Mil26F.strFmult_of_phases`
(the strong induction on `k` with the base case `strFmult_base_case`, the case `k = 0`, and the induction step
`strFmult_step_of_phases`) applied to `phase3Stmt_holds` (Phase 3) and `phase4Stmt_holds` (Phase 4). The data `p`, `k`
are implicit arguments so that the frozen body is the bare assembly `by exact RestrictedAPInverse.Proof.Mil26.strFmult`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.Mil26

open Classical in
/-- **[Mil26] Theorem 4** (`strFmult`), with the type of the frozen statement. -/
theorem strFmult {p : ℕ} [Fact p.Prime] {k : ℕ} :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  RestrictedAPInverse.Mil26F.strFmult_of_phases p
    (fun k hk => RestrictedAPInverse.Mil26F.phase3Stmt_holds p k hk)
    (fun k hk => RestrictedAPInverse.Mil26F.phase4Stmt_holds p k hk) k

end RestrictedAPInverse.Proof.Mil26
