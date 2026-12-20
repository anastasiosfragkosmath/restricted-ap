module

public import RestrictedKAP.PIT.GenCoreCap
public import RestrictedKAP.PIT.GenCoreLoss

/-!
# `CoreStmt`: common capture constants

`capI_common` : from `CapAdjoinStmt p q` for all `2 ≤ q ≤ M`, common constants `L, C ≥ 1` with
`CapI p ι q L C` for all `2 ≤ q ≤ M` and all slot types `ι`; this is the hypothesis of `cleaning`
([G, Proposition 7.3]).

No `sorry`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.Gen14

theorem capAdjoin_common (p : ℕ) [Fact p.Prime] (M : ℕ)
    (h : ∀ q, 2 ≤ q → q ≤ M → CapAdjoin.CapAdjoinStmt p q) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ q, 2 ≤ q → q ≤ M → CapAdjoin.CapAdjoin p q L C := by
  induction M with
  | zero => exact ⟨1, 1, le_rfl, le_rfl, fun q h2 hq => by omega⟩
  | succ M ih =>
    obtain ⟨L, C, hL, hC, hc⟩ := ih fun q h2 hq => h q h2 (by omega)
    by_cases hM : 2 ≤ M + 1
    · obtain ⟨L', C', _, h'⟩ := h (M + 1) hM le_rfl
      refine ⟨max L L', max C C', hL.trans (le_max_left _ _), hC.trans (le_max_left _ _),
        fun q h2 hq => ?_⟩
      rcases Nat.lt_or_ge q (M + 1) with hlt | hge
      · exact CapAdjoin.capAdjoin_mono (le_max_left _ _) (le_max_left _ _) (hc q h2 (by omega))
      · have hq' : q = M + 1 := by omega
        subst hq'
        exact CapAdjoin.capAdjoin_mono (le_max_right _ _) (le_max_right _ _) h'
    · exact ⟨L, C, hL, hC, fun q h2 hq => by omega⟩

/-- Common capture constants in the internal language. -/
theorem capI_common (p : ℕ) [Fact p.Prime] (M : ℕ)
    (h : ∀ q, 2 ≤ q → q ≤ M → CapAdjoin.CapAdjoinStmt p q) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧
      ∀ (ι : Type) [DecidableEq ι] (q : ℕ), 2 ≤ q → q ≤ M → CapI p ι q L C := by
  obtain ⟨L, C, hL, hC, hc⟩ := capAdjoin_common p M h
  exact ⟨L, C, hL, hC, fun ι _ q h2 hq => capI_of_capAdjoin (hc q h2 hq) ι⟩

end RestrictedKAP.PIT.Gen14
