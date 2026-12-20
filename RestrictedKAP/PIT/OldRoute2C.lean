module

public import RestrictedKAP.PIT.OldRoute2B

/-!
# Old-route statements of [PIT26]: the crossing lemma at arities `d ≤ 4`

`CommonFactors.crossing_lemma` ([PIT26, §4.1, L653-L683]; `sorry` in `CommonFactors.lean`, used by
nothing) is **not proved** in general.  `crossing_lemma_le_four` records what is proved: its
conclusion for every `d ≤ 4` and every prime `p ≥ 3` (for `d ≤ 3` there is no cut with both sides
of size `≥ 2`; `d = 4` is `Cross.crossing_four`).  For `d ≥ 5` the statement is open here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.OldRoute2
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedAPInverse

/-- The conclusion of `CommonFactors.crossing_lemma` for `d ≤ 4`, `p ≥ 3`. -/
theorem crossing_lemma_le_four (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (d : ℕ) (hd4 : d ≤ 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ (I : Finset (Fin d)), 2 ≤ I.card → 2 ≤ Iᶜ.card → ∀ u : ℕ,
          CutRankLE p I α u → PartitionRankOffCutLE p I α u →
          ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
            (m : ℝ) ≤ C * u ∧
            (∀ j, (J j).Nonempty ∧ (J j ⊂ I ∨ J j ⊂ Iᶜ) ∧ IsFormOn p (J j) (φ j)) ∧
            InIdealOf p J φ α := by
  rcases Nat.lt_or_ge d 4 with h | h
  · refine ⟨1, one_pos, ?_⟩
    intro G _ _ _ α hα I hI hIc
    exfalso
    have e := Finset.card_add_card_compl I
    simp only [Fintype.card_fin] at e
    omega
  · obtain rfl : d = 4 := le_antisymm hd4 h
    exact Cross.crossing_four p hp

end RestrictedKAP.PIT.OldRoute2
