module

public import RestrictedAPInverse.Rank.DownsetStep

/-!
# The down-set proposition

The down-set proposition ([LukaRank] L521-L531, L534-L535):
downward induction on `|𝓕|`, starting at `𝓕 = P(ι)` (`downClaim_univ`) and removing one maximal non-empty set at a time
(`downClaim_step`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Induction

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- **Induction for the down-set proposition** ([LukaRank] L529): the downward induction on `|𝓕|`. -/
theorem downClaim_all {Cs : ℝ} {Ds : ℕ} (hCs : 0 < Cs)
    (hS : ∀ j ≤ Fintype.card ι, StrongWith j Cs (Ds : ℝ)) :
    ∀ (m : ℕ) (F : Finset (Finset ι)), IsDownSet F → F.Nonempty → Fintype.card (Finset ι) - F.card = m →
      ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 1 ≤ D ∧ DownClaimWith F C D := by
  intro m
  induction m with
  | zero =>
    intro F _ _ hm
    have hle : F.card ≤ Fintype.card (Finset ι) := Finset.card_le_univ F
    have hF : F = Finset.univ := Finset.eq_univ_of_card F (by omega)
    subst hF
    exact ⟨1, 1, one_pos, le_rfl, downClaim_univ⟩
  | succ m ih =>
    intro F hF hFne hm
    have hlt : F.card < Fintype.card (Finset ι) := by
      have := Finset.card_le_univ F
      omega
    obtain ⟨I0, hI0⟩ : ∃ I0 : Finset ι, Minimal (fun I => I ∉ F) I0 := by
      refine exists_minimal_of_wellFoundedLT _ ?_
      by_contra hcon
      push_neg at hcon
      have : F = Finset.univ := Finset.eq_univ_iff_forall.2 fun I => by simpa using hcon I
      rw [this] at hlt
      simp at hlt
    have hI0F : I0 ∉ F := hI0.1
    have hsub : ∀ J ⊆ I0, J ≠ I0 → J ∈ F := by
      intro J hJ hne
      by_contra hJF
      exact hne (le_antisymm hJ (hI0.2 hJF hJ))
    obtain ⟨I1, hI1⟩ := hFne
    have hemptyF : (∅ : Finset ι) ∈ F := hF I1 hI1 ∅ (Finset.empty_subset _)
    have hI0ne : I0.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hI0F hemptyF
    have hdown : IsDownSet (insert I0 F) := by
      intro I hI J hJ
      rcases Finset.mem_insert.1 hI with rfl | hIF
      · by_cases hJI : J = I
        · exact Finset.mem_insert.2 (Or.inl hJI)
        · exact Finset.mem_insert_of_mem (hsub J hJ hJI)
      · exact Finset.mem_insert_of_mem (hF I hIF J hJ)
    have hcard : (insert I0 F).card = F.card + 1 := Finset.card_insert_of_notMem hI0F
    obtain ⟨C, D, hC, hD, hclaim⟩ := ih (insert I0 F) hdown ⟨I0, Finset.mem_insert_self _ _⟩ (by omega)
    have hmax : ∀ I ∈ insert I0 F, I0 ⊆ I → I = I0 := by
      intro I hI hsubI
      rcases Finset.mem_insert.1 hI with rfl | hIF
      · rfl
      · exact absurd (hF I hIF I0 hsubI) hI0F
    have hstep := downClaim_step hCs hS hdown (Finset.mem_insert_self _ _) hI0ne hmax hC hD hclaim
    rw [Finset.erase_insert hI0F] at hstep
    refine ⟨C * (1 + Cs * (C + Fintype.card ι + 1) ^ Ds), D * (1 + Ds), ?_, ?_, hstep⟩
    · have : 0 < Cs * (C + Fintype.card ι + 1) ^ Ds := by positivity
      positivity
    · nlinarith

/-- **`LukaRank.prop-downset-columns`** ([LukaRank] L521-L525), for every non-empty down-set: explicit constants depending only on
`ι`, `𝓕` and the Strong constants `Cs, Ds`. -/
theorem prop_downset_columns {Cs : ℝ} {Ds : ℕ} (hCs : 0 < Cs)
    (hS : ∀ j ≤ Fintype.card ι, StrongWith j Cs (Ds : ℝ)) {F : Finset (Finset ι)} (hF : IsDownSet F)
    (hne : F.Nonempty) : ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 1 ≤ D ∧ DownClaimWith F C D :=
  downClaim_all hCs hS _ F hF hne rfl

end Induction

end RestrictedAPInverse.Rank
