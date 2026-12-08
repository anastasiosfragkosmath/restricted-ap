module

public import RestrictedAPInverse.Mil26F.Phase3LinDefs
public import RestrictedAPInverse.Mil26F.Phase3AvgCount

/-!
# [Mil26] Proposition `inductivemlbogstep`: the conversions between rounds
The iteration `Mil26.multbogstep` ([Mil26] L1432-L1436, L1642-L1648) applies the proposition once for each maximal set `I` of the
current down-set `𝒟`, until `𝒟 = {∅}`. The input of the proposition is `MLBogData` (with the splitting `V_x = V'_x ∩ {α_x = 0}`
and the maximal `I`), the output is `MLBogOut` (no `α`, no `I`). The raw input of the proposition (forms `θ_i, γ_i`, index sets
`A_x, B_x` of size `≤ r`, a `𝒟`-dependent variety `V_x` of codimension `≤ r`) has exactly the shape of an `MLBogOut`
(`R = RV = r`, with `𝒟` a down-set), so one conversion serves both purposes:

* `MLBogOut.toData o hR I ...`: the `MLBogData` with `r` components (`R, RV ≤ r`, padding by zero components) for the
  maximal set `I ∈ o.𝒟`: the components of `V'` with support `I` become `α_x`, the others stay in `V'_x` (the padding
  components have empty support and are `0`). Same lists, same `A_x, B_x`, and `S_x` is unchanged as a set
  (`zeroSet_Svar_toData`), so that `Resp` and multilinearity are unchanged (`resp_toData`, `respHyp_toData_iff`).
* `exists_maximal_nonempty`: the next maximal `I` of a down-set (any maximal set among the nonempty members).
* `isDownSet_erase_of_max`: `𝒟 ∖ {I}` is a down-set when `I` is maximal.
* `MLBogOut.exists_nextData`: the interface of the iteration.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Conv

variable {p k M R RV : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]

/-- `𝒟 ∖ {I}` is a down-set when `I ∈ 𝒟` is maximal. -/
lemma isDownSet_erase_of_max {𝒟 : Finset (Finset (Fin k))} (hd : Rank.IsDownSet 𝒟) {I : Finset (Fin k)}
    (hmax : ∀ J ∈ 𝒟, I ⊆ J → J = I) : Rank.IsDownSet (𝒟.erase I) := by
  intro K hK J hJK
  rw [Finset.mem_erase] at hK ⊢
  refine ⟨?_, hd K hK.2 J hJK⟩
  rintro rfl
  exact hK.1 (hmax K hK.2 hJK)

/-- A maximal nonempty member of a family with a nonempty member: it is maximal for inclusion in the family. -/
lemma exists_maximal_nonempty {𝒟 : Finset (Finset (Fin k))} (h : ∃ J ∈ 𝒟, J.Nonempty) :
    ∃ I ∈ 𝒟, I.Nonempty ∧ ∀ J ∈ 𝒟, I ⊆ J → J = I := by
  classical
  obtain ⟨J₀, hJ₀, hne⟩ := h
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (𝒟.filter fun J => J.Nonempty) Finset.card
    ⟨J₀, Finset.mem_filter.2 ⟨hJ₀, hne⟩⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.1, hI.2, fun J hJ hIJ => ?_⟩
  have hJne : J.Nonempty := hI.2.mono hIJ
  have := hmax J (Finset.mem_filter.2 ⟨hJ, hJne⟩)
  exact (Finset.eq_of_subset_of_card_le hIJ this).symm

variable (o : MLBogOut p k M R RV G₀ G) {r : ℕ} (hR : R ≤ r) (I : Finset (Fin k))
  (hdown : Rank.IsDownSet o.𝒟) (hI : I ∈ o.𝒟) (hmax : ∀ J ∈ o.𝒟, I ⊆ J → J = I) (hI0 : I.Nonempty)

open Classical in
/-- **The conversion `MLBogOut → MLBogData`** ([Mil26] L1508-L1509): see the module docstring. -/
def MLBogOut.toData : MLBogData p k M r G₀ G where
  Iθ := o.Iθ
  Jγ := o.Jγ
  θ := o.θ
  γ := o.γ
  θ_form := o.θ_form
  θ_add := o.θ_add
  γ_form := o.γ_form
  A := o.A
  B := o.B
  A_card x := (o.A_card x).trans hR
  B_card x := (o.B_card x).trans hR
  𝒟 := o.𝒟
  down := hdown
  I := I
  I_mem := hI
  I_max := hmax
  V' x :=
    { supp := fun j => if h : j.val < RV then
        (if (o.V' x).supp ⟨j.val, h⟩ = I then ∅ else (o.V' x).supp ⟨j.val, h⟩) else ∅
      comp := fun j => if h : j.val < RV then
        (if (o.V' x).supp ⟨j.val, h⟩ = I then (fun _ => 0) else (o.V' x).comp ⟨j.val, h⟩) else fun _ => 0
      isFormOn := fun j => by
        by_cases h : j.val < RV
        · by_cases hs : (o.V' x).supp ⟨j.val, h⟩ = I
          · simp only [h, hs, dite_true, ite_true]
            exact Rank.isFormOn_zero ∅
          · simp only [h, hs, dite_true, ite_false]
            exact (o.V' x).isFormOn _
        · simp only [h, dite_false]
          exact Rank.isFormOn_zero ∅ }
  V'_dep x j := by
    have h0 : (∅ : Finset (Fin k)) ∈ o.𝒟.erase I :=
      Finset.mem_erase.2 ⟨fun h => by rw [← h] at hI0; simp at hI0, hdown I hI ∅ (Finset.empty_subset _)⟩
    by_cases h : j.val < RV
    · by_cases hs : (o.V' x).supp ⟨j.val, h⟩ = I
      · simpa only [h, hs, dite_true, ite_true] using h0
      · simp only [h, hs, dite_true, ite_false]
        exact Finset.mem_erase.2 ⟨hs, o.V'_dep x _⟩
    · simpa only [h, dite_false] using h0
  V'_adm x j := by
    by_cases h : j.val < RV
    · by_cases hs : (o.V' x).supp ⟨j.val, h⟩ = I
      · right
        intro w
        simp only [h, hs, dite_true, ite_true]
      · simp only [h, hs, dite_true, ite_false]
        exact o.V'_adm x _
    · right
      intro w
      simp only [h, dite_false]
  α x j := if h : j.val < RV then
      (if (o.V' x).supp ⟨j.val, h⟩ = I then (o.V' x).comp ⟨j.val, h⟩ else fun _ => 0) else fun _ => 0
  α_form x j := by
    by_cases h : j.val < RV
    · by_cases hs : (o.V' x).supp ⟨j.val, h⟩ = I
      · simp only [h, hs, dite_true, ite_true]
        have := (o.V' x).isFormOn ⟨j.val, h⟩
        rwa [hs] at this
      · simp only [h, hs, dite_true, ite_false]
        exact Rank.isFormOn_zero I
    · simp only [h, dite_false]
      exact Rank.isFormOn_zero I

include hR hdown hI hmax hI0

/-- The converted data are admissible. -/
lemma MLBogOut.adm_toData : (o.toData hR I hdown hI hmax hI0).Adm :=
  ⟨o.adm_γ, o.adm_θ⟩

open Classical in
/-- **`S_x` is unchanged by the conversion**: `V_x = V'_x ∩ {α_x = 0}` has the same zero set as the `V'_x` of `o`. -/
lemma MLBogOut.zeroSet_Svar_toData (hRV : RV ≤ r) (x : G₀) :
    ((o.toData hR I hdown hI hmax hI0).Svar x).zeroSet = (o.Svar x).zeroSet := by
  ext w
  rw [MLBogData.mem_zeroSet_Svar, MLBogOut.mem_zeroSet_Svar]
  have hC : w ∈ ((o.toData hR I hdown hI hmax hI0).Cvar x).zeroSet ↔ ∀ i ∈ o.A x, o.γ i w = 0 :=
    MLBogData.mem_zeroSet_Cvar _ x w
  have hL : w ∈ ((o.toData hR I hdown hI hmax hI0).Lvar x).zeroSet ↔ ∀ i ∈ o.B x, o.θ i x w = 0 :=
    MLBogData.mem_zeroSet_Lvar _ x w
  rw [hC, hL]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨hV, hα⟩ j
    have hj : j.val < r := lt_of_lt_of_le j.2 hRV
    by_cases hs : (o.V' x).supp j = I
    · have := hα ⟨j.val, hj⟩
      simpa [MLBogOut.toData, j.2, hs] using this
    · have := hV ⟨j.val, hj⟩
      simpa [MLBogOut.toData, j.2, hs] using this
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · dsimp only [MLBogOut.toData]
      by_cases hj : j.val < RV
      · by_cases hs : (o.V' x).supp ⟨j.val, hj⟩ = I
        · simp [hj, hs]
        · simpa [hj, hs] using h ⟨j.val, hj⟩
      · simp [hj]
    · dsimp only [MLBogOut.toData]
      by_cases hj : j.val < RV
      · by_cases hs : (o.V' x).supp ⟨j.val, hj⟩ = I
        · simpa [hj, hs] using h ⟨j.val, hj⟩
        · simp [hj, hs]
      · simp [hj]

variable {H : Type} [AddCommGroup H]

/-- **Respectedness is unchanged by the conversion**. -/
lemma MLBogOut.resp_toData (hRV : RV ≤ r) (ψ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀) :
    (o.toData hR I hdown hI hmax hI0).Resp ψ q ↔ o.Resp ψ q := by
  unfold MLBogData.Resp MLBogOut.Resp
  simp only [MLBogOut.zeroSet_Svar_toData o hR I hdown hI hmax hI0 hRV]

open Classical in
/-- **The respectedness hypothesis for the next round, in terms of `o.Resp`**: `RespHyp` of the converted data is the count of
`o`-respected tuples (`d' ∈ {2, …, 2 D₀}`). -/
lemma MLBogOut.respHyp_toData_iff [Fintype G₀] (hRV : RV ≤ r) (ψ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (ε : ℝ)
    (D₀ : ℕ) :
    (o.toData hR I hdown hI hmax hI0).RespHyp ψ X ε D₀ ↔
      ∀ d' : ℕ, 2 ≤ d' → d' ≤ 2 * D₀ →
        (1 - ε) * (Fintype.card G₀ : ℝ) ^ (2 * d' - 1) ≤
          (((Finset.univ : Finset (Fin (2 * d') → G₀)).filter fun q =>
            altSum q = 0 ∧ (∀ j, q j ∈ X) ∧ o.Resp ψ q).card : ℝ) := by
  unfold MLBogData.RespHyp
  simp only [MLBogOut.resp_toData o hR I hdown hI hmax hI0 hRV]

omit hI hmax hI0 hdown in
/-- **The interface of the iteration**: from the output `o` of a round (or the raw input of the proposition), with `o.𝒟` a
down-set having a nonempty member, an `MLBogData` with `r ≥ max R RV` components, a nonempty maximal `I` of `o.𝒟`, the same
lists and domains `S_x`, hence the same multilinearity and respectedness. -/
theorem MLBogOut.exists_nextData (hRV : RV ≤ r) (hdown : Rank.IsDownSet o.𝒟) (hne : ∃ J ∈ o.𝒟, J.Nonempty) :
    ∃ d : MLBogData p k M r G₀ G, d.I.Nonempty ∧ d.𝒟 = o.𝒟 ∧ d.Adm ∧
      (∀ x, (d.Svar x).zeroSet = (o.Svar x).zeroSet) ∧
      (∀ (ψ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀), d.Resp ψ q ↔ o.Resp ψ q) := by
  obtain ⟨I, hI, hI0, hmax⟩ := exists_maximal_nonempty hne
  exact ⟨o.toData hR I hdown hI hmax hI0, hI0, rfl, o.adm_toData hR I hdown hI hmax hI0,
    o.zeroSet_Svar_toData hR I hdown hI hmax hI0 hRV, fun ψ n q => o.resp_toData hR I hdown hI hmax hI0 hRV ψ q⟩

end Conv

end RestrictedAPInverse.Mil26F
