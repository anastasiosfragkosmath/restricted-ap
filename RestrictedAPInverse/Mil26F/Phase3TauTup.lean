module

public import RestrictedAPInverse.Mil26F.Phase3TauDefs

/-!
# [Mil26] the `τ` agreement claim, the tuple variety `∩_i D̃_{a_i,x_i,y_i}`

The domain `∩_{i ∈ [n]} D̃_{a_i,x_i,y_i}` of the alternating sum of the `τ`'s ([Mil26] L1590, L1604-L1610) as one mixed-linear map.
The varieties `D̃_{a,x,y}` have a number of components depending on `(a,x,y)` (the `str`-parts `R_{a,x}`), so the intersection over `i`
is built from `piVar` of the uniform `Dpair` and the `str`-forms of all the roles as one map indexed by a sigma type:

* `MLBogData.Rtup`: the forms `α^{str}_{v_ρ,i}`, `ρ ∈ [n] × [4]`, `i < s_{v_ρ}`, all forms on `I`;
* `MLBogData.DtilTup`: `∩_i D_{a_i,x_i} ∩ D_{a_i,y_i}` together with `Rtup`; `mem_zeroSet_DtilTup`: its variety is `∩_i D̃_i`;
* `Adm.dtilTup`, `card_nzIdx_DtilTup`: admissibility and the component count `≤ 16 n r` of its compression.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Tup

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)]

namespace MLBogData

variable (d : MLBogData p k m r G₀ G) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) {n : ℕ}
  (q : Fin n → G₀ × G₀ × G₀)

/-- The `str`-forms `α^{str}_{v_ρ, i} = λ_{v_ρ,i}·α_{v_ρ}` of all the roles `ρ ∈ [n] × [4]` of the tuple `q` as one mixed-linear map
(all components are forms on `I`): the variety `∩_i (R_{a_i,x_i} ∩ R_{a_i,y_i})` ([Mil26] L1608-L1610). -/
def Rtup : MixedLinearMap p G (Fintype.card (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))) where
  supp _ := d.I
  comp l := d.alphaStr lam (rolePt q ((Fintype.equivFin _).symm l).1) ((Fintype.equivFin _).symm l).2
  isFormOn _ := d.isFormOn_comb_alpha _ _

/-- **`∩_i D̃_{a_i,x_i,y_i}`** ([Mil26] L1590, L1604-L1606) as one mixed-linear map. -/
def DtilTup :
    MixedLinearMap p G (n * (DN m r + DN m r) + Fintype.card (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))) :=
  (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2).append (d.Rtup lam q)

lemma mem_zeroSet_Rtup (w : ∀ i, G i) :
    w ∈ (d.Rtup lam q).zeroSet ↔
      ∀ i, w ∈ (d.Rvar lam (q i).1 (q i).2.1).zeroSet ∧ w ∈ (d.Rvar lam (q i).1 (q i).2.2).zeroSet := by
  constructor
  · intro h i
    rw [mem_zeroSet_Rvar, mem_zeroSet_Rvar]
    have key : ∀ (κ : Fin 4) (j : Fin (s (rolePt q (i, κ)))), d.alphaStr lam (rolePt q (i, κ)) j w = 0 := by
      intro κ j
      have := h ((Fintype.equivFin (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))) ⟨(i, κ), j⟩)
      change d.alphaStr lam (rolePt q ((Fintype.equivFin (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))).symm
        ((Fintype.equivFin (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))) ⟨(i, κ), j⟩)).1)
        ((Fintype.equivFin (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))).symm
        ((Fintype.equivFin (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ)))) ⟨(i, κ), j⟩)).2 w = 0 at this
      rw [Equiv.symm_apply_apply] at this
      exact this
    exact ⟨⟨fun j => key 0 j, fun j => key 1 j⟩, ⟨fun j => key 2 j, fun j => key 3 j⟩⟩
  · intro h l
    have key : ∀ σ : (Σ ρ : Fin n × Fin 4, Fin (s (rolePt q ρ))), d.alphaStr lam (rolePt q σ.1) σ.2 w = 0 := by
      rintro ⟨⟨i, κ⟩, j⟩
      have := h i
      rw [mem_zeroSet_Rvar, mem_zeroSet_Rvar] at this
      obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := this
      fin_cases κ
      · exact h0 j
      · exact h1 j
      · exact h2 j
      · exact h3 j
    exact key _

lemma mem_zeroSet_DtilTup (w : ∀ i, G i) :
    w ∈ (d.DtilTup lam q).zeroSet ↔ ∀ i, w ∈ (d.Dtil lam (q i).1 (q i).2.1 (q i).2.2).zeroSet := by
  unfold DtilTup
  rw [MixedLinearMap.zeroSet_append, Set.mem_inter_iff, zeroSet_piVar, mem_zeroSet_Rtup]
  simp only [mem_zeroSet_Dtil]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1 i, h2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

variable {d lam q}

lemma Adm.dtilTup (h : d.Adm) (hI : d.I.Nonempty) : TauAdmVar (d.DtilTup lam q) :=
  TauAdmVar.append (TauAdmVar.piVar fun _ => h.dpair _ _ _) fun _ => Or.inl hI

lemma card_nzIdx_DtilTup (hs : ∀ x, s x ≤ r) : (nzIdx (d.DtilTup lam q)).card ≤ 16 * n * r := by
  have h1 : (nzIdx (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2)).card ≤ n * (12 * r) := by
    rw [card_nzIdx_piVar]
    calc ∑ i, (nzIdx (d.Dpair (q i).1 (q i).2.1 (q i).2.2)).card ≤ ∑ _i : Fin n, 12 * r :=
          Finset.sum_le_sum fun i _ => d.card_nzIdx_Dpair _ _ _
      _ = n * (12 * r) := by simp
  have h2 : (nzIdx (d.Rtup lam q)).card ≤ n * (4 * r) := by
    refine (card_nzIdx_le_self _).trans ?_
    rw [Fintype.card_sigma]
    calc ∑ ρ : Fin n × Fin 4, Fintype.card (Fin (s (rolePt q ρ))) ≤ ∑ _ρ : Fin n × Fin 4, r :=
          Finset.sum_le_sum fun ρ _ => by simpa using hs _
      _ = n * (4 * r) := by simp [mul_assoc]
  unfold DtilTup
  rw [card_nzIdx_append]
  nlinarith

end MLBogData

end Tup

end RestrictedAPInverse.Mil26F
