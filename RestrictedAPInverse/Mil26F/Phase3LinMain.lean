module

public import RestrictedAPInverse.Mil26F.Phase3LinOut

/-!
# [Mil26] `inductivemlbogstep`, linearization of the varieties: the new system and `S'_a ⊆ U_a`

On top of `Phase3LinOut` (the lists, the index sets `Aidx`, `Bidx`): the variety `Vnew a`
`= ∩_{t, ±} (V'_{v_t (+a)} ∩ V''_{v_t (+a)})` ([Mil26] L1633-L1637; it is `(𝒟 ∖ {I})`-dependent), the output structure
`LinIn.out` and the containment `S'_a ⊆ U_a` (`zeroSet_out_subset_Uset`), which lets `ψ_a` (defined on `U_a` by `psi_exists`)
be restricted to `S'_a`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Lin

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

namespace LinIn

variable {d : MLBogData p k m r G₀ G} {s : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)} {D₀ m' RW : ℕ}
  (L : LinIn d lam D₀ m' RW)

/-- **`V'_a`** of the new system: `∩ (V'_{v} ∩ V''_{v})` over the points `v ∈ {v_t, v_t + a}` ([Mil26] L1633-L1637). -/
def Vnew (a : G₀) : MixedLinearMap p G (Fintype.card (LinPt D₀ × Bool) * (r + RW)) :=
  piVar (fun u : Fin (Fintype.card (LinPt D₀ × Bool)) =>
    (d.V' (L.ptOf a ((Fintype.equivFin (LinPt D₀ × Bool)).symm u))).append
      (L.V'' (L.ptOf a ((Fintype.equivFin (LinPt D₀ × Bool)).symm u))))

lemma mem_zeroSet_Vnew (a : G₀) (w : ∀ i, G i) :
    w ∈ (L.Vnew a).zeroSet ↔ ∀ u : LinPt D₀ × Bool,
      w ∈ (d.V' (L.ptOf a u)).zeroSet ∧ w ∈ (L.V'' (L.ptOf a u)).zeroSet := by
  unfold Vnew
  rw [zeroSet_piVar]
  constructor
  · intro h u
    have := h (Fintype.equivFin (LinPt D₀ × Bool) u)
    simpa [MixedLinearMap.zeroSet_append] using this
  · intro h i
    simpa [MixedLinearMap.zeroSet_append] using h ((Fintype.equivFin (LinPt D₀ × Bool)).symm i)

lemma Vnew_supp (a : G₀) (j : Fin (Fintype.card (LinPt D₀ × Bool) * (r + RW))) :
    ((L.Vnew a).supp j ∈ d.𝒟.erase d.I) ∧
      (((L.Vnew a).supp j).Nonempty ∨ ∀ w, (L.Vnew a).comp j w = 0) := by
  have key : ∀ (y : G₀) (l : Fin (r + RW)), ((d.V' y).append (L.V'' y)).supp l ∈ d.𝒟.erase d.I ∧
      ((((d.V' y).append (L.V'' y)).supp l).Nonempty ∨ ∀ w, ((d.V' y).append (L.V'' y)).comp l w = 0) := by
    intro y l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [MixedLinearMap.append, Fin.append_left]
      exact ⟨d.V'_dep y l, d.V'_adm y l⟩
    · simp only [MixedLinearMap.append, Fin.append_right]
      exact ⟨L.V''_dep y l, L.V''_adm y l⟩
  exact key _ _

/-- **The output system of the linearization** ([Mil26] L1622-L1638): see `Phase3LinOut`. -/
def out (hadm : d.Adm) (hI : d.I.Nonempty) :
    MLBogOut p k (Fintype.card (LinIdx D₀ m m')) (32 * D₀ * r) (Fintype.card (LinPt D₀ × Bool) * (r + RW)) G₀ G where
  Iθ i := L.Iθ ((Fintype.equivFin (LinIdx D₀ m m')).symm i)
  Jγ i := L.Jγ ((Fintype.equivFin (LinIdx D₀ m m')).symm i)
  θ i := L.θf ((Fintype.equivFin (LinIdx D₀ m m')).symm i)
  γ i := L.γf ((Fintype.equivFin (LinIdx D₀ m m')).symm i)
  θ_form i x := L.θf_form _ x
  θ_add i := L.θf_add _
  γ_form i := L.γf_form _
  adm_θ i x := L.adm_θf hadm hI _ x
  adm_γ i := L.adm_γf hadm hI _
  A a := (L.Aidx a).map (Fintype.equivFin (LinIdx D₀ m m')).toEmbedding
  B a := (L.Bidx a).map (Fintype.equivFin (LinIdx D₀ m m')).toEmbedding
  A_card a := by rw [Finset.card_map]; exact L.card_Aidx a
  B_card a := by rw [Finset.card_map]; exact L.card_Bidx a
  𝒟 := d.𝒟.erase d.I
  V' := L.Vnew
  V'_dep a j := (L.Vnew_supp a j).1
  V'_adm a j := (L.Vnew_supp a j).2

lemma mem_zeroSet_out_Svar (hadm : d.Adm) (hI : d.I.Nonempty) (a : G₀) (w : ∀ i, G i) :
    w ∈ ((L.out hadm hI).Svar a).zeroSet ↔
      (∀ q ∈ L.Aidx a, L.γf q w = 0) ∧ (∀ q ∈ L.Bidx a, L.θf q a w = 0) ∧ w ∈ (L.Vnew a).zeroSet := by
  rw [MLBogOut.mem_zeroSet_Svar]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h q hq
      have := h _ (Finset.mem_map_of_mem (Fintype.equivFin (LinIdx D₀ m m')).toEmbedding hq)
      simpa [out] using this
    · intro h i hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hi
      simpa [out] using h q hq
  · constructor
    · intro h q hq
      have := h _ (Finset.mem_map_of_mem (Fintype.equivFin (LinIdx D₀ m m')).toEmbedding hq)
      simpa [out] using this
    · intro h i hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hi
      simpa [out] using h q hq

/-- The containments at one point `v_t` ([Mil26] L1626-L1638): `S'_a` lies in `D_{a,v_t}` and in `R_{a,v_t}`. -/
lemma vertex (a : G₀) (w : ∀ i, G i) (hA : ∀ q ∈ L.Aidx a, L.γf q w = 0) (hB : ∀ q ∈ L.Bidx a, L.θf q a w = 0)
    (hV : w ∈ (L.Vnew a).zeroSet) (t : LinPt D₀) :
    w ∈ (d.Dvar a (L.vtx t)).zeroSet ∧ w ∈ (d.Rvar lam a (L.vtx t)).zeroSet := by
  have hV' := (L.mem_zeroSet_Vnew a w).1 hV
  have hv0 := hV' (t, false)
  have hv1 := hV' (t, true)
  simp only [ptOf, Bool.false_eq_true, ↓reduceIte] at hv0 hv1
  rw [d.mem_zeroSet_Dvar, d.mem_zeroSet_Rvar]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hv1.1, hv0.1⟩, ?_, ?_⟩
  · refine (d.mem_zeroSet_Cvar _ _).2 fun j hj => ?_
    exact hA _ (L.mem_Aidx_γ a t (Or.inl hj))
  · refine (d.mem_zeroSet_Cvar _ _).2 fun j hj => ?_
    exact hA _ (L.mem_Aidx_γ a t (Or.inr hj))
  · refine (d.mem_zeroSet_Lvar _ _).2 fun j hj => ?_
    rw [d.θ_add j (L.vtx t) a w]
    have h1 : d.θ j (L.vtx t) w = 0 := hA _ (L.mem_Aidx_θ a t (Or.inl hj))
    have h2 : d.θ j a w = 0 := hB _ (L.mem_Bidx_θ a t hj)
    rw [h1, h2, add_zero]
  · refine (d.mem_zeroSet_Lvar _ _).2 fun j hj => ?_
    exact hA _ (L.mem_Aidx_θ a t (Or.inr hj))
  · intro i
    have h3 := L.V''_spec _ i w hv1.2
    show comb (d.α (L.vtx t + a)) (lam (L.vtx t + a) i) w = 0
    rw [h3, L.θ'_add]
    have h1 : L.θ' (L.jf _ i) (L.vtx t) (d.I.restrict w) = 0 := hA _ (L.mem_Aidx_θ'_a a t i)
    have h2 : L.θ' (L.jf _ i) a (d.I.restrict w) = 0 := hB _ (L.mem_Bidx_θ' a t i)
    have h4 : L.γ' (L.jf _ i) (d.I.restrict w) = 0 := hA _ (L.mem_Aidx_γ'_a a t i)
    rw [h1, h2, h4]
    simp
  · intro i
    have h3 := L.V''_spec _ i w hv0.2
    show comb (d.α (L.vtx t)) (lam (L.vtx t) i) w = 0
    rw [h3]
    have h1 : L.θ' (L.jf _ i) (L.vtx t) (d.I.restrict w) = 0 := hA _ (L.mem_Aidx_θ'_v a t i)
    have h4 : L.γ' (L.jf _ i) (d.I.restrict w) = 0 := hA _ (L.mem_Aidx_γ'_v a t i)
    rw [h1, h4]
    simp

/-- **`S'_a ⊆ U_a`** ([Mil26] L1626-L1638): the new domain lies in `U_a = ∩_i D̃_{a,x_i,y_i}`. -/
theorem zeroSet_out_subset_Uset (hadm : d.Adm) (hI : d.I.Nonempty) (a : G₀) :
    ((L.out hadm hI).Svar a).zeroSet ⊆ d.Uset lam L.ω a := by
  intro w hw i
  obtain ⟨hA, hB, hV⟩ := (L.mem_zeroSet_out_Svar hadm hI a w).1 hw
  have h0 := L.vertex a w hA hB hV (i, false)
  have h1 := L.vertex a w hA hB hV (i, true)
  have e0 : L.vtx (i, false) = (L.ω i).1 := by simp [vtx]
  have e1 : L.vtx (i, true) = (L.ω i).2 := by simp [vtx]
  rw [e0] at h0
  rw [e1] at h1
  rw [d.mem_zeroSet_Dtil, d.mem_zeroSet_Dpair]
  exact ⟨⟨h0.1, h1.1⟩, h0.2, h1.2⟩

end LinIn

end Lin

end RestrictedAPInverse.Mil26F
