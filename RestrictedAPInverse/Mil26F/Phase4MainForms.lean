module

public import RestrictedAPInverse.Mil26F.Phase4S1Main
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineGlobal

/-!
# [Mil26] Phase 4, `phase4mainres`: the variety `U ⊆ G_{[0,k]}` and the map `Φ`

Definition of `Φ` in the proof of `phase4mainres` (arXiv:2609.33733v2/multihom2.tex L1976-L1978): "we may define a multilinear variety
`U = (S × G_{[k]}) ∩ (G_0 × W') ∩ V'`. Define `Φ(a, x_{[k]}) = θ_a(x_{[k]})`. Clearly, it is multilinear in `G_{[k]}`. For
the direction `G_0` … showing that `Φ` is affine in direction `G_0`."

* `ph4m_subML f`: the forms `x ↦ f_j(x_0)` on the coordinate `0` (they cut out `S × G_{[k]}`).
* `ph4m_sysML γ`: the linear system `γ` as a mixed-linear map on `G_{[0,k]}` (the variety `V'` whose slices are the `V'_x`).
* `ph4m_assemble`: for `β = (S × G_{[k]}) ∩ (G_0 × W') ∩ V'` (padded by zero forms): `Φ(a, x) = θ_a(x)` is affine in the
  direction `0` (in the additive-quadruple form `CombineGlobal.AffineDir0`) and multilinear in the directions `[k]` on
  `{β = 0}`, and the display `PetEqn4` (the repaired `PET:eqn4`) holds for every `x` of the projection
  variety, given the count of 16-tuples on `W' ∩ V'_x ∩ ⋂ V'_{y_i}`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Forms

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] {c r s : ℕ}

/-- The forms `x ↦ f_j(x_0)` on the coordinate `0`. -/
def ph4m_subML (f : Fin c → G 0 →+ ZMod p) : MixedLinearMap p G c where
  supp _ := {0}
  comp j x := f j (x 0)
  isFormOn j := by
    refine ⟨fun x y h => by beta_reduce; rw [h 0 (Finset.mem_singleton_self 0)], fun i hi x a b => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hi
    beta_reduce
    simp only [Function.update_self, map_add]

/-- A linear system `(V_x)_{x ∈ G_0}` of varieties in `G_{[k]}` as a mixed-linear map on `G_{[0,k]}`. -/
def ph4m_sysML (γ : LinSys p (G 0) (fun i : Fin k => G i.succ) r) : MixedLinearMap p G r where
  supp j := insert 0 ((γ.supp j).map (Fin.succEmb k))
  comp j x := γ.comp j (x 0) (Fin.tail x)
  isFormOn j := by
    refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
    · beta_reduce
      rw [h 0 (Finset.mem_insert_self _ _)]
      exact (γ.isFormOn j (y 0)).1 _ _ fun i hi =>
        h i.succ (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, hi, rfl⟩))
    · beta_reduce
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simp only [Function.update_self, Fin.tail_update_zero]
        exact γ.additive j _ a b
      · obtain ⟨l, hl, hli⟩ := Finset.mem_map.1 hi'
        have hli' : i = l.succ := hli.symm
        subst hli'
        have h0 : ∀ v : G l.succ, (Function.update x l.succ v) 0 = x 0 := fun v =>
          Function.update_of_ne (Fin.succ_ne_zero l).symm _ _
        simp only [h0, Fin.tail_update_succ]
        exact (γ.isFormOn j (x 0)).2 l hl (Fin.tail x) a b

lemma ph4m_mem_subML (f : Fin c → G 0 →+ ZMod p) (x : ∀ i, G i) :
    x ∈ (ph4m_subML f : MixedLinearMap p G c).zeroSet ↔ ∀ j, f j (x 0) = 0 := Iff.rfl

lemma ph4m_mem_sysML (γ : LinSys p (G 0) (fun i : Fin k => G i.succ) r) (x : ∀ i, G i) :
    x ∈ (ph4m_sysML γ).zeroSet ↔ Fin.tail x ∈ γ.zeroSet (x 0) := Iff.rfl

open Classical in
/-- The zero set of `tailSlice`: the components whose coordinate set meets `[k]`. -/
lemma ph4m_mem_tailSlice (β : MixedLinearMap p G r) (z : G 0) (w : ∀ i : Fin k, G i.succ) :
    w ∈ (tailSlice β z).zeroSet ↔ ∀ j, (∃ i : Fin k, i.succ ∈ β.supp j) → β.comp j (Fin.cons z w) = 0 := by
  constructor
  · intro h j hj
    have := h j
    simpa [tailSlice, hj] using this
  · intro h j
    by_cases hj : ∃ i : Fin k, i.succ ∈ β.supp j
    · simpa [tailSlice, hj] using h j hj
    · simp [tailSlice, hj]

lemma ph4m_tailSlice_append (β₁ : MixedLinearMap p G r) (β₂ : MixedLinearMap p G s) (z : G 0)
    (w : ∀ i : Fin k, G i.succ) :
    w ∈ (tailSlice (β₁.append β₂) z).zeroSet ↔ w ∈ (tailSlice β₁ z).zeroSet ∧ w ∈ (tailSlice β₂ z).zeroSet := by
  simp only [ph4m_mem_tailSlice]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h (Fin.castAdd s j) (by simpa [MixedLinearMap.append] using hj)
      simpa [MixedLinearMap.append] using this
    · have := h (Fin.natAdd r j) (by simpa [MixedLinearMap.append] using hj)
      simpa [MixedLinearMap.append] using this
  · rintro ⟨h1, h2⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hj
      have := h1 j (by simpa [MixedLinearMap.append] using hj)
      simpa [MixedLinearMap.append] using this
    · intro hj
      have := h2 j (by simpa [MixedLinearMap.append] using hj)
      simpa [MixedLinearMap.append] using this

lemma ph4m_subZeroSet_append_left (β₁ : MixedLinearMap p G r) (β₂ : MixedLinearMap p G s)
    (I : Finset (Fin (k + 1))) {x : ∀ i, G i} (h : x ∈ (β₁.append β₂).subZeroSet I) : x ∈ β₁.subZeroSet I := by
  intro j hj
  have := h (Fin.castAdd s j) (by simpa [MixedLinearMap.append] using hj)
  simpa [MixedLinearMap.append] using this

end Forms

section Assemble

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] {c s r pad t : ℕ}

open Classical in
/-- **The definition of `Φ` in `phase4mainres`** ([Mil26] L1976-L1978), with the conclusion in the form of the display `PetEqn4`
(as used in the application of Phase 4). `S = {a : f(a) = 0}` is the subspace, `W` the variety `W'`, `γ` the linear system `V'`,
`θ_a` the maps; `hquad` is the respectedness of additive quadruples in `S` and `hcount` the count of 16-tuples. -/
theorem ph4m_assemble (hk : 1 ≤ k) (f : Fin c → G 0 →+ ZMod p) (W : MixedLinearMap p (fun i : Fin k => G i.succ) s)
    (hW : W.IsHomogeneous) (γ : LinSys p (G 0) (fun i : Fin k => G i.succ) r)
    (θ : G 0 → (∀ i : Fin k, G i.succ) → H)
    (hml : ∀ a, (∀ j, f j a = 0) → IsMultilinearOn (W.zeroSet ∩ γ.zeroSet a) (θ a))
    (hquad : ∀ a₁ a₂ a₃ a₄ : G 0, (∀ j, f j a₁ = 0) → (∀ j, f j a₂ = 0) → (∀ j, f j a₃ = 0) → (∀ j, f j a₄ = 0) →
      a₁ + a₂ = a₃ + a₄ → ∀ y ∈ W.zeroSet, y ∈ γ.zeroSet a₁ → y ∈ γ.zeroSet a₂ → y ∈ γ.zeroSet a₃ →
        y ∈ γ.zeroSet a₄ → θ a₁ y + θ a₂ y = θ a₃ y + θ a₄ y)
    (X₃ : Finset (G 0)) (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H t)
    (hcount : ∀ a, (∀ j, f j a = 0) →
      Real.exp (-((c + s + r + pad : ℕ) : ℝ)) * (Fintype.card (G 0) : ℝ) ^ 15 ≤
        ((Finset.univ.filter fun y : Fin 16 → G 0 => (∀ j, y j ∈ X₃) ∧ altSum y = a ∧
          ∀ w ∈ W.zeroSet, w ∈ γ.zeroSet a → (∀ j, w ∈ γ.zeroSet (y j)) →
            θ a w = altMap (fun z w => (φ3 z).toFun w) y w).card : ℝ)) :
    ∃ β : MixedLinearMap p G (c + s + r + pad), β.IsHomogeneous ∧
      CombineGlobal.AffineDir0 β.zeroSet (fun x => θ (x 0) (Fin.tail x)) ∧
      IsMultilinearOnCoords {i | i ≠ 0} β.zeroSet (fun x => θ (x 0) (Fin.tail x)) ∧
      ∀ x : G 0, (Fin.cons x 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1))) →
        PetEqn4 ((c + s + r + pad : ℕ) : ℝ) β (fun x => θ (x 0) (Fin.tail x)) X₃ φ3 x := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨β, hβdef⟩ : ∃ β : MixedLinearMap p G (c + s + r + pad),
      β = (((ph4m_subML f).append (CombineGlobal.liftTail W)).append (ph4m_sysML γ)).append (ph4t_zeroML p G pad) :=
    ⟨_, rfl⟩
  have hβh : β.IsHomogeneous := by
    rw [hβdef]
    refine ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append (ph4s1_isHomogeneous_append ?_ ?_) ?_) ?_
    · exact fun _ => Finset.singleton_nonempty 0
    · exact CombineGlobal.liftTail_isHomogeneous hW
    · exact fun j => ⟨0, Finset.mem_insert_self _ _⟩
    · exact fun _ => Finset.univ_nonempty
  have hβmem : ∀ x : ∀ i, G i, x ∈ β.zeroSet ↔
      (∀ j, f j (x 0) = 0) ∧ Fin.tail x ∈ W.zeroSet ∧ Fin.tail x ∈ γ.zeroSet (x 0) := by
    intro x
    rw [hβdef, MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun j => rfl⟩
  have hslice : ∀ (z : G 0) (w : ∀ i : Fin k, G i.succ),
      w ∈ (tailSlice β z).zeroSet ↔ w ∈ W.zeroSet ∧ w ∈ γ.zeroSet z := by
    intro z w
    rw [hβdef, ph4m_tailSlice_append, ph4m_tailSlice_append, ph4m_tailSlice_append]
    simp only [ph4m_mem_tailSlice]
    constructor
    · rintro ⟨⟨⟨-, h2⟩, h3⟩, -⟩
      refine ⟨fun j => ?_, fun j => ?_⟩
      · obtain ⟨i, hi⟩ := hW j
        have := h2 j ⟨i, Finset.mem_map.2 ⟨i, hi, rfl⟩⟩
        simpa [CombineGlobal.liftTail] using this
      · obtain ⟨i, hi⟩ := γ.supp_nonempty j
        have := h3 j ⟨i, Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, hi, rfl⟩)⟩
        simpa [ph4m_sysML] using this
    · rintro ⟨h2, h3⟩
      refine ⟨⟨⟨fun j hj => ?_, fun j _ => ?_⟩, fun j _ => ?_⟩, fun j _ => rfl⟩
      · obtain ⟨i, hi⟩ := hj
        exact absurd (Finset.mem_singleton.1 hi) (Fin.succ_ne_zero i)
      · have := h2 j
        simpa [CombineGlobal.liftTail] using this
      · have := h3 j
        simpa [ph4m_sysML] using this
  refine ⟨β, hβh, ?_, ?_, ?_⟩
  · -- affine in the direction `0`
    intro x a₁ a₂ a₃ a₄ hadd h1 h2 h3 h4
    rw [hβmem] at h1 h2 h3 h4
    simp only [Function.update_self, Fin.tail_update_zero] at h1 h2 h3 h4 ⊢
    exact hquad a₁ a₂ a₃ a₄ h1.1 h2.1 h3.1 h4.1 hadd _ h1.2.1 h1.2.2 h2.2.2 h3.2.2 h4.2.2
  · -- multilinear in the directions `[k]`
    intro i hi x a b ha hb hab
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hi
    rw [hβmem] at ha hb hab
    have h0 : ∀ v : G l.succ, (Function.update x l.succ v) 0 = x 0 := fun v =>
      Function.update_of_ne (Fin.succ_ne_zero l).symm _ _
    simp only [h0, Fin.tail_update_succ] at ha hb hab ⊢
    exact hml (x 0) ha.1 l (Fin.tail x) a b ⟨ha.2.1, ha.2.2⟩ ⟨hb.2.1, hb.2.2⟩ ⟨hab.2.1, hab.2.2⟩
  · -- the display `PetEqn4`
    intro x hx
    have hfx : ∀ j, f j x = 0 := by
      rw [hβdef] at hx
      have h1 := ph4m_subZeroSet_append_left _ _ _
        (ph4m_subZeroSet_append_left _ _ _ (ph4m_subZeroSet_append_left _ _ _ hx))
      intro j
      have := h1 j (Finset.Subset.refl _)
      simpa [ph4m_subML] using this
    unfold PetEqn4
    refine (hcount x hfx).trans (ph4x_card_filter_mono fun y hy => ⟨hy.1, hy.2.1, fun w hw hwy => ?_⟩)
    rw [hslice] at hw
    have := hy.2.2 w hw.1 hw.2 (fun j => ((hslice (y j) w).1 (hwy j).1).2)
    simpa using this

end Assemble

end RestrictedAPInverse.Mil26F
