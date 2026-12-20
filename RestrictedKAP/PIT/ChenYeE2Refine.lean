module

public import RestrictedKAP.PIT.ChenYeE2Defs

/-!
# `lem:refine` over an arbitrary field `E`
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.E

namespace Rf

open RestrictedKAP.PIT.ChenYe.Small

lemma isFormOn_piecewise {E : Type*} [Field E] {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] {S K : Finset ι} (hK : K ⊆ S) {f : (∀ i, G i) → E}
    (hf : IsFormOnE E S f) (a : ∀ i, G i) :
    IsFormOnE E K (fun x => f (K.piecewise x a)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x u v => ?_, fun i hi x c u => ?_⟩
  · by_cases hiK : i ∈ K
    · simp [Finset.piecewise_eq_of_mem _ _ _ hiK, h i hiK]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hiK]
  · have e : ∀ w : G i, K.piecewise (Function.update x i w) a
        = Function.update (K.piecewise x a) i w := fun w =>
      (Finset.update_piecewise_of_mem (s := K) (f := x) (g := a) hi w).symm
    simp only [e]
    exact hf.2.1 i (hK hi) _ u v
  · have e : ∀ w : G i, K.piecewise (Function.update x i w) a
        = Function.update (K.piecewise x a) i w := fun w =>
      (Finset.update_piecewise_of_mem (s := K) (f := x) (g := a) hi w).symm
    simp only [e]
    exact hf.2.2 i (hK hi) _ c u

lemma form_zero_of_span {E : Type*} [Field E] {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (E) (G i)] {S : Finset ι}
    {f : (∀ i, G i) → E} (hf : IsFormOnE E S f) (a b : ∀ i, G i)
    (h0 : ∀ x : ∀ i, G i, (∀ i ∈ S, x i = a i ∨ x i = b i) → f x = 0)
    (c : ∀ i, G i) (hc : ∀ i ∈ S, c i ∈ Submodule.span (E) {a i, b i}) : f c = 0 := by
  have key : ∀ T : Finset ι, ∀ x : ∀ i, G i,
      (∀ i ∈ S, i ∉ T → x i = a i ∨ x i = b i) →
      (∀ i ∈ S, i ∈ T → x i ∈ Submodule.span (E) {a i, b i}) → f x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro x h1 _; exact h0 x (fun i hi => h1 i hi (by simp))
    | insert i0 T hi0 ih =>
      intro x h1 h2
      by_cases hS : i0 ∈ S
      · obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 (h2 i0 hS (by simp))
        have hx : Function.update x i0 (s • a i0 + t • b i0) = x := by
          rw [hst]; simp
        suffices H : f (Function.update x i0 (s • a i0 + t • b i0)) = 0 by rwa [hx] at H
        rw [hf.2.1 i0 hS, hf.2.2 i0 hS, hf.2.2 i0 hS]
        rw [ih (Function.update x i0 (a i0)), ih (Function.update x i0 (b i0))]
        · simp
        · intro i hi hiT
          by_cases h : i = i0
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact h1 i hi (by simp [h, hiT])
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hi0 (h ▸ hiT)
          rw [Function.update_of_ne h]
          exact h2 i hi (Finset.mem_insert_of_mem hiT)
        · intro i hi hiT
          by_cases h : i = i0
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact h1 i hi (by simp [h, hiT])
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hi0 (h ▸ hiT)
          rw [Function.update_of_ne h]
          exact h2 i hi (Finset.mem_insert_of_mem hiT)
      · have : f x = f (Function.update x i0 (a i0)) :=
          hf.1 _ _ fun i hi => by
            have h : i ≠ i0 := fun h => hS (h ▸ hi)
            rw [Function.update_of_ne h]
        rw [this]
        refine ih _ ?_ ?_
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hS (h ▸ hi)
          rw [Function.update_of_ne h]
          exact h1 i hi (by simp [h, hiT])
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hS (h ▸ hi)
          rw [Function.update_of_ne h]
          exact h2 i hi (Finset.mem_insert_of_mem hiT)
  exact key S c (fun i hi hn => absurd hi hn) (fun i hi _ => hc i hi)

/-- Lemma `lem:refine`. -/
theorem lem_refine_E (E : Type*) [Field E] {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (E) (G i)] {s : ℕ}
    (Γ : MixedLinearMapE E G s) (J : Finset ι) (hJ : ∀ j, Γ.supp j ⊆ J) (a : ∀ i, G i)
    (ha : a ∈ Γ.zeroSet) :
    ∃ (s' : ℕ) (Γa : MixedLinearMapE E G s'), s' ≤ (2 ^ J.card - 1) * s ∧
      (∀ j, Γa.supp j ⊆ J) ∧ (Γ.IsHomogeneous → Γa.IsHomogeneous) ∧
      Γa.zeroSet ⊆ Γ.zeroSet ∧
      ∀ b ∈ Γa.zeroSet, ∀ c : ∀ i, G i,
        (∀ i ∈ J, c i ∈ Submodule.span (E) {a i, b i}) → c ∈ Γ.zeroSet := by
  let idx : Type := Σ j : Fin s, ↥((Γ.supp j).powerset.erase ∅)
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  have hmem : ∀ q : idx, q.2.1 ⊆ Γ.supp q.1 ∧ q.2.1.Nonempty := by
    intro q
    obtain ⟨K, hK⟩ := q.2
    rw [Finset.mem_erase, Finset.mem_powerset] at hK
    exact ⟨hK.2, Finset.ne_empty_iff_nonempty.1 hK.1⟩
  let Γa : MixedLinearMapE E G (Fintype.card idx) :=
    ⟨fun n => (e.symm n).2.1,
     fun n x => Γ.comp (e.symm n).1 (((e.symm n).2.1).piecewise x a),
     fun n => isFormOn_piecewise (hmem _).1 (Γ.isFormOn _) a⟩
  have hZ : ∀ b ∈ Γa.zeroSet, ∀ c : ∀ i, G i,
      (∀ i ∈ J, c i ∈ Submodule.span (E) {a i, b i}) → c ∈ Γ.zeroSet := by
    classical
    intro b hb c hc j
    refine form_zero_of_span (Γ.isFormOn j) a b ?_ c (fun i hi => hc i (hJ j hi))
    intro x hx
    set K := (Γ.supp j).filter (fun i => x i = b i) with hKdef
    have hxK : Γ.comp j x = Γ.comp j (K.piecewise b a) := by
      refine (Γ.isFormOn j).1 _ _ fun i hi => ?_
      by_cases hiK : i ∈ K
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiK]
        exact (Finset.mem_filter.1 hiK).2
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiK]
        rcases hx i hi with h | h
        · exact h
        · exact absurd (Finset.mem_filter.2 ⟨hi, h⟩) hiK
    rw [hxK]
    by_cases hK : K = ∅
    · rw [hK, Finset.piecewise_empty]; exact ha j
    · let q : idx := ⟨j, ⟨K, Finset.mem_erase.2 ⟨hK, Finset.mem_powerset.2
        (Finset.filter_subset _ _)⟩⟩⟩
      have h : Γ.comp (e.symm (e q)).1 (((e.symm (e q)).2.1).piecewise b a) = 0 := hb (e q)
      rw [Equiv.symm_apply_apply] at h
      exact h
  refine ⟨Fintype.card idx, Γa, ?_, ?_, ?_, ?_, hZ⟩
  · rw [Fintype.card_sigma]
    have : ∀ j : Fin s, Fintype.card ↥((Γ.supp j).powerset.erase ∅) ≤ 2 ^ J.card - 1 := by
      intro j
      rw [Fintype.card_coe, Finset.card_erase_of_mem (by simp), Finset.card_powerset]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
        (Finset.card_le_card (hJ j))) 1
    calc ∑ j : Fin s, Fintype.card ↥((Γ.supp j).powerset.erase ∅)
        ≤ ∑ j : Fin s, (2 ^ J.card - 1) := Finset.sum_le_sum fun j _ => this j
      _ = (2 ^ J.card - 1) * s := by simp [mul_comm]
  · intro n
    exact (hmem _).1.trans (hJ _)
  · intro _ n
    exact (hmem _).2
  · intro b hb
    refine hZ b hb b fun i _ => Submodule.subset_span (by simp)


end Rf

alias lem_refine_E := Rf.lem_refine_E

end RestrictedKAP.PIT.ChenYe.E
