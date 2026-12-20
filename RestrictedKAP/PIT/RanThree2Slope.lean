module

public import RestrictedKAP.PIT.RanThree2In

/-!
# Arity three: `HasSlope` on the pairs gives the dual slope of the system of binary factors
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse

section Slope

variable {p : ℕ} [Fact p.Prime] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 3)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- The cutting map of slot `i`: old unaries and extra functionals. -/
def cutMap (J₀ : Fin m₀ → Finset (Fin 3)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) {κ : Type}
    (i : Fin 3) (μ : G i →ₗ[ZMod p] (κ → ZMod p)) :
    G i →ₗ[ZMod p] (Fin m₀ ⊕ κ → ZMod p) :=
  LinearMap.pi (Sum.elim (fun j => LinearMap.proj j ∘ₗ uMap J₀ φ₀ i)
    (fun k => LinearMap.proj k ∘ₗ μ))

theorem cutMap_inl {κ : Type} (i : Fin 3) (μ : G i →ₗ[ZMod p] (κ → ZMod p)) (y : G i)
    (j : Fin m₀) : cutMap J₀ φ₀ i μ y (Sum.inl j) = uMap J₀ φ₀ i y j := rfl

theorem cutMap_inr {κ : Type} (i : Fin 3) (μ : G i →ₗ[ZMod p] (κ → ZMod p)) (y : G i)
    (k : κ) : cutMap J₀ φ₀ i μ y (Sum.inr k) = μ y k := rfl

theorem cutMap_zero {κ : Type} {i : Fin 3} {μ : G i →ₗ[ZMod p] (κ → ZMod p)} {y : G i}
    (h : cutMap J₀ φ₀ i μ y = 0) : y ∈ Y0 J₀ φ₀ i ∧ μ y = 0 := by
  constructor
  · show uMap J₀ φ₀ i y = 0
    funext j
    exact congrFun h (Sum.inl j)
  · funext k
    exact congrFun h (Sum.inr k)

theorem slope_bridge (hP : ProperFactors p J₀ φ₀) {L : ℝ}
    (hs : ∀ I : Finset (Fin 3), 2 ≤ I.card → I ⊂ Finset.univ → HasSlope p J₀ φ₀ I L) :
    (sysOf hP).Slope (sysOf hP).supp (Y0 J₀ φ₀) L := by
  classical
  intro u W hW hpos
  have hfr : finrank (ZMod p) (W.map (extB (p := p) J₀)) = finrank (ZMod p) W :=
    (Submodule.equivMapOfInjective (extB (p := p) J₀) extB_inj W).finrank_eq.symm
  have hI2 : 2 ≤ ({u}ᶜ : Finset (Fin 3)).card := by
    rw [Finset.card_compl]
    simp
  have hIss : ({u}ᶜ : Finset (Fin 3)) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    simp
  have hsupp : ∀ c ∈ W, ∀ j, extB J₀ c j ≠ 0 → J₀ j = ({u}ᶜ : Finset (Fin 3)) := by
    intro c hc j hj
    by_cases h2 : (J₀ j).card = 2
    · have h3 : c ⟨j, h2⟩ ≠ 0 := by
        rw [← extB_val c ⟨j, h2⟩]
        exact hj
      have h4 : (sysOf hP).v ⟨j, h2⟩ = u := by
        by_contra hne
        exact h3 (hW hc _ hne)
      rw [J_eq hP ⟨j, h2⟩]
      exact congrArg (fun a => ({a}ᶜ : Finset (Fin 3))) h4
    · exact absurd (extB_not c h2) hj
  obtain ⟨c', hc'W, hc'⟩ := hs _ hI2 hIss (W.map (extB (p := p) J₀)) (by
    rintro c' hc' j hj
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hc'
    exact hsupp c hc j hj) (by rw [hfr]; exact hpos)
  obtain ⟨c, hcW, rfl⟩ := Submodule.mem_map.1 hc'W
  refine ⟨c, hcW, fun N hN => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hc' (cd (Y0 J₀ φ₀) N) (by rw [hfr]; exact hcon) ?_
  set I : Finset (Fin 3) := {u}ᶜ with hI
  set α : (∀ i, G i) → ZMod p := fun x => ∑ j, extB J₀ c j * φ₀ j x with hα
  have hαQ : ∀ x, α x = (sysOf hP).Qf c x := fun x => sum_extB c (fun j => φ₀ j x)
  have hαf : IsFormOn p I α := by
    refine Ledger.isFormOn_sum _ (fun j x => extB J₀ c j * φ₀ j x) (fun j _ => ?_)
    by_cases h0 : extB J₀ c j = 0
    · simp only [h0, zero_mul]
      exact Ledger.isFormOn_zero _
    · have := hsupp c hcW j h0
      exact Ledger.isFormOn_smul _ (this ▸ (hP j).2.2)
  choose n μ hn hμ using fun i => exists_cutmap (Y0 J₀ φ₀ i) (N i)
  have hvan : ∀ x, (∀ i ∈ I, cutMap J₀ φ₀ i (μ i) (x i) = 0) → α x = 0 := by
    intro x hx
    have h1 : α x = α (Function.update x u 0) := by
      refine hαf.1 _ _ (fun i hi => ?_)
      have : i ≠ u := by simpa [hI] using hi
      rw [Function.update_of_ne this]
    rw [h1, hαQ]
    have hb : ∀ i, Function.update x u 0 i ∈ Y0 J₀ φ₀ i ∧ Function.update x u 0 i ∈ N i := by
      intro i
      rcases eq_or_ne i u with rfl | hiu
      · rw [Function.update_self]
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · rw [Function.update_of_ne hiu]
        have hiI : i ∈ I := by simpa [hI] using hiu
        obtain ⟨h2, h3⟩ := cutMap_zero (hx i hiI)
        exact ⟨h2, hμ i _ h2 h3⟩
    exact hN _ (fun i => (hb i).2) (fun i => (hb i).1)
  obtain ⟨g, hg, hfx⟩ := decomp (fun i => cutMap J₀ φ₀ i (μ i)) I (Finset.Subset.refl _) α hαf hvan
  refine ⟨fun x => ∑ q : (Σ i : I, Fin (n i.1)), μ q.1.1 (x q.1.1) q.2 * g q.1.1 (Sum.inr q.2) x,
    ?_, fun j x => ∑ i ∈ I, if J₀ j = {i} then g i (Sum.inl j) x else 0, ?_, ?_⟩
  · refine prOn_of_fintype (σ := Σ i : I, Fin (n i.1)) I (fun q => {q.1.1})
      (fun q x => μ q.1.1 (x q.1.1) q.2) (fun q => g q.1.1 (Sum.inr q.2)) (fun q => ?_)
      (fun x => rfl) ?_
    · refine ⟨Finset.singleton_nonempty _, single_ssub u _ q.1.2, ?_, hg _ q.1.2 _⟩
      exact isFormOn_slot q.1.1 (LinearMap.proj q.2 ∘ₗ μ q.1.1)
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, hn]
      rw [Finset.sum_coe_sort I (fun i => cdim (Y0 J₀ φ₀ i) (N i))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  · intro j _
    refine Ledger.isFormOn_sum _ (fun i x => if J₀ j = {i} then g i (Sum.inl j) x else 0)
      (fun i hi => ?_)
    by_cases h : J₀ j = {i}
    · simp only [h, if_true]
      exact hg i hi _
    · simp only [h, if_false]
      exact Ledger.isFormOn_zero _
  · intro x
    have key : ∀ j, ∀ i ∈ I, cutMap J₀ φ₀ i (μ i) (x i) (Sum.inl j) * g i (Sum.inl j) x =
        if J₀ j ⊂ I then φ₀ j x * (if J₀ j = {i} then g i (Sum.inl j) x else 0) else 0 := by
      intro j i hi
      rw [cutMap_inl, uMap_apply hP]
      by_cases h : J₀ j = {i}
      · have : J₀ j ⊂ I := h ▸ single_ssub u i hi
        rw [if_pos h, if_pos this, if_pos h]
      · simp [h]
    have e1 : ∑ i ∈ I, ∑ j, cutMap J₀ φ₀ i (μ i) (x i) (Sum.inl j) * g i (Sum.inl j) x =
        ∑ j ∈ Finset.univ.filter (fun j => J₀ j ⊂ I), φ₀ j x *
          ∑ i ∈ I, if J₀ j = {i} then g i (Sum.inl j) x else 0 := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_congr rfl (key j)]
      by_cases hss : J₀ j ⊂ I
      · simp [hss, Finset.mul_sum]
      · simp [hss]
    have e2 : ∑ i ∈ I, ∑ k, cutMap J₀ φ₀ i (μ i) (x i) (Sum.inr k) * g i (Sum.inr k) x =
        ∑ q : (Σ i : I, Fin (n i.1)), μ q.1.1 (x q.1.1) q.2 * g q.1.1 (Sum.inr q.2) x := by
      rw [Fintype.sum_sigma]
      rw [← Finset.sum_coe_sort I]
      rfl
    beta_reduce
    rw [hfx x]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [e1, e2]
    ring

end Slope

end RestrictedKAP.PIT.RanSteps.Three
