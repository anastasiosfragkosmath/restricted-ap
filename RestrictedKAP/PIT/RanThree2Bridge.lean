module

public import RestrictedKAP.PIT.RanThree2Abs

/-!
# Arity three: the translation layer between forms (`IsFormOn`) and the dual language of boxes

Generic lemmas: a form vanishing on a box cut out by linear functionals is a combination of
these functionals with forms on the remaining slots (`decomp`); packaging of partition-rank and
ideal presentations indexed by arbitrary finite types.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse

section LinAlg

variable {F : Type*} [Field F] {E E' : Type*} [AddCommGroup E] [Module F E] [AddCommGroup E']
  [Module F E']

theorem exists_pinv (ℓ : E →ₗ[F] E') : ∃ r : E' →ₗ[F] E, ∀ y, ℓ (r (ℓ y)) = ℓ y := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective ℓ.rangeRestrict
    (LinearMap.range_rangeRestrict ℓ)
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range ℓ).subtype
    (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ q, fun y => ?_⟩
  have h1 : q (ℓ y) = ℓ.rangeRestrict y := by
    have := congrArg (fun f => f (ℓ.rangeRestrict y)) hq
    simpa using this
  have h2 : ∀ z, ℓ (s z) = z := fun z => by
    have := congrArg (fun f => (f z : E')) hs
    simpa using this
  rw [LinearMap.comp_apply, h1, h2]
  rfl

theorem exists_cutmap [FiniteDimensional F E] (Y N : Submodule F E) :
    ∃ (n : ℕ) (μ : E →ₗ[F] (Fin n → F)), n = cdim Y N ∧ ∀ y ∈ Y, μ y = 0 → y ∈ N := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Y
  set A' := (N ⊓ Y) ⊔ C with hA'
  refine ⟨finrank F (E ⧸ A'), ((Module.finBasis F (E ⧸ A')).equivFun : _ →ₗ[F] _) ∘ₗ A'.mkQ,
    ?_, ?_⟩
  · have h1 := Submodule.finrank_quotient_add_finrank A'
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (N ⊓ Y) C
    have h3 : (N ⊓ Y) ⊓ C = ⊥ := by
      rw [eq_bot_iff, ← hC.inf_eq_bot]
      exact inf_le_inf_right _ inf_le_right
    have h4 := Submodule.finrank_add_eq_of_isCompl hC
    rw [h3, finrank_bot, ← hA'] at h2
    unfold cdim
    omega
  · intro y hy h
    have h0 : A'.mkQ y = 0 := by
      have := (Module.finBasis F (E ⧸ A')).equivFun.injective (a₁ := A'.mkQ y) (a₂ := 0)
      apply this
      simpa using h
    have hm : y ∈ A' := by simpa using h0
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hm
    have hcY : c ∈ Y := by
      have := Y.sub_mem hy ha.2
      simpa using this
    have : c ∈ Y ⊓ C := ⟨hcY, hc⟩
    rw [hC.inf_eq_bot] at this
    rw [(Submodule.mem_bot F).1 this, add_zero]
    exact ha.1

end LinAlg

section Forms

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem lin_of_form {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    {i : Fin d} (hi : i ∈ I) (x : ∀ i, G i) :
    IsLinearMap (ZMod p) (fun y => f (Function.update x i y)) :=
  ⟨hf.2 i hi x, fun c a => by simpa using hf.map_update_smul hi x c a⟩

theorem isFormOn_of_lin {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p}
    (h1 : ∀ x y, (∀ i ∈ I, x i = y i) → f x = f y)
    (h2 : ∀ i ∈ I, ∀ x, IsLinearMap (ZMod p) (fun y => f (Function.update x i y))) :
    IsFormOn p I f :=
  ⟨h1, fun i hi x a b => (h2 i hi x).map_add a b⟩

open Classical in
/-- The linear functional `y ↦ f (0, …, y, …, 0)` (`y` in slot `u`), or `0` if this is not
linear. -/
def slotLin (f : (∀ i, G i) → ZMod p) (u : Fin d) : G u →ₗ[ZMod p] ZMod p :=
  if h : IsLinearMap (ZMod p) (fun y : G u => f (Function.update 0 u y)) then h.mk' _ else 0

theorem slotLin_apply {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    {u : Fin d} (hu : u ∈ I) (y : G u) : slotLin f u y = f (Function.update 0 u y) := by
  unfold slotLin
  rw [dif_pos (lin_of_form hf hu 0)]
  rfl

theorem slotLin_eq {f : (∀ i, G i) → ZMod p} {u : Fin d} (hf : IsFormOn p {u} f)
    (x : ∀ i, G i) : slotLin f u (x u) = f x := by
  rw [slotLin_apply hf (Finset.mem_singleton_self u)]
  refine hf.1 _ _ (fun i hi => ?_)
  obtain rfl := Finset.mem_singleton.1 hi
  simp

theorem isFormOn_slot (u : Fin d) (φ : G u →ₗ[ZMod p] ZMod p) :
    IsFormOn p {u} (fun x : ∀ i, G i => φ (x u)) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · show φ (x u) = φ (y u)
    rw [h u (Finset.mem_singleton_self u)]
  · obtain rfl := Finset.mem_singleton.1 hi
    simp

theorem isFormOn_fix {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (i : Fin d) (a : G i) : IsFormOn p (I \ {i}) (fun x => f (Function.update x i a)) := by
  refine ⟨fun x y h => hf.1 _ _ (fun j hj => ?_), fun j hj x u v => ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (Finset.mem_sdiff.2 ⟨hj, by simpa using hji⟩)
  · obtain ⟨hjI, hji⟩ := Finset.mem_sdiff.1 hj
    have hji : j ≠ i := by simpa using hji
    have e : ∀ w, Function.update (Function.update x j w) i a =
        Function.update (Function.update x i a) j w := fun w =>
      Function.update_comm hji _ _ _
    simp only [e]
    exact hf.2 j hjI _ _ _

theorem isFormOn_compSlot {I : Finset (Fin d)} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (i : Fin d) (M : G i →ₗ[ZMod p] G i) :
    IsFormOn p I (fun x => f (Function.update x i (M (x i)))) := by
  refine ⟨fun x y h => ?_, fun j hj x u v => ?_⟩
  · by_cases hi : i ∈ I
    · beta_reduce
      rw [h i hi]
      refine hf.1 _ _ (fun j hj => ?_)
      rcases eq_or_ne j i with rfl | hji
      · simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact h j hj
    · refine hf.1 _ _ (fun j hj => ?_)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j hj
  · beta_reduce
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Function.update_idem, map_add]
      exact hf.2 j hj _ _ _
    · have e : ∀ w, Function.update (Function.update x j w) i (M (Function.update x j w i)) =
          Function.update (Function.update x i (M (x i))) j w := fun w => by
        rw [Function.update_of_ne (Ne.symm hji)]
        exact Function.update_comm hji _ _ _
      simp only [e]
      exact hf.2 j hj _ _ _

/-- **Vanishing on a box ⟹ ideal of the cutting functionals.** -/
theorem decomp {I : Finset (Fin d)} {κ : Fin d → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (ℓ : ∀ i, G i →ₗ[ZMod p] (κ i → ZMod p)) :
    ∀ A : Finset (Fin d), A ⊆ I → ∀ f : (∀ i, G i) → ZMod p, IsFormOn p I f →
      (∀ x, (∀ i ∈ A, ℓ i (x i) = 0) → f x = 0) →
      ∃ g : ∀ i, κ i → (∀ i, G i) → ZMod p, (∀ i ∈ A, ∀ k, IsFormOn p (I \ {i}) (g i k)) ∧
        ∀ x, f x = ∑ i ∈ A, ∑ k, ℓ i (x i) k * g i k x := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _ f hf hv
    exact ⟨fun _ _ _ => 0, by simp, fun x => by simpa using hv x (by simp)⟩
  | insert i A hi ih =>
    intro hA f hf hv
    have hiI : i ∈ I := hA (Finset.mem_insert_self _ _)
    obtain ⟨r, hr⟩ := exists_pinv (ℓ i)
    set π : G i →ₗ[ZMod p] G i := LinearMap.id - r ∘ₗ ℓ i with hπ
    have hπk : ∀ y, ℓ i (π y) = 0 := fun y => by simp [hπ, hr]
    obtain ⟨g', hg', hf'⟩ := ih (fun j hj => hA (Finset.mem_insert_of_mem hj))
      (fun x => f (Function.update x i (π (x i)))) (isFormOn_compSlot hf i π) (fun x hx => by
        apply hv
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [hπk]
        · have : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne this]
          exact hx j hj)
    refine ⟨Function.update g' i
      (fun k x => f (Function.update x i (r (fun j => if k = j then 1 else 0)))), ?_, ?_⟩
    · intro j hj k
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact isFormOn_fix hf _ _
      · have : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne this]
        exact hg' j hj k
    · intro x
      rw [Finset.sum_insert hi, Function.update_self]
      have h2 : ∑ j ∈ A, ∑ k, ℓ j (x j) k * Function.update g' i
          (fun k x => f (Function.update x i (r (fun j => if k = j then 1 else 0)))) j k x =
          ∑ j ∈ A, ∑ k, ℓ j (x j) k * g' j k x :=
        Finset.sum_congr rfl (fun j hj => by
          have hji : j ≠ i := by rintro rfl; exact hi hj
          rw [Function.update_of_ne hji])
      rw [h2, ← hf' x]
      have hl := lin_of_form hf hiI x
      have e1 : x i = π (x i) + r (ℓ i (x i)) := by simp [hπ]
      have e2 := LinearMap.pi_apply_eq_sum_univ r (ℓ i (x i))
      have e3 : f x = hl.mk' _ (x i) := by simp
      have e4 : hl.mk' _ (x i) = hl.mk' _ (π (x i)) + hl.mk' _ (r (ℓ i (x i))) := by
        rw [← map_add, ← e1]
      rw [e3, e4, e2, map_sum]
      simp only [map_smul, smul_eq_mul, IsLinearMap.mk'_apply]
      ring

end Forms

end RestrictedKAP.PIT.RanSteps.Three
