module

public import RestrictedKAP.PIT.Thm14S4

/-!
# Arity four, stages (S1) and (S6): box calculus for lists of factors (any arity)

For a list `(J₀, φ₀)` of proper factors on `Fin d`: the box `yBox` cut out by the unary factors, the
cutting maps, and `box_relrank`: a form on a support `I` (`2 ≤ |I|`) vanishing on a box
`(yBox ⊓ N)` has relative rank `≤ ∑_{i ∈ I} codim` modulo the unary factors on the support `I`.
This is the generic form of `slope_bridge` of `RanThree2Slope` (arity three).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14S16
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (slotLin slotLin_eq slotLin_apply lin_of_form isFormOn_slot
  isFormOn_fix decomp exists_cutmap prOn_of_fintype inIdealOf_indexed cdim)

section Box

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin d)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- The unary factors of slot `u`, as a linear map. -/
def unMap (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (u : Fin d) :
    G u →ₗ[ZMod p] (Fin m₀ → ZMod p) :=
  LinearMap.pi fun j => if J₀ j = {u} then slotLin (φ₀ j) u else 0

theorem unMap_apply (hP : ProperFactors p J₀ φ₀) (u : Fin d) (x : ∀ i, G i) (j : Fin m₀) :
    unMap J₀ φ₀ u (x u) j = if J₀ j = {u} then φ₀ j x else 0 := by
  unfold unMap
  rw [LinearMap.pi_apply]
  split_ifs with h
  · exact slotLin_eq (h ▸ (hP j).2.2) x
  · rfl

/-- The box cut out by the unary factors. -/
def yBox (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (u : Fin d) :
    Submodule (ZMod p) (G u) :=
  LinearMap.ker (unMap J₀ φ₀ u)

theorem yBox_spec (hP : ProperFactors p J₀ φ₀) {u : Fin d} {j : Fin m₀} (hj : J₀ j = {u})
    {x : ∀ i, G i} (hx : x u ∈ yBox J₀ φ₀ u) : φ₀ j x = 0 := by
  have h1 : unMap J₀ φ₀ u (x u) = 0 := hx
  have h2 := unMap_apply hP u x j
  rw [h1, if_pos hj] at h2
  exact h2.symm

/-- The cutting map of slot `i`: old unaries and extra functionals. -/
def cutM (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) {κ : Type}
    (i : Fin d) (μ : G i →ₗ[ZMod p] (κ → ZMod p)) : G i →ₗ[ZMod p] (Fin m₀ ⊕ κ → ZMod p) :=
  LinearMap.pi (Sum.elim (fun j => LinearMap.proj j ∘ₗ unMap J₀ φ₀ i)
    (fun k => LinearMap.proj k ∘ₗ μ))

theorem cutM_inl {κ : Type} (i : Fin d) (μ : G i →ₗ[ZMod p] (κ → ZMod p)) (y : G i)
    (j : Fin m₀) : cutM J₀ φ₀ i μ y (Sum.inl j) = unMap J₀ φ₀ i y j := rfl

theorem cutM_inr {κ : Type} (i : Fin d) (μ : G i →ₗ[ZMod p] (κ → ZMod p)) (y : G i)
    (k : κ) : cutM J₀ φ₀ i μ y (Sum.inr k) = μ y k := rfl

theorem cutM_zero {κ : Type} {i : Fin d} {μ : G i →ₗ[ZMod p] (κ → ZMod p)} {y : G i}
    (h : cutM J₀ φ₀ i μ y = 0) : y ∈ yBox J₀ φ₀ i ∧ μ y = 0 := by
  constructor
  · show unMap J₀ φ₀ i y = 0
    funext j
    exact congrFun h (Sum.inl j)
  · funext k
    exact congrFun h (Sum.inr k)

theorem single_ssub_of_card {I : Finset (Fin d)} (hI : 2 ≤ I.card) {i : Fin d} (hi : i ∈ I) :
    ({i} : Finset (Fin d)) ⊂ I := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi, fun h => ?_⟩
  rw [← h] at hI
  simp at hI

/-- **A form on `I` vanishing on a box has small relative rank.** -/
theorem box_relrank (hP : ProperFactors p J₀ φ₀) {I : Finset (Fin d)} (hI : 2 ≤ I.card)
    {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) (N : ∀ i, Submodule (ZMod p) (G i))
    (hv : ∀ x : ∀ i, G i, (∀ i ∈ I, x i ∈ yBox J₀ φ₀ i ∧ x i ∈ N i) → α x = 0) :
    RelRankOnLE p I (Finset.univ.filter fun j => J₀ j ⊂ I) J₀ φ₀ α
      (∑ i ∈ I, cdim (yBox J₀ φ₀ i) (N i)) := by
  classical
  choose n μ hn hμ using fun i => exists_cutmap (yBox J₀ φ₀ i) (N i)
  have hvan : ∀ x : ∀ i, G i, (∀ i ∈ I, cutM J₀ φ₀ i (μ i) (x i) = 0) → α x = 0 := by
    intro x hx
    refine hv x (fun i hi => ?_)
    obtain ⟨h2, h3⟩ := cutM_zero (hx i hi)
    exact ⟨h2, hμ i _ h2 h3⟩
  obtain ⟨g, hg, hfx⟩ := decomp (fun i => cutM J₀ φ₀ i (μ i)) I (Finset.Subset.refl _) α hα hvan
  refine ⟨fun x => ∑ q : (Σ i : I, Fin (n i.1)), μ q.1.1 (x q.1.1) q.2 * g q.1.1 (Sum.inr q.2) x,
    ?_, fun j x => ∑ i ∈ I, if J₀ j = {i} then g i (Sum.inl j) x else 0, ?_, ?_⟩
  · refine prOn_of_fintype (σ := Σ i : I, Fin (n i.1)) I (fun q => {q.1.1})
      (fun q x => μ q.1.1 (x q.1.1) q.2) (fun q => g q.1.1 (Sum.inr q.2)) (fun q => ?_)
      (fun x => rfl) ?_
    · refine ⟨Finset.singleton_nonempty _, single_ssub_of_card hI q.1.2, ?_, hg _ q.1.2 _⟩
      exact isFormOn_slot q.1.1 (LinearMap.proj q.2 ∘ₗ μ q.1.1)
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, hn]
      rw [Finset.sum_coe_sort I (fun i => cdim (yBox J₀ φ₀ i) (N i))]
  · intro j _
    refine RestrictedKAP.PIT.RanSteps.Ledger.isFormOn_sum _
      (fun i x => if J₀ j = {i} then g i (Sum.inl j) x else 0) (fun i hi => ?_)
    by_cases h : J₀ j = {i}
    · simp only [h, if_true]
      exact hg i hi _
    · simp only [h, if_false]
      exact RestrictedKAP.PIT.RanSteps.Ledger.isFormOn_zero _
  · intro x
    have key : ∀ j, ∀ i ∈ I, cutM J₀ φ₀ i (μ i) (x i) (Sum.inl j) * g i (Sum.inl j) x =
        if J₀ j ⊂ I then φ₀ j x * (if J₀ j = {i} then g i (Sum.inl j) x else 0) else 0 := by
      intro j i hi
      rw [cutM_inl, unMap_apply hP]
      by_cases h : J₀ j = {i}
      · have : J₀ j ⊂ I := h ▸ single_ssub_of_card hI hi
        rw [if_pos h, if_pos this, if_pos h]
      · simp [h]
    have e1 : ∑ i ∈ I, ∑ j, cutM J₀ φ₀ i (μ i) (x i) (Sum.inl j) * g i (Sum.inl j) x =
        ∑ j ∈ Finset.univ.filter (fun j => J₀ j ⊂ I), φ₀ j x *
          ∑ i ∈ I, if J₀ j = {i} then g i (Sum.inl j) x else 0 := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_congr rfl (key j)]
      by_cases hss : J₀ j ⊂ I
      · simp [hss, Finset.mul_sum]
      · simp [hss]
    have e2 : ∑ i ∈ I, ∑ k, cutM J₀ φ₀ i (μ i) (x i) (Sum.inr k) * g i (Sum.inr k) x =
        ∑ q : (Σ i : I, Fin (n i.1)), μ q.1.1 (x q.1.1) q.2 * g q.1.1 (Sum.inr q.2) x := by
      rw [Fintype.sum_sigma]
      rw [← Finset.sum_coe_sort I]
      rfl
    beta_reduce
    rw [hfx x]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [e1, e2]
    ring

end Box

end RestrictedKAP.PIT.Thm14S16
