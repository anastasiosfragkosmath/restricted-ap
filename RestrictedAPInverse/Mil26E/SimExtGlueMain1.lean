module

public import RestrictedAPInverse.Mil26E.SimExtGlueSetup

/-!
# [Mil26] §4: uniqueness on good slices and the Markov step of the gluing
* `good_point_zero`: a map `Δ`, multilinear on `V ∩ (U^{(I^c)} × G_I)`, vanishing on `V ∩ {α = 0}` and on `V ∩ U`,
  vanishes at every point of a good slice (`qr_unique_sub` for the slice; this is the slice step of the uniqueness part of
  the step `gluing-and-global-extension` of `simext-singlestepprop`);
* `markov_bad`: Markov's inequality for the base points with many failing pairs (the adaptation of
  `failing_pairs_markov`, with the count of `glue_count_dir`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Main1

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma subZero_piecewise {r : ℕ} {γ : MixedLinearMap p G r} {I : Finset ι} {x : ∀ i, G i}
    (hx : x ∈ γ.subZeroSet Iᶜ) (z : ∀ i, G i) : Iᶜ.piecewise x z ∈ γ.subZeroSet Iᶜ := by
  intro j hj
  rw [← hx j hj]
  refine (γ.isFormOn j).1 _ _ fun i hi => ?_
  exact Finset.piecewise_eq_of_mem _ _ _ (hj hi)

/-- **Uniqueness on a good slice** (`gluing-and-global-extension`, "by uniqueness part of Lemma
`trivialextensionsverydense`", the slice step): a map `Δ`, multilinear on `V ∩ (U^{(I^c)} × G_I)`, vanishing on
`{α = 0}` and on `V ∩ U`, vanishes at every point of a good slice. -/
theorem good_point_zero (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {θ : ℝ} (hθ : θ ≤ qrExtThreshold p I.card (r + r)) {Δ : (∀ i, G i) → H}
    (hΔ : IsMultilinearOn (β.zeroSet ∩ γ.subZeroSet Iᶜ) Δ)
    (h0 : ∀ x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ, α x = 0 → Δ x = 0)
    (h1 : ∀ x ∈ β.zeroSet ∩ γ.zeroSet, Δ x = 0) {x : ∀ i, G i} (hx : x ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ)
    (hgd : GoodData I α β γ θ x) : Δ x = 0 := by
  obtain ⟨hxβ, hxγ, hq, a, ha, haB⟩ := hgd
  have hqβ : ∀ μ : Fin r → ZMod p, ‖𝔼 z, ep p (α z + ∑ i, μ i * (β.slice Iᶜ x).comp i z)‖ <
      qrExtThreshold p I.card r := by
    intro μ
    have h1 : IsQuasirandomWrt p θ α (β.slice Iᶜ x) :=
      isQuasirandomWrt_of_comp (Fin.castAdd r) (Fin.castAdd_injective _ _)
        (fun i => by simp [MixedLinearMap.slice, MixedLinearMap.append]) hq
    exact lt_of_lt_of_le (h1 μ) (hθ.trans (qrExtThreshold_anti _ (by omega)))
  have hmem : ∀ z, z ∈ (β.slice Iᶜ x).zeroSet → Iᶜ.piecewise x z ∈ β.zeroSet ∩ γ.subZeroSet Iᶜ :=
    fun z hz => ⟨hz, subZero_piecewise hx.2 z⟩
  have hml : IsMultilinearOnCoords (↑I : Set ι) (β.slice Iᶜ x).zeroSet (fun z => Δ (Iᶜ.piecewise x z)) := by
    intro i hi z a' b ha' hb hab
    have := isMultilinearOnCoords_slice_ext hΔ I x i hi z a' b
    exact this (hmem _ ha') (hmem _ hb) (hmem _ hab)
  have hxz : x ∈ (β.slice Iᶜ x).zeroSet := by
    show Iᶜ.piecewise x x ∈ β.zeroSet
    rw [Finset.piecewise_same]; exact hx.1
  have key := qr_unique_sub I hα (β.slice Iᶜ x) (slice_supp_subset_ext I β x) hqβ
    (ψ := fun z => Δ (Iᶜ.piecewise x z)) (ψ' := fun _ => (0 : H))
    (fun z z' h => by rw [piecewise_compl_congr x h]) (fun _ _ _ => rfl) hml
    (fun i _ z a b _ _ _ => by simp)
    (fun w hw hw0 => by
      show Δ (Iᶜ.piecewise x w) = 0
      exact h0 _ (hmem w hw) (by rw [form_piecewise hα]; exact hw0))
    (z := a) ((mem_zeroSet_append_slice β γ I x a).1 haB).1 ha
    (by
      show Δ (Iᶜ.piecewise x a) = 0
      exact h1 _ ((mem_zeroSet_append_slice β γ I x a).1 haB))
  have := key x hxz
  simpa [Finset.piecewise_same] using this

/-- Markov's inequality for the base points with more than `ε |G_d|²` failing pairs. -/
lemma markov_bad {X : Type*} [DecidableEq X] (S : Finset X) (f : X → ℝ) (hf : ∀ a, 0 ≤ f a) {ε D M : ℝ}
    (hε : 0 < ε) (hD : 0 < D) (hsum : ∑ a ∈ S, f a ≤ ε * ε * D * M) :
    ((S.filter fun a => ε * D < f a).card : ℝ) ≤ ε * M := by
  have h1 : ((S.filter fun a => ε * D < f a).card : ℝ) * (ε * D) ≤ ∑ a ∈ S, f a := by
    calc ((S.filter fun a => ε * D < f a).card : ℝ) * (ε * D) = ∑ _a ∈ S.filter fun a => ε * D < f a, ε * D := by
          simp [Finset.sum_const]
      _ ≤ ∑ a ∈ S.filter fun a => ε * D < f a, f a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2.le
      _ ≤ ∑ a ∈ S, f a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => hf a
  have h2 : ((S.filter fun a => ε * D < f a).card : ℝ) * (ε * D) ≤ (ε * M) * (ε * D) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end Main1

end RestrictedAPInverse.Mil26E
