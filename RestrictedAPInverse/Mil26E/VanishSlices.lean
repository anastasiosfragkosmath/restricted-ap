module

public import RestrictedAPInverse.Mil26E.ConnLayers2

/-!
# [Mil26] §3: vanishing MM-maps, the slice step

Source passage (arXiv:2609.33733v2/multihom2.tex L866):

* `vanishingmmmaps`, quasirandom slices:`quasirandom_slices` (with `bad_slice_count_gen`, the application of
  `quasirandomrest` at an arbitrary set `J` of sliced coordinates, summing over the `p^r` nonzero combinations of the
  components of the map; `bad_slice_count` of `ConnLayers2` is the case `J = {d}`).

Not in this module: `vanishing-on-slices` (needs `qrExtension` on the sub-product `G_I`, i.e. a transport of the
extension criterion from `Fin k` to a sub-index set), `trivialextensionsverydense`, `global-vanishing`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section VanishSlices

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

open Classical in
/-- General form of `bad_slice_count`: slicing at an arbitrary set `J` of coordinates with `A ∩ Jᶜ ≠ ∅`. -/
lemma bad_slice_count_gen {A J : Finset ι} (hAJ : (A ∩ Jᶜ).Nonempty)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p A (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η ρ β) :
    ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (J.piecewise u w))
          (β.slice J u)).card : ℝ) ≤
      (p : ℝ) ^ (r + s) * Real.sqrt η * (Fintype.card (∀ i, G i) : ℝ) := by
  set T : Finset (Fin r → ZMod p) := Finset.univ.filter (fun μ => μ ≠ 0) with hT
  have hsub : (Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (J.piecewise u w))
          (β.slice J u)) ⊆
      T.biUnion (fun μ => Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (J.piecewise u w)) (β.slice J u)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsQuasirandomMapWrt, not_forall] at hu
    obtain ⟨μ, hμ, hbad⟩ := hu
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨μ, by simpa [hT] using hμ, hbad⟩
  have hTc : (T.card : ℝ) ≤ (p : ℝ) ^ r := by
    have h1 : T.card ≤ Fintype.card (Fin r → ZMod p) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin r → ZMod p) = p ^ r := by simp [ZMod.card]
    have : T.card ≤ p ^ r := h1.trans h2.le
    exact_mod_cast this
  have hterm : ∀ μ ∈ T, ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (J.piecewise u w)) (β.slice J u)).card : ℝ) ≤
      Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i) := by
    intro μ hμ
    have hμ' : μ ≠ 0 := (Finset.mem_filter.1 hμ).2
    have hα : IsFormOn p A (fun x => ∑ l, μ l * ρ l x) :=
      Rank.isFormOn_sum _ _ (fun l _ => Rank.isFormOn_const_mul (hρ l) (μ l))
    exact quasirandomrest hα β (hqr μ hμ') J hAJ
  calc ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (J.piecewise u w))
          (β.slice J u)).card : ℝ)
      ≤ ((T.biUnion (fun μ => Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (J.piecewise u w)) (β.slice J u))).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ∑ μ ∈ T, ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (J.piecewise u w)) (β.slice J u)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _μ ∈ T, Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i) := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ r * (Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i)) :=
        mul_le_mul_of_nonneg_right hTc (by positivity)
    _ = (p : ℝ) ^ (r + s) * Real.sqrt η * (Fintype.card (∀ i, G i) : ℝ) := by rw [pow_add]; ring

lemma isFormOn_append {I : Finset ι} {r₁ r₂ : ℕ} {α₁ : Fin r₁ → (∀ i, G i) → ZMod p}
    {α₂ : Fin r₂ → (∀ i, G i) → ZMod p} (h₁ : ∀ l, IsFormOn p I (α₁ l)) (h₂ : ∀ l, IsFormOn p I (α₂ l)) :
    ∀ l, IsFormOn p I ((Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l) := by
  intro l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simpa using h₁ l
  · simpa using h₂ l

open Classical in
/-- **`vanishingmmmaps` (`quasirandom-slices`)** ([Mil26] L866): let `I ≠ ∅`, `α₁, α₂` multilinear maps on `G_I` such that
`(α₁, α₂)` is `η`-quasirandom with respect to the mixed-linear map `β : G_{[k]} → F_p^s` (`V = {β = 0}`). Then the set `Y` of
points `y` of `V^{(I^c)}` for which `(α₁, α₂)` is `η^{1/4}`-quasirandom with respect to `β_{y_{I^c}}` (`β.slice Iᶜ y`) satisfies
`|Y| ≥ |V^{(I^c)}| - √η p^{r₁+r₂+s}|G|`.

Representation: `y_{I^c}` is a full point `y` (the slice depends on `y_{I^c}` only), so the sets and the bound are counted on
full points, which is the printed statement multiplied by `|G_I|`. The union over the `p^{r₁+r₂}` nonzero combinations is
inside `bad_slice_count_gen`. -/
theorem quasirandom_slices {I : Finset ι} (hI : I.Nonempty) {r₁ r₂ : ℕ} {α₁ : Fin r₁ → (∀ i, G i) → ZMod p}
    {α₂ : Fin r₂ → (∀ i, G i) → ZMod p} (h₁ : ∀ l, IsFormOn p I (α₁ l)) (h₂ : ∀ l, IsFormOn p I (α₂ l))
    (β : MixedLinearMap p G s) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) β) :
    ((Finset.univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ).card : ℝ) -
        (p : ℝ) ^ (r₁ + r₂ + s) * Real.sqrt η * (Fintype.card (∀ i, G i) : ℝ) ≤
      ((Finset.univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧
        IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
          (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w))
          (β.slice Iᶜ y)).card : ℝ) := by
  have hIJ : (I ∩ Iᶜᶜ).Nonempty := by simpa using hI
  have hB := bad_slice_count_gen hIJ (isFormOn_append h₁ h₂) β hqr
  have hsub : (Finset.univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ) ⊆
      (Finset.univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧
        IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
          (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w))
          (β.slice Iᶜ y)) ∪
      (Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
          (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise u w))
          (β.slice Iᶜ u)) := by
    intro y hy
    by_cases h : IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
        (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w))
        (β.slice Iᶜ y)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧
        IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
          (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w))
          (β.slice Iᶜ y))
    (Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
          (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise u w))
          (β.slice Iᶜ u))
  have h3 := this.trans h2
  have h4 : (_ : ℝ) ≤ _ := Nat.cast_le.2 h3
  push_cast at h4
  linarith

end VanishSlices

end RestrictedAPInverse.Mil26E
