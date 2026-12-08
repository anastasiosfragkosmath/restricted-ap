module

public import RestrictedAPInverse.Mil26E.SimExtSliceTau

/-!
# [Mil26] §4: the glued map `φ'` and its respected triples

Step `gluing-and-global-extension` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L923), the first half:
the map `φ'` on `(Y × G_I) ∩ V` obtained by merging the slice extensions `φ^{ext}_y` (`glue_exists`), with
* `φ' = φ` on `V ∩ {α = 0}` and `φ' = ψ` on `V ∩ U` at good points (`glue_eq_phi`, `glue_eq_psi`);
* `φ'` respects every triple `(a[d := q₁], a[d := q₂], a[d := q₁ + q₂])` of good points of `V`: in a direction `d ∈ I` by the
  multilinearity of a single slice extension (the slice extensions at slices agreeing outside `I` coincide by the
  uniqueness part of `qrExtension`: `spec_unique`), in a direction `d ∉ I` by `tau_zero` provided `α` is quasirandom
  with respect to the pair of slices (`glue_respects`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section GlueSpec

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma piecewise_compl_congr' {I : Finset ι} {y y' : ∀ i, G i} (hy : ∀ i ∈ Iᶜ, y i = y' i) (z : ∀ i, G i) :
    Iᶜ.piecewise y z = Iᶜ.piecewise y' z := by
  funext i
  by_cases hi : i ∈ Iᶜ
  · simp [Finset.piecewise_eq_of_mem _ _ _ hi, hy i hi]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]

/-- Two slice extensions at slices agreeing outside `I` (and `α` quasirandom) coincide on `V_y`: the uniqueness part of
`qrExtension`. This is the independence of the extension of the choice of the representative of the slice. -/
theorem spec_unique (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {θ : ℝ} (hθ : θ ≤ qrExtThreshold p I.card (r + r)) {φ ψ : (∀ i, G i) → H}
    {y y' : ∀ i, G i} (hy : ∀ i ∈ Iᶜ, y i = y' i)
    (hq : IsQuasirandomWrt p θ α ((β.append γ).slice Iᶜ y)) {f f' : (∀ i, G i) → H}
    (hf : SliceExtSpec I α β γ φ ψ y f) (hf' : SliceExtSpec I α β γ φ ψ y' f') {a : ∀ i, G i}
    (ha : α a ≠ 0) (haB : a ∈ ((β.append γ).slice Iᶜ y).zeroSet) :
    ∀ w ∈ (β.slice Iᶜ y).zeroSet, f w = f' w := by
  have hpw := piecewise_compl_congr' (I := I) hy
  have hset : (β.slice Iᶜ y').zeroSet = (β.slice Iᶜ y).zeroSet := by
    ext w
    simp only [MixedLinearMap.mem_zeroSet_slice, hpw]
  have hsetB : ((β.append γ).slice Iᶜ y').zeroSet = ((β.append γ).slice Iᶜ y).zeroSet := by
    ext w
    simp only [MixedLinearMap.mem_zeroSet_slice, hpw]
  have hqβ : ∀ μ : Fin r → ZMod p, ‖𝔼 x, ep p (α x + ∑ i, μ i * (β.slice Iᶜ y).comp i x)‖ <
      qrExtThreshold p I.card r := by
    intro μ
    have h1 : IsQuasirandomWrt p θ α (β.slice Iᶜ y) :=
      isQuasirandomWrt_of_comp (Fin.castAdd r) (Fin.castAdd_injective _ _)
        (fun i => by simp [MixedLinearMap.slice, MixedLinearMap.append]) hq
    exact lt_of_lt_of_le (h1 μ) (hθ.trans (qrExtThreshold_anti _ (by omega)))
  have hf'm : IsMultilinearOnCoords (↑I : Set ι) (β.slice Iᶜ y).zeroSet f' := hset ▸ hf'.2.1
  have haβ : a ∈ (β.slice Iᶜ y).zeroSet := ((mem_zeroSet_append_slice β γ I y a).1 haB).1
  refine qr_unique_sub I hα (β.slice Iᶜ y) (slice_supp_subset_ext I β y) hqβ hf.1 hf'.1 hf.2.1 hf'm
    (fun w hw hw0 => ?_) haβ ha ?_
  · rw [hf.2.2.1 w hw hw0, hf'.2.2.1 w (hset ▸ hw) hw0, hpw]
  · rw [hf.2.2.2 a haB, hf'.2.2.2 a (hsetB ▸ haB), hpw]

/-- The hypotheses on a good slice used by the gluing. -/
def GoodData (I : Finset ι) (α : (∀ i, G i) → ZMod p) {r : ℕ} (β γ : MixedLinearMap p G r) (θ : ℝ)
    (y : ∀ i, G i) : Prop :=
  y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ ∧ IsQuasirandomWrt p θ α ((β.append γ).slice Iᶜ y) ∧
    ∃ a, α a ≠ 0 ∧ a ∈ ((β.append γ).slice Iᶜ y).zeroSet

/-- The merge of the slice extensions: for each good `x` a slice extension `f_x` (`SliceExtSpec`) exists, and `φ'` is
`x ↦ f_x(x)`. -/
theorem glue_exists (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {θ : ℝ} (hθ : θ ≤ qrExtThreshold p I.card (r + r)) {φ ψ : (∀ i, G i) → H}
    (hφ : IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ) (hψ : IsMultilinearOn γ.zeroSet ψ)
    (hagree : ∀ x ∈ β.zeroSet, α x = 0 → x ∈ γ.zeroSet → φ x = ψ x) (Gd : (∀ i, G i) → Prop)
    (hGd : ∀ y, Gd y → GoodData I α β γ θ y) :
    ∃ φ' : (∀ i, G i) → H, ∀ x, Gd x → ∃ f, SliceExtSpec I α β γ φ ψ x f ∧ φ' x = f x := by
  classical
  have hex : ∀ x, Gd x → ∃ f, SliceExtSpec I α β γ φ ψ x f := by
    intro x hx
    obtain ⟨-, -, hq, a, ha, haB⟩ := hGd x hx
    exact slice_extension I hα β γ hθ hq hφ hψ hagree ha haB
  refine ⟨fun x => if h : Gd x then (Classical.choose (hex x h)) x else 0, fun x hx => ?_⟩
  exact ⟨Classical.choose (hex x hx), Classical.choose_spec (hex x hx), by simp [hx]⟩

/-- On `V ∩ {α = 0}` the merged map is `φ`. -/
lemma glue_eq_phi {I : Finset ι} {α : (∀ i, G i) → ZMod p} {r : ℕ}
    {β γ : MixedLinearMap p G r} {φ ψ : (∀ i, G i) → H} {φ' : (∀ i, G i) → H} {x : ∀ i, G i}
    (hx : ∃ f, SliceExtSpec I α β γ φ ψ x f ∧ φ' x = f x) (hxV : x ∈ β.zeroSet) (hx0 : α x = 0) :
    φ' x = φ x := by
  obtain ⟨f, hf, h⟩ := hx
  have : x ∈ (β.slice Iᶜ x).zeroSet := by
    show Iᶜ.piecewise x x ∈ β.zeroSet
    rwa [Finset.piecewise_same]
  rw [h, hf.2.2.1 x this hx0, Finset.piecewise_same]

/-- On `V ∩ U` the merged map is `ψ`. -/
lemma glue_eq_psi {I : Finset ι} {r : ℕ}
    {α : (∀ i, G i) → ZMod p} {β γ : MixedLinearMap p G r} {φ ψ : (∀ i, G i) → H} {φ' : (∀ i, G i) → H}
    {x : ∀ i, G i} (hx : ∃ f, SliceExtSpec I α β γ φ ψ x f ∧ φ' x = f x) (hxV : x ∈ β.zeroSet)
    (hxU : x ∈ γ.zeroSet) : φ' x = ψ x := by
  obtain ⟨f, hf, h⟩ := hx
  have : x ∈ ((β.append γ).slice Iᶜ x).zeroSet := by
    show Iᶜ.piecewise x x ∈ (β.append γ).zeroSet
    rw [Finset.piecewise_same, MixedLinearMap.zeroSet_append]
    exact ⟨hxV, hxU⟩
  rw [h, hf.2.2.2 x this, Finset.piecewise_same]

/-- The merged map respects every triple of the relation: in a direction `d ∈ I` by the multilinearity of the slice
extension (and its independence of the representative), in a direction `d ∉ I` by `tau_zero`. -/
theorem glue_respects (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ qrExtThreshold p I.card (r + r))
    (hθ2 : θ ≤ ((p : ℝ) ^ (connC I.card * (1 + ((r + r) + (r + r)) + 1)))⁻¹)
    {φ ψ : (∀ i, G i) → H} (hφ : IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ)
    (hψ : IsMultilinearOn γ.zeroSet ψ) {φ' : (∀ i, G i) → H} (Gd : (∀ i, G i) → Prop)
    (hGd : ∀ y, Gd y → GoodData I α β γ θ y)
    (hφ' : ∀ x, Gd x → ∃ f, SliceExtSpec I α β γ φ ψ x f ∧ φ' x = f x)
    (d : ι) (a : ∀ i, G i) (q₁ q₂ : G d)
    (h1 : Gd (Function.update a d q₁)) (h2 : Gd (Function.update a d q₂))
    (h3 : Gd (Function.update a d (q₁ + q₂)))
    (v1 : Function.update a d q₁ ∈ β.zeroSet) (v2 : Function.update a d q₂ ∈ β.zeroSet)
    (hpair : d ∉ I → IsQuasirandomWrt p θ (fun z => α ((Iᶜ \ {d}).piecewise a z))
      ((pairMap (β.append γ) d q₁ q₂).slice (Iᶜ \ {d}) a)) :
    φ' (Function.update a d q₁) + φ' (Function.update a d q₂) = φ' (Function.update a d (q₁ + q₂)) := by
  obtain ⟨fa, hfa, hea⟩ := hφ' _ h1
  obtain ⟨fb, hfb, heb⟩ := hφ' _ h2
  obtain ⟨fc, hfc, hec⟩ := hφ' _ h3
  rw [hea, heb, hec]
  by_cases hd : d ∈ I
  · -- direction in `I`: all three slices coincide
    have hdc : d ∉ Iᶜ := by simpa using hd
    have hagr : ∀ (u u' : G d), ∀ i ∈ Iᶜ, Function.update a d u i = Function.update a d u' i := by
      intro u u' i hi
      have : i ≠ d := fun h => hdc (h ▸ hi)
      simp [Function.update_of_ne this]
    obtain ⟨-, -, hqa, a₀, ha₀, ha₀B⟩ := hGd _ h1
    have hab := spec_unique I hα β γ (hθ1) (hagr q₁ q₂) hqa hfa hfb ha₀ ha₀B
    have hac := spec_unique I hα β γ (hθ1) (hagr q₁ (q₁ + q₂)) hqa hfa hfc ha₀ ha₀B
    have hmem : ∀ u : G d, Function.update a d u ∈ β.zeroSet →
        Function.update a d u ∈ (β.slice Iᶜ (Function.update a d q₁)).zeroSet := by
      intro u hu
      show Iᶜ.piecewise (Function.update a d q₁) (Function.update a d u) ∈ β.zeroSet
      have := piecewise_compl_congr' (I := I) (hagr q₁ u) (Function.update a d u)
      rw [this, Finset.piecewise_same]
      exact hu
    have v3 : Function.update a d (q₁ + q₂) ∈ β.zeroSet := (isTripleClosed_zeroSet β d a q₁ q₂).1 v1 v2
    rw [← hab _ (hmem q₂ v2), ← hac _ (hmem _ v3)]
    exact hfa.2.1 d hd a q₁ q₂ (hmem q₁ v1) (hmem q₂ v2) (hmem _ v3)
  · have hdc : d ∈ Iᶜ := by simpa using hd
    have hpwy : ∀ u : G d, Iᶜ.piecewise (Function.update a d u) a = Function.update a d u := by
      intro u
      funext i
      by_cases hi : i ∈ Iᶜ
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
      · have : i ≠ d := fun h => hd (by simpa using (h ▸ hi : d ∉ Iᶜ))
        simp [Finset.piecewise_eq_of_notMem _ _ _ hi, Function.update_of_ne this]
    have hdep : ∀ (f : (∀ i, G i) → H) (u : G d), (∀ x x' : ∀ i, G i, (∀ i ∈ I, x i = x' i) → f x = f x') →
        f (Function.update a d u) = f a := by
      intro f u hf
      refine hf _ _ fun i hi => ?_
      have : i ≠ d := fun h => hd (h ▸ hi)
      simp [Function.update_of_ne this]
    have v3 : Function.update a d (q₁ + q₂) ∈ β.zeroSet := (isTripleClosed_zeroSet β d a q₁ q₂).1 v1 v2
    have hya : Function.update a d q₁ ∈ (β.append γ).subZeroSet Iᶜ := by
      rw [subZeroSet_append]; exact ⟨(hGd _ h1).1, (hGd _ h1).2.1⟩
    have hyb : Function.update a d q₂ ∈ (β.append γ).subZeroSet Iᶜ := by
      rw [subZeroSet_append]; exact ⟨(hGd _ h2).1, (hGd _ h2).2.1⟩
    have key := tau_zero I hα β γ hd hθ0 hθ1 hθ2 (hpair hd) hya hyb hφ hψ hfa hfb hfc a
      (by show Iᶜ.piecewise _ a ∈ β.zeroSet; rw [hpwy]; exact v1)
      (by show Iᶜ.piecewise _ a ∈ β.zeroSet; rw [hpwy]; exact v2)
    rw [hdep fa q₁ hfa.1, hdep fb q₂ hfb.1, hdep fc (q₁ + q₂) hfc.1]
    exact key

end GlueSpec

end RestrictedAPInverse.Mil26E
