module

public import RestrictedAPInverse.Mil26E.DichotomyQrSub
public import RestrictedAPInverse.Mil26E.VanishOnSlices
public import RestrictedAPInverse.Mil26E.SimExtGoodSlices
public import RestrictedAPInverse.Mil26E.SimExtBasic

/-!
# [Mil26] §4: the extension on a single slice

Step `slicewise-extension` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L910-L912): `slice_extension`.

On a slice `y_{I^c}` where `α` is `θ`-quasirandom with respect to `(β_y, γ_y)`, `φ_y` is extended from `V_y ∩ {α = 0}` to
`V_y` by `qr_extension_sub` with the value `ψ(a, y)` at a point `a ∈ {α ≠ 0} ∩ V_y ∩ U_y`. The extension equals `ψ_y` on all
of `V_y ∩ U_y` (the independence of the choice of `a`), by `qr_unique_sub` for the `2r`-component map `(β_y, γ_y)`.
The connectedness of `{α ≠ 0} ∩ V_y ∩ U_y` printed in the claim is thus not needed for the independence (only the
non-emptiness is used): two points `a, a'` of the set give the same extension because both extensions equal `ψ_y`.

Helpers: `qrExtThreshold_anti`, `isQuasirandomWrt_of_comp` (quasirandomness passes to a sub-selection of components),
`piecewise_compl_update`, `piecewise_compl_congr`, `form_piecewise`, `slice_supp_subset_ext`, `isMultilinearOnCoords_slice_ext`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section SliceExt

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- The threshold of `eq.qrConditionForExtensions` decreases with the number `m` of components. -/
lemma qrExtThreshold_anti (k : ℕ) {m m' : ℕ} (h : m ≤ m') : qrExtThreshold p k m' ≤ qrExtThreshold p k m := by
  unfold qrExtThreshold
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) ^ 2) := by positivity
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 ?_)) hk
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- Quasirandomness passes to a sub-selection of the components. -/
lemma isQuasirandomWrt_of_comp {m n : ℕ} {α : (∀ i, G i) → ZMod p} {η : ℝ} {B : MixedLinearMap p G n}
    {B' : MixedLinearMap p G m} (e : Fin m → Fin n) (he : Function.Injective e)
    (hcomp : ∀ i, B'.comp i = B.comp (e i)) (h : IsQuasirandomWrt p η α B) :
    IsQuasirandomWrt p η α B' := by
  classical
  intro μ
  set μ' : Fin n → ZMod p := Function.extend e μ 0 with hμ'
  have key : ∀ x, ∑ j, μ' j * B.comp j x = ∑ i, μ i * B'.comp i x := by
    intro x
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) ?_,
      Finset.sum_image (fun a _ b _ h => he h)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hμ', he.extend_apply, hcomp]
    · intro j _ hj
      have : ¬ ∃ a, e a = j := by simpa using hj
      rw [hμ', Function.extend_apply' _ _ _ this]
      simp
  have := h μ'
  simpa only [key] using this

lemma piecewise_compl_update {I : Finset ι} {i : ι} (hi : i ∈ I) (y x : ∀ i, G i) (a : G i) :
    Iᶜ.piecewise y (Function.update x i a) = Function.update (Iᶜ.piecewise y x) i a := by
  have : i ∉ Iᶜ := by simpa using hi
  exact (Finset.update_piecewise_of_notMem Iᶜ y x this a).symm

lemma piecewise_compl_congr {I : Finset ι} (y : ∀ i, G i) {x x' : ∀ i, G i} (h : ∀ i ∈ I, x i = x' i) :
    Iᶜ.piecewise y x = Iᶜ.piecewise y x' := by
  funext i
  by_cases hi : i ∈ I
  · have : i ∉ Iᶜ := by simpa using hi
    simp [Finset.piecewise_eq_of_notMem _ _ _ this, h i hi]
  · have : i ∈ Iᶜ := by simpa using hi
    simp [Finset.piecewise_eq_of_mem _ _ _ this]

lemma form_piecewise {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) (y x : ∀ i, G i) :
    α (Iᶜ.piecewise y x) = α x := by
  refine hα.1 _ _ fun i hi => ?_
  have : i ∉ Iᶜ := by simpa using hi
  exact Finset.piecewise_eq_of_notMem _ _ _ this

lemma slice_supp_subset_ext {r : ℕ} (I : Finset ι) (β : MixedLinearMap p G r) (y : ∀ i, G i) (j : Fin r) :
    (β.slice Iᶜ y).supp j ⊆ I := by
  intro i hi
  have := (Finset.mem_sdiff.1 hi).2
  simpa using this

/-- A slice of a map multilinear on `S` is multilinear in the coordinates of `I` on the slice of `S`. -/
lemma isMultilinearOnCoords_slice_ext {S : Set (∀ i, G i)} {φ : (∀ i, G i) → H} (hφ : IsMultilinearOn S φ)
    (I : Finset ι) (y : ∀ i, G i) :
    IsMultilinearOnCoords (↑I : Set ι) {x | Iᶜ.piecewise y x ∈ S} (fun x => φ (Iᶜ.piecewise y x)) := by
  intro i hi x a b ha hb hab
  have hi' : i ∈ I := hi
  simp only [Set.mem_ofPred_eq, piecewise_compl_update hi'] at ha hb hab ⊢
  exact hφ i _ a b ha hb hab

/-- **`simext-singlestepprop` (`slicewise-extension`)** ([Mil26] L910-L912), the extension on one slice. `y` is a
slice at which `α` is `θ`-quasirandom with respect to `(β_y, γ_y)` (`θ` below the threshold of
`eq.qrConditionForExtensions` for `2r` components), `a` is a point of `{α ≠ 0} ∩ V_y ∩ U_y`. The extension `f` of
`φ_y` from `V_y ∩ {α = 0}` to `V_y` with the value `ψ(a, y)` at `a` exists, depends on the coordinates of `I` only,
and equals `ψ_y` on all of `V_y ∩ U_y` (not only at `a`: this is the independence of the choice of `a`; it follows from
the uniqueness part of `qrExtension` for `(β_y, γ_y)`, so the connectedness of the printed claim is not needed). -/
theorem slice_extension (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {θ : ℝ} (hθ : θ ≤ qrExtThreshold p I.card (r + r)) {y : ∀ i, G i}
    (hq : IsQuasirandomWrt p θ α ((β.append γ).slice Iᶜ y)) {φ ψ : (∀ i, G i) → H}
    (hφ : IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ) (hψ : IsMultilinearOn γ.zeroSet ψ)
    (hagree : ∀ x ∈ β.zeroSet, α x = 0 → x ∈ γ.zeroSet → φ x = ψ x)
    {a : ∀ i, G i} (ha : α a ≠ 0) (haB : a ∈ ((β.append γ).slice Iᶜ y).zeroSet) :
    ∃ f : (∀ i, G i) → H, (∀ x x' : ∀ i, G i, (∀ i ∈ I, x i = x' i) → f x = f x') ∧
      IsMultilinearOnCoords (↑I : Set ι) (β.slice Iᶜ y).zeroSet f ∧
      (∀ x ∈ (β.slice Iᶜ y).zeroSet, α x = 0 → f x = φ (Iᶜ.piecewise y x)) ∧
      (∀ x ∈ ((β.append γ).slice Iᶜ y).zeroSet, f x = ψ (Iᶜ.piecewise y x)) := by
  have hBz : ∀ x, x ∈ ((β.append γ).slice Iᶜ y).zeroSet ↔
      Iᶜ.piecewise y x ∈ β.zeroSet ∧ Iᶜ.piecewise y x ∈ γ.zeroSet := by
    intro x
    rw [MixedLinearMap.mem_zeroSet_slice, MixedLinearMap.zeroSet_append]
    rfl
  have hβz : ∀ x, x ∈ (β.slice Iᶜ y).zeroSet ↔ Iᶜ.piecewise y x ∈ β.zeroSet := fun x => Iff.rfl
  have hqβ : ∀ μ : Fin r → ZMod p, ‖𝔼 x, ep p (α x + ∑ i, μ i * (β.slice Iᶜ y).comp i x)‖ <
      qrExtThreshold p I.card r := by
    intro μ
    have h1 : IsQuasirandomWrt p θ α (β.slice Iᶜ y) :=
      isQuasirandomWrt_of_comp (Fin.castAdd r) (Fin.castAdd_injective _ _)
        (fun i => by simp [MixedLinearMap.slice, MixedLinearMap.append]) hq
    exact lt_of_lt_of_le (h1 μ) (hθ.trans (qrExtThreshold_anti _ (by omega)))
  have hqB : ∀ μ : Fin (r + r) → ZMod p, ‖𝔼 x, ep p (α x + ∑ i, μ i * ((β.append γ).slice Iᶜ y).comp i x)‖ <
      qrExtThreshold p I.card (r + r) := fun μ => lt_of_lt_of_le (hq μ) hθ
  have hφd : ∀ x x' : ∀ i, G i, (∀ i ∈ I, x i = x' i) → φ (Iᶜ.piecewise y x) = φ (Iᶜ.piecewise y x') :=
    fun x x' h => by rw [piecewise_compl_congr y h]
  have hφy : IsMultilinearOnCoords (↑I : Set ι) {x | x ∈ (β.slice Iᶜ y).zeroSet ∧ α x = 0}
      (fun x => φ (Iᶜ.piecewise y x)) := by
    have := isMultilinearOnCoords_slice_ext hφ I y
    intro i hi x a' b ha' hb hab
    refine this i hi x a' b ?_ ?_ ?_
    · exact ⟨ha'.1, show α _ = 0 by rw [form_piecewise hα]; exact ha'.2⟩
    · exact ⟨hb.1, show α _ = 0 by rw [form_piecewise hα]; exact hb.2⟩
    · exact ⟨hab.1, show α _ = 0 by rw [form_piecewise hα]; exact hab.2⟩
  obtain ⟨f, hfd, hfm, hfe, hfa⟩ := qr_extension_sub I hα (β.slice Iᶜ y) (slice_supp_subset_ext I β y) hqβ hφd hφy
    (z := a) ((hBz a).1 haB).1 ha (ψ (Iᶜ.piecewise y a))
  refine ⟨f, hfd, hfm, fun x hx hx0 => hfe x hx (by exact hx0), ?_⟩
  have hsub : ∀ x ∈ ((β.append γ).slice Iᶜ y).zeroSet, x ∈ (β.slice Iᶜ y).zeroSet := fun x hx => ((hBz x).1 hx).1
  have hψd : ∀ x x' : ∀ i, G i, (∀ i ∈ I, x i = x' i) → ψ (Iᶜ.piecewise y x) = ψ (Iᶜ.piecewise y x') :=
    fun x x' h => by rw [piecewise_compl_congr y h]
  have hψy : IsMultilinearOnCoords (↑I : Set ι) ((β.append γ).slice Iᶜ y).zeroSet
      (fun x => ψ (Iᶜ.piecewise y x)) := by
    have := isMultilinearOnCoords_slice_ext hψ I y
    intro i hi x a' b ha' hb hab
    exact this i hi x a' b ((hBz _).1 ha').2 ((hBz _).1 hb).2 ((hBz _).1 hab).2
  have hfB : IsMultilinearOnCoords (↑I : Set ι) ((β.append γ).slice Iᶜ y).zeroSet f := by
    intro i hi x a' b ha' hb hab
    exact hfm i hi x a' b (hsub _ ha') (hsub _ hb) (hsub _ hab)
  exact qr_unique_sub I hα ((β.append γ).slice Iᶜ y) (slice_supp_subset_ext I _ y) hqB hfd hψd hfB hψy
    (fun x hx hx0 => by
      rw [hfe x (hsub x hx) hx0]
      have := (hBz x).1 hx
      exact hagree _ this.1 (by rw [form_piecewise hα]; exact hx0) this.2)
    haB ha (by rw [hfa])

end SliceExt

end RestrictedAPInverse.Mil26E
