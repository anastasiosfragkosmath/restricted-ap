module

public import RestrictedAPInverse.Mil26E.DichotomyFormula

/-!
# [Mil26] §3: the glue for the formula of bounded length

Claim `claim-formula-length` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1183-L1189), the
passage from the slice-level formula (`claim_formula_length`, `DichotomyFormula.lean`) to the full variety:

* `ePrime`, the point `e'` of the source (`e'_{I∖{i₀}} = e_{I∖{i₀}}`, `e'_{i₀} = ∑_j ρ_j(x_I) e^{(j)}_{i₀}`, the coordinates
  outside `I` those of `x`), and `ePrime_mem`: `e'` lies in the slice `W_{x_{I^c}}` of `W = V ⊕ β` (`x_{I^c} ∈ U` means
  `(x_{I^c}, e^{(j)}) ∈ W`; linearity of `W` and `ρ` in the direction `i₀`), with the same `ρ`-values as `x`;
* `claim_formula_length_slice`: `claim_formula_length` for the slice `M = W.slice Iᶜ x`, with the constant components of
  `M` vanishing because `x_{I^c} ∈ U`.

The case `t' = 0` (no `ρ`, hence no points `e^{(j)}`) is excluded (`0 < t`); then `U` is not defined by the printed text.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Glue

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]

lemma form_update_sum {K : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p K f) {i : ι} (hi : i ∈ K)
    (x : ∀ j, G j) {κ : Type*} (s : Finset κ) (c : κ → ZMod p) (a : κ → G i) :
    f (Function.update x i (∑ j ∈ s, c j • a j)) = ∑ j ∈ s, c j * f (Function.update x i (a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.map_update_zero hi x
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, hf.2 i hi, ih, hf.map_update_smul hi]

lemma piecewise_update_of_mem {I : Finset ι} {i : ι} (hi : i ∈ I) (y z : ∀ i, G i) (v : G i) :
    Iᶜ.piecewise y (Function.update z i v) = Function.update (Iᶜ.piecewise y z) i v := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [Finset.piecewise_eq_of_notMem _ _ _ (show k ∉ Iᶜ by simpa using hi)]
  · simp only [Function.update_of_ne hk]
    by_cases hkI : k ∈ Iᶜ
    · simp [Finset.piecewise_eq_of_mem _ _ _ hkI]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hkI, Function.update_of_ne hk]

lemma piecewise_idem (J : Finset ι) (y z : ∀ i, G i) : J.piecewise y (J.piecewise y z) = J.piecewise y z := by
  funext k
  by_cases hk : k ∈ J <;> simp [hk]

/-- The point `e'` of [Mil26] L1187-L1189: `e'_{I∖{i₀}} = e_{I∖{i₀}}`, `e'_{i₀} = ∑_j ρ_j(y) e^{(j)}_{i₀}`, and the
coordinates outside `I` are those of `y`. -/
def ePrime {t : ℕ} (I : Finset ι) (i₀ : ι) (ρ : Fin t → (∀ i, G i) → ZMod p) (ht : 0 < t) (e : Fin t → ∀ i, G i)
    (y : ∀ i, G i) : ∀ i, G i :=
  Iᶜ.piecewise y (Function.update (e ⟨0, ht⟩) i₀ (∑ j, ρ j y • e j i₀))

lemma update_e_eq {t : ℕ} {i₀ : ι} (e : Fin t → ∀ i, G i) (ht : 0 < t) (hed : ∀ l l' i, i ≠ i₀ → e l i = e l' i)
    (j : Fin t) : Function.update (e ⟨0, ht⟩) i₀ (e j i₀) = e j :=
  update_eq_of_agree fun k hk => hed _ _ k hk

/-- **The glue for `claim-formula-length`** ([Mil26] L1183-L1189): the point `e'` lies in the slice variety
`W_{y_{I^c}}` (using `y_{I^c} ∈ U`, i.e. `(y_{I^c}, e^{(j)}) ∈ W` for all `j`, and linearity of `W` and `ρ` in the
direction `i₀`) and has the same `ρ`-values as `y`. -/
theorem ePrime_mem {s t : ℕ} (W : MixedLinearMap p G s) {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) (ht : 0 < t) (e : Fin t → ∀ i, G i)
    (hed : ∀ l l' i, i ≠ i₀ → e l i = e l' i) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    (y : ∀ i, G i) (he : ∀ j, Iᶜ.piecewise y (e j) ∈ W.zeroSet) :
    ePrime I i₀ ρ ht e y ∈ (W.slice Iᶜ y).zeroSet ∧ (∀ l, ρ l (ePrime I i₀ ρ ht e y) = ρ l y) ∧
      ∀ i ∉ I, y i = ePrime I i₀ ρ ht e y i := by
  set v : G i₀ := ∑ j, ρ j y • e j i₀ with hv
  set e0 := e ⟨0, ht⟩ with he0
  have hP : ∀ j, Function.update (Iᶜ.piecewise y e0) i₀ (e j i₀) = Iᶜ.piecewise y (e j) := by
    intro j
    rw [← piecewise_update_of_mem hi₀, update_e_eq e ht hed j]
  refine ⟨?_, ?_, ?_⟩
  · intro f
    show W.comp f (Iᶜ.piecewise y (ePrime I i₀ ρ ht e y)) = 0
    rw [ePrime, piecewise_idem, piecewise_update_of_mem hi₀]
    by_cases hf : i₀ ∈ W.supp f
    · rw [form_update_sum (W.isFormOn f) hf _ Finset.univ (fun j => ρ j y) (fun j => e j i₀)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hP j, he j f, mul_zero]
    · have := (W.isFormOn f).1 (Function.update (Iᶜ.piecewise y e0) i₀ v) (Iᶜ.piecewise y e0) (fun k hk => by
        have : k ≠ i₀ := fun h => hf (h ▸ hk)
        simp [Function.update_of_ne this])
      rw [this]
      have := he ⟨0, ht⟩ f
      simpa [he0] using this
  · intro l
    have h1 := (hρ l).1 (ePrime I i₀ ρ ht e y) (Function.update e0 i₀ v) (fun k hk => by
      have : k ∉ Iᶜ := by simpa using hk
      simp only [ePrime, Finset.piecewise_eq_of_notMem _ _ _ this]
      rfl)
    rw [h1, form_update_sum (hρ l) hi₀ _ Finset.univ (fun j => ρ j y) (fun j => e j i₀)]
    simp only [he0, update_e_eq e ht hed, heρ, mul_ite, mul_one, mul_zero]
    simp
  · intro i hi
    simp [ePrime, Finset.piecewise_eq_of_mem _ _ _ (show i ∈ Iᶜ by simpa using hi)]

/-- **`nonvanishing-or-variety-dichotomy` (`claim-formula-length`)** ([Mil26] L1183-L1189), the passage to the full
variety: `W` is the mixed-linear map of `V` and `β`, `y ∈ W`, `y_{I^c} ∈ U` (`(y_{I^c}, e^{(j)}) ∈ W`), `ρ` is
`η`-quasirandom with respect to the slice `W_{y_{I^c}}`. Then there are at most `(|I|+2)^2` points `d` (of the slice, so
`(y_{I^c}, d_I) ∈ W`, with `ρ(d) = 0`), independent of the map, with `θ y = ∑ θ(d)` for every `θ` that depends on the
coordinates of `I` only, is multilinear on the slice variety in them and vanishes at `e'`. -/
theorem claim_formula_length_slice {s t : ℕ} (W : MixedLinearMap p G s) {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) (ht : 0 < t) (e : Fin t → ∀ i, G i)
    (hed : ∀ l l' i, i ≠ i₀ → e l i = e l' i) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ ((p : ℝ) ^ (connC I.card * (t + s + 1)))⁻¹)
    (y : ∀ i, G i) (hy : y ∈ W.zeroSet) (he : ∀ j, Iᶜ.piecewise y (e j) ∈ W.zeroSet)
    (hqr : IsQuasirandomMapWrt p η ρ (W.slice Iᶜ y)) :
    ∃ L : List (∀ i, G i), L.length ≤ (I.card + 2) ^ 2 ∧
      (∀ d ∈ L, d ∈ (W.slice Iᶜ y).zeroSet ∧ ∀ l, ρ l d = 0) ∧
        ∀ θ : (∀ i, G i) → H, (∀ a b : ∀ i, G i, (∀ i ∈ I, a i = b i) → θ a = θ b) →
          IsMultilinearOnCoords (I : Set ι) (W.slice Iᶜ y).zeroSet θ → θ (ePrime I i₀ ρ ht e y) = 0 →
            θ y = (L.map θ).sum := by
  obtain ⟨hmem, hρe, hag⟩ := ePrime_mem W hi₀ ρ hρ ht e hed heρ y he
  refine claim_formula_length (W.slice Iᶜ y) ?_ ?_ ρ hρ hη0 hη hqr ?_ hmem (fun l => (hρe l).symm) hag
  · intro j k hk
    have := (Finset.mem_sdiff.1 hk).2
    simpa using this
  · intro j hj x
    have hsub : W.supp j ⊆ Iᶜ := by
      intro k hk
      by_contra hkc
      have : k ∈ (W.slice Iᶜ y).supp j := Finset.mem_sdiff.2 ⟨hk, hkc⟩
      rw [hj] at this
      exact absurd this (Finset.notMem_empty _)
    show W.comp j (Iᶜ.piecewise y x) = 0
    rw [← he ⟨0, ht⟩ j]
    exact (W.isFormOn j).1 _ _ fun k hk => by
      have := hsub hk
      simp [Finset.piecewise_eq_of_mem _ _ _ this]
  · show Iᶜ.piecewise y y ∈ W.zeroSet
    have : Iᶜ.piecewise y y = y := by
      funext k
      by_cases h : k ∈ Iᶜ <;> simp [Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, h]
    rw [this]; exact hy

end Glue

end RestrictedAPInverse.Mil26E
