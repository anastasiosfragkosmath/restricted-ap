module

public import RestrictedAPInverse.Mil26E.TrivExtDenseMain

/-!
# [Mil26] §3: the extension of the very-dense lemma is `E_y + E_z`
Auxiliary to the formula-length lemma for `Mil26.trivialextensionsverydense` (`DichotomyTef.lean`): every extension `Φ`
of the induction step of `TrivExtDenseMain.lean` (multilinear on `V`, equal to `φ` on `A' = ⋃_t A'_t × {t}`) satisfies
`Φ(x) = E_y(x) + E_z(x)` for every decomposition `x_{i0} = y + z` into good slices whose fibre points lie in `V`
([Mil26] L813-L815). This is by Lemma U on each good slice `V_t` (`Φ(· , t) - E_t` is `J ∖ {i0}`-multilinear on `V_t` and
vanishes on `A'_t`) and multilinearity of `Φ` in direction `i0`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E.TED

open Classical

section PhiEq

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]
  {r : ℕ}

/-- Every multilinear extension `Φ` of the step data `SH` is `E_y + E_z` at `x` for every decomposition
`x_{i0} = y + z` into good slices. -/
theorem SH.phi_eq {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)}
    {φ : (∀ i, G i) → H} {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H}
    {ε η θ : ℝ} (D : SH J i0 β A φ X Ap E ε η θ)
    (hcyl : ∀ t ∈ X, ∀ y : ∀ i, G i, Function.update y i0 t ∈ Ap t ↔ y ∈ Ap t)
    (Φ : (∀ i, G i) → H) (hΦd : DepOn J Φ) (hΦm : IsMultilinearOnCoords (J : Set ι) β.zeroSet Φ)
    (hΦe : ∀ x, x i0 ∈ X → x ∈ Ap (x i0) → Φ x = φ x) :
    ∀ x ∈ β.zeroSet, ∀ y z, y ∈ X → z ∈ X → Function.update x i0 y ∈ β.zeroSet →
      Function.update x i0 z ∈ β.zeroSet → y + z = x i0 → Φ x = E y x + E z x := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hslice : ∀ t ∈ X, ∀ w, Function.update w i0 t ∈ β.zeroSet → Φ (Function.update w i0 t) = E t w := by
    intro t ht w hw
    have hne : ∃ y0, Function.update y0 i0 t ∈ β.zeroSet := by
      have := ht
      rw [D.hX] at this
      exact this.1
    set γ := vt β i0 t with hγ
    set Ψ : (∀ i, G i) → H := fun y => Φ (Function.update y i0 t) - E t y with hΨ
    have hagree : ∀ (y y' : ∀ i, G i), (∀ i ∈ J.erase i0, y i = y' i) →
        ∀ i ∈ J, Function.update y i0 t i = Function.update y' i0 t i := by
      intro y y' hyy i hi
      by_cases hii : i = i0
      · subst hii; simp
      · simp [Function.update_of_ne hii, hyy i (Finset.mem_erase.2 ⟨hii, hi⟩)]
    have hΨd : DepOn (J.erase i0) Ψ := by
      intro y y' hyy
      simp only [hΨ]
      rw [hΦd _ _ (hagree y y' hyy), D.hEdep t ht y y' hyy]
    have hzs : γ.zeroSet = {y | Function.update y i0 t ∈ β.zeroSet} := by
      ext y; exact mem_vt β i0 t y
    have hΨm : IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) γ.zeroSet Ψ := by
      rw [hzs]
      exact isMultilinearOnCoords_sub (isMultilinearOnCoords_slice hΦm i0 t) (D.hEml t ht)
    have hθ0 : 0 ≤ θ := by
      have h := (Nat.cast_nonneg (cnt {y | Function.update y i0 t ∈ β.zeroSet ∧ y ∉ Ap t}) : (0 : ℝ) ≤ _).trans
        (D.hApcnt t ht)
      by_contra hneg
      have hneg := not_le.1 hneg
      nlinarith
    have hε0 : 0 ≤ ε := by rw [D.hε]; exact mul_self_nonneg η
    have hθδ : θ ≤ deltaU p (J.erase i0).card r := by
      have h6 := D.hnumRel
      have hp8 : 0 ≤ 8 * (p : ℝ) ^ r * ε := by positivity
      calc θ ≤ 6 * θ + 8 * (p : ℝ) ^ r * ε := by linarith
        _ ≤ deltaU p (J.card - 1) (6 * r) := h6
        _ ≤ deltaU p (J.erase i0).card r := by
          rw [Finset.card_erase_of_mem D.hi0]
          exact deltaU_anti hp _ (by omega)
    have hcnt : (cnt {y | y ∈ γ.zeroSet ∧ Ψ y ≠ 0} : ℝ) ≤
        deltaU p (J.erase i0).card r * Fintype.card (∀ i, G i) := by
      have hsub : {y | y ∈ γ.zeroSet ∧ Ψ y ≠ 0} ⊆ {y | Function.update y i0 t ∈ β.zeroSet ∧ y ∉ Ap t} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        refine ⟨(mem_vt β i0 t y).1 hy.1, fun hyA => hy.2 ?_⟩
        simp only [hΨ]
        rw [hΦe (Function.update y i0 t) (by simpa using ht) (by simpa using (hcyl t ht y).2 hyA),
          D.hEext t ht y hyA, sub_self]
      calc (cnt {y | y ∈ γ.zeroSet ∧ Ψ y ≠ 0} : ℝ) ≤
          (cnt {y | Function.update y i0 t ∈ β.zeroSet ∧ y ∉ Ap t} : ℝ) := by exact_mod_cast cnt_mono hsub
        _ ≤ θ * Fintype.card (∀ i, G i) := D.hApcnt t ht
        _ ≤ _ := mul_le_mul_of_nonneg_right hθδ hN.le
    have key := uniq_sparse r (J.erase i0).card (J.erase i0) rfl γ (vt_supp_subset β i0 t D.hβJ)
      (homOrZero_vt D.hβ i0 t hne) Ψ hΨd hΨm hcnt w ((mem_vt β i0 t w).2 hw)
    exact sub_eq_zero.1 key
  intro x hx y z hy hz hyV hzV hyz
  have h1 := hΦm i0 (Finset.mem_coe.2 D.hi0) x y z hyV hzV (by rw [hyz, Function.update_eq_self]; exact hx)
  rw [hyz, Function.update_eq_self] at h1
  have e1 : Φ (Function.update x i0 y) = E y x := by
    have h := hslice y hy (Function.update x i0 y) (by simpa using hyV)
    rw [Function.update_idem] at h
    rw [h]
    exact D.hEdep y hy _ _ (fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have e2 : Φ (Function.update x i0 z) = E z x := by
    have h := hslice z hz (Function.update x i0 z) (by simpa using hzV)
    rw [Function.update_idem] at h
    rw [h]
    exact D.hEdep z hz _ _ (fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [← h1, e1, e2]

end PhiEq

end RestrictedAPInverse.Mil26E.TED
