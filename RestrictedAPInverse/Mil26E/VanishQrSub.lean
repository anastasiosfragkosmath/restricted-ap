module

public import RestrictedAPInverse.Mil26E.VanishSlices
public import RestrictedAPInverse.Extension.QrExtensionFintype
public import RestrictedAPInverse.Rank.ExtColumns

/-!
# [Mil26] §3: `qrExtension` uniqueness for data supported on a set of coordinates
Support for `vanishingmmmaps` (vanishing on slices, L868): the slices of an MM-map over a coordinate set keep the
index type (the sliced coordinates become irrelevant), so the extension criterion has to be applied to data that depend
on the coordinates of a subset `I` only. `qr_unique_sub` is the uniqueness half of `qr_extension_fintype`
(`Mil26.qrExtension`, `Mil26.eq.qrConditionForExtensions`), transported to the sub-product `G_I` by extension by zero
(`restrictMLM`, `expect_extendByZero`); the threshold is `qrExtThreshold p |I| m`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section QrSub

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- The mixed-linear map on the sub-product `G_I` obtained from one supported in `I` (extension by zero). -/
def restrictMLM (I : Finset ι) {m : ℕ} (β : MixedLinearMap p G m) (hβ : ∀ j, β.supp j ⊆ I) :
    MixedLinearMap p (fun i : I => G i) m where
  supp j := (β.supp j).subtype (· ∈ I)
  comp j y := β.comp j (extendByZero I y)
  isFormOn j := by
    refine ⟨fun y y' h => (β.isFormOn j).1 _ _ fun i hi => ?_, fun i _ y a b => ?_⟩
    · have hiI : i ∈ I := hβ j hi
      have := h ⟨i, hiI⟩ (by simpa using hi)
      simp [extendByZero, hiI, this]
    · rename_i hi
      simp only [extendByZero_update]
      exact (β.isFormOn j).2 i (Finset.mem_subtype.1 hi) _ a b

lemma mem_zeroSet_restrictMLM (I : Finset ι) {m : ℕ} (β : MixedLinearMap p G m) (hβ : ∀ j, β.supp j ⊆ I)
    (y : ∀ i : I, G i) : y ∈ (restrictMLM I β hβ).zeroSet ↔ extendByZero I y ∈ β.zeroSet := Iff.rfl

/-- The variety of a map supported in `I` depends on the coordinates of `I` only. -/
lemma mem_zeroSet_iff_of_agree (I : Finset ι) {m : ℕ} (β : MixedLinearMap p G m) (hβ : ∀ j, β.supp j ⊆ I)
    {x y : ∀ i, G i} (h : ∀ i ∈ I, x i = y i) : x ∈ β.zeroSet ↔ y ∈ β.zeroSet := by
  constructor
  · intro hx j
    rw [← hx j]
    exact (β.isFormOn j).1 _ _ fun i hi => (h i (hβ j hi)).symm
  · intro hx j
    rw [← hx j]
    exact (β.isFormOn j).1 _ _ fun i hi => h i (hβ j hi)

lemma extendByZero_restrict_agree (I : Finset ι) (x : ∀ i, G i) :
    ∀ i ∈ I, extendByZero I (fun i : I => x i) i = x i := by
  intro i hi
  simp [extendByZero, hi]

/-- Uniqueness part of `qrExtension` for data supported on a set `I` of coordinates (transport to the sub-product
`G_I`): `ρ` a form on `I`, `β` with supports in `I`, two maps depending only on the coordinates of `I`, multilinear
(in the coordinates of `I`) on `{β = 0}` and agreeing on `{ρ = 0}` and at one point `z` with `ρ z ≠ 0`, agree on
`{β = 0}`. The quasirandomness is the printed bound of `eq.qrConditionForExtensions` with `k = |I|`. -/
theorem qr_unique_sub (I : Finset ι) {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p I ρ) {m : ℕ}
    (β : MixedLinearMap p G m) (hβ : ∀ j, β.supp j ⊆ I)
    (hqr : ∀ μ : Fin m → ZMod p, ‖𝔼 x, ep p (ρ x + ∑ i, μ i * β.comp i x)‖ < qrExtThreshold p I.card m)
    {ψ ψ' : (∀ i, G i) → H}
    (hψd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ x = ψ y)
    (hψ'd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ' x = ψ' y)
    (hψ : IsMultilinearOnCoords (↑I : Set ι) β.zeroSet ψ) (hψ' : IsMultilinearOnCoords (↑I : Set ι) β.zeroSet ψ')
    (heq : ∀ x ∈ β.zeroSet, ρ x = 0 → ψ x = ψ' x)
    {z : ∀ i, G i} (hz : z ∈ β.zeroSet) (hρz : ρ z ≠ 0) (hzz : ψ z = ψ' z) :
    ∀ x ∈ β.zeroSet, ψ x = ψ' x := by
  classical
  set β' := restrictMLM I β hβ with hβ'
  have hρ' : IsFormOn p Finset.univ (fun y : ∀ i : I, G i => ρ (extendByZero I y)) := by
    refine ⟨fun y y' h => hρ.1 _ _ fun i hi => ?_, fun i _ y a b => ?_⟩
    · have := h ⟨i, hi⟩ (Finset.mem_univ _)
      simp [extendByZero, hi, this]
    · simp only [extendByZero_update]
      exact hρ.2 i i.2 _ a b
  have hmulti : ∀ {f : (∀ i, G i) → H}, IsMultilinearOnCoords (↑I : Set ι) β.zeroSet f →
      IsMultilinearOn (G := fun i : I => G i) β'.zeroSet (fun y => f (extendByZero I y)) := by
    intro f hf i y a b h1 h2 h3
    have e1 : extendByZero I (Function.update y i a) ∈ β.zeroSet := h1
    have e2 : extendByZero I (Function.update y i b) ∈ β.zeroSet := h2
    have e3 : extendByZero I (Function.update y i (a + b)) ∈ β.zeroSet := h3
    rw [extendByZero_update] at e1 e2 e3
    have := hf i i.2 (extendByZero I y) a b e1 e2 e3
    simpa only [extendByZero_update] using this
  set z' : ∀ i : I, G i := fun i => z i with hz'
  have hqr' : ∀ μ : Fin m → ZMod p, (∀ i, β'.supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 y : (∀ i : I, G i), ep p (ρ (extendByZero I y) + ∑ i, μ i * β'.comp i y)‖ <
        1 / (2 * (Fintype.card I : ℝ) ^ 2) *
          ((p : ℝ) ^ ((2 * Fintype.card I ^ 2 + Fintype.card I + 1) * (m + 1) * 2 ^ (2 * Fintype.card I + 3)))⁻¹ := by
    intro μ _
    have h1 := expect_extendByZero (G := G) I (fun x => ep p (ρ x + ∑ i, μ i * β.comp i x)) (by
      intro x y hxy
      have e1 : ρ x = ρ y := hρ.1 x y hxy
      have e2 : ∀ i, β.comp i x = β.comp i y := fun i => (β.isFormOn i).1 x y fun a ha => hxy a (hβ i ha)
      simp only [e1, e2])
    have h2 : 𝔼 y : (∀ i : I, G i), ep p (ρ (extendByZero I y) + ∑ i, μ i * β'.comp i y) =
        𝔼 x : (∀ i, G i), ep p (ρ x + ∑ i, μ i * β.comp i x) := h1
    rw [h2]
    have := hqr μ
    simpa [qrExtThreshold, Fintype.card_coe] using this
  have hz0 : z' ∈ β'.zeroSet := by
    rw [hβ', mem_zeroSet_restrictMLM]
    exact (mem_zeroSet_iff_of_agree I β hβ (extendByZero_restrict_agree I z)).2 hz
  have hρz' : ρ (extendByZero I z') ≠ 0 := by
    rw [hρ.1 _ z (extendByZero_restrict_agree I z)]
    exact hρz
  have hU := (Extension.qr_extension_fintype p (fun i : I => G i) H (fun y => ρ (extendByZero I y)) hρ' m β'
    (fun y => ψ (extendByZero I y)) (hmulti hψ |>.mono (fun y hy => hy.1))
    hqr' z' hz0 hρz' (ψ (extendByZero I z'))).2
  intro x hx
  set y : ∀ i : I, G i := fun i => x i with hy
  have hxy := extendByZero_restrict_agree I x
  have hy0 : y ∈ β'.zeroSet := by
    rw [hβ', mem_zeroSet_restrictMLM]
    exact (mem_zeroSet_iff_of_agree I β hβ hxy).2 hx
  have := hU (fun y => ψ (extendByZero I y)) (fun y => ψ' (extendByZero I y)) (hmulti hψ)
    (fun x _ _ => rfl) rfl (hmulti hψ') (fun x hx0 hx1 => by
      have hx0' := (mem_zeroSet_restrictMLM I β hβ x).1 hx0
      exact (heq _ hx0' hx1).symm) (by
      show ψ' (extendByZero I z') = ψ (extendByZero I z')
      rw [hψ'd _ z (extendByZero_restrict_agree I z), hψd _ z (extendByZero_restrict_agree I z)]
      exact hzz.symm) y hy0
  rw [hψd _ x hxy, hψ'd _ x hxy] at this
  exact this

end QrSub

end RestrictedAPInverse.Mil26E
