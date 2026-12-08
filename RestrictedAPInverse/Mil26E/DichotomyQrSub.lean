module

public import RestrictedAPInverse.Mil26E.VanishQrSub

/-!
# [Mil26] §2: `qrExtension` (existence) for data supported on a set of coordinates
`qr_extension_sub` is the existence half of `Extension.qr_extension_fintype` (`Mil26.qrExtension`,
`Mil26.eq.qrConditionForExtensions`) for forms and varieties supported on a set `I` of coordinates and maps that depend on
the coordinates of `I` only and are multilinear in them; it is the companion of `qr_unique_sub` (`VanishQrSub.lean`,
uniqueness) and is transported to the sub-product `G_I` by extension by zero. The threshold is `qrExtThreshold p |I| m`.
It is general (not specific to the dichotomy) and is meant for reuse.
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section QrSubExist

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- A map multilinear on `S` in the coordinates of `I`, restricted to the sub-product `G_I` by extension by zero. -/
lemma isMultilinearOn_extendByZero (I : Finset ι) {S : Set (∀ i, G i)} {f : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords (↑I : Set ι) S f) :
    IsMultilinearOn (G := fun i : I => G i) {y | extendByZero I y ∈ S} (fun y => f (extendByZero I y)) := by
  intro i y a b h1 h2 h3
  have e1 : extendByZero I (Function.update y i a) ∈ S := h1
  have e2 : extendByZero I (Function.update y i b) ∈ S := h2
  have e3 : extendByZero I (Function.update y i (a + b)) ∈ S := h3
  rw [extendByZero_update] at e1 e2 e3
  have := hf i i.2 (extendByZero I y) a b e1 e2 e3
  simpa only [extendByZero_update] using this

/-- Existence part of `qrExtension` for data supported on a set `I` of coordinates (the companion of `qr_unique_sub`):
`ρ` a form on `I`, `β` with supports in `I`, `φ` depending on the coordinates of `I` only and multilinear (in them) on
`{β = 0} ∩ {ρ = 0}`, `z ∈ {β = 0}` with `ρ z ≠ 0` and `h₀ ∈ H`: there is `ψ`, depending on `I` only and multilinear on
`{β = 0}`, extending `φ` with `ψ z = h₀`. The quasirandomness is the printed bound of `eq.qrConditionForExtensions` with
`k = |I|` (for all coefficient vectors). -/
theorem qr_extension_sub (I : Finset ι) {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p I ρ) {m : ℕ}
    (β : MixedLinearMap p G m) (hβ : ∀ j, β.supp j ⊆ I)
    (hqr : ∀ μ : Fin m → ZMod p, ‖𝔼 x, ep p (ρ x + ∑ i, μ i * β.comp i x)‖ < qrExtThreshold p I.card m)
    {φ : (∀ i, G i) → H} (hφd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → φ x = φ y)
    (hφ : IsMultilinearOnCoords (↑I : Set ι) {x | x ∈ β.zeroSet ∧ ρ x = 0} φ)
    {z : ∀ i, G i} (hz : z ∈ β.zeroSet) (hρz : ρ z ≠ 0) (h₀ : H) :
    ∃ ψ : (∀ i, G i) → H, (∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ x = ψ y) ∧
      IsMultilinearOnCoords (↑I : Set ι) β.zeroSet ψ ∧
      (∀ x ∈ β.zeroSet, ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀ := by
  classical
  set β' := restrictMLM I β hβ with hβ'
  have hρ' : IsFormOn p Finset.univ (fun y : ∀ i : I, G i => ρ (extendByZero I y)) := by
    refine ⟨fun y y' h => hρ.1 _ _ fun i hi => ?_, fun i _ y a b => ?_⟩
    · have := h ⟨i, hi⟩ (Finset.mem_univ _)
      simp [extendByZero, hi, this]
    · simp only [extendByZero_update]
      exact hρ.2 i i.2 _ a b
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
  set z' : ∀ i : I, G i := fun i => z i with hz'
  have hz0 : z' ∈ β'.zeroSet := by
    rw [hβ', mem_zeroSet_restrictMLM]
    exact (mem_zeroSet_iff_of_agree I β hβ (extendByZero_restrict_agree I z)).2 hz
  have hρz' : ρ (extendByZero I z') ≠ 0 := by
    rw [hρ.1 _ z (extendByZero_restrict_agree I z)]
    exact hρz
  have hφ' : IsMultilinearOn (G := fun i : I => G i) {y | y ∈ β'.zeroSet ∧ ρ (extendByZero I y) = 0}
      (fun y => φ (extendByZero I y)) := isMultilinearOn_extendByZero I hφ
  obtain ⟨⟨ψ', hψ1, hψ2, hψ3⟩, -⟩ := Extension.qr_extension_fintype p (fun i : I => G i) H
    (fun y => ρ (extendByZero I y)) hρ' m β' (fun y => φ (extendByZero I y)) hφ' hqr' z' hz0 hρz' h₀
  refine ⟨fun x => ψ' (fun i : I => x i), fun x y h => ?_, ?_, ?_, ?_⟩
  · simp only
    congr 1
    funext i
    exact h i i.2
  · intro i hi x a b h1 h2 h3
    have key : ∀ c : G i, Function.update x i c ∈ β.zeroSet →
        (fun j : I => (Function.update x i c) j) ∈ β'.zeroSet := by
      intro c hc
      rw [hβ', mem_zeroSet_restrictMLM]
      exact (mem_zeroSet_iff_of_agree I β hβ (extendByZero_restrict_agree I _)).2 hc
    have hr : ∀ c : G i, (fun j : I => (Function.update x i c) j) =
        Function.update (fun j : I => x j) ⟨i, hi⟩ c := fun c => restrict_update_of_mem I x hi c
    simp only [hr]
    have := hψ1 ⟨i, hi⟩ (fun j : I => x j) a b (by rw [← hr]; exact key a h1) (by rw [← hr]; exact key b h2)
      (by rw [← hr]; exact key (a + b) h3)
    exact this
  · intro x hx hρx
    have hxy := extendByZero_restrict_agree I x
    have hy0 : (fun i : I => x i) ∈ β'.zeroSet := by
      rw [hβ', mem_zeroSet_restrictMLM]
      exact (mem_zeroSet_iff_of_agree I β hβ hxy).2 hx
    have := hψ2 (fun i : I => x i) hy0 (by rw [hρ.1 _ x hxy]; exact hρx)
    simp only at this ⊢
    rw [this]
    exact hφd _ x hxy
  · exact hψ3

end QrSubExist

end RestrictedAPInverse.Mil26E
