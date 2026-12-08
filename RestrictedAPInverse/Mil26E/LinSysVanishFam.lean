module

public import RestrictedAPInverse.Mil26E.LinSysVanishCF
public import RestrictedAPInverse.Mil26E.VanishGlobal
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# [Mil26] §3: family forms of `vanishingmmmaps` and `arankprank`, domination over parameters

Infrastructure for the step `apply-restriction-and-vanishing` of `lin-sys-vanishing` (arXiv:2609.33733v2/multihom2.tex
L1014-L1019):

* `vanishing_fam`: `vanishingmmmaps` with the forms `α₁, α₂` and the variety given by families indexed by finite types;
* `cf_uniform`: `coordinate_free_sys` with constants uniform in `|I| ≤ |ι|` (for `η ≤ 1/2`);
* `dom_A`: `dom_x` averaged over the parameter `a ∈ G_0`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

/-- **`Mil26.vanishingmmmaps`, family form**: the theorem with the forms `α₁, α₂` and the variety indexed by finite types
(reindexed by `Fintype.equivFin`). -/
theorem vanishing_fam (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (I : Finset ι), I.Nonempty →
      ∀ {κ₁ κ₂ κβ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κβ]
      (α₁ : κ₁ → (∀ i, G i) → ZMod p) (α₂ : κ₂ → (∀ i, G i) → ZMod p),
      (∀ l, IsFormOn p I (α₁ l)) → (∀ l, IsFormOn p I (α₂ l)) →
      ∀ (bs : κβ → Finset ι) (bc : κβ → (∀ i, G i) → ZMod p), (∀ k, IsFormOn p (bs k) (bc k)) →
      (∀ k, (bs k).Nonempty) →
      ∀ η : ℝ, η ≤ ((p : ℝ) ^ (C * (Fintype.card κ₁ + Fintype.card κ₂ + Fintype.card κβ)))⁻¹ →
      (∀ ν : κ₁ ⊕ κ₂ → ZMod p, ν ≠ 0 → ∀ δ : κβ → ZMod p,
        ‖𝔼 x, ep p (∑ k, ν k * Sum.elim α₁ α₂ k x + ∑ k, δ k * bc k x)‖ < η) →
      ∀ φ : (∀ i, G i) → H, IsMultilinearOn {x | ∀ k, bc k x = 0} φ →
      (∀ x, (∀ k, bc k x = 0) → (∀ l, α₁ l x = 0) → φ x = 0) →
      (∀ x, (∀ k, bc k x = 0) → (∀ l, α₂ l x = 0) → φ x = 0) →
      ∀ x, (∀ k, bc k x = 0) → φ x = 0 := by
  obtain ⟨C, hC⟩ := vanishingmmmaps ι
  refine ⟨C, ?_⟩
  intro p _ G _ _ _ H _ _ I hI κ₁ κ₂ κβ _ _ _ α₁ α₂ h₁ h₂ bs bc hb hbn η hη hqr φ hφ hv1 hv2 x hx
  classical
  let e₁ := Fintype.equivFin κ₁
  let e₂ := Fintype.equivFin κ₂
  let eβ := Fintype.equivFin κβ
  let β := Extension.mlmOfFam bs bc hb
  have hβh : β.IsHomogeneous := fun j => hbn _
  have hzs : β.zeroSet = {x | ∀ k, bc k x = 0} := by
    ext y; exact Extension.mem_zeroSet_mlmOfFam
  have hη' : η ≤ ((p : ℝ) ^ (C * (Fintype.card κ₁ + Fintype.card κ₂ + Fintype.card κβ)))⁻¹ := hη
  have hq : IsQuasirandomMapWrt p η
      (Fin.append (fun l : Fin (Fintype.card κ₁) => α₁ (e₁.symm l))
        (fun l : Fin (Fintype.card κ₂) => α₂ (e₂.symm l)) :
        Fin (Fintype.card κ₁ + Fintype.card κ₂) → (∀ i, G i) → ZMod p) β := by
    intro μ hμ w
    set ν : κ₁ ⊕ κ₂ → ZMod p := fun k => Sum.elim (fun a => μ (Fin.castAdd _ (e₁ a)))
      (fun b => μ (Fin.natAdd _ (e₂ b))) k with hν
    have hν0 : ν ≠ 0 := by
      intro h0
      apply hμ
      funext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · have := congrFun h0 (Sum.inl (e₁.symm l))
        simpa [hν] using this
      · have := congrFun h0 (Sum.inr (e₂.symm l))
        simpa [hν] using this
    have hsum1 : ∀ y : ∀ i, G i, ∑ l, μ l * (Fin.append (fun l : Fin (Fintype.card κ₁) => α₁ (e₁.symm l))
        (fun l : Fin (Fintype.card κ₂) => α₂ (e₂.symm l)) : Fin (Fintype.card κ₁ + Fintype.card κ₂) →
          (∀ i, G i) → ZMod p) l y = ∑ k, ν k * Sum.elim α₁ α₂ k y := by
      intro y
      rw [Fin.sum_univ_add, Fintype.sum_sum_type]
      simp only [Fin.append_left, Fin.append_right, hν, Sum.elim_inl, Sum.elim_inr]
      congr 1
      · rw [← Equiv.sum_comp e₁]; simp
      · rw [← Equiv.sum_comp e₂]; simp
    have hsum2 : ∀ y : ∀ i, G i, ∑ j, w j * β.comp j y = ∑ k, w (eβ k) * bc k y := by
      intro y
      rw [← Equiv.sum_comp eβ]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [β, Extension.mlmOfFam, eβ]
    have := hqr ν hν0 (fun k => w (eβ k))
    convert this using 2
    refine Finset.expect_congr rfl fun y _ => ?_
    show ep p (∑ l, μ l * _ + _) = _
    rw [hsum1, hsum2]
  have hφ' : IsMultilinearOn β.zeroSet φ := by rw [hzs]; exact hφ
  refine hC p G H I hI (Fintype.card κ₁) (Fintype.card κ₂) (Fintype.card κβ)
    (fun l => α₁ (e₁.symm l)) (fun l => α₂ (e₂.symm l)) (fun l => h₁ _) (fun l => h₂ _) β hβh η
    hη' hq φ hφ' (fun y hy hα => ?_) (fun y hy hα => ?_) x (by rw [hzs]; exact hx)
  · exact hv1 y (by rw [hzs] at hy; exact hy) (fun l => by simpa using hα (e₁ l))
  · exact hv2 y (by rw [hzs] at hy; exact hy) (fun l => by simpa using hα (e₂ l))

/-- `coordinate_free_sys` with the constants uniform in `|I| ≤ |ι|`, for `η ≤ 1/2`. -/
theorem cf_uniform (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C Ae : ℝ, 0 < C ∧ 0 < Ae ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (I : Finset ι)
        (σ : A → (∀ i, G i) → ZMod p), (∀ a, IsFormOn p I (σ a)) →
        (∀ x (a b : A), σ (a + b) x = σ a x + σ b x) →
        ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → η ≤ ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (σ a x)‖ →
        ∃ (r : ℕ) (ζ : MixedLinearMap p G r), (r : ℝ) ≤ C * Real.log (2 / η) ^ Ae ∧ ζ.IsHomogeneous ∧
          (∀ t, ζ.supp t ⊆ I) ∧ ∀ x ∈ ζ.zeroSet, ∀ a, σ a x = 0 := by
  have hex : ∀ k : ℕ, ∃ CA : ℝ × ℝ, 0 < CA.1 ∧ 0 < CA.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (I : Finset ι), I.card = k →
        ∀ (σ : A → (∀ i, G i) → ZMod p), (∀ a, IsFormOn p I (σ a)) →
        (∀ x (a b : A), σ (a + b) x = σ a x + σ b x) →
        ∀ η : ℝ, 0 < η → η ≤ ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (σ a x)‖ →
        ∃ (r : ℕ) (ζ : MixedLinearMap p G r), (r : ℝ) ≤ CA.1 * Real.log (2 / η) ^ CA.2 ∧ ζ.IsHomogeneous ∧
          (∀ t, ζ.supp t ⊆ I) ∧ ∀ x ∈ ζ.zeroSet, ∀ a, σ a x = 0 := by
    intro k
    obtain ⟨C, Ae, hC, hAe, h⟩ := coordinate_free_sys k
    exact ⟨(C, Ae), hC, hAe, fun p _ G _ _ _ A _ _ _ I => h p G A I⟩
  choose CA hC hA h using hex
  set n := Fintype.card ι
  refine ⟨∑ k ∈ Finset.range (n + 1), (CA k).1, ∑ k ∈ Finset.range (n + 1), (CA k).2, ?_, ?_, ?_⟩
  · exact Finset.sum_pos (fun k _ => hC k) ⟨0, by simp⟩
  · exact Finset.sum_pos (fun k _ => hA k) ⟨0, by simp⟩
  intro p _ G _ _ _ A _ _ _ I σ hσ hadd η hη hη2 hbias
  have hk : I.card ∈ Finset.range (n + 1) := by
    have := Finset.card_le_univ I
    simp only [Finset.mem_range]; omega
  obtain ⟨r, ζ, hr, hhom, hsupp, hzero⟩ := h I.card p G A I rfl σ hσ hadd η hη hbias
  refine ⟨r, ζ, ?_, hhom, hsupp, hzero⟩
  have hL : 1 ≤ Real.log (2 / η) := by
    have h4 : (4 : ℝ) ≤ 2 / η := by
      rw [le_div_iff₀ hη]; linarith
    have : Real.log 4 ≤ Real.log (2 / η) := Real.log_le_log (by norm_num) h4
    have h42 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_three
      linarith
    linarith
  have hCle : (CA I.card).1 ≤ ∑ k ∈ Finset.range (n + 1), (CA k).1 :=
    Finset.single_le_sum (f := fun k => (CA k).1) (fun k _ => (hC k).le) hk
  have hAle : (CA I.card).2 ≤ ∑ k ∈ Finset.range (n + 1), (CA k).2 :=
    Finset.single_le_sum (f := fun k => (CA k).2) (fun k _ => (hA k).le) hk
  calc (r : ℝ) ≤ (CA I.card).1 * Real.log (2 / η) ^ (CA I.card).2 := hr
    _ ≤ (∑ k ∈ Finset.range (n + 1), (CA k).1) * Real.log (2 / η) ^ (CA I.card).2 :=
        mul_le_mul_of_nonneg_right hCle (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun k _ => (hC k).le)
        exact Real.rpow_le_rpow_of_exponent_le hL hAle

section DomA

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {A : Type} [Fintype A]

/-- `dom_x` averaged over the parameter. -/
lemma dom_A {I : Finset ι} (hI : I.Nonempty) (f : A → (∀ i, G i) → ZMod p) (hf : ∀ a, IsFormOn p I (f a))
    {C : Type} [Fintype C] (T : C → Finset ι) (hT : ∀ c, ¬ I ⊆ T c) (g : C → A → (∀ i, G i) → ZMod p)
    (hg : ∀ c a, IsFormOn p (T c) (g c a)) (ε : C → ZMod p) :
    ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (f a x + ∑ c, ε c * g c a x)‖ ≤
      ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (f a x)‖ := by
  choose b hb0 hb using fun a => bias_form_nonneg hI (hf a)
  have h1 : 𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (f a x) = ((𝔼 a, b a : ℝ) : ℂ) := by
    push_cast
    exact Finset.expect_congr rfl fun a _ => hb a
  have h2 : ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (f a x)‖ = 𝔼 a, b a := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.expect_nonneg fun a _ => hb0 a
  rw [h2]
  calc ‖𝔼 a : A, 𝔼 x : ∀ i, G i, ep p (f a x + ∑ c, ε c * g c a x)‖
      ≤ 𝔼 a : A, ‖𝔼 x : ∀ i, G i, ep p (f a x + ∑ c, ε c * g c a x)‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 a, b a := by
        refine Finset.expect_le_expect fun a _ => ?_
        have := dom_x hI (hf a) T hT (fun c => g c a) (fun c => hg c a) ε
        rw [hb a, Complex.norm_real, Real.norm_of_nonneg (hb0 a)] at this
        exact this

end DomA

end RestrictedAPInverse.Mil26E
