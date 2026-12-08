module

public import RestrictedAPInverse.Mil26E.TrivExtDense
public import RestrictedAPInverse.Mil26E.VanishOnSlices

/-!
# [Mil26] §4: vanishing of MM-maps

Statements `vanishingmmmaps` (global vanishing) and `vanishingmmmaps` itself (arXiv:2609.33733v2/multihom2.tex L856-L871):

* `global_vanishing`: a multilinear map on a variety of codimension `s` that is nonzero at at most `ε|G|` points of `V`, with
  `ε ≤ p^{-C(s+1)}`, vanishes (the printed use of the uniqueness part of `trivialextensionsverydense` with `A` the zero set;
  in the corrected form of the lemma this is Lemma U, `TED.uniq_sparse_full`);
* `vanishingmmmaps`: the theorem, from `quasirandom_slices`, `vanishing_on_slices` and `global_vanishing`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Classical

section Global

/-- **`vanishingmmmaps` (global vanishing)** ([Mil26] L870): `φ` multilinear on `V = {β = 0} ⊆ G_{[k]}` (`β` a homogeneous
mixed-linear map with `s` components) that is nonzero at at most `ε|G_{[k]}|` points of `V`, `ε ≤ p^{-C(s+1)}`, vanishes on
`V`. (The source applies `trivialextensionsverydense` to `A = Z(φ)`: `φ` and `0` both extend `0` from `A'`; the corrected lemma
gives this as Lemma U, `TED.uniq_sparse_full`, with `C = k + 1`.) `C` depends on `k = |ι|` only and precedes `p`. -/
theorem global_vanishing (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] (s : ℕ) (β : MixedLinearMap p G s), β.IsHomogeneous →
      ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ → ∀ ε : ℝ, ε ≤ ((p : ℝ) ^ (C * (s + 1)))⁻¹ →
      ((univ.filter fun x => x ∈ β.zeroSet ∧ φ x ≠ 0).card : ℝ) ≤ ε * Fintype.card (∀ i, G i) →
      ∀ x ∈ β.zeroSet, φ x = 0 := by
  refine ⟨Fintype.card ι + 1, ?_⟩
  intro p _ G _ _ _ H _ s β hβ φ hφ ε hε hcount
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hNn : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
  refine TED.uniq_sparse_full β hβ φ hφ ?_
  refine hcount.trans ?_
  refine mul_le_mul_of_nonneg_right (hε.trans ?_) hNn
  apply inv_anti₀ (by positivity)
  set k := Fintype.card ι with hk
  have h1 : (2 : ℝ) ^ (k + 1) ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hp2 _
  calc (2 : ℝ) ^ (k + 1) * (p : ℝ) ^ (k * s) ≤ (p : ℝ) ^ (k + 1) * (p : ℝ) ^ (k * s) := by gcongr
    _ ≤ (p : ℝ) ^ ((k + 1) * (s + 1)) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by nlinarith)

end Global

section Vanishing

/-- **`Mil26.vanishingmmmaps`** ([Mil26] L856-L861): `V = {β = 0} ⊆ G_{[k]}` (`β` a homogeneous mixed-linear map with `s`
components), `∅ ≠ I ⊆ [k]`, `α₁, α₂` multilinear maps on `G_I` (forms on `I`) such that `(α₁, α₂)` is `η`-quasirandom with
respect to `β`, `φ` multilinear on `V` with `φ = 0` on `V ∩ Q₁` and `V ∩ Q₂` (`Q_j = {α_j = 0} × G_{[k]∖I}`). If
`η ≤ p^{-C(r₁+r₂+s)}` then `φ = 0` on `V`.

Proof as printed: `Y` from `quasirandom_slices`, `φ` vanishes on each slice over `Y` (`vanishing_on_slices`), so `φ` vanishes
at all but `√η p^{r₁+r₂+s}|G|` points of `V`, hence everywhere (`global_vanishing`, that is Lemma U for
`trivialextensionsverydense`). Constants: `C` depends on `k = |ι|` only and precedes `p`, the spaces and the maps. The
degenerate cases `r₁ = 0` or `r₂ = 0` (where `Q_j ⊇ V`) are handled directly: the printed threshold `p^{-C(r₁+r₂+s)}` is
vacuous when `r₁ + r₂ + s = 0`. The carriers are `Type`. -/
theorem vanishingmmmaps (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (I : Finset ι), I.Nonempty →
      ∀ (r₁ r₂ s : ℕ) (α₁ : Fin r₁ → (∀ i, G i) → ZMod p) (α₂ : Fin r₂ → (∀ i, G i) → ZMod p),
      (∀ l, IsFormOn p I (α₁ l)) → (∀ l, IsFormOn p I (α₂ l)) → ∀ (β : MixedLinearMap p G s), β.IsHomogeneous →
      ∀ η : ℝ, η ≤ ((p : ℝ) ^ (C * (r₁ + r₂ + s)))⁻¹ →
      IsQuasirandomMapWrt p η (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) β →
      ∀ φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet φ →
      (∀ x ∈ β.zeroSet, (∀ l, α₁ l x = 0) → φ x = 0) → (∀ x ∈ β.zeroSet, (∀ l, α₂ l x = 0) → φ x = 0) →
      ∀ x ∈ β.zeroSet, φ x = 0 := by
  obtain ⟨C₁, hC₁⟩ := vanishing_on_slices ι
  obtain ⟨C₂, hC₂⟩ := global_vanishing ι
  refine ⟨6 * C₁ + 4 * C₂ + 10, ?_⟩
  intro p _ G _ _ _ H _ _ I hI r₁ r₂ s α₁ α₂ h₁ h₂ β hβ η hη hqr φ hφ hv1 hv2 x hx
  by_cases hr1 : r₁ = 0
  · subst hr1; exact hv1 x hx (fun l => Fin.elim0 l)
  by_cases hr2 : r₂ = 0
  · subst hr2; exact hv2 x hx (fun l => Fin.elim0 l)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hpp : 0 < (p : ℝ) := by linarith
  have hR2 : 2 ≤ r₁ + r₂ + s := by omega
  have hRr : (2 : ℝ) ≤ (r₁ : ℝ) + r₂ + s := by exact_mod_cast hR2
  -- η > 0
  have hη0 : 0 < η := by
    have hne : (Pi.single (⟨0, by omega⟩ : Fin (r₁ + r₂)) (1 : ZMod (p)) : Fin (r₁ + r₂) → ZMod p) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    have h := hqr _ hne (fun _ => 0)
    exact lt_of_le_of_lt (norm_nonneg _) (by simpa using h)
  -- thresholds
  have hη4 : η ^ (1 / 4 : ℝ) ≤ ((p : ℝ) ^ (C₁ * (r₁ + r₂ + s + 1)))⁻¹ := by
    refine TED.rpow_le_inv_pow hp1 hη0 hη (by norm_num) ?_
    push_cast
    have hc1 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
    nlinarith
  have hηs : Real.sqrt η ≤ ((p : ℝ) ^ (r₁ + r₂ + s + C₂ * (s + 1)))⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    refine TED.rpow_le_inv_pow hp1 hη0 hη (by norm_num) ?_
    push_cast
    have hc1 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
    have hsR : (s : ℝ) + 1 ≤ (r₁ : ℝ) + r₂ + s := by
      have : s + 1 ≤ r₁ + r₂ + s := by omega
      exact_mod_cast this
    nlinarith
  -- the good slices
  have hY := quasirandom_slices hI h₁ h₂ β hqr
  set A : Finset (∀ i, G i) := univ.filter fun y => y ∈ β.subZeroSet Iᶜ with hA
  set Yf : Finset (∀ i, G i) := univ.filter fun y => y ∈ β.subZeroSet Iᶜ ∧
    IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ))
      (fun l w => (Fin.append α₁ α₂ : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) l (Iᶜ.piecewise y w))
      (β.slice Iᶜ y) with hYf
  have hYA : Yf ⊆ A := by
    intro y hy
    simp only [hYf, hA, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  -- φ vanishes on the good slices
  have hZ : ∀ y ∈ Yf, y ∈ β.zeroSet → φ y = 0 := by
    intro y hy hyV
    simp only [hYf, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hpw : ∀ z : ∀ i, G i, ∀ l, ∀ F : Fin r₁ → (∀ i, G i) → ZMod p, (∀ l, IsFormOn p I (F l)) →
        F l (Iᶜ.piecewise y z) = F l z := by
      intro z l F hF
      refine (hF l).1 _ _ fun i hi => ?_
      have : i ∉ Iᶜ := by simpa using hi
      simp [Finset.piecewise, this]
    have hpw2 : ∀ z : ∀ i, G i, ∀ l, ∀ F : Fin r₂ → (∀ i, G i) → ZMod p, (∀ l, IsFormOn p I (F l)) →
        F l (Iᶜ.piecewise y z) = F l z := by
      intro z l F hF
      refine (hF l).1 _ _ fun i hi => ?_
      have : i ∉ Iᶜ := by simpa using hi
      simp [Finset.piecewise, this]
    have key := hC₁ p G H I hI r₁ r₂ s α₁ α₂ h₁ h₂ β φ hφ y hy.1 (η ^ (1 / 4 : ℝ)) hη4 hy.2
      (fun z hz hα => hv1 _ hz (fun l => by rw [hpw z l α₁ h₁]; exact hα l))
      (fun z hz hα => hv2 _ hz (fun l => by rw [hpw2 z l α₂ h₂]; exact hα l)) y
    have e : Iᶜ.piecewise y y = y := by
      funext i; by_cases h : i ∈ Iᶜ <;> simp [Finset.piecewise, h]
    have := key (by rw [e]; exact hyV)
    rwa [e] at this
  -- counting
  have hcount : ((univ.filter fun z => z ∈ β.zeroSet ∧ φ z ≠ 0).card : ℝ) ≤
      (p : ℝ) ^ (r₁ + r₂ + s) * Real.sqrt η * Fintype.card (∀ i, G i) := by
    have hsub : (univ.filter fun z => z ∈ β.zeroSet ∧ φ z ≠ 0) ⊆ A \ Yf := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine Finset.mem_sdiff.2 ⟨?_, fun hzY => hz.2 (hZ z hzY hz.1)⟩
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact MixedLinearMap.zeroSet_subset_subZeroSet β Iᶜ hz.1
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_sdiff_add_card_eq_card hYA
    have h3 : ((A \ Yf).card : ℝ) + Yf.card = A.card := by exact_mod_cast h2
    calc ((univ.filter fun z => z ∈ β.zeroSet ∧ φ z ≠ 0).card : ℝ) ≤ (A \ Yf).card := by exact_mod_cast h1
      _ = A.card - Yf.card := by linarith
      _ ≤ _ := by linarith [hY]
  have hε : (p : ℝ) ^ (r₁ + r₂ + s) * Real.sqrt η ≤ ((p : ℝ) ^ (C₂ * (s + 1)))⁻¹ := by
    calc (p : ℝ) ^ (r₁ + r₂ + s) * Real.sqrt η ≤ (p : ℝ) ^ (r₁ + r₂ + s) * ((p : ℝ) ^ (r₁ + r₂ + s + C₂ * (s + 1)))⁻¹ := by gcongr
      _ = ((p : ℝ) ^ (C₂ * (s + 1)))⁻¹ := by
          have hpow : (p : ℝ) ^ (r₁ + r₂ + s + C₂ * (s + 1)) = (p : ℝ) ^ (r₁ + r₂ + s) * (p : ℝ) ^ (C₂ * (s + 1)) :=
            pow_add _ _ _
          rw [hpow]; field_simp
  exact hC₂ p G H s β hβ φ hφ _ hε hcount x hx

end Vanishing

end RestrictedAPInverse.Mil26E
