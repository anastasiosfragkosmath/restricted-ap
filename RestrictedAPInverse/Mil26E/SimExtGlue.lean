module

public import RestrictedAPInverse.Mil26E.TrivExtDense
public import RestrictedAPInverse.Mil26E.AlmostMultilinear

/-!
# [Mil26] §4: almost multilinear maps extend uniquely
The composition of `almost-multilinear-maps` and `trivialextensionsverydense` used in
Step `gluing-and-global-extension` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L923-L929): `almost_multilinear_extension`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Classical in
/-- The composition used in the step `gluing-and-global-extension` of `simext-singlestepprop` ([Mil26] L923-L929): the lemma
`almost-multilinear-maps` gives a set `A'` on which a map that respects the directional additive triples of the relation
`R` is multilinear, and `trivialextensionsverydense` extends such a map from a very dense subset `Z ⊆ A'` to a multilinear
map `Φ` on the whole variety `V`, which is unique (`Ψ = φ` on `Z` implies `Ψ = Φ` on `V`). The set `Z` depends only on `R`
(and `β`, `ε`, `H`), not on `φ`.

Hypotheses as in `almost_multilinear_maps` (reading: per base point, at most `ε|G_d|²` pairs fail, among all
pairs of `G_d²`, the triples being inside `A`; for the per-base-point form derived from a total count see
`failing_pairs_markov`). The constants precede `p`, the spaces and the maps. `H` is quantified before `Z` (the extension
lemma `trivialextensionsverydense` is stated for a fixed `H`). -/
theorem almost_multilinear_extension (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∃ b : ℝ, 0 < b ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε → ε ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
        ∀ A : Finset (∀ i, G i), (∀ x ∈ A, x ∈ β.zeroSet) →
        ∀ R : (d : Fin k) → (∀ i, G i) → G d → G d → Prop,
          (∀ d a x y, R d a x y → Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧
            Function.update a d (x + y) ∈ A) →
          (∀ d : Fin k, ((Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧
              ((Finset.univ.filter fun q : G d × G d => R d a q.1 q.2).card : ℝ) <
                (1 - ε) * (Fintype.card (G d) : ℝ) ^ 2).card : ℝ) ≤
            ε * (Finset.univ.filter fun a : ∀ i, G i => a d = 0).card) →
          ∃ Z : Finset (∀ i, G i), Z ⊆ A ∧
            ((Finset.univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ Z).card : ℝ) ≤ ε ^ b * Fintype.card (∀ i, G i) ∧
            ∀ φ : (∀ i, G i) → H,
              (∀ d a x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
                φ (Function.update a d (x + y))) →
              ∃ Φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Φ ∧ (∀ x ∈ Z, Φ x = φ x) ∧
                ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Ψ → (∀ x ∈ Z, Ψ x = φ x) →
                  ∀ x ∈ β.zeroSet, Ψ x = Φ x := by
  obtain ⟨C₁, C, a, hC0, ha0, hAM⟩ := almost_multilinear_maps k hk
  obtain ⟨C_T, a_T, haT0, haT1, hTE⟩ := trivialextensionsverydense (Fin k)
  set m : ℕ := ⌈C⌉₊ with hm
  refine ⟨C₁ + ⌈((C_T + m : ℕ) : ℝ) / a⌉₊ + ⌈((2 * m : ℕ) : ℝ) / (a * a_T)⌉₊, a * a_T / 2, by positivity, ?_⟩
  intro p _ G _ _ _ H _ r β hβ ε hε0 hεC A hAV R hRA hcount
  set Cb : ℕ := C₁ + ⌈((C_T + m : ℕ) : ℝ) / a⌉₊ + ⌈((2 * m : ℕ) : ℝ) / (a * a_T)⌉₊ with hCb
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  set q : ℝ := (p : ℝ) ^ (r + 1) with hq
  have hq2 : 2 ≤ q := by
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ q := pow_le_pow_right₀ (by linarith) (by omega)
  have hq1 : 1 ≤ q := by linarith
  have hqC : ∀ n : ℕ, (p : ℝ) ^ (n * (r + 1)) = q ^ n := by
    intro n; rw [hq, ← pow_mul, mul_comm]
  have hεq : ε ≤ (q ^ Cb) ^ (-1 : ℤ) := by
    rw [zpow_neg_one, ← hqC]; exact hεC
  have hεq' : ε ≤ (q ^ Cb)⁻¹ := by simpa using hεq
  have hε1 : ε ≤ 1 := hεq'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hq1))
  have hε₁ : ε ≤ ((p : ℝ) ^ (C₁ * (r + 1)))⁻¹ := by
    refine hεC.trans ?_
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ (by omega))
  -- almost multilinear maps
  obtain ⟨A', hA'A, hA'size, hA'ml⟩ := hAM p G r β hβ ε hε0 hε₁ A hAV R hRA hcount
  have hA'V : ∀ x ∈ A', x ∈ β.zeroSet := fun x hx => hAV x (hA'A hx)
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Vc : ℝ := ((univ.filter fun y => y ∈ β.zeroSet).card : ℝ) with hVc
  have hVN : Vc ≤ N := by
    rw [hVc, hN]; exact_mod_cast Finset.card_le_univ _
  set ε' : ℝ := C * ε ^ a with hε'
  have hε'0 : 0 < ε' := by positivity
  -- numerics
  have hCq : C ≤ q ^ m := by
    have h1 : C ≤ (m : ℝ) := Nat.le_ceil C
    have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) hq2 m))
  have hCba : ((C_T + m : ℕ) : ℝ) ≤ Cb * a := by
    have h1 : ((C_T + m : ℕ) : ℝ) / a ≤ ⌈((C_T + m : ℕ) : ℝ) / a⌉₊ := Nat.le_ceil _
    have h2 : (⌈((C_T + m : ℕ) : ℝ) / a⌉₊ : ℝ) ≤ Cb := by
      rw [hCb]; push_cast; linarith [(Nat.cast_nonneg C₁ : (0 : ℝ) ≤ C₁),
        (Nat.cast_nonneg ⌈((2 * m : ℕ) : ℝ) / (a * a_T)⌉₊ : (0 : ℝ) ≤ _)]
    have := h1.trans h2
    rwa [div_le_iff₀ ha0] at this
  have hCbm : (m : ℝ) ≤ Cb * (a * a_T / 2) := by
    have h1 : ((2 * m : ℕ) : ℝ) / (a * a_T) ≤ ⌈((2 * m : ℕ) : ℝ) / (a * a_T)⌉₊ := Nat.le_ceil _
    have h2 : (⌈((2 * m : ℕ) : ℝ) / (a * a_T)⌉₊ : ℝ) ≤ Cb := by
      rw [hCb]; push_cast; linarith [(Nat.cast_nonneg C₁ : (0 : ℝ) ≤ C₁),
        (Nat.cast_nonneg ⌈((C_T + m : ℕ) : ℝ) / a⌉₊ : (0 : ℝ) ≤ _)]
    have := h1.trans h2
    rw [div_le_iff₀ (by positivity)] at this
    push_cast at this
    linarith
  have hε1' : ε ^ a ≤ (q ^ (C_T + m))⁻¹ := TED.rpow_le_inv_pow hq1 hε0 hεq' ha0.le hCba
  have hε'T : ε' ≤ ((p : ℝ) ^ (C_T * (r + 1)))⁻¹ := by
    rw [hqC]
    calc ε' = C * ε ^ a := rfl
      _ ≤ q ^ m * (q ^ (C_T + m))⁻¹ := by gcongr
      _ = (q ^ C_T)⁻¹ := by
          rw [pow_add]; field_simp
  have hsizeV : ((univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A').card : ℝ) ≤ ε' * Fintype.card (∀ i, G i) := by
    have hsub : (univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A') = (univ.filter fun y => y ∈ β.zeroSet) \ A' := by
      ext x; simp
    have h1 : ((univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A').card : ℝ) = Vc - A'.card := by
      rw [hsub, Finset.card_sdiff_of_subset (fun x hx => by simpa using hA'V x hx)]
      rw [Nat.cast_sub (Finset.card_le_card (fun x hx => by simpa using hA'V x hx))]
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) (univ.filter fun y => y ∈ β.zeroSet).card, Real.rpow_nonneg hε0.le a]
  obtain ⟨Z, hZA', hZsize, hext⟩ := hTE p G H r β hβ ε' hε'0 hε'T A' hA'V hsizeV
  refine ⟨Z, hZA'.trans hA'A, ?_, ?_⟩
  · refine hZsize.trans ?_
    -- ε'^{a_T} ≤ ε^{a a_T / 2}
    have hb0 : 0 ≤ a * a_T / 2 := by positivity
    have hεb : ε ^ (a * a_T / 2) ≤ (q ^ m)⁻¹ := TED.rpow_le_inv_pow hq1 hε0 hεq' hb0 hCbm
    have hrw : ε' ^ a_T = C ^ a_T * (ε ^ (a * a_T / 2) * ε ^ (a * a_T / 2)) := by
      rw [hε', Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0]
      congr 2; ring
    have hCa : C ^ a_T ≤ q ^ m := by
      calc C ^ a_T ≤ (q ^ m) ^ a_T := Real.rpow_le_rpow hC0.le hCq haT0.le
        _ ≤ (q ^ m) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hq1) (by linarith)
        _ = q ^ m := Real.rpow_one _
    have hεpos : 0 ≤ ε ^ (a * a_T / 2) := by positivity
    have : ε' ^ a_T ≤ ε ^ (a * a_T / 2) := by
      rw [hrw]
      calc C ^ a_T * (ε ^ (a * a_T / 2) * ε ^ (a * a_T / 2)) ≤ q ^ m * ((q ^ m)⁻¹ * ε ^ (a * a_T / 2)) := by
            gcongr
        _ = ε ^ (a * a_T / 2) := by field_simp
    exact mul_le_mul_of_nonneg_right this hN0.le
  · intro φ hφ
    obtain ⟨Φ, hΦm, hΦe, hΦu⟩ := hext φ (hA'ml H φ hφ)
    exact ⟨Φ, hΦm, fun x hx => hΦe x hx, fun Ψ hΨ hΨe x hx => hΦu Ψ hΨ hΨe x hx⟩

end RestrictedAPInverse.Mil26E
