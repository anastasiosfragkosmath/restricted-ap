module

public import RestrictedAPInverse.Mil26F.ZeroSetsMain
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] L2019: the zero set of a sum of two MM-`t`-maps

Observation on sums of zero sets in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019).

* `obs_zero_set_sum`: for MM-`t`-maps `γ₁, γ₂` on homogeneous mixed-linear varieties `S₁, S₂ ⊆ G_{[k]}` whose zero sets have
  at least `ε |G_{[k]}|` points, the zero set of `γ₁ + γ₂` (taken inside `S₁ ∩ S₂`) has at least
  `exp (-(2 k C (log p)² (t + log (2/ε))^D)) |G_{[k]}|` points. `C, D > 0` depend on `k` only and are chosen before `p`
  and the spaces.

Proof: `Mil26F.mmrmapszerosetslemma` gives homogeneous varieties `W_j ⊆ Z(γ_j)` of codimension `R_j ≤ C log p (t + log(2/ε))^D`
(note `|Z(γ_j)| ≥ ε |G_{[k]}| ≥ ε |S_j|`); `W₁ ∩ W₂ ⊆ Z(γ₁+γ₂)` is the variety of the concatenation, and `Mil26E.lowcodsize`
gives `|W₁ ∩ W₂| ≥ p^{-k(R₁+R₂)} |G_{[k]}|`. The printed edge `poscorvars` is not used (graph note).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse

namespace RestrictedAPInverse.Mil26F

open Classical in
/-- **The observation on sums of zero sets** ([Mil26] L2019). -/
theorem obs_zero_set_sum (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (t : ℕ)
        (γ₁ γ₂ : MMMap p G H t), γ₁.dom.IsHomogeneous → γ₂.dom.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε →
        ε * (Fintype.card (∀ i, G i) : ℝ) ≤
          ((Finset.univ.filter fun x => x ∈ γ₁.dom.zeroSet ∧ γ₁.toFun x = 0).card : ℝ) →
        ε * (Fintype.card (∀ i, G i) : ℝ) ≤
          ((Finset.univ.filter fun x => x ∈ γ₂.dom.zeroSet ∧ γ₂.toFun x = 0).card : ℝ) →
        Real.exp (-(2 * k * C * (Real.log p) ^ 2 * ((t : ℝ) + Real.log (2 / ε)) ^ D)) *
            (Fintype.card (∀ i, G i) : ℝ) ≤
          ((Finset.univ.filter fun x => x ∈ γ₁.dom.zeroSet ∧ x ∈ γ₂.dom.zeroSet ∧
            γ₁.toFun x + γ₂.toFun x = 0).card : ℝ) := by
  obtain ⟨C, D, hC, hD, hmain⟩ := mmrmapszerosetslemma k
  refine ⟨C, D, hC, hD, ?_⟩
  intro p _ G _ _ _ H _ _ t γ₁ γ₂ h₁ h₂ ε hε hZ₁ hZ₂
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hN : (0 : ℝ) ≤ (Fintype.card (∀ i, G i) : ℝ) := Nat.cast_nonneg _
  have hsub : ∀ γ : MMMap p G H t,
      ((Finset.univ.filter fun x => x ∈ γ.dom.zeroSet).card : ℝ) ≤ (Fintype.card (∀ i, G i) : ℝ) := by
    intro γ
    exact_mod_cast (Finset.card_le_univ _)
  have hcond : ∀ γ : MMMap p G H t,
      ε * (Fintype.card (∀ i, G i) : ℝ) ≤
        ((Finset.univ.filter fun x => x ∈ γ.dom.zeroSet ∧ γ.toFun x = 0).card : ℝ) →
      ε * ((Finset.univ.filter fun x => x ∈ γ.dom.zeroSet).card : ℝ) ≤
        ((Finset.univ.filter fun x => x ∈ γ.dom.zeroSet ∧ γ.toFun x = 0).card : ℝ) := by
    intro γ h
    exact le_trans (mul_le_mul_of_nonneg_left (hsub γ) hε.le) h
  obtain ⟨R₁, β₁, hβ₁, hR₁, hs₁⟩ := hmain p G H t γ₁ h₁ ε hε (hcond γ₁ hZ₁)
  obtain ⟨R₂, β₂, hβ₂, hR₂, hs₂⟩ := hmain p G H t γ₂ h₂ ε hε (hcond γ₂ hZ₂)
  have hβ : (β₁.append β₂).IsHomogeneous := isHomogeneous_append hβ₁ hβ₂
  have hlow := Mil26E.lowcodsize (β₁.append β₂) hβ
  rw [Fintype.card_fin] at hlow
  refine le_trans ?_ (le_trans hlow ?_)
  · apply mul_le_mul_of_nonneg_right _ hN
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hpow : ((p : ℝ) ^ (k * (R₁ + R₂))) = Real.exp ((k * (R₁ + R₂) : ℕ) * Real.log p) := by
      rw [Real.exp_natCast_mul, Real.exp_log hpos]
    rw [hpow, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have hR : ((R₁ : ℝ) + R₂) ≤ 2 * (C * Real.log p * ((t : ℝ) + Real.log (2 / ε)) ^ D) := by
      linarith
    push_cast
    have h1 : (k : ℝ) * ((R₁ : ℝ) + R₂) * Real.log p ≤
        (k : ℝ) * (2 * (C * Real.log p * ((t : ℝ) + Real.log (2 / ε)) ^ D)) * Real.log p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hk) hlogp
    nlinarith [h1]
  · exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MixedLinearMap.zeroSet_append,
        Set.mem_inter_iff] at hx ⊢
      obtain ⟨h1, h2⟩ := hs₁ hx.1
      obtain ⟨h3, h4⟩ := hs₂ hx.2
      exact ⟨h1, h3, by rw [h2, h4, add_zero]⟩)

end RestrictedAPInverse.Mil26F
