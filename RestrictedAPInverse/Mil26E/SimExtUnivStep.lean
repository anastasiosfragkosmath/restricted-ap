module

public import RestrictedAPInverse.Mil26E.SimExtSliceExt

/-!
# [Mil26] §4: the single step for `I = [k]`

A corrected form of `simext-singlestepprop` for the case `I = [k]`: for
`I = [k]` the printed pair hypothesis is vacuous and the printed statement is false, but if `α` is globally
`η`-quasirandom with respect to `(β, γ)` the single-step conclusion holds with domain `V = {β = 0}`.

`simext_singlestep_univ`: `α` is a form on all of `[k]`, `η ≤ p^{-C(r+1)}`, `IsQuasirandomWrt p η α (β.append γ)`. Proof: the
quasirandomness gives a point `a ∈ V ∩ U` with `α a ≠ 0` (`goodSlice_of_quasirandom` at the trivial slice `y = 0`); the existence
part of `qrExtension` (`Extension.qr_extension_fintype`) for `β` gives the unique multilinear `Θ` on `V` extending `φ` with
`Θ a = ψ a`; the uniqueness part for `(β, γ)` gives `Θ = ψ` on `V ∩ U`; any other competitor `Θ'` has `Θ' a = ψ a`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section UnivStep

/-- **`simext-singlestepprop` for `I = [k]`** ([Mil26] L879-L929): the global quasirandomness of
`α` with respect to `(β, γ)` replaces the (vacuous) pair hypothesis. The extension domain `V ∩ ({α = 0} ∪ U^{(∅)})` is `V`. The
constant `C` depends on `k` only and precedes `p`; `β, γ` are homogeneous with `r` components each. -/
theorem simext_singlestep_univ (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α → ∀ (r : ℕ)
      (β γ : MixedLinearMap p G r), β.IsHomogeneous → γ.IsHomogeneous → ∀ η : ℝ, 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ → IsQuasirandomWrt p η α (β.append γ) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ → IsMultilinearOn γ.zeroSet ψ →
      (∀ x ∈ β.zeroSet, α x = 0 → x ∈ γ.zeroSet → φ x = ψ x) →
      ∃ Θ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Θ ∧
        (∀ x ∈ β.zeroSet, α x = 0 → Θ x = φ x) ∧ (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Θ x = ψ x) ∧
        ∀ Θ' : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Θ' →
          (∀ x ∈ β.zeroSet, α x = 0 → Θ' x = φ x) → (∀ x ∈ β.zeroSet ∩ γ.zeroSet, Θ' x = ψ x) →
          ∀ x ∈ β.zeroSet, Θ' x = Θ x := by
  refine ⟨8 * connC k + 2 * vsC k, ?_⟩
  intro p _ G _ _ _ H _ _ α hα r β γ hβh hγh η hη0 hηC hqr φ ψ hφ hψ hagree
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hη1 : η ≤ 1 := hηC.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
  have hpw : ∀ x : ∀ i, G i, (Finset.univ : Finset (Fin k))ᶜ.piecewise (0 : ∀ i, G i) x = x := fun x => by
    rw [Finset.compl_univ, Finset.piecewise_empty]
  -- a point `a ∈ V ∩ U` with `α a ≠ 0`
  have hGood : GoodSlice η α β γ Finset.univ 0 := by
    refine goodSlice_of_quasirandom hα β γ hη0 (C := 8 * connC k + 2 * vsC k) (by simp) hηC ?_ ?_ ?_
    · intro j hj
      exfalso
      obtain ⟨i, hi⟩ := hβh j
      have := hj hi
      simp at this
    · intro j hj
      exfalso
      obtain ⟨i, hi⟩ := hγh j
      have := hj hi
      simp at this
    · intro μ
      have h := hqr μ
      have hle : η ≤ η ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
        simpa using this
      refine lt_of_lt_of_le ?_ hle
      simpa [MixedLinearMap.slice, hpw] using h
  obtain ⟨a, haα, haz⟩ := hGood.2.1
  have haB : a ∈ (β.append γ).zeroSet := by
    intro j
    have := haz j
    simpa [MixedLinearMap.slice, hpw] using this
  have haβ : a ∈ β.zeroSet := (MixedLinearMap.zeroSet_append β γ ▸ haB : a ∈ β.zeroSet ∩ γ.zeroSet).1
  have haγ : a ∈ γ.zeroSet := (MixedLinearMap.zeroSet_append β γ ▸ haB : a ∈ β.zeroSet ∩ γ.zeroSet).2
  -- the threshold of `qrExtension`
  have hθ : η ≤ qrExtThreshold p k (r + r) := by
    refine eta_le_thr hk le_rfl (inv_pow_anti ?_ hηC)
    nlinarith [Nat.zero_le (connC k * (r + 1)), Nat.zero_le (vsC k * r)]
  have hqrB : ∀ μ : Fin (r + r) → ZMod p, (∀ i, (β.append γ).supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 x, ep p (α x + ∑ i, μ i * (β.append γ).comp i x)‖ <
        1 / (2 * (Fintype.card (Fin k) : ℝ) ^ 2) *
          ((p : ℝ) ^ ((2 * Fintype.card (Fin k) ^ 2 + Fintype.card (Fin k) + 1) * ((r + r) + 1) *
            2 ^ (2 * Fintype.card (Fin k) + 3)))⁻¹ := by
    intro μ _
    have := lt_of_lt_of_le (hqr μ) hθ
    simpa [qrExtThreshold] using this
  have hqrβ : ∀ μ : Fin r → ZMod p, (∀ i, β.supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 x, ep p (α x + ∑ i, μ i * β.comp i x)‖ <
        1 / (2 * (Fintype.card (Fin k) : ℝ) ^ 2) *
          ((p : ℝ) ^ ((2 * Fintype.card (Fin k) ^ 2 + Fintype.card (Fin k) + 1) * (r + 1) *
            2 ^ (2 * Fintype.card (Fin k) + 3)))⁻¹ := by
    intro μ _
    have h1 : IsQuasirandomWrt p η α β :=
      isQuasirandomWrt_of_comp (Fin.castAdd r) (Fin.castAdd_injective _ _)
        (fun i => by simp [MixedLinearMap.append]) hqr
    have := lt_of_lt_of_le (h1 μ) (hθ.trans (qrExtThreshold_anti k (m := r) (m' := r + r) (by omega)))
    simpa [qrExtThreshold] using this
  have hφ' : IsMultilinearOn {x | x ∈ β.zeroSet ∧ α x = 0} φ := hφ.mono fun x hx => hx
  have hψ' : IsMultilinearOn {x | x ∈ (β.append γ).zeroSet ∧ α x = 0} ψ :=
    hψ.mono fun x hx => by
      have := (MixedLinearMap.zeroSet_append β γ ▸ hx.1 : x ∈ β.zeroSet ∩ γ.zeroSet)
      exact this.2
  obtain ⟨⟨Θ, hΘm, hΘφ, hΘa⟩, hU⟩ := Extension.qr_extension_fintype p G H α hα r β φ hφ' hqrβ a haβ haα (ψ a)
  obtain ⟨-, hU2⟩ := Extension.qr_extension_fintype p G H α hα (r + r) (β.append γ) ψ hψ' hqrB a haB haα (ψ a)
  have hzs : ∀ x, x ∈ β.zeroSet ∩ γ.zeroSet ↔ x ∈ (β.append γ).zeroSet := fun x => by
    rw [MixedLinearMap.zeroSet_append]
  have hΘψ : ∀ x ∈ β.zeroSet ∩ γ.zeroSet, Θ x = ψ x := by
    intro x hx
    have hΘB : IsMultilinearOn (β.append γ).zeroSet Θ := by
      refine hΘm.mono fun y hy => ?_
      exact ((hzs y).2 hy).1
    have hψB : IsMultilinearOn (β.append γ).zeroSet ψ := by
      refine hψ.mono fun y hy => ?_
      exact ((hzs y).2 hy).2
    refine hU2 Θ ψ hΘB (fun y hy h0 => ?_) hΘa hψB (fun y hy h0 => rfl) rfl x ((hzs x).1 hx)
    have hy' := (hzs y).2 hy
    rw [hΘφ y hy'.1 h0]
    exact hagree y hy'.1 h0 hy'.2
  refine ⟨Θ, hΘm, hΘφ, hΘψ, fun Θ' hΘ'm hΘ'φ hΘ'ψ x hx => ?_⟩
  exact hU Θ' Θ hΘ'm hΘ'φ (by rw [hΘ'ψ a ⟨haβ, haγ⟩]) hΘm hΘφ hΘa x hx

end UnivStep

end RestrictedAPInverse.Mil26E
