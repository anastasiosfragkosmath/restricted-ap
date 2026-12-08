module

public import RestrictedAPInverse.Extension.ZeCancel8

/-!
# [MultilinearExtensions] Theorem 3.1: the extension map is well defined, and the frozen statement
`pathIndep_of_one`: for `ρ(z) = 1`, two good paths from `z` to `λ x` and `μ x` have the same sum. The proof is the printed one:
`orthoStrong` gives `e` for the points of both paths; `manipProp` is applied to both paths with `ν = λ⁻¹`, and the
difference of the two expressions is a difference of two instances of `zeCancelation` (`τ = λ⁻¹ μ` against `σ = 1`).
`pathIndep` removes the assumption `ρ(z) = 1` by the scaling reduction.

`qr_extension` is the frozen `MLExt.qrExtension` with the index type `Fin k`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H}

/-- **Well-definedness** for `ρ(z) = 1` ([MultilinearExtensions] §3.1, L338-L541). -/
theorem pathIndep_of_one [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β)
    (hφ : IsMultilinearOn (B0 ρ β) φ) {z : ∀ i, G i} (hz : z ∈ β.zeroSet) (hz1 : ρ z = 1) :
    PathIndep ρ β φ z (pathBound ι) := by
  intro x P P'
  let pts : Fin (P.s + 1) ⊕ Fin (P'.s + 1) → ∀ i, G i :=
    Sum.elim (fun t => P.q t) (fun t => P'.q t)
  have hn : Fintype.card (Fin (P.s + 1) ⊕ Fin (P'.s + 1)) ≤ 2 * pathBound ι + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have := P.hs
    have := P'.hs
    omega
  obtain ⟨e, he1, he2, he3, he4⟩ := orthoStrong hρ hqr z pts hn
  have hz0 : ρ z ≠ 0 := by rw [hz1]; exact one_ne_zero
  have hxne : ρ x ≠ 0 := P.ne_zero hρ hz0
  have hprodeq : ∏ i, P'.lam i = ∏ i, P.lam i := by
    have h1 := P.prod_mul hρ
    have h2 := P'.prod_mul hρ
    exact mul_right_cancel₀ hxne (h2.trans h1.symm)
  have hlamne : (∏ i, P.lam i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => P.hlam i
  set ν : ι → ZMod p := fun i => (P.lam i)⁻¹ with hνdef
  have hν : ∀ i, ν i ≠ 0 := fun i => inv_ne_zero (P.hlam i)
  have hνprod : ∏ i, ν i = (∏ i, P.lam i)⁻¹ := by
    simp [hνdef, Finset.prod_inv_distrib]
  have hprod1 : (∏ i, ν i) * ∏ i, P.lam i = 1 := by rw [hνprod]; exact inv_mul_cancel₀ hlamne
  have hprod2 : (∏ i, ν i) * ∏ i, P'.lam i = 1 := by rw [hprodeq]; exact hprod1
  have hP := manipProp hρ hφ P hz1 ν hν hprod1 he1
    (fun I h1 h2 t ht => he2 (Sum.inl ⟨t, Nat.lt_succ_of_le ht⟩) I h1 h2)
    (fun t ht j J h1 h2 => he3 (Sum.inl ⟨t, Nat.lt_succ_of_le ht⟩) j J h1 h2)
  have hP' := manipProp hρ hφ P' hz1 ν hν hprod2 he1
    (fun I h1 h2 t ht => he2 (Sum.inr ⟨t, Nat.lt_succ_of_le ht⟩) I h1 h2)
    (fun t ht j J h1 h2 => he3 (Sum.inr ⟨t, Nat.lt_succ_of_le ht⟩) j J h1 h2)
  rw [hprodeq] at hP'
  -- `zeCancelation` for `τ = ν λ'` against `σ = 1`
  have hq0 : P.q 0 = z := P.hq0
  have hτ : ∏ i, (ν i * P'.lam i) = 1 := by rw [Finset.prod_mul_distrib]; exact hprod2
  have hzc := zeCancelation hρ hφ hz hz1 he1
    (fun I h1 h2 => by
      have := he2 (Sum.inl ⟨0, Nat.zero_lt_succ _⟩) I h1 h2
      simpa [pts, hq0] using this)
    (fun j J h1 h2 => by
      have := he3 (Sum.inl ⟨0, Nat.zero_lt_succ _⟩) j J h1 h2
      simpa [pts, hq0] using this)
    he4 (fun i => ν i * P'.lam i) (fun _ => (1 : ZMod p)) hτ (Finset.prod_const_one)
  have e1 : (fun i => (ν i * P.lam i) • e i) = fun i => (1 : ZMod p) • e i := by
    funext i; simp [hνdef, inv_mul_cancel₀ (P.hlam i)]
  have e2 : (fun i => z i + (ν i * P.lam i) • e i) = fun i => z i + (1 : ZMod p) • e i := by
    funext i; simp [hνdef, inv_mul_cancel₀ (P.hlam i)]
  rw [hP, hP', e1, e2]
  linear_combination (norm := module) hzc

/-- **Well-definedness** ([MultilinearExtensions] §3.1): path independence for
`ρ(z) ≠ 0` (the scaling reduction `ρ ↦ ρ(z)⁻¹ ρ`). -/
theorem pathIndep [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β)
    (hφ : IsMultilinearOn (B0 ρ β) φ) {z : ∀ i, G i} (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) :
    PathIndep ρ β φ z (pathBound ι) := by
  have hc : (ρ z)⁻¹ ≠ 0 := inv_ne_zero hz0
  refine pathIndep_of_smul (ρ z)⁻¹ ?_
  refine pathIndep_of_one (ρ := fun y => (ρ z)⁻¹ * ρ y) (isFormOn_const_mul hρ _)
    (qrCondition_smul hρ hqr hc) ?_ hz (inv_mul_cancel₀ hz0)
  rw [B0_smul β hc]
  exact hφ

end RestrictedAPInverse.Extension
