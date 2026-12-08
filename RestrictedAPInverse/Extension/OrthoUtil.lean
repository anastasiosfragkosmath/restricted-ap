module

public import RestrictedAPInverse.Extension.Extend4
public import RestrictedAPInverse.Rank.StrongForms

/-!
# [MultilinearExtensions] Theorem 3.1, well-definedness: utilities
(scaling reduction `ρ ↦ c ρ`; averages over a replaced coordinate; `nonzeroPtLemma` for index types; the
exponent inequality `T ≥ k (N + 1) + k + a + m + 1` of `orthoStrong`)

* `bias_const_mul`, `qrCondition_smul`, `B0_smul`, `GoodPath.smulRho`, `pathIndep_of_smul`: the scaling reduction:
  replacing `ρ` by `c ρ` (`c = ρ(z)⁻¹`) leaves `B⁰` and the quasirandomness condition invariant
  (the substitution `x_{i₀} ↦ c x_{i₀}` on the full-support forms) and does not change good paths or their sums.
* `expect_expect_update`: `𝔼_x 𝔼_a F(x with x_i := a) = 𝔼_x F(x)`.
* `nonzeroPt_idx`: `nonzeroPtLemma` with the forms indexed by finite types.
* `exponent_ineq`: the pure `ℕ` inequality for the exponents of `orthoStrong` (exponent bookkeeping; with the
  cruder count `Nf` of forms, which is all the argument needs).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]

/-- The permutation of `G_ι` rescaling the coordinate `i` by a unit `c`. -/
def scaleCoordEquiv (i : ι) {c : ZMod p} (hc : c ≠ 0) : (∀ i, G i) ≃ (∀ i, G i) where
  toFun x := Function.update x i (c • x i)
  invFun x := Function.update x i (c⁻¹ • x i)
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [smul_smul, inv_mul_cancel₀ hc]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [smul_smul, mul_inv_cancel₀ hc]
    · simp [Function.update_of_ne hj]

/-- The substitution `x_{i₀} ↦ c x_{i₀}`: if `g` is homogeneous of degree one in `x_{i₀}`, then `bias (c g) = bias g`. -/
lemma bias_const_mul {g : (∀ i, G i) → ZMod p} {c : ZMod p} (hc : c ≠ 0) (i₀ : ι)
    (hg : ∀ x, g (Function.update x i₀ (c • x i₀)) = c * g x) :
    bias p (fun x => c * g x) = bias p g := by
  unfold bias
  refine Fintype.expect_equiv (scaleCoordEquiv i₀ hc) (fun x => ep p (c * g x)) (fun y => ep p (g y))
    (fun x => ?_)
  show _ = ep p (g (Function.update x i₀ (c • x i₀)))
  rw [hg x]

/-- Scaling reduction: `QrCondition ρ β` implies `QrCondition (c ρ) β` for `c ≠ 0`. -/
lemma qrCondition_smul [Nonempty ι] {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ}
    {β : MixedLinearMap p G m} (hqr : QrCondition ρ β) {c : ZMod p} (hc : c ≠ 0) :
    QrCondition (fun x => c * ρ x) β := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro μ hμ
  have h := hqr (fun i => c⁻¹ * μ i) (fun i hi => by simp [hμ i hi])
  have e : (fun x => c * ρ x + ∑ i, μ i * β.comp i x) =
      fun x => c * (ρ x + ∑ i, (c⁻¹ * μ i) * β.comp i x) := by
    funext x
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [e, bias_const_mul hc i₀]
  · exact h
  · intro x
    have hterm : ∀ i, (c⁻¹ * μ i) * β.comp i (Function.update x i₀ (c • x i₀)) =
        c * ((c⁻¹ * μ i) * β.comp i x) := by
      intro i
      by_cases hs : β.supp i = Finset.univ
      · rw [(β.isFormOn i).map_update_smul (by rw [hs]; exact Finset.mem_univ _) x c (x i₀),
          Function.update_eq_self]
        ring
      · simp [hμ i hs]
    rw [hρ.map_update_smul (Finset.mem_univ i₀) x c (x i₀), Function.update_eq_self]
    simp only [hterm, mul_add, Finset.mul_sum]

lemma B0_smul {ρ : (∀ i, G i) → ZMod p} {m : ℕ} (β : MixedLinearMap p G m) {c : ZMod p} (hc : c ≠ 0) :
    B0 (fun x => c * ρ x) β = B0 ρ β := by
  ext x
  simp [B0, hc]

/-- A good path for `ρ` is a good path for `c ρ`. -/
def GoodPath.smulRho {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {z x : ∀ i, G i} {S : ℕ}
    (P : GoodPath ρ β z x S) (c : ZMod p) : GoodPath (fun y => c * ρ y) β z x S :=
  { P with hB := fun t ht => ⟨(P.hB t ht).1, by simp only [(P.hB t ht).2]⟩ }

lemma GoodPath.smulRho_sum {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {z x : ∀ i, G i}
    {S : ℕ} (φ : (∀ i, G i) → H) (P : GoodPath ρ β z x S) (c : ZMod p) : (P.smulRho c).sum φ = P.sum φ :=
  rfl

/-- Path independence for `c ρ` implies path independence for `ρ`. -/
lemma pathIndep_of_smul {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H}
    {z : ∀ i, G i} {S : ℕ} (c : ZMod p) (h : PathIndep (fun y => c * ρ y) β φ z S) : PathIndep ρ β φ z S :=
  fun x P P' => h x (P.smulRho c) (P'.smulRho c)

/-- `𝔼_x 𝔼_a F(x with x_i := a) = 𝔼_x F(x)`. -/
lemma expect_expect_update (F : (∀ i, G i) → ℂ) (i : ι) :
    𝔼 x : ∀ i, G i, 𝔼 a : G i, F (Function.update x i a) = 𝔼 x : ∀ i, G i, F x := by
  let e : (∀ i, G i) × G i ≃ (∀ i, G i) × G i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => Prod.ext (by simp) (by simp)
      right_inv := fun q => Prod.ext (by simp) (by simp) }
  calc 𝔼 x : ∀ i, G i, 𝔼 a : G i, F (Function.update x i a)
      = 𝔼 q : (∀ i, G i) × G i, F (Function.update q.1 i q.2) := by
        rw [← Finset.univ_product_univ, Finset.expect_product' (f := fun x a => F (Function.update x i a))]
    _ = 𝔼 q : (∀ i, G i) × G i, F q.1 :=
        Fintype.expect_equiv e _ _ (fun q => rfl)
    _ = 𝔼 x : ∀ i, G i, F x := by
        rw [← Finset.univ_product_univ, Finset.expect_product' (f := fun x _ => F x)]
        simp

/-- `nonzeroPtLemma` with the forms indexed by finite types. -/
theorem nonzeroPt_idx [Nonempty ι] (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ)
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (β : κ₁ → (∀ i, G i) → ZMod p)
    (hβ : ∀ i, IsFormOn p Finset.univ (β i)) (I : κ₂ → Finset ι) (γ : κ₂ → (∀ i, G i) → ZMod p)
    (hI : ∀ i, (I i).Nonempty ∧ I i ≠ Finset.univ) (hγ : ∀ i, IsFormOn p (I i) (γ i))
    (hbias : ∀ lam : κ₁ → ZMod p, ‖bias p (fun x => ρ x + ∑ i, lam i * β i x)‖ <
      ((p : ℝ) ^ (Fintype.card ι * (Fintype.card κ₁ + Fintype.card κ₂)))⁻¹) :
    ∃ x, ρ x = 1 ∧ (∀ i, β i x = 0) ∧ ∀ i, γ i x = 0 := by
  let e₁ := Fintype.equivFin κ₁
  let e₂ := Fintype.equivFin κ₂
  obtain ⟨x, h1, h2, h3⟩ := nonzeroPtLemma (p := p) (G := G) ρ hρ (r := Fintype.card κ₁)
    (fun i => β (e₁.symm i)) (fun i => hβ _) (m := Fintype.card κ₂) (fun i => I (e₂.symm i))
    (fun i => γ (e₂.symm i)) (fun i => hI _) (fun i => hγ _) (by
      intro lam
      have h := hbias (fun i => lam (e₁ i))
      have hs : ∀ x, ∑ i : Fin (Fintype.card κ₁), lam i * β (e₁.symm i) x =
          ∑ i : κ₁, lam (e₁ i) * β i x := fun x => by
        simpa using Equiv.sum_comp e₁.symm (fun j => lam (e₁ j) * β j x)
      have hfun : (fun x => ρ x + ∑ i : Fin (Fintype.card κ₁), lam i * β (e₁.symm i) x) =
          fun x => ρ x + ∑ i : κ₁, lam (e₁ i) * β i x := funext fun x => by rw [hs x]
      rw [hfun]
      exact h)
  exact ⟨x, h1, fun i => by simpa using h2 (e₁ i), fun i => by simpa using h3 (e₂ i)⟩

/-- The exponent inequality of `orthoStrong` (exponent bookkeeping, with the crude count
`Nf = (2 𝐬 + 3)(m+1) 2^k` of forms, `𝐬 = (2k+1)(2^k-1)+1`): `k (Nf + 1) + k + a + m + 1 ≤ T`, where
`a = (m+1) 2^{k+2}` and `T = (2k²+k+1)(m+1) 2^{2k+3}` is the frozen threshold. -/
lemma exponent_ineq (k m : ℕ) (hk : 1 ≤ k) :
    k * ((2 * ((2 * k + 1) * (2 ^ k - 1) + 1) + 3) * (m + 1) * 2 ^ k + 1) + k + (m + 1) * 2 ^ (k + 2) + m + 1 ≤
      (2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3) := by
  have hkP : k < 2 ^ k := Nat.lt_two_pow_self
  generalize hP : 2 ^ k = P at hkP ⊢
  have hP2 : 2 ≤ P := by omega
  have e1 : 2 ^ (k + 2) = 4 * P := by rw [pow_add, hP]; ring
  have e2 : 2 ^ (2 * k + 3) = 8 * (P * P) := by
    rw [show 2 * k + 3 = k + k + 3 by ring, pow_add, pow_add, hP]; ring
  rw [e1, e2]
  generalize hM : m + 1 = M
  have hM1 : 1 ≤ M := by omega
  have hmM : m + 1 ≤ M := by omega
  have hS : (2 * k + 1) * (P - 1) + 1 ≤ (2 * k + 1) * P + 1 := by
    have : P - 1 ≤ P := Nat.sub_le _ _
    nlinarith
  have hX : (2 * ((2 * k + 1) * (P - 1) + 1) + 3) * M * P ≤ (4 * k + 7) * (M * (P * P)) := by
    have h1 : 2 * ((2 * k + 1) * (P - 1) + 1) + 3 ≤ (4 * k + 7) * P := by nlinarith
    calc (2 * ((2 * k + 1) * (P - 1) + 1) + 3) * M * P ≤ ((4 * k + 7) * P) * M * P := by gcongr
      _ = (4 * k + 7) * (M * (P * P)) := by ring
  set u := M * (P * P) with hu
  have hku : k ≤ u := by
    have : P ≤ P * P := Nat.le_mul_self P
    have : P * P ≤ M * (P * P) := Nat.le_mul_of_pos_left _ hM1
    omega
  have h4 : 4 * (M * P) ≤ 2 * u := by
    rw [hu]
    have : 2 * P ≤ P * P := by nlinarith
    nlinarith [Nat.zero_le M]
  have hMu : M ≤ u := Nat.le_mul_of_pos_right _ (by positivity)
  have hk1 : k * ((2 * ((2 * k + 1) * (P - 1) + 1) + 3) * M * P) ≤ k * ((4 * k + 7) * u) := by gcongr
  have h0 : 0 ≤ k * k * u := Nat.zero_le _
  have h00 : 0 ≤ k * u := Nat.zero_le _
  have hmain : k * ((4 * k + 7) * u) + k + k + 4 * (M * P) + M ≤ (2 * k ^ 2 + k + 1) * M * (8 * (P * P)) := by
    have : (2 * k ^ 2 + k + 1) * M * (8 * (P * P)) = 16 * (k * k * u) + 8 * (k * u) + 8 * u := by
      rw [hu]; ring
    rw [this]
    nlinarith
  calc k * ((2 * ((2 * k + 1) * (P - 1) + 1) + 3) * M * P + 1) + k + M * (4 * P) + m + 1
      = k * ((2 * ((2 * k + 1) * (P - 1) + 1) + 3) * M * P) + k + k + 4 * (M * P) + (m + 1) := by ring
    _ ≤ k * ((4 * k + 7) * u) + k + k + 4 * (M * P) + M := by omega
    _ ≤ _ := hmain

end RestrictedAPInverse.Extension
