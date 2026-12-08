module

public import RestrictedAPInverse.Extension.Core

/-!
# [MultilinearExtensions] Theorem 3.1: uniqueness
`hbias_of_qr`: the quasirandomness condition `eq.qrCondition` (restated for the frozen `qrExtension`, in the form
`‖𝔼 ep(ρ + ∑ μ_i β_i)‖ < (1/(2k²)) p^{-(2k²+k+1)(m+1)2^{2k+3}}` for `μ` supported on `ℐ = {i : I_i = [k]}`) implies the
hypothesis of `nonzeroConnIntro` and `layerPath`.

`qrExtension_unique` is the second conjunct of Theorem 3.1: two multilinear extensions of `φ` to `B` that agree at
`z ∈ B ∖ B⁰` agree on `B`. The printed argument ([MultilinearExtensions] L10-L16): along a path `z = q⁰, …, q^s = λ·x`
of single-coordinate steps (`layerPath`) one has `ψ(q^{t+1}) = ψ(q^t) + φ(q^{t+1} ⊖ q^t)`, and `ψ(λ·x) = (∏ λ_i) ψ(x)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]

/-- **`MLExt.eq.qrCondition`** ([MultilinearExtensions] display `qrCondition`, `arXiv:1906.04807v1/main.tex` L331), `F = F_p`,
`k = |ι|`, as used in the frozen statement: the quasirandomness hypothesis of Theorem 3.1. -/
def QrCondition (ρ : (∀ i, G i) → ZMod p) {m : ℕ} (β : MixedLinearMap p G m) : Prop :=
  ∀ μ : Fin m → ZMod p, (∀ i, β.supp i ≠ Finset.univ → μ i = 0) →
    ‖bias p (fun x => ρ x + ∑ i, μ i * β.comp i x)‖ <
      1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
        ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹

/-- The condition `eq.qrCondition` implies the hypothesis of `nonzeroConnIntro`/`layerPath`. -/
lemma hbias_of_qr [Nonempty ι] {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}
    (hqr : QrCondition ρ β) (lam : Fin m → ZMod p) :
    (bias p (fun x => ρ x - ∑ i ∈ Finset.univ.filter (fun i => β.supp i = Finset.univ), lam i * β.comp i x)).re ≤
      ((p : ℝ) ^ (4 * (Fintype.card ι + 1) * (m + 1)))⁻¹ := by
  classical
  set k := Fintype.card ι with hk
  have hk1 : 1 ≤ k := Fintype.card_pos
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  let μ : Fin m → ZMod p := fun i => if β.supp i = Finset.univ then -lam i else 0
  have hμ : ∀ i, β.supp i ≠ Finset.univ → μ i = 0 := fun i hi => by simp [μ, hi]
  have hsum : ∀ x, ρ x - ∑ i ∈ Finset.univ.filter (fun i => β.supp i = Finset.univ), lam i * β.comp i x =
      ρ x + ∑ i, μ i * β.comp i x := by
    intro x
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : β.supp i = Finset.univ <;> simp [μ, hi]
  have h1 := hqr μ hμ
  have h2 : (bias p (fun x => ρ x - ∑ i ∈ Finset.univ.filter (fun i => β.supp i = Finset.univ),
      lam i * β.comp i x)).re ≤ ‖bias p (fun x => ρ x + ∑ i, μ i * β.comp i x)‖ := by
    simp only [hsum]
    exact Complex.re_le_norm _
  refine h2.trans (h1.le.trans ?_)
  have hc : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hE : 4 * (k + 1) * (m + 1) ≤ (2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3) := by
    have h8 : 8 ≤ 2 ^ (2 * k + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * (k + 1) * (m + 1) = (4 * (k + 1)) * (m + 1) := by ring
      _ ≤ (2 * k ^ 2 + k + 1) * 8 * (m + 1) := by nlinarith
      _ ≤ (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 3) * (m + 1) := by gcongr
      _ = _ := by ring
  have hpp : ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹ ≤
      ((p : ℝ) ^ (4 * (k + 1) * (m + 1)))⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by linarith) hE
  calc 1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹
      ≤ 1 * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hpp

/-- Along a good path, a multilinear extension `ψ` of `φ` telescopes: `ψ(q^t) = ψ(q⁰) + ∑_{t' < t} φ(q^{t'+1} ⊖ q^{t'})`. -/
lemma psi_path {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ} {β : MixedLinearMap p G m}
    {φ ψ : (∀ i, G i) → H} (hψ : IsMultilinearOn β.zeroSet ψ)
    (hψφ : ∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) {q : ℕ → ∀ i, G i} {d : ℕ → ι} {s : ℕ}
    (hstep : ∀ t < s, ∀ j, j ≠ d t → q (t + 1) j = q t j) (hB : ∀ t ≤ s, q t ∈ β.zeroSet)
    (hρq : ∀ t ≤ s, ρ (q t) = ρ (q 0)) :
    ∀ t ≤ s, ψ (q t) = ψ (q 0) + ∑ t' ∈ Finset.range t, φ (stepVec q d t') := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ht' : t < s := Nat.lt_of_succ_le ht
    obtain ⟨hv, hs⟩ := psi_step hρ hψ (hstep t ht') (hB t ht'.le) (hB (t + 1) ht)
      ((hρq t ht'.le).trans (hρq (t + 1) ht).symm)
    rw [hs, ih ht'.le, hψφ _ hv.1 hv.2, Finset.sum_range_succ, add_assoc]

/-- **Uniqueness** ([MultilinearExtensions] Theorem 3.1, uniqueness part, L10-L16), `F = F_p`: under
the quasirandomness condition `eq.qrCondition`, two maps `ψ, ψ'` that are multilinear on `B`, agree with `φ` on `B⁰` and
take the same value at `z ∈ B ∖ B⁰` agree on `B`. -/
theorem qrExtension_unique [Nonempty ι] {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ) {m : ℕ}
    {β : MixedLinearMap p G m} (hqr : QrCondition ρ β) {φ ψ ψ' : (∀ i, G i) → H} {z : ∀ i, G i}
    (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) (hψ : IsMultilinearOn β.zeroSet ψ)
    (hψφ : ∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) (hψ' : IsMultilinearOn β.zeroSet ψ')
    (hψ'φ : ∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ' x = φ x) (hzz : ψ z = ψ' z) :
    ∀ x ∈ β.zeroSet, ψ x = ψ' x := by
  intro x hx
  by_cases hx0 : ρ x = 0
  · rw [hψφ x hx hx0, hψ'φ x hx hx0]
  · obtain ⟨s, q, d, lam, -, hq0, hlam, hqs, hstep, hρq, hβq⟩ := layerPath ρ hρ β.supp β.comp β.isFormOn
      (fun lam => hbias_of_qr hqr lam) z x hz0 hx0 (fun j => hz j) (fun j => hx j)
    have hBq : ∀ t ≤ s, q t ∈ β.zeroSet := fun t ht j => hβq t ht j
    have hstep' : ∀ t < s, ∀ j, j ≠ d t → q (t + 1) j = q t j := fun t ht => (hstep t ht).1
    have hρq' : ∀ t ≤ s, ρ (q t) = ρ (q 0) := by
      intro t ht; rw [hρq t ht, hq0]
    have h1 := psi_path hρ hψ hψφ hstep' hBq hρq' s le_rfl
    have h2 := psi_path hρ hψ' hψ'φ hstep' hBq hρq' s le_rfl
    rw [hq0] at h1 h2
    have h3 : ψ (q s) = ψ' (q s) := by rw [h1, h2, hzz]
    rw [hqs, isMultilinearOn_map_scale (zeroSet_closed β) hψ hx,
      isMultilinearOn_map_scale (zeroSet_closed β) hψ' hx] at h3
    have hne : (∏ i, lam i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hlam i
    exact smul_right_injective H hne h3

end RestrictedAPInverse.Extension
