module

public import RestrictedAPInverse.Extension.Manip3

/-!
# [MultilinearExtensions] Theorem 3.1, §3.1: Proposition `manipProp`
`manip_sum`: along a good path `q⁰ = z, …, q^s = λ x` with `E` orthogonal to every `q^t`,
`∑_t φ(q^{t+1} ⊖ q^t) = Fval φ E (λ x) - Fval φ E z` (telescoping `phi_step`).

`manipProp` is the printed Proposition with `E = (λ_i ν_i e_i)` (the conditions (ii), (iii) with
`J = I_j`; and `ρ(z) = 1`, justified by the scaling reduction `OrthoUtil.lean`).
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

lemma B0_scale (hρ : IsFormOn p Finset.univ ρ) {x : ∀ i, G i} (hx : x ∈ B0 ρ β) (lam : ι → ZMod p) :
    (fun i => lam i • x i) ∈ B0 ρ β :=
  ⟨zeroSet_scale hx.1 lam, by rw [isFormOn_map_scale hρ lam x, hx.2, mul_zero]⟩

/-- `φ(λ • w) = (∏ λ) φ(w)` when `λ • w ∈ B⁰` and `λ` has no zero entry. -/
lemma phi_scale_of_mem (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {w : ∀ i, G i}
    {lam : ι → ZMod p} (hlam : ∀ i, lam i ≠ 0) (h : (fun i => lam i • w i) ∈ B0 ρ β) :
    φ (fun i => lam i • w i) = (∏ i, lam i) • φ w := by
  have hw : w ∈ B0 ρ β := by
    have := B0_scale hρ h (fun i => (lam i)⁻¹)
    have e : (fun i => (lam i)⁻¹ • lam i • w i) = w := by
      funext i; simp [smul_smul, inv_mul_cancel₀ (hlam i)]
    rwa [e] at this
  exact isMultilinearOn_map_scale (B0_closed hρ β) hφ hw lam

/-- Telescoping of `phi_step` along a good path. -/
theorem manip_sum [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ)
    {z x : ∀ i, G i} {S : ℕ} (P : GoodPath ρ β z x S) {E : ∀ i, G i} (hO : ∀ t ≤ P.s, Orth ρ β E (P.q t)) :
    P.sum φ = Fval φ E (fun i => P.lam i • x i) - Fval φ E z := by
  have key : ∀ t ≤ P.s, ∑ t' ∈ Finset.range t, φ (stepVec P.q P.d t') =
      Fval φ E (P.q t) - Fval φ E (P.q 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ht' : t < P.s := ht
      rw [Finset.sum_range_succ, ih ht'.le]
      have := phi_step hρ hφ (hO t ht'.le) (hO (t + 1) ht) (P.hstep t ht')
      show _ + φ (Function.update (P.q (t + 1)) (P.d t) _) = _
      rw [this]; abel
  have := key P.s le_rfl
  rw [P.hq0, P.hqs] at this
  exact this

/-- **`MLExt.manipProp`** ([MultilinearExtensions] Proposition `manipProp`, `arXiv:1906.04807v1/main.tex` L370-L418): for a good path `q⁰ = z, …, q^s = (λ_i x_i)` (`P`), nonzero `ν_i` with `∏ ν_i ∏ λ_i = 1`, and a point `e`
with `ρ(e) = -1`, `ρ(e_I, q^t_{[k] ∖ I}) = 0` for all proper non-empty `I` and `t ≤ s`, and
`β_j(e_J, q^t_{I_j ∖ J}) = 0` for all non-empty `J ⊆ I_j` (`J = I_j` included), and `ρ(z) = 1` (scaling reduction),
`∑_t φ(q^{t+1} ⊖ q^t) = (∏ λ) φ(x + ν e) - φ(z + νλ e) - ∑_I (∏ λ) φ((ν e)_I, x_rest) + ∑_I φ((λν e)_I, z_rest)`, the sums
over the proper non-empty `I ⊆ [k]`. -/
theorem manipProp [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ)
    {z x : ∀ i, G i} {S : ℕ} (P : GoodPath ρ β z x S) (hz1 : ρ z = 1) (ν : ι → ZMod p)
    (hν : ∀ i, ν i ≠ 0) (hprod : (∏ i, ν i) * ∏ i, P.lam i = 1) {e : ∀ i, G i} (he1 : ρ e = -1)
    (he2 : ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∀ t ≤ P.s, ρ (I.piecewise e (P.q t)) = 0)
    (he3 : ∀ t ≤ P.s, ∀ (j : Fin m) (J : Finset ι), J.Nonempty → J ⊆ β.supp j →
      β.comp j (J.piecewise e (P.q t)) = 0) :
    P.sum φ = (∏ i, P.lam i) • φ (fun i => x i + ν i • e i) - φ (fun i => z i + (ν i * P.lam i) • e i)
      - ∑ I ∈ properNE ι, (∏ i, P.lam i) • φ (I.piecewise (fun i => ν i • e i) x)
      + ∑ I ∈ properNE ι, φ (I.piecewise (fun i => (ν i * P.lam i) • e i) z) := by
  set σ : ι → ZMod p := fun i => ν i * P.lam i with hσdef
  have hσ : ∏ i, σ i = 1 := by rw [hσdef, Finset.prod_mul_distrib]; exact hprod
  set E : ∀ i, G i := fun i => σ i • e i with hE
  have hO : ∀ t ≤ P.s, Orth ρ β E (P.q t) := fun t ht =>
    Orth.smul hρ ⟨(P.hB t ht).1, (P.hB t ht).2.trans hz1, he1, fun I h1 h2 => he2 I h1 h2 t ht,
      fun j J h1 h2 => he3 t ht j J h1 h2⟩ σ hσ
  have hsum := manip_sum hρ hφ P hO
  have hOs := hO P.s le_rfl
  rw [P.hqs] at hOs
  set c : ∀ i, G i := fun i => P.lam i • x i with hc
  -- the value at `λ x + E`
  have h1 : φ (fun j => c j + E j) = (∏ i, P.lam i) • φ (fun i => x i + ν i • e i) := by
    have e1 : (fun j => c j + E j) = fun i => P.lam i • (x i + ν i • e i) := by
      funext i; simp [hc, hE, hσdef, smul_add, smul_smul, mul_comm]
    rw [e1]
    refine phi_scale_of_mem hρ hφ P.hlam ?_
    rw [← e1, ← Mpt_univ]
    exact Mpt_mem_B0 hρ hOs (Finset.disjoint_empty_left _) (iff_of_true rfl (by simp))
  have h2 : ∀ I ∈ properNE ι, φ (I.piecewise E c) =
      (∏ i, P.lam i) • φ (I.piecewise (fun i => ν i • e i) x) := by
    intro I hI
    obtain ⟨hI1, hI2⟩ := mem_properNE.1 hI
    have e1 : I.piecewise E c = fun i => P.lam i • (I.piecewise (fun i => ν i • e i) x) i := by
      funext i
      by_cases hi : i ∈ I <;> simp [Finset.piecewise, hi, hc, hE, hσdef, smul_smul, mul_comm]
    rw [e1]
    refine phi_scale_of_mem hρ hφ P.hlam ?_
    rw [← e1, ← Mpt_empty_right]
    exact Mpt_mem_B0 hρ hOs (Finset.disjoint_empty_right _)
      (iff_of_false (Finset.nonempty_iff_ne_empty.1 hI1) (by simpa using hI2))
  rw [hsum]
  unfold Fval
  rw [h1, Finset.sum_congr rfl h2]
  simp only [hE, hσdef]
  abel

end RestrictedAPInverse.Extension
