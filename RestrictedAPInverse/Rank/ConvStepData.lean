module

public import RestrictedAPInverse.Rank.ConvStepAssembly

/-!
# Numerics and layer data of the step of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L637-L648): the logarithms of the parameters `η/8` and `η/(8 |F|^s)`
(`step_logs`), the new layer map `γ' = (τ, φ, δ)` with its layers `Λ'` (`stepGamma`, `stepLam`), and `∑ |c'| ≤ 1`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Numeric

variable {p : ℕ} [Fact p.Prime]

lemma eight_le_p_pow : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (two_le_p (p := p)) 3
  norm_num at h
  exact h

/-- Logarithms of `p/θ₃`, `p/ε₁`, `ε₁⁻¹` for `θ₃ = η/8`, `ε₁ = θ₃ / p^s` ([LukaRank] L641-L645). -/
lemma step_logs {η : ℝ} (hη : 0 < η) (s : ℕ) :
    Real.logb p (p / (η / 8)) ≤ 3 + Real.logb p (p / η) ∧
    Real.logb p (p / ((η / 8) / (p : ℝ) ^ s)) ≤ ((s : ℝ) + 3) + Real.logb p (p / η) ∧
    Real.logb p (((η / 8) / (p : ℝ) ^ s)⁻¹) ≤ ((s : ℝ) + 2) + Real.logb p (p / η) := by
  have hp0 : (0 : ℝ) < p := by have := two_le_p (p := p); linarith
  have h8 := eight_le_p_pow (p := p)
  have hps : (0 : ℝ) < (p : ℝ) ^ s := pow_pos hp0 s
  refine ⟨?_, ?_, ?_⟩
  · have := logb_le_of_le_pow (p := p) hη (a := (p : ℝ) / (η / 8)) (by positivity) 3 1 (by
      have e1 : (p : ℝ) / (η / 8) = 8 * p / η := by field_simp
      have e2 : (p : ℝ) ^ 3 * ((p : ℝ) / η) ^ 1 = (p : ℝ) ^ 3 * p / η := by ring
      rw [e1, e2]
      refine (div_le_div_iff_of_pos_right hη).2 ?_
      nlinarith)
    simpa using this
  · have := logb_le_of_le_pow (p := p) hη (a := (p : ℝ) / ((η / 8) / (p : ℝ) ^ s)) (by positivity) (s + 3) 1 (by
      have e1 : (p : ℝ) / ((η / 8) / (p : ℝ) ^ s) = 8 * p * (p : ℝ) ^ s / η := by field_simp
      have e2 : (p : ℝ) ^ (s + 3) * ((p : ℝ) / η) ^ 1 = (p : ℝ) ^ (s + 3) * p / η := by ring
      rw [e1, e2]
      refine (div_le_div_iff_of_pos_right hη).2 ?_
      rw [pow_add]
      nlinarith [mul_nonneg (sub_nonneg.2 h8) (mul_pos hps hp0).le])
    push_cast at this
    simpa using this
  · have := logb_le_of_le_pow (p := p) hη (a := ((η / 8) / (p : ℝ) ^ s)⁻¹) (by positivity) (s + 2) 1 (by
      have e1 : ((η / 8) / (p : ℝ) ^ s)⁻¹ = 8 * (p : ℝ) ^ s / η := by field_simp
      have e2 : (p : ℝ) ^ (s + 2) * ((p : ℝ) / η) ^ 1 = (p : ℝ) ^ (s + 2) * p / η := by ring
      rw [e1, e2]
      refine (div_le_div_iff_of_pos_right hη).2 ?_
      rw [pow_add]
      nlinarith [mul_nonneg (sub_nonneg.2 h8) hps.le])
    push_cast at this
    simpa using this

end Numeric

section Data

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {G : Fin (j + 2) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {s u m s' w : ℕ}

/-- The new layer map `γ' = (τ, φ, δ)`, indexed by `(Fin s × Fin u) ⊕ (Fin s' ⊕ Fin w)`. -/
def stepGamma (τ : Fin s → (∀ i, G i) → Fin u → ZMod p) (φ : (∀ i, G i) → Fin s' → ZMod p)
    (δ : (∀ i, G i) → Fin w → ZMod p) (x : ∀ i, G i) : (Fin s × Fin u) ⊕ (Fin s' ⊕ Fin w) → ZMod p :=
  Sum.elim (fun va => τ va.1 x va.2) (Sum.elim (φ x) (δ x))

/-- The new layers `Λ'`: `ν · τ = 0` with `φ ∉ L_ν` for some `ν`, or `δ ∈ L_δ` ([LukaRank] L645-L648). -/
def stepLam (L : (Fin s → ZMod p) → Finset (Fin s' → ZMod p)) (Lδ : Finset (Fin w → ZMod p)) :
    Set (((Fin s × Fin u) ⊕ (Fin s' ⊕ Fin w)) → ZMod p) :=
  {W | (∃ lam : Fin s → ZMod p, (∀ a : Fin u, ∑ v, lam v * W (Sum.inl (v, a)) = 0) ∧
      (fun q => W (Sum.inr (Sum.inl q))) ∉ L lam) ∨ (fun q => W (Sum.inr (Sum.inr q))) ∈ Lδ}

lemma sum_smul_eq_zero_iff (lam : Fin s → ZMod p) (τ : Fin s → Fin u → ZMod p) :
    ∑ v, lam v • τ v = 0 ↔ ∀ a : Fin u, ∑ v, lam v * τ v a = 0 := by
  rw [funext_iff]
  refine forall_congr' fun a => ?_
  simp [Finset.sum_apply]

lemma mem_stepLam (τ : Fin s → (∀ i, G i) → Fin u → ZMod p) (φ : (∀ i, G i) → Fin s' → ZMod p)
    (δ : (∀ i, G i) → Fin w → ZMod p) (L : (Fin s → ZMod p) → Finset (Fin s' → ZMod p))
    (Lδ : Finset (Fin w → ZMod p)) (x : ∀ i, G i) :
    stepGamma τ φ δ x ∈ stepLam L Lδ ↔
      (∃ lam : Fin s → ZMod p, ∑ v, lam v • τ v x = 0 ∧ φ x ∉ L lam) ∨ δ x ∈ Lδ := by
  simp only [stepLam, stepGamma, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, sum_smul_eq_zero_iff]

lemma isMultiaffine_stepGamma {τ : Fin s → (∀ i, G i) → Fin u → ZMod p} {φ : (∀ i, G i) → Fin s' → ZMod p}
    {δ : (∀ i, G i) → Fin w → ZMod p} (hτ : ∀ v, IsMultiaffine (τ v)) (hφ : IsMultiaffine φ)
    (hδ : IsMultiaffine δ) : IsMultiaffine (stepGamma τ φ δ) := by
  refine isMultiaffine_sumElim (A := fun x (va : Fin s × Fin u) => τ va.1 x va.2) (fun d x a b c => ?_)
    (isMultiaffine_sumElim hφ hδ)
  funext va
  exact congrFun (hτ va.1 d x a b c) va.2

lemma sum_norm_stepC {c : Fin m → ℂ} (hc : ∑ i, ‖c i‖ ≤ 1) :
    ∑ q : Fin m × Fin m × (Fin u → ZMod p), ‖stepC c q‖ ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card (Fin u → ZMod p) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ q : Fin m × Fin m × (Fin u → ZMod p), ‖stepC c q‖ =
      ‖c q.1‖ * ‖c q.2.1‖ * ((Fintype.card (Fin u → ZMod p) : ℝ))⁻¹ := by
    intro q
    simp [stepC, norm_inv]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∀ i i' : Fin m, (Fintype.card (Fin u → ZMod p) : ℝ) *
      (‖c i‖ * ‖c i'‖ * ((Fintype.card (Fin u → ZMod p) : ℝ))⁻¹) = ‖c i‖ * ‖c i'‖ := by
    intro i i'
    field_simp
  simp only [h2]
  rw [← Finset.sum_mul_sum]
  have h0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

end Data

end RestrictedAPInverse.Rank
