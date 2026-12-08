module

public import RestrictedAPInverse.Mil26F.Phase4MainSteps12
public import RestrictedAPInverse.Mil26F.Phase4MainSteps34
public import RestrictedAPInverse.Mil26F.Phase4MainCompose
public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineAux

/-!
# [Mil26] Phase 4, `phase4mainres`: the chain of the four propositions

The chain in the proof of `phase4mainres` (arXiv:2609.33733v2/multihom2.tex L1974-L1976).

* `ph4m_comap`: a linear system pulled back along an additive map (restriction to the subspace `U`, and the extension of a
  system on `U` to `G_0` along a projection `G_0 → U`, so that the final system `V' ∩ V''` is a linear system on `G_0`).
* `ph4m_forms`: linear forms cutting out a subspace, as many as its codimension.
* `ph4m_polyC`, `ph4m_logeps`, `ph4m_natlog`: arithmetic.
* `ph4m_chain`: steps 1-2 on `G_0` (`ph4m_steps12`), steps 3-4 on the subspace `U` (`ph4m_steps34`), the 16-term formula
  (`ph4m_compose`). The output is the data of `ph4m_assemble`: forms `f` cutting out the subspace `S ≤ U ≤ G_0`, the variety
  `W₄`, the linear system `γ = V' ∩ V''`, the maps `Θ_a`, and the density `ε` of the 16-tuples, with
  `codim S + codim W₄ + codim γ + log ε⁻¹ ≤ K (r + 1 + log (2/c))^B`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Alg

variable {p : ℕ} [Fact p.Prime]

/-- A linear system pulled back along an additive map. -/
def ph4m_comap {A B : Type} [AddCommGroup A] [AddCommGroup B] {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {r : ℕ} (α : LinSys p A G r) (f : B →+ A) : LinSys p B G r where
  supp := α.supp
  comp j b x := α.comp j (f b) x
  supp_nonempty := α.supp_nonempty
  isFormOn j b := α.isFormOn j (f b)
  additive j x a b := by rw [map_add]; exact α.additive j x _ _

lemma ph4m_comap_zeroSet {A B : Type} [AddCommGroup A] [AddCommGroup B] {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {r : ℕ} (α : LinSys p A G r) (f : B →+ A) (b : B) :
    (ph4m_comap α f).zeroSet b = α.zeroSet (f b) := rfl

/-- Linear forms cutting out a subspace, as many as its codimension. -/
lemma ph4m_forms {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M] (U : Submodule (ZMod p) M) :
    ∃ (c : ℕ) (f : Fin c → M →+ ZMod p), c = Module.finrank (ZMod p) (M ⧸ U) ∧
      ∀ x, x ∈ U ↔ ∀ j, f j x = 0 := by
  let b := Module.finBasis (ZMod p) (M ⧸ U)
  refine ⟨_, fun j => ((b.coord j).comp U.mkQ).toAddMonoidHom, rfl, fun x => ⟨fun hx j => ?_, fun h => ?_⟩⟩
  · show b.coord j (U.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hx, map_zero]
  · have h0 : b.repr (U.mkQ x) = 0 := by
      ext j
      exact h j
    have h1 : U.mkQ x = 0 := (LinearEquiv.map_eq_zero_iff b.repr).1 h0
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1

lemma ph4m_coe_altSum {M : Type} [AddCommGroup M] [Module (ZMod p) M] (U : Submodule (ZMod p) M) {n : ℕ}
    (a : Fin n → U) : altSum (fun i => (a i : M)) = ((altSum a : U) : M) := by
  have h := map_sum U.subtype (fun i : Fin n => (-1 : ℤ) ^ (i : ℕ) • a i) Finset.univ
  simp only [map_zsmul, Submodule.subtype_apply] at h
  exact h.symm

/-- `⌊log₂ m⌋ ≤ 2 log m`. -/
lemma ph4m_natlog (m : ℕ) (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
  have h1 : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : (0.5 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h4 : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  nlinarith

/-- The logarithm of the density of the 16-tuples. -/
lemma ph4m_logeps {c₃ u N ρ D₂ : ℝ} (hc₃ : 0 < c₃) (hu : 0 < u) (hN : 0 < N) (hρ : 0 < ρ) :
    Real.log (c₃ * (u / N) ^ 3 * (ρ ^ D₂) ^ 4)⁻¹ =
      Real.log c₃⁻¹ + 3 * Real.log (N / u) + 4 * (D₂ * Real.log ρ⁻¹) := by
  have h1 : 0 < u / N := div_pos hu hN
  have h2 : 0 < ρ ^ D₂ := Real.rpow_pos_of_pos hρ _
  rw [Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_mul hc₃.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div hu.ne' hN.ne', Real.log_rpow hρ, Real.log_inv, Real.log_inv,
    Real.log_div hN.ne' hu.ne']
  push_cast
  ring

/-- The final codimension bound. -/
lemma ph4m_polyC (C₁ C₂ D₂ K₁ B₁ K₃ B₃ D₁ lp : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hD₂ : 0 < D₂) (hK₁ : 0 < K₁)
    (hB₁ : 0 < B₁) (hK₃ : 0 < K₃) (hB₃ : 0 < B₃) (hD₁ : 0 < D₁) (hlp : 0 ≤ lp) :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ (r s₂ r₂ lm cU cS s₄ r₄ : ℕ) (L Lc L₂ Lc₃ LU Lε : ℝ), 0 ≤ L → 0 ≤ Lc →
      Lc ≤ (D₁ + 1) * L → 0 ≤ L₂ → L₂ ≤ (2 * D₁ + 1) * L → (lm : ℝ) ≤ 2 * (D₁ * L) →
      (s₂ : ℝ) ≤ K₁ * ((r : ℝ) + 1 + L) ^ B₁ → (r₂ : ℝ) ≤ K₁ * ((r : ℝ) + 1 + L) ^ B₁ →
      (cU : ℝ) ≤ C₁ * Lc ^ C₂ → ((cS : ℝ) + s₄ + r₄) + Lc₃ ≤ K₃ * ((s₂ : ℝ) + r₂ + 1 + lm) ^ B₃ → 0 ≤ Lc₃ →
      LU ≤ cU * lp → Lε ≤ Lc₃ + 3 * LU + 4 * (D₂ * L₂) →
      ((cU + cS + s₄ + (r₂ + r₄) : ℕ) : ℝ) + Lε ≤ K * ((r : ℝ) + 1 + L) ^ B := by
  obtain ⟨f₁, hP1, hf1⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₁ * x ^ B₁ :=
    ⟨_, ph4t_poly_rpow ph4t_poly_id (fun x hx => by linarith) K₁ B₁ hK₁.le hB₁, fun _ => rfl⟩
  have hf1n : ∀ x : ℝ, 1 ≤ x → 0 ≤ f₁ x := fun x hx => by
    have : (0 : ℝ) ≤ x := by linarith
    rw [hf1]; positivity
  obtain ⟨fU, hPU, hfU⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = C₁ * ((D₁ + 1) * x) ^ C₂ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_mul ph4t_poly_id (D₁ + 1) (by positivity))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        positivity) C₁ C₂ hC₁.le hC₂, fun _ => rfl⟩
  have hfUn : ∀ x : ℝ, 1 ≤ x → 0 ≤ fU x := fun x hx => by
    have : (0 : ℝ) ≤ x := by linarith
    rw [hfU]; positivity
  obtain ⟨f₃, hP3, hf3⟩ : ∃ f : ℝ → ℝ, Ph4Poly f ∧ ∀ x, f x = K₃ * (2 * f₁ x + (2 * D₁ + 1) * x) ^ B₃ :=
    ⟨_, ph4t_poly_rpow (ph4t_poly_add (ph4t_poly_mul hP1 2 (by norm_num))
        (ph4t_poly_mul ph4t_poly_id (2 * D₁ + 1) (by positivity)))
      (fun x hx => by
        have h0 : (0 : ℝ) ≤ x := by linarith
        have := hf1n x hx
        positivity) K₃ B₃ hK₃.le hB₃, fun _ => rfl⟩
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4t_poly_add (ph4t_poly_add (ph4t_poly_add (ph4t_poly_add hPU hP3) hP1)
    (ph4t_poly_mul hPU (3 * lp) (by positivity)))
    (ph4t_poly_mul ph4t_poly_id (4 * (D₂ * (2 * D₁ + 1))) (by positivity))
  refine ⟨K, B, hK, hB, ?_⟩
  intro r s₂ r₂ lm cU cS s₄ r₄ L Lc L₂ Lc₃ LU Lε hL hLc0 hLc hL₂0 hL₂ hlm hs₂ hr₂ hcU h34 hLc₃ hLU hLε
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (r : ℝ) + 1 + L := ⟨_, rfl⟩
  rw [← hx] at hs₂ hr₂ ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hLx : L ≤ x := by rw [hx]; linarith
  have hKx := hKB x hx1
  dsimp only at hKx
  rw [← hf1] at hs₂ hr₂
  have hcS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hs₄0 : (0 : ℝ) ≤ s₄ := Nat.cast_nonneg _
  have hr₄0 : (0 : ℝ) ≤ r₄ := Nat.cast_nonneg _
  have hs₂0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
  have hr₂0 : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  have hlm0 : (0 : ℝ) ≤ lm := Nat.cast_nonneg _
  have hcU' : (cU : ℝ) ≤ fU x := by
    rw [hfU]
    exact ph4x_bd hC₁.le hC₂.le hLc0
      (hLc.trans (mul_le_mul_of_nonneg_left hLx (by positivity))) hcU
  have h34' : ((cS : ℝ) + s₄ + r₄) + Lc₃ ≤ f₃ x := by
    rw [hf3]
    refine ph4x_bd hK₃.le hB₃.le (by positivity) ?_ h34
    have hm := mul_le_mul_of_nonneg_left hLx (show (0 : ℝ) ≤ 2 * D₁ by positivity)
    have e : (2 * D₁ + 1) * x = 2 * D₁ * x + x := by ring
    have e' : 2 * (D₁ * L) = 2 * D₁ * L := by ring
    rw [e]
    rw [e'] at hlm
    linarith
  have hLU' : 3 * LU ≤ 3 * lp * fU x := by
    have := mul_le_mul_of_nonneg_right hcU' hlp
    linarith
  have hL₂' : 4 * (D₂ * L₂) ≤ 4 * (D₂ * (2 * D₁ + 1)) * x := by
    have h1 := mul_le_mul_of_nonneg_left hLx (show (0 : ℝ) ≤ 2 * D₁ + 1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hL₂.trans h1) hD₂.le
    have e : 4 * (D₂ * (2 * D₁ + 1)) * x = 4 * (D₂ * ((2 * D₁ + 1) * x)) := by ring
    rw [e]
    linarith
  push_cast
  linarith

end Alg

open Classical in
/-- **`Mil26.phase4mainres#chain`** ([Mil26] L1974-L1976). See the module docstring. -/
theorem ph4m_chain (k : ℕ) (hk : 0 < k) (p : ℕ) [Fact p.Prime] :
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r), W.IsHomogeneous →
        ∀ (Φ : G₀ → MMMap p G H (r + r)), (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c ≤ 1 →
          c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
            (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) →
          ∃ (cf : ℕ) (f : Fin cf → G₀ →+ ZMod p) (s₄ : ℕ) (W₄ : MixedLinearMap p G s₄) (rγ : ℕ)
            (γ : LinSys p G₀ G rγ) (Θ : G₀ → (∀ i, G i) → H) (ε : ℝ),
            0 < ε ∧ ε ≤ 1 ∧ W₄.IsHomogeneous ∧
            (∀ a, (∀ j, f j a = 0) → IsMultilinearOn (W₄.zeroSet ∩ γ.zeroSet a) (Θ a)) ∧
            (∀ a₁ a₂ a₃ a₄ : G₀, (∀ j, f j a₁ = 0) → (∀ j, f j a₂ = 0) → (∀ j, f j a₃ = 0) →
              (∀ j, f j a₄ = 0) → a₁ + a₂ = a₃ + a₄ → ∀ y ∈ W₄.zeroSet, y ∈ γ.zeroSet a₁ → y ∈ γ.zeroSet a₂ →
                y ∈ γ.zeroSet a₃ → y ∈ γ.zeroSet a₄ → Θ a₁ y + Θ a₂ y = Θ a₃ y + Θ a₄ y) ∧
            (∀ a, (∀ j, f j a = 0) → ε * (Fintype.card G₀ : ℝ) ^ 15 ≤
              ((Finset.univ.filter fun y : Fin 16 → G₀ => (∀ j, y j ∈ X) ∧ altSum y = a ∧
                ∀ w ∈ W₄.zeroSet, w ∈ γ.zeroSet a → (∀ j, w ∈ γ.zeroSet (y j)) →
                  Θ a w = altMap (fun z w => (Φ z).toFun w) y w).card : ℝ)) ∧
            ((cf + s₄ + rγ : ℕ) : ℝ) + Real.log ε⁻¹ ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B := by
  obtain ⟨D₁, hD₁, h12⟩ := ph4m_steps12 k hk
  obtain ⟨C₁, C₂, D₂, K₁, B₁, hC₁, hC₂, hD₂, hK₁, hB₁, h12p⟩ := h12 p
  obtain ⟨K₃, B₃, hK₃, hB₃, h34⟩ := ph4m_steps34 k hk p
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4m_polyC C₁ C₂ D₂ K₁ B₁ K₃ B₃ D₁ (Real.log p) hC₁ hC₂ hD₂ hK₁ hB₁ hK₃ hB₃ hD₁
    (Real.log_nonneg hp1)
  refine ⟨K, B, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW Φ hdom X c hc hc1 hlarge
  obtain ⟨U, s₂, W₂, r₂, α₂, θ, X', m, ψ, hU, hW₂, hW₂W, hα₂, hs₂, hr₂, hX'X, hm1, hm, hψ, hml, hgood, hfin⟩ :=
    h12p G H G₀ W α hW Φ hdom X c hc hc1 hlarge
  have hN0 : (0 : ℝ) < (Fintype.card G₀ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have : Fintype U := Fintype.ofFinite U
  have hUc0 : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  -- steps 3 and 4 on the subspace `U`
  obtain ⟨c₃, S, s₄, W₄, r₄, α₄, θ', hc₃0, hc₃1, hW₄, hW₄W₂, hα₄, hml', hgood', hquad', hbd34⟩ :=
    h34 G H U W₂ (ph4m_comap α₂ U.subtype.toAddMonoidHom) hW₂ (fun a => θ a) (fun a => hml a a.2) m ψ hψ
      (fun a ha => hfin (fun i => (a i : G₀)) (fun i => (a i).2) (by rw [ph4m_coe_altSum, ha]; rfl))
  -- the projection and the forms
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype U)
  have hπu : ∀ u : U, π u = u := fun u => LinearMap.congr_fun hπ u
  obtain ⟨cU, fU, hcU, hfU⟩ := ph4m_forms U
  obtain ⟨cS, fS, hcS, hfS⟩ := ph4m_forms S
  obtain ⟨f, hf⟩ : ∃ f : Fin (cU + cS) → G₀ →+ ZMod p, ∀ a, (∀ j, f j a = 0) → ∃ ha : a ∈ U, (⟨a, ha⟩ : U) ∈ S :=
    ⟨Fin.append fU (fun j => (fS j).comp π.toAddMonoidHom), fun a h => by
      have haU : a ∈ U := (hfU a).2 fun j => by simpa using h (Fin.castAdd cS j)
      refine ⟨haU, (hfS _).2 fun j => ?_⟩
      have := h (Fin.natAdd cU j)
      simp only [Fin.append_right, AddMonoidHom.comp_apply] at this
      rw [← hπu ⟨a, haU⟩]
      exact this⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : LinSys p G₀ G (r₂ + r₄), ∀ a, γ.zeroSet a = α₂.zeroSet a ∩ α₄.zeroSet (π a) :=
    ⟨α₂.append (ph4m_comap α₄ π.toAddMonoidHom), fun a => LinSys.zeroSet_append _ _ a⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : G₀ → (∀ i, G i) → H, φ = fun a => (Φ a).toFun := ⟨_, rfl⟩
  rw [← hφdef] at hgood
  -- the densities
  have hc₁ := ph4t_pow_mem hc hc1 hD₁.le
  have hmR : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hρ0 : 0 < (c / 2) ^ D₁ / (2 * m) := div_pos hc₁.1 hmR
  refine ⟨cU + cS, f, s₄, W₄, r₂ + r₄, γ, fun a => θ' (π a),
    c₃ * ((Fintype.card U : ℝ) / (Fintype.card G₀ : ℝ)) ^ 3 * (((c / 2) ^ D₁ / (2 * m)) ^ D₂) ^ 4,
    by positivity, ?_, hW₄, ?_, ?_, ?_, ?_⟩
  · -- `ε ≤ 1`
    have h1 : (Fintype.card U : ℝ) / (Fintype.card G₀ : ℝ) ≤ 1 :=
      (div_le_one hN0).2 (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective))
    have h2 : (c / 2) ^ D₁ / (2 * m) ≤ 1 := by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [div_le_one hmR]
      linarith [hc₁.2]
    have h3 : ((c / 2) ^ D₁ / (2 * m)) ^ D₂ ≤ 1 := Real.rpow_le_one hρ0.le h2 hD₂.le
    exact mul_le_one₀ (mul_le_one₀ hc₃1 (by positivity) (pow_le_one₀ (by positivity) h1)) (by positivity)
      (pow_le_one₀ (by positivity) h3)
  · -- multilinearity
    intro a ha
    obtain ⟨haU, haS⟩ := hf a ha
    have hπa : π a = ⟨a, haU⟩ := hπu ⟨a, haU⟩
    show IsMultilinearOn _ (θ' (π a))
    rw [hπa]
    refine (hml' _ haS).mono fun z hz => ⟨hz.1, ?_⟩
    have := hz.2
    rw [hγ] at this
    exact this.1
  · -- additive quadruples
    intro a₁ a₂ a₃ a₄ h1 h2 h3 h4 hadd y hy hy1 hy2 hy3 hy4
    obtain ⟨h1U, h1S⟩ := hf a₁ h1
    obtain ⟨h2U, h2S⟩ := hf a₂ h2
    obtain ⟨h3U, h3S⟩ := hf a₃ h3
    obtain ⟨h4U, h4S⟩ := hf a₄ h4
    have e1 : π a₁ = ⟨a₁, h1U⟩ := hπu ⟨a₁, h1U⟩
    have e2 : π a₂ = ⟨a₂, h2U⟩ := hπu ⟨a₂, h2U⟩
    have e3 : π a₃ = ⟨a₃, h3U⟩ := hπu ⟨a₃, h3U⟩
    have e4 : π a₄ = ⟨a₄, h4U⟩ := hπu ⟨a₄, h4U⟩
    rw [hγ] at hy1 hy2 hy3 hy4
    have hq := hquad' ![π a₁, π a₃, π a₂, π a₄]
      (fun i => by
        fin_cases i
        · show π a₁ ∈ S
          rw [e1]; exact h1S
        · show π a₃ ∈ S
          rw [e3]; exact h3S
        · show π a₂ ∈ S
          rw [e2]; exact h2S
        · show π a₄ ∈ S
          rw [e4]; exact h4S)
      (by
        rw [ph4x_alt4]
        show π a₁ - π a₃ + π a₂ - π a₄ = 0
        have h : π a₁ + π a₂ = π a₃ + π a₄ := by rw [← map_add, ← map_add, hadd]
        have e : π a₁ - π a₃ + π a₂ - π a₄ = (π a₁ + π a₂) - (π a₃ + π a₄) := by abel
        rw [e, h, sub_self])
      y hy
      (fun i => by
        fin_cases i
        · exact hy1.2
        · exact hy3.2
        · exact hy2.2
        · exact hy4.2)
    rw [ph4x_altMap4] at hq
    have hq' : θ' (π a₁) y - θ' (π a₃) y + θ' (π a₂) y - θ' (π a₄) y = 0 := hq
    show θ' (π a₁) y + θ' (π a₂) y = θ' (π a₃) y + θ' (π a₄) y
    rw [← sub_eq_zero, ← hq']
    abel
  · -- the 16-term formula
    intro a ha
    obtain ⟨haU, haS⟩ := hf a ha
    have hπa : π a = ⟨a, haU⟩ := hπu ⟨a, haU⟩
    have hcomp := ph4m_compose γ W₄.zeroSet φ θ (θ' (π a)) a X'
      ((Finset.univ.filter fun τ : Fin 3 → U => ph4m_good2 W₄.zeroSet (ph4m_comap α₂ U.subtype.toAddMonoidHom) α₄
        (fun a : U => θ a) (θ' ⟨a, haU⟩) ⟨a, haU⟩ τ).image fun τ j => (τ j : G₀))
      (fun u => Finset.univ.filter fun σ : Fin 3 → G₀ => ph4r_good W₂.zeroSet α₂ α₂ φ X' (θ u) u σ)
      (by
        intro τ hτ z hz hza hzτ
        obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hτ
        have hg := (Finset.mem_filter.1 hτ').2
        rw [hγ] at hza
        have h1 := hg z hz hza.1 (fun j => by
          have := hzτ j
          rw [hγ, hπu] at this
          exact this.2)
        rw [hπa, h1]
        show θ (τ' 0) z + θ (τ' 1) z - θ (τ' 2) z - θ ((τ' 0 + τ' 1 - τ' 2 - ⟨a, haU⟩ : U) : G₀) z = _
        rfl)
      (by
        intro τ _ i σ hσ
        obtain ⟨hrep, hg⟩ := (Finset.mem_filter.1 hσ).2
        refine ⟨hrep, fun z hz hzu hzσ => ?_⟩
        rw [hγ] at hzu
        exact hg z (hW₄W₂ hz) hzu.1 (fun j => by
          have := hzσ j
          rw [hγ] at this
          exact this.1))
      (c₃ * (Fintype.card U : ℝ) ^ 3) (((c / 2) ^ D₁ / (2 * m)) ^ D₂ * (Fintype.card G₀ : ℝ) ^ 3)
      (by positivity) (by positivity)
      (by
        rw [Finset.card_image_of_injective _ (fun τ τ' h => by
          funext j
          exact Subtype.ext (congrFun h j))]
        exact hgood' _ haS)
      (by
        intro τ hτ i
        obtain ⟨τ', -, rfl⟩ := Finset.mem_image.1 hτ
        refine hgood _ ?_
        fin_cases i
        · exact (τ' 0).2
        · exact (τ' 2).2
        · exact (τ' 1).2
        · exact U.sub_mem (U.sub_mem (U.add_mem (τ' 0).2 (τ' 1).2) (τ' 2).2) haU)
    have e : c₃ * ((Fintype.card U : ℝ) / (Fintype.card G₀ : ℝ)) ^ 3 * (((c / 2) ^ D₁ / (2 * m)) ^ D₂) ^ 4 *
        (Fintype.card G₀ : ℝ) ^ 15 = c₃ * (Fintype.card U : ℝ) ^ 3 *
          (((c / 2) ^ D₁ / (2 * m)) ^ D₂ * (Fintype.card G₀ : ℝ) ^ 3) ^ 4 := by
      field_simp
    rw [e]
    refine hcomp.trans (ph4x_card_filter_mono fun y hy => ⟨fun j => hX'X (hy.1 j), hy.2.1, ?_⟩)
    rw [hφdef] at hy
    exact hy.2.2
  · -- the bound
    have h2c : (1 : ℝ) ≤ 2 / c := (one_le_div hc).2 (hc1.trans one_le_two)
    obtain ⟨hL₂0, hL₂⟩ := ph4m_log12 hc hc1 hD₁ hm1 hm
    have hmR1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hlm : (Nat.log 2 m : ℝ) ≤ 2 * (D₁ * Real.log (2 / c)) := by
      refine (ph4m_natlog m hm1).trans ?_
      have h := Real.log_le_log (by linarith) hm
      rw [Real.log_rpow (by positivity)] at h
      linarith
    have hcUle : (cU : ℝ) ≤ C₁ * Real.log (2 / (c / 2) ^ D₁) ^ C₂ := by
      rw [hcU]; exact hU
    have hcard := CombineAux.submodule_card_ge U (cU : ℝ) (by rw [hcU])
    rw [Nat.card_eq_fintype_card] at hcard
    have hLU : Real.log ((Fintype.card G₀ : ℝ) / (Fintype.card U : ℝ)) ≤ cU * Real.log p := by
      have h1 : (Fintype.card G₀ : ℝ) / (Fintype.card U : ℝ) ≤ Real.exp (cU * Real.log p) := by
        rw [div_le_iff₀ hUc0]
        have h2 := mul_le_mul_of_nonneg_left hcard (Real.exp_pos (cU * Real.log p)).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
        exact h2
      have h3 := Real.log_le_log (div_pos hN0 hUc0) h1
      rwa [Real.log_exp] at h3
    have hLε := ph4m_logeps (D₂ := D₂) hc₃0 hUc0 hN0 hρ0
    rw [inv_div] at hLε
    have hLc₃ : 0 ≤ Real.log c₃⁻¹ := Real.log_nonneg ((one_le_inv₀ hc₃0).2 hc₃1)
    have hbd := hKB r s₂ r₂ (Nat.log 2 m) cU cS s₄ r₄ (Real.log (2 / c)) (Real.log (2 / (c / 2) ^ D₁))
      (Real.log (2 * m / (c / 2) ^ D₁)) (Real.log c₃⁻¹)
      (Real.log ((Fintype.card G₀ : ℝ) / (Fintype.card U : ℝ))) _ (Real.log_nonneg h2c)
      (Real.log_nonneg ((one_le_div hc₁.1).2 (hc₁.2.trans one_le_two))) (ph4x_log_dens hc hc1 D₁) hL₂0 hL₂ hlm
      hs₂ hr₂ hcUle (by rw [hcS]; exact hbd34) hLc₃ hLU
      hLε.le
    exact hbd

end RestrictedAPInverse.Mil26F
