module

public import RestrictedAPInverse.Mil26F.Phase4S1Tools
public import RestrictedAPInverse.Mil26E.LinSysExtTuple
public import RestrictedAPInverse.Mil26E.LinSysVanishTuple

/-!
# [Mil26] Phase 4: weak gluing from common neighbours

The step shared by the extension claim of `Mil26.ph4step1` (arXiv:2609.33733v2/multihom2.tex L1802-L1805) and the claim of
`Mil26.rob-bog-ruzsa-step2` (L1858-L1868): "Apply Theorem `lin-sys-vanishing` to pass to a subvariety independent of the pair,
then apply Theorem `linsystextns`".

`ph4g_glue`: for a linear system `(V_a)`, tuple lengths `ℓ, ℓ'`, a codimension `s` and densities `c_e, c_v` there are a
variety `Z` and a linear system `(Ṽ_a)`, `Ṽ_a ⊆ V_a`, of codimension `≤ K (r + s + 1 + log c_e⁻¹ + log c_v⁻¹)^B`, such that:
if `F_τ` (`τ ∈ X ⊆ G_0^ℓ`) is multilinear on `W ∩ V_{τ_1} ∩ ⋯ ∩ V_{τ_ℓ}` and at least `c_e |G_0|^{2ℓ}` pairs `(τ, τ') ∈ X²` have
`F_τ = F_{τ'}` on `W ∩ V_τ ∩ V_{τ'} ∩ V_σ` for at least `c_v |G_0|^{ℓ'}` tuples `σ`, then some `Ψ`, multilinear on `W ∩ Z`, equals
`F_τ` on `W ∩ Z ∩ Ṽ_{τ_1} ∩ ⋯ ∩ Ṽ_{τ_ℓ}` for at least `(c_e/2)^E |G_0|^ℓ` tuples `τ ∈ X`. It combines `lin_sys_vanishing_tuple`
and `linsystextns_tuple` (the product-form conversion is inside the latter).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- The zero set of `W ∩ V_{τ_1} ∩ ⋯ ∩ V_{τ_ℓ}` as an appended mixed-linear map. -/
lemma ph4g_mem_appendTuple {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {A : Type} [AddCommGroup A] {r s ℓ : ℕ} (W : MixedLinearMap p G s)
    (α : LinSys p A G r) (τ : Fin ℓ → A) (x : ∀ i, G i) :
    x ∈ (W.append (linSysAt (α.tuple ℓ) τ)).zeroSet ↔ x ∈ W.zeroSet ∧ ∀ j, x ∈ α.zeroSet (τ j) := by
  rw [MixedLinearMap.zeroSet_append, zeroSet_linSysAt, Set.mem_inter_iff, LinSys.mem_tuple_zeroSet]

open Classical in
/-- **Weak gluing from common neighbours** (the common step of [Mil26] L1802-L1805 and L1858-L1868). See the module
docstring. `E` depends on `k` only; `K, B` on `k, p, ℓ, ℓ'`. -/
theorem ph4g_glue (k : ℕ) (hk : 0 < k) (ℓ ℓ' : ℕ) (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') :
    ∃ E : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r) (s : ℕ)
        (ce cv : ℝ), 0 < ce → ce ≤ 1 → 0 < cv → cv ≤ 1 →
        ∃ (t : ℕ) (Z : MixedLinearMap p G t) (r' : ℕ) (β : LinSys p A G r'), Z.IsHomogeneous ∧
          (t : ℝ) ≤ K * ((r : ℝ) + s + 1 + Real.log ce⁻¹ + Real.log cv⁻¹) ^ B ∧
          (r' : ℝ) ≤ K * ((r : ℝ) + s + 1 + Real.log ce⁻¹ + Real.log cv⁻¹) ^ B ∧
          (∀ a, β.zeroSet a ⊆ α.zeroSet a) ∧
          ∀ (W : MixedLinearMap p G s), W.IsHomogeneous → ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H]
            (X : Finset (Fin ℓ → A)) (F : (Fin ℓ → A) → (∀ i, G i) → H),
            (∀ τ ∈ X, IsMultilinearOn (W.zeroSet ∩ {x | ∀ j, x ∈ α.zeroSet (τ j)}) (F τ)) →
            ce * (Fintype.card A : ℝ) ^ (2 * ℓ) ≤ (((X ×ˢ X).filter fun q : (Fin ℓ → A) × (Fin ℓ → A) =>
              cv * (Fintype.card A : ℝ) ^ ℓ' ≤ ((Finset.univ.filter fun σ : Fin ℓ' → A =>
                ∀ x ∈ W.zeroSet, (∀ j, x ∈ α.zeroSet (q.1 j)) → (∀ j, x ∈ α.zeroSet (q.2 j)) →
                  (∀ j, x ∈ α.zeroSet (σ j)) → F q.1 x = F q.2 x).card : ℝ)).card : ℝ) →
            ∃ Ψ : (∀ i, G i) → H, IsMultilinearOn (W.zeroSet ∩ Z.zeroSet) Ψ ∧
              (ce / 2) ^ E * (Fintype.card A : ℝ) ^ ℓ ≤ ((X.filter fun τ =>
                ∀ x ∈ W.zeroSet, x ∈ Z.zeroSet → (∀ j, x ∈ β.zeroSet (τ j)) → Ψ x = F τ x).card : ℝ) := by
  obtain ⟨E, hE⟩ := linsystextns_tuple k hk ℓ hℓ
  refine ⟨E, fun p _ => ?_⟩
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := lin_sys_vanishing_tuple (Fin k) p ℓ' hℓ'
  obtain ⟨C₂, D₂, hC₂, hD₂, h₂⟩ := hE p
  -- the bounding polynomial
  have hf1 : Ph4Poly (fun y : ℝ => C₁ * ((2 * (ℓ : ℝ) + 1) * y) ^ D₁) :=
    ph4t_poly_rpow (ph4t_poly_mul ph4t_poly_id (2 * (ℓ : ℝ) + 1) (by positivity))
      (fun x hx => by have : (0 : ℝ) ≤ x := by linarith
                      positivity) C₁ D₁ hC₁.le hD₁
  have hf2 : Ph4Poly (fun y : ℝ => C₂ * (y + C₁ * ((2 * (ℓ : ℝ) + 1) * y) ^ D₁) ^ D₂) :=
    ph4t_poly_rpow (ph4t_poly_add ph4t_poly_id hf1)
      (fun x hx => by have : (0 : ℝ) ≤ x := by linarith
                      positivity) C₂ D₂ hC₂.le hD₂
  obtain ⟨K, B, hK, hB, hKB⟩ := ph4t_poly_add (ph4t_poly_add ph4t_poly_id hf1) hf2
  refine ⟨K, B, hK, hB, ?_⟩
  intro G _ _ _ A _ _ _ r α s ce cv hce hce1 hcv hcv1
  obtain ⟨t₁, Z₁, hZ₁, ht₁, hv⟩ := h₁ G A r α (s + ℓ * r + ℓ * r) cv hcv hcv1
  obtain ⟨t₂, Z₂, r', β, hZ₂, ht₂, hr', hβα, hG⟩ := h₂ G A r α (s + t₁) ce hce hce1
  have hLe : 0 ≤ Real.log ce⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hce]; exact hce1)
  have hLv : 0 ≤ Real.log cv⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hcv]; exact hcv1)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  set y : ℝ := (r : ℝ) + s + 1 + Real.log ce⁻¹ + Real.log cv⁻¹ with hy
  have hy1 : 1 ≤ y := by rw [hy]; linarith
  have hy0 : 0 ≤ y := by linarith
  have hb1 : (t₁ : ℝ) ≤ C₁ * ((2 * (ℓ : ℝ) + 1) * y) ^ D₁ := by
    refine ht₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hD₁.le) hC₁.le)
    push_cast
    rw [hy]
    nlinarith [mul_nonneg hℓ0 hr0, mul_nonneg hℓ0 hs0, mul_nonneg hℓ0 hLe, mul_nonneg hℓ0 hLv]
  have hb1' : (0 : ℝ) ≤ C₁ * ((2 * (ℓ : ℝ) + 1) * y) ^ D₁ := by positivity
  have hb2 : C₂ * ((r : ℝ) + ((s + t₁ : ℕ) : ℝ) + Real.log ce⁻¹) ^ D₂ ≤
      C₂ * (y + C₁ * ((2 * (ℓ : ℝ) + 1) * y) ^ D₁) ^ D₂ := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hD₂.le) hC₂.le
    push_cast
    rw [hy]
    linarith
  have hb2' : (0 : ℝ) ≤ C₂ * (y + C₁ * ((2 * (ℓ : ℝ) + 1) * y) ^ D₁) ^ D₂ := by positivity
  have hKy := hKB y hy1
  dsimp only at hKy
  refine ⟨t₁ + t₂, Z₁.append Z₂, r', β, ph4s1_isHomogeneous_append hZ₁ hZ₂, ?_, ?_, hβα, ?_⟩
  · push_cast
    have := ht₂.trans hb2
    linarith
  · linarith
  · intro W hW H _ _ X F hF hpairs
    have hW' : (W.append Z₁).IsHomogeneous := ph4s1_isHomogeneous_append hW hZ₁
    have hG' := hG (W.append Z₁) hW' H X F
      (fun τ hτ => (hF τ hτ).mono (Set.inter_subset_inter_left _ (by
        rw [MixedLinearMap.zeroSet_append]; exact Set.inter_subset_left)))
    have hagree : AgreeingPairs X ce (W.append Z₁).zeroSet
        (fun τ : Fin ℓ → A => {x | ∀ j, x ∈ α.zeroSet (τ j)}) F := by
      unfold AgreeingPairs
      have hcard : (Fintype.card (Fin ℓ → A) : ℝ) ^ 2 = (Fintype.card A : ℝ) ^ (2 * ℓ) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [hcard]
      refine hpairs.trans ?_
      refine Nat.cast_le.2 (Finset.card_le_card fun q hq => ?_)
      obtain ⟨hqX, hq⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_filter.2 ⟨hqX, ?_⟩
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqX
      -- the variety `W ∩ V_τ ∩ V_τ'`
      set Wq := (W.append (linSysAt (α.tuple ℓ) q.1)).append (linSysAt (α.tuple ℓ) q.2) with hWq
      have hWqh : Wq.IsHomogeneous := ph4s1_isHomogeneous_append
        (ph4s1_isHomogeneous_append hW (isHomogeneous_linSysAt _ _)) (isHomogeneous_linSysAt _ _)
      have hmem : ∀ x, x ∈ Wq.zeroSet ↔
          (x ∈ W.zeroSet ∧ ∀ j, x ∈ α.zeroSet (q.1 j)) ∧ ∀ j, x ∈ α.zeroSet (q.2 j) := by
        intro x
        rw [hWq, MixedLinearMap.zeroSet_append, zeroSet_linSysAt, Set.mem_inter_iff, LinSys.mem_tuple_zeroSet,
          ph4g_mem_appendTuple]
      have hml : IsMultilinearOn Wq.zeroSet (fun x => F q.1 x - F q.2 x) := by
        refine mlonS_sub ((hF q.1 hq1).mono ?_) ((hF q.2 hq2).mono ?_)
        · intro x hx
          exact ⟨((hmem x).1 hx).1.1, ((hmem x).1 hx).1.2⟩
        · intro x hx
          exact ⟨((hmem x).1 hx).1.1, ((hmem x).1 hx).2⟩
      have hvan := hv Wq hWqh H (fun x => F q.1 x - F q.2 x) hml (by
        refine hq.trans (Nat.cast_le.2 (Finset.card_le_card fun σ hσ => ?_))
        have hσ' := (Finset.mem_filter.1 hσ).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx hxσ => ?_⟩
        obtain ⟨⟨hxW, hx1⟩, hx2⟩ := (hmem x).1 hx
        exact sub_eq_zero.2 (hσ' x hxW hx1 hx2 hxσ))
      intro x hx hx1 hx2
      rw [MixedLinearMap.zeroSet_append] at hx
      exact sub_eq_zero.1 (hvan x ((hmem x).2 ⟨⟨hx.1, hx1⟩, hx2⟩) hx.2)
    obtain ⟨Ψ, hΨ, hcount⟩ := hG' hagree
    refine ⟨Ψ, ?_, ?_⟩
    · refine hΨ.mono ?_
      rw [MixedLinearMap.zeroSet_append, MixedLinearMap.zeroSet_append]
      exact fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
    · have hcard : (Fintype.card (Fin ℓ → A) : ℝ) = (Fintype.card A : ℝ) ^ ℓ := by simp
      rw [hcard] at hcount
      refine hcount.trans (Nat.cast_le.2 (Finset.card_le_card fun τ hτ => ?_))
      obtain ⟨hτX, hτ⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hτ
      refine Finset.mem_filter.2 ⟨hτX, fun x hxW hxZ hxβ => ?_⟩
      rw [MixedLinearMap.zeroSet_append] at hxZ
      refine hτ x ?_ hxZ.2 hxβ
      rw [MixedLinearMap.zeroSet_append]
      exact ⟨hxW, hxZ.1⟩

end RestrictedAPInverse.Mil26F
