module

public import RestrictedAPInverse.Mil26F.ChangeCategoryDot
public import RestrictedAPInverse.Mil26F.ApplyPass

/-!
# [Mil26] §8, proof of Theorem 4: application of Phase 2

Application of Phase 2 in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2003).  Theorem `changecategorystep` is applied to the
system `(φ^{(1)}_x)_{x ∈ U₁}` of `apply_phase1` (every additive quadruple of `U₁` is `exp(-r₁)`-respected), with the subspace
`U₁` as the ambient group (the source leaves this unstated: the subspace is taken as the ambient group).

`apply_phase2` takes exactly the data that `apply_phase1` outputs for the system (`U`, `φ1`, `r` with `0 ≤ r ≤ qpUpper K' A' c`,
the quadruples `exp(-r)`-respected), so it composes with `apply_phase1` by instantiating the generic spaces with `G i.succ`.
Conclusion: `r₂ ≤ qpUpper K₂ (A' A₀) c` (`= log^{O(1)}(2c⁻¹)`), a system of homogeneous mixed-linear maps `V_x` (`x ∈ U`) with
`r₂` components extending `φ^{(1)}_x`, such that for every `d ≤ D` at most `ε` times the number of additive `2d`-tuples of `U`
are not variety-respected, and for `1 ≤ d ≤ D` at least `(1 - ε)|U|^{2d-1}` additive `2d`-tuples of `U` are variety-respected.

Deviations from the printed statement: the tuples are counted in `U` (printed: `|G_0|^{2d-1}`, the subspace is the ambient
group); `D` and `ε` are parameters (`d_bog`, `ε_bog` of `multbogstep`, with `ε ≤ 1`); the exponent `A₀` depends on `k, D` only
and `K₂` on `p, k, D, ε, K', A'`; the codimension is the number `r₂` of components.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

lemma altSum_coe {p : ℕ} [Fact p.Prime] {G₀ : Type} [AddCommGroup G₀] [Module (ZMod p) G₀] (U : Submodule (ZMod p) G₀)
    {n : ℕ} (y : Fin n → U) : altSum (fun i => (y i : G₀)) = ((altSum y : U) : G₀) := by
  unfold altSum
  simp

open Classical in
/-- **Application of Phase 2** ([Mil26] L2003): `changecategorystep` applied to the system `φ^{(1)}` of `apply_phase1`
on the ambient group `U`.  See the module docstring. -/
theorem apply_phase2 (k D : ℕ) (hk : 1 ≤ k) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (K' A' : ℝ), 0 ≤ K' → 0 ≤ A' → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        {G₀ : Type} [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (c : ℝ), 0 < c → c ≤ 1 →
        ∀ (r : ℝ), 0 ≤ r → r ≤ qpUpper K' A' c →
        ∀ (U : Submodule (ZMod p) G₀) (φ1 : G₀ → (∀ i, G i) → H),
          (∀ x ∈ U, IsMultilinearOn Set.univ (φ1 x)) →
          (∀ y : Fin 4 → G₀, (∀ i, y i ∈ U) → IsAdditiveTuple y → IsCRespected φ1 (Real.exp (-r)) y) →
          ∃ r₂ : ℕ, (r₂ : ℝ) ≤ qpUpper K₂ (A' * A₀) c ∧
            ∃ V : U → MMMap p G H r₂, (∀ x, (V x).dom.IsHomogeneous) ∧ (∀ x, (V x).toFun = φ1 x) ∧
              (∀ d : ℕ, d ≤ D →
                ((Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q ∧ ¬ IsVarietyRespected V q).card :
                  ℝ) ≤ ε * (Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q).card) ∧
              (∀ d : ℕ, 1 ≤ d → d ≤ D →
                (1 - ε) * (Fintype.card U : ℝ) ^ (2 * d - 1) ≤
                  ((Finset.univ.filter fun q : Fin (2 * d) → U => IsAdditiveTuple q ∧ IsVarietyRespected V q).card :
                    ℝ)) := by
  obtain ⟨A₀, hA₀, H1⟩ := changecategorystep_unconditional k D hk
  refine ⟨A₀, hA₀, fun p _ K' A' hK' hA' ε hε0 hε1 => ?_⟩
  obtain ⟨C, hC, H2⟩ := H1 p
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlε : Real.log 2 ≤ Real.log (2 / ε) := log_two_le_log_two_div hε0 hε1
  set M : ℝ := Real.log (2 / ε) / Real.log 2 ^ A' + K' with hM
  have hM0 : 0 ≤ M :=
    add_nonneg (div_nonneg (le_trans hl2.le hlε) (Real.rpow_nonneg hl2.le _)) hK'
  refine ⟨C * M ^ A₀, by positivity, ?_⟩
  intro G _ _ _ H _ _ _ G₀ _ _ _ c hc hc1 r hr0 hrK U φ1 hφ1 hresp
  have hec : 0 < ε * Real.exp (-r) := by positivity
  obtain ⟨r₂, hr₂, V, hV1, hV2, hV3, hV4⟩ :=
    H2 (ι := Fin k) (Fintype.card_fin k) G H (G₀ := U) (fun x => φ1 x.1) (fun x => hφ1 x.1 x.2) (Real.exp (-r))
      (Real.exp_pos _)
      (fun y hy => by
        have := hresp (fun i => (y i : G₀)) (fun i => (y i).2) (by
          unfold IsAdditiveTuple at hy ⊢
          rw [altSum_coe, hy]; rfl)
        exact this) ε hε0 hε1
  refine ⟨r₂, ?_, V, hV1, hV2, hV3, hV4⟩
  refine le_trans hr₂ ?_
  set L := Real.log (2 / c) with hL
  have hLge : Real.log 2 ≤ L := log_two_le_log_two_div hc hc1
  have hLpos : 0 < L := lt_of_lt_of_le hl2 hLge
  have hlog : Real.log (2 / (ε * Real.exp (-r))) = Real.log (2 / ε) + r := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (2 / ε), ← Real.exp_neg, neg_neg,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h1 : Real.log 2 ^ A' ≤ L ^ A' := Real.rpow_le_rpow hl2.le hLge hA'
  have h1p : 0 < Real.log 2 ^ A' := Real.rpow_pos_of_pos hl2 A'
  have hLe : 0 ≤ L ^ A' := Real.rpow_nonneg hLpos.le A'
  have hr' : r ≤ K' * L ^ A' := hrK
  have hle : Real.log (2 / ε) + r ≤ M * L ^ A' := by
    have : Real.log (2 / ε) ≤ Real.log (2 / ε) / Real.log 2 ^ A' * L ^ A' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1p]
      exact mul_le_mul_of_nonneg_left h1 (le_trans hl2.le hlε)
    rw [hM]; nlinarith
  have hpos : 0 ≤ Real.log (2 / ε) + r := by linarith
  unfold qpUpper
  rw [hlog]
  calc C * (Real.log (2 / ε) + r) ^ A₀ ≤ C * (M * L ^ A') ^ A₀ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos hle hA₀.le) hC.le
    _ = C * M ^ A₀ * L ^ (A' * A₀) := by
        rw [Real.mul_rpow hM0 hLe, Real.rpow_mul hLpos.le]; ring

end RestrictedAPInverse.Mil26F
