module

public import RestrictedAPInverse.Mil26F.MLBogStepCore
public import RestrictedAPInverse.Mil26F.MLBogRegMFree
public import RestrictedAPInverse.Mil26F.MultBogVar

/-!
# [Mil26] Proposition `inductivemlbogstep`
Proposition `inductivemlbogstep` ([Mil26] L1493-L1501, proof L1503-L1640, arXiv:2609.33733v2/multihom2.tex).

`inductivemlbogstep_prop` composes `mlbogregularization_mfree` (the regularization, with the induction hypothesis
`GM.StrFmultStmt p n`, `n = 1..k`, as premise), the qr/str split (`exists_qrSplit`) and `mlbogstep_core`. The bias threshold of the
regularization is `η₀ = exp(-(C₁ (r + log(2/η))^{e₁}))` and `η = ε p^{-C (2 D₀ r + 1)}` (`propEta`, so `η ≤ ε`, `η ≤ 1/8`,
`η ≤ p^{-C(2 D₀ r + 1)}`), where `C` is the threshold constant of `psi_exists`.

Output: `M = (4 D₀ + 1)(m + m')` forms, index sets of size `≤ R = 32 D₀ r`, `RV = 8 D₀ (r + r Rpp)` components of `V'`,
`m' ≤ exp(C₂ (2 r log(2 η⁻¹ (m+1)))^{e₂})`, `Rpp ≤ CV (1 + log(2/η₀))^{AV}`.

**Deviations from the printed proposition** (besides those of `mlbogstep_core`): the output bounds are given through the
two sizes `R, RV` and the explicit regularization bounds (no `O(1)` absorbed into `ε`), with constants depending on `p, k, D₀`
(the constants `C, CV, AV` do not depend on `p`); the data carry `Adm` (forms with a nonempty coordinate set or `0`).

**The variety `T_{a,x}`.** The per-step conclusion also exports the VARIETY `T_{a,x}`: for `a ∈ A` and every `x` with `RespTriple (a, x, x₁)`
there is a multilinear variety `S` (`MultBog.MLVar p G ρ S`, `ρ = 2 (32 D₀ r) + RV + 10 r`, the zero set of an admissible
mixed-linear map with at most `ρ` non-zero components) with `S ⊆ {S'_a = 0}` and `ψ_a = φ_{x+a} - φ_x` on `S`.  This is the shape
`MultBog.GoodP` that the tree composition (`MultBog.multbog_tree_ml`) consumes; the density bound is kept.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E Module

/-- The accuracy `η = ε p^{-C (2 D₀ r + 1)}` used in the proposition. -/
def propEta (p C : ℕ) (ε : ℝ) (D₀ r : ℕ) : ℝ := ε * ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹

/-- The bias threshold `η₀ = exp(-(C₁ (r + log(2/η))^{e₁}))` of the regularization. -/
def propEta0 (C₁ e₁ : ℝ) (r : ℕ) (η : ℝ) : ℝ := Real.exp (-(C₁ * ((r : ℝ) + Real.log (2 / η)) ^ e₁))

lemma propEta_pos (p C : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (D₀ r : ℕ) : 0 < propEta p C ε D₀ r := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold propEta
  exact mul_pos hε (inv_pos.2 (pow_pos this _))

lemma propEta_le_eps (p C : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (D₀ r : ℕ) : propEta p C ε D₀ r ≤ ε := by
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (C * (2 * D₀ * r + 1)) :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  unfold propEta
  calc ε * ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹ ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h1) hε.le
    _ = ε := mul_one ε

lemma propEta_le_inv (p C : ℕ) [Fact p.Prime] {ε : ℝ} (hε1 : ε ≤ 1) (D₀ r : ℕ) :
    propEta p C ε D₀ r ≤ ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹ := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold propEta
  calc ε * ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹ ≤ 1 * ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹ :=
        mul_le_mul_of_nonneg_right hε1 (inv_nonneg.2 (pow_nonneg this.le _))
    _ = _ := one_mul _

lemma propEta0_pos (C₁ e₁ : ℝ) (r : ℕ) (η : ℝ) : 0 < propEta0 C₁ e₁ r η := Real.exp_pos _

lemma propEta0_le_one {C₁ e₁ : ℝ} (hC₁ : 0 < C₁) (r : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    propEta0 C₁ e₁ r η ≤ 1 := by
  unfold propEta0
  refine Real.exp_le_one_iff.2 ?_
  have h1 : (0 : ℝ) ≤ Real.log (2 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have : 0 ≤ C₁ * ((r : ℝ) + Real.log (2 / η)) ^ e₁ :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (by positivity) _)
  linarith

open Classical in
/-- **`Mil26.inductivemlbogstep`** ([Mil26] L1493-L1501): see the module docstring. -/
theorem inductivemlbogstep_prop (k : ℕ) (hk : 0 < k) :
    ∃ (C : ℕ) (CV AV : ℝ), 0 < CV ∧ 0 < AV ∧ ∀ (p : ℕ) [Fact p.Prime] (D₀ : ℕ),
      (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) →
      ∃ C₁ e₁ C₂ e₂ : ℝ, 0 < C₁ ∧ 0 < e₁ ∧ 0 < C₂ ∧ 0 < e₂ ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] (m r : ℕ) (d : MLBogData p k m r G₀ G)
        (_hI : d.I.Nonempty) (_hadm : d.Adm) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀),
        (∀ x ∈ X, IsMultilinearOn (d.Svar x).zeroSet (φ x)) →
        ∀ {ε : ℝ}, 1 ≤ D₀ → 0 < ε → ε ≤ 1 / 8 → d.RespHyp φ X ε D₀ →
        ∃ (m' Rpp M RV : ℕ) (o : MLBogOut p k M (32 * D₀ * r) RV G₀ G) (A : Finset G₀) (ψ : G₀ → (∀ i, G i) → H)
          (x₁ : G₀),
          M = (4 * D₀ + 1) * (m + m') ∧ RV = 8 * D₀ * (r + r * Rpp) ∧ 0 < m' ∧
          (m' : ℝ) ≤ Real.exp (C₂ * (2 * r * Real.log (2 / propEta p C ε D₀ r * ((m : ℝ) + 1))) ^ e₂) ∧
          (Rpp : ℝ) ≤ CV * (1 + Real.log (2 / propEta0 C₁ e₁ r (propEta p C ε D₀ r))) ^ AV ∧
          o.𝒟 = d.𝒟.erase d.I ∧
          ((Fintype.card G₀ : ℝ) - A.card ≤
            (D₀ + 1) * (2 * D₀ * ((ε + 3 * propEta p C ε D₀ r) + (propEta p C ε D₀ r + 2 * ε)) *
              (Fintype.card G₀ : ℝ)) + 2 * ((D₀ + 1) * ε * (Fintype.card G₀ : ℝ))) ∧
          (∀ a ∈ A, IsMultilinearOn (o.Svar a).zeroSet (ψ a)) ∧
          (∀ a ∈ A,
            2 * (((Finset.univ : Finset G₀).filter fun x => ¬ d.RespTriple φ X (a, x, x₁)).card : ℝ) <
              (Fintype.card G₀ : ℝ) ∧
            ∀ x, d.RespTriple φ X (a, x, x₁) →
              (∃ S : Set (∀ i, G i), MultBog.MLVar p G (2 * (32 * D₀ * r) + RV + 10 * r) S ∧
                S ⊆ (o.Svar a).zeroSet ∧ ∀ w ∈ S, ψ a w = φ (x + a) w - φ x w) ∧
              ((p : ℝ) ^ (k * (2 * (32 * D₀ * r) + RV + 10 * r)))⁻¹ * Fintype.card (∀ i, G i) ≤
                (((Finset.univ : Finset (∀ i, G i)).filter fun w =>
                  ψ a w - (φ (x + a) w - φ x w) = 0).card : ℝ)) ∧
          ∀ (dd : ℕ), 2 ≤ dd → dd ≤ D₀ →
            (((Finset.univ : Finset (Fin (2 * dd) → G₀)).filter fun a =>
                altSum a = 0 ∧ (∀ i, a i ∈ A) ∧ ¬ o.Resp ψ a).card : ℝ) ≤
              (D₀ + 1) * ((propEta p C ε D₀ r + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (2 * dd - 1)) := by
  obtain ⟨C, CV, AV, hCV, hAV, hcore⟩ := mlbogstep_core k hk
  refine ⟨C, CV, AV, hCV, hAV, ?_⟩
  intro p _ D₀ hIH
  obtain ⟨C₁, e₁, C₂, e₂, hC₁, he₁, hC₂, he₂, hreg⟩ := mlbogregularization_mfree p k D₀ hIH
  refine ⟨C₁, e₁, C₂, e₂, hC₁, he₁, hC₂, he₂, ?_⟩
  intro G₀ _ _ _ G _ _ _ H _ _ m r d hI hadm φ X hφX ε hD hε0 hε8 hresp
  have hηpos := propEta_pos p C hε0 D₀ r
  have hη2 : propEta p C ε D₀ r ≤ 1 / 2 := (propEta_le_eps p C hε0 D₀ r).trans (by linarith)
  have hηC := propEta_le_inv p C (ε := ε) (by linarith) D₀ r
  obtain ⟨m', θ', γ', s, lam, hm'pos, hm'b, hθf, hθa, hγf, hlin, hb, hII, hIII⟩ :=
    hreg G₀ G r m d hI X (propEta p C ε D₀ r) hηpos hη2
  obtain ⟨sp⟩ := exists_qrSplit lam hlin
  obtain ⟨Rpp, L, A, ψ, x₁, hR, hDout, hcard, hmult, hP2, hres⟩ :=
    hcore p G₀ G H m r d hI hadm lam hlin sp φ X hφX θ' γ' hθf hθa hγf
      (propEta0 C₁ e₁ r (propEta p C ε D₀ r)) (propEta0_pos _ _ _ _)
      (propEta0_le_one hC₁ r hηpos (by linarith)) hb hD hε0 hε8 hηpos hηC hresp hII hIII
  refine ⟨m', Rpp, Fintype.card (LinIdx D₀ m m'), Fintype.card (LinPt D₀ × Bool) * (r + r * Rpp),
    L.out hadm hI, A, ψ, x₁, card_LinIdx D₀ m m', ?_, hm'pos, hm'b, hR, hDout, hcard, hmult, ?_, hres⟩
  · rw [card_LinPt_bool]
  · intro a ha
    obtain ⟨h1, h2⟩ := hP2 a ha
    refine ⟨h1, fun x hx => ⟨?_, (h2 x hx).2⟩⟩
    have hadmT : TauAdmVar (L.T hadm hI sp.mu a x x₁) :=
      TauAdmVar.append ((L.out hadm hI).admSvar a)
        (TauAdmVar.append (TauAdmVar.append (MLBogData.admVar_combVar (d := d) hI _ _)
            (MLBogData.admVar_combVar (d := d) hI _ _))
          (TauAdmVar.append (admVar_Svar_d hadm hI _) (admVar_Svar_d hadm hI _)))
    refine ⟨(L.T hadm hI sp.mu a x x₁).zeroSet,
      ⟨_, L.T hadm hI sp.mu a x x₁, hadmT, L.card_nzIdx_T_le hadm hI sp a x x₁, rfl⟩, ?_, (h2 x hx).1⟩
    intro w hw
    exact ((L.mem_zeroSet_T hadm hI sp.mu a x x₁ w).1 hw).1

end RestrictedAPInverse.Mil26F
