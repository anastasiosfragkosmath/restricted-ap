module

public import RestrictedKAP.PIT.Thm14BReg

/-!
# (B2) at arity four: the endgame for one cut (Step 4)

`cut_endgame`: if the cut defect `τ(c,p)(a,b) + σ(a,b)(c,p) - ∑ A_e(a,b) B_e(c,p)` vanishes on
the box `K` and has rank `≤ ρ` on `K_A × K_B` at every point `(c,p)` of `X_C × X_P`, then `τ` has
a presentation of small cost modulo Koszul terms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Cut

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- Slope with defect: a space of forms of `𝒬` (strict slope `L` on `Y`) all of whose elements
have rank `≤ ρ` on the sub-box `K` has dimension `≤ (codim K + 3ρ) / L` (matrix-space lemma). -/
theorem slope_small (hF : 3 ≤ Fintype.card F) (YA KA : Submodule F A) (YB KB : Submodule F B)
    (hKA : KA ≤ YA) (hKB : KB ≤ YB) {L : ℕ} (hL : 0 < L) (𝒬 : Submodule F (Bil F A B))
    (hsl : SlopeS YA YB L 𝒬) (ρ : ℕ) (T : Submodule F (Bil F A B)) (hT : T ≤ 𝒬)
    (hsm : ∀ u ∈ T, ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ KA ∧ N2 ≤ KB ∧
      cdim KA N1 + cdim KB N2 ≤ ρ ∧ u ∈ van N1 N2) :
    finrank F T ≤ (cdim YA KA + cdim YB KB + 3 * ρ) / L := by
  classical
  haveI : Finite ↥T := Module.finite_of_finite F
  let β : ↥T → ↥KA →ₗ[F] ↥KB →ₗ[F] F := fun u => (u : Bil F A B).domRestrict₁₂ KA KB
  have hβ : ∀ u a b, β u a b = (u : Bil F A B) a b := fun u a b => rfl
  obtain ⟨A', B', hcost, hvan⟩ := pk_vanish_abs (F := F) hF ρ β
    (fun a x c => ⟨c • a + x, by
      ext u w
      simp [hβ]⟩)
    (fun u => by
      obtain ⟨N1, N2, h1, h2, hc, hv⟩ := hsm u.1 u.2
      have h3 := finrank_range_add_le_of_vanish (β u) (N1.comap KA.subtype)
        (N2.comap KB.subtype) (fun a ha b hb => hv a.1 ha b.1 hb)
      rw [fr_comap, fr_comap] at h3
      have h4 := cdim_add KA N1
      have h5 := cdim_add KB N2
      omega)
  have hN1 : A'.map KA.subtype ≤ KA := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hN2 : B'.map KB.subtype ≤ KB := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hv : T ≤ van (A'.map KA.subtype) (B'.map KB.subtype) := by
    rintro u hu _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hvan ⟨u, hu⟩ a ha b hb
  have h1 := hsl T hT _ _ (hN1.trans hKA) (hN2.trans hKB) hv
  have h2 := cdim_chain' YA hN1
  have h3 := cdim_chain' YB hN2
  have h4 := cdim_eq_sub hN1
  have h5 := cdim_eq_sub hN2
  have h6 : finrank F ↥(A'.map KA.subtype) = finrank F A' := Submodule.finrank_map_subtype_eq _ _
  have h7 : finrank F ↥(B'.map KB.subtype) = finrank F B' := Submodule.finrank_map_subtype_eq _ _
  rw [Nat.le_div_iff_mul_le hL, mul_comm]
  omega

/-- **Step 4 of (B2) (endgame) for one cut.** -/
theorem cut_endgame (hF : 3 ≤ Fintype.card F) (YA KA : Submodule F A) (YB KB : Submodule F B)
    (hKA : KA ≤ YA) (hKB : KB ≤ YB) {L : ℕ} (hL : 0 < L) (𝒬 : Submodule F (Bil F A B))
    (hsl : SlopeS YA YB L 𝒬) (𝒬' : Submodule F (Bil F C P)) (XC KC : Submodule F C)
    (XP KP : Submodule F P) (τ : Ten F C P A B) (hτ : ∀ c p, τ c p ∈ 𝒬) (σ : Ten F A B C P)
    (hσ : ∀ a b, σ a b ∈ 𝒬') {Ee : Type} [Fintype Ee] (Ae : Ee → Bil F A B)
    (Be : Ee → Bil F C P)
    (hcut : ∀ a ∈ KA, ∀ b ∈ KB, ∀ c ∈ KC, ∀ p ∈ KP,
      τ c p a b + σ a b c p = ∑ e, Ae e a b * Be e c p)
    (ρ : ℕ)
    (hsmall : ∀ c ∈ XC, ∀ p ∈ XP, ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ KA ∧
      N2 ≤ KB ∧ cdim KA N1 + cdim KB N2 ≤ ρ ∧
      ∀ a ∈ N1, ∀ b ∈ N2, τ c p a b + σ a b c p = ∑ e, Ae e a b * Be e c p)
    (z : ℕ) (hz : finrank F ↥(𝒬' ⊓ van KC KP) ≤ z) :
    ∃ (Kz : Ten F C P A B) (D : Submodule F (Bil F A B)) (BC : Submodule F C),
      (∀ c p, Kz c p ∈ 𝒬) ∧ (∀ a b, tr Kz a b ∈ 𝒬') ∧ D ≤ 𝒬 ∧ BC ≤ XC ∧
      (∀ c ∈ BC, ∀ p ∈ XP, τ c p + Kz c p ∈ D) ∧
      L * (finrank F D + cdim XC BC) ≤
        L * (4 * Fintype.card Ee + 3 * z) + 3 * (cdim YA KA + cdim YB KB + 3 * ρ) := by
  classical
  set τ2 : Ten F C P A B :=
    τ - ∑ e, (Be e).compr₂ (LinearMap.toSpanSingleton F (Bil F A B) (Ae e)) with hτ2
  have hτ2a : ∀ c p, τ2 c p = τ c p - ∑ e, Be e c p • Ae e := by
    intro c p
    simp [hτ2, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]
  have hcut2 : ∀ a ∈ KA, ∀ b ∈ KB, ∀ c ∈ KC, ∀ p ∈ KP, τ2 c p a b + σ a b c p = 0 := by
    intro a ha b hb c hc p hp
    rw [hτ2a]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have e1 : ∑ e, Be e c p * Ae e a b = ∑ e, Ae e a b * Be e c p :=
      Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [e1]
    linear_combination hcut a ha b hb c hc p hp
  obtain ⟨ι, _, ev, d, ν, hev, hd, hν, hdec⟩ := ext_decomp τ2 σ 𝒬' hσ KA KB KC KP hcut2
  obtain ⟨nQ, φ, hnQ, hcoord⟩ := exists_coords_sub (M := Bil F C P) (𝒬' ⊓ van KC KP)
  set Pj : Fin (finrank F ↥(𝒬' ⊓ van KC KP)) → Bil F A B := fun j => ν.compr₂ (φ j) with hPj
  have hνdec : ∀ a b c p, ν a b c p = ∑ j, Pj j a b * nQ j c p := by
    intro a b c p
    have h1 := hcoord (ν a b) (hν a b)
    conv_lhs => rw [h1]
    simp [LinearMap.sum_apply, hPj, LinearMap.compr₂_apply]
  set Ps : Submodule F (Bil F A B) :=
    Submodule.span F (Set.range Ae) ⊔ Submodule.span F (Set.range Pj) with hPsdef
  have hPs : finrank F Ps ≤ Fintype.card Ee + z := by
    have h1 : finrank F Ps ≤ finrank F ↥(Submodule.span F (Set.range Ae)) +
        finrank F ↥(Submodule.span F (Set.range Pj)) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 : finrank F ↥(Submodule.span F (Set.range Ae)) ≤ Fintype.card Ee :=
      finrank_range_le_card (R := F) Ae
    have h3 : finrank F ↥(Submodule.span F (Set.range Pj)) ≤
        Fintype.card (Fin (finrank F ↥(𝒬' ⊓ van KC KP))) := finrank_range_le_card (R := F) Pj
    rw [Fintype.card_fin] at h3
    omega
  have hAe : ∀ e, Ae e ∈ Ps := fun e =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨e, rfl⟩)
  set Sm : Set (Bil F A B) := {u | ∃ (N1 : Submodule F A) (N2 : Submodule F B), N1 ≤ KA ∧
    N2 ≤ KB ∧ cdim KA N1 + cdim KB N2 ≤ ρ ∧ u ∈ van N1 N2} with hSm
  set m : ℕ := (cdim YA KA + cdim YB KB + 3 * ρ) / L with hm
  let ψf : ι ⊕ Fin (finrank F ↥(𝒬' ⊓ van KC KP)) → Bil F C P := Sum.elim ev nQ
  have hψf : ∀ j, ψf j ∈ 𝒬' := by
    rintro (i | j)
    · exact hev i
    · exact (hnQ j).1
  let uf : ι ⊕ Fin (finrank F ↥(𝒬' ⊓ van KC KP)) → Bil F A B := Sum.elim d Pj
  obtain ⟨A0, D, κ, hDQ, hκ, hcost, hmem⟩ := endgame (X3 := ↥XC) (X4 := ↥XP) (U := Bil F A B)
    hF 𝒬 Ps Sm m
    (fun T hT hsm => slope_small hF YA KA YB KB hKA hKB hL 𝒬 hsl ρ T hT hsm)
    (τ.domRestrict₁₂ XC XP) (fun y y' => hτ _ _)
    (fun j => (ψf j).domRestrict₁₂ XC XP) uf
    (by
      rintro (i | j)
      · obtain ⟨c, -, p, -, hdi⟩ := hd i
        show d i ∈ 𝒬 ⊔ Ps
        rw [hdi, hτ2a]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (hτ c p))
          (Submodule.mem_sup_right (Submodule.sum_mem _ fun e _ =>
            Submodule.smul_mem _ _ (hAe e)))
      · exact Submodule.mem_sup_right
          (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)))
    (fun e => (Be e).domRestrict₁₂ XC XP) (fun e => -Ae e)
    (fun e => Submodule.mem_sup_right (Submodule.neg_mem _ (hAe e)))
    (by
      intro y y'
      obtain ⟨N1, N2, h1, h2, hc, hv⟩ := hsmall y.1 y.2 y'.1 y'.2
      refine ⟨N1, N2, h1, h2, hc, fun a ha b hb => ?_⟩
      have hs := hv a ha b hb
      have hσd := hdec a (h1 ha) b (h2 hb) y.1 y'.1
      have hν' := hνdec a b y.1 y'.1
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, LinearMap.domRestrict₁₂_apply, LinearMap.neg_apply, ψf, uf,
        Sum.elim_inl, Sum.elim_inr]
      have e1 : ∑ j, nQ j y.1 y'.1 * Pj j a b = ∑ j, Pj j a b * nQ j y.1 y'.1 :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ∑ k, Be k y.1 y'.1 * -(Ae k a b) = -∑ e, Ae e a b * Be e y.1 y'.1 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e1, e2, ← hν', ← hσd]
      linear_combination hs)
  set Kz : Ten F C P A B :=
    ∑ j, (ψf j).compr₂ (LinearMap.toSpanSingleton F (Bil F A B) (κ j)) with hKz
  have hKza : ∀ c p, Kz c p = ∑ j, ψf j c p • κ j := by
    intro c p
    simp [hKz, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]
  have hBC : A0.map XC.subtype ≤ XC := by rintro _ ⟨y, -, rfl⟩; exact y.2
  refine ⟨Kz, D, A0.map XC.subtype, fun c p => ?_, fun a b => ?_, hDQ, hBC, ?_, ?_⟩
  · rw [hKza]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hκ j)
  · have e : tr Kz a b = ∑ j, κ j a b • ψf j := by
      ext c p
      rw [tr_apply, hKza]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hψf j)
  · rintro _ ⟨y, hy, rfl⟩ p hp
    have := hmem y hy ⟨p, hp⟩
    rw [hKza]
    exact this
  · have h1 := cdim_eq_sub hBC
    have h2 : finrank F ↥(A0.map XC.subtype) = finrank F A0 :=
      Submodule.finrank_map_subtype_eq _ _
    have h3 : L * m ≤ cdim YA KA + cdim YB KB + 3 * ρ := Nat.mul_div_le _ _
    have h4 : finrank F D + cdim XC (A0.map XC.subtype) ≤ 4 * Fintype.card Ee + 3 * z + 3 * m := by
      omega
    calc L * (finrank F D + cdim XC (A0.map XC.subtype))
        ≤ L * (4 * Fintype.card Ee + 3 * z + 3 * m) := Nat.mul_le_mul_left L h4
      _ = L * (4 * Fintype.card Ee + 3 * z) + 3 * (L * m) := by ring
      _ ≤ _ := by omega

end Cut

end RestrictedKAP.PIT.Thm14
