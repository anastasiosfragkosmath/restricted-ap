module

public import RestrictedAPInverse.Extension.ZeCancel7

/-!
# [MultilinearExtensions] Proposition `zeCancelation`
The pair steps `pair_step` (given the points `u, v` of `exists_gridData`) are chained over a pivot coordinate `c0`:
`(τ_i)` is changed into `(σ_i)` one coordinate `j ≠ c0` at a time, by `(δ, η) = (σ_j / τ_j, τ_j / σ_j)` at `(j, c0)`, which
keeps the product equal to `1`. The conclusion is the printed statement: for `τ, σ` with `∏ τ_i = ∏ σ_i = 1`,
`φ(z + τ e) - ∑_I φ((τ e)_I, z_rest) = φ(z + σ e) - ∑_I φ((σ e)_I, z_rest)`.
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

lemma ne_zero_of_prod_eq_one {τ : ι → ZMod p} (h : ∏ i, τ i = 1) (i : ι) : τ i ≠ 0 := by
  have : ∏ i, τ i ≠ 0 := by rw [h]; exact one_ne_zero
  exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ i)

/-- **`MLExt.zeCancelation`** ([MultilinearExtensions] Proposition `zeCancelation`, `arXiv:1906.04807v1/main.tex` L474-L494): let `z ∈ B` with `ρ(z) = 1` (scaling reduction), and let `e` satisfy (i), (ii), (iii) for the
one-point sequence `q^0 = z` (including `J = I_j`) and (iv) (`he4`: the bias bound of `orthoStrong`). Then for
`τ, σ` with `∏ τ_i = ∏ σ_i = 1`,
`φ(z + τ e) - ∑_I φ((τ e)_I, z_rest) = φ(z + σ e) - ∑_I φ((σ e)_I, z_rest)`, the sums over the proper non-empty `I ⊆ [k]`. -/
theorem zeCancelation [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ)
    {z e : ∀ i, G i} (hz : z ∈ β.zeroSet) (hz1 : ρ z = 1) (he1 : ρ e = -1)
    (he2 : ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ρ (I.piecewise e z) = 0)
    (he3 : ∀ (j : Fin m) (J : Finset ι), J.Nonempty → J ⊆ β.supp j → β.comp j (J.piecewise e z) = 0)
    (he4 : ∀ c1 c2 : ι, c1 ≠ c2 → ∀ lam : ι → ZMod p, (∀ j, j ≠ c1 → j ≠ c2 → lam j ≠ 0) →
        ∀ μ : Fin m → ZMod p, (∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0) →
          ‖innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j)‖ ≤
            ((p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)))⁻¹)
    (τ σ : ι → ZMod p) (hτ : ∏ i, τ i = 1) (hσ : ∏ i, σ i = 1) :
    φ (fun i => z i + τ i • e i) - ∑ I ∈ properNE ι, φ (I.piecewise (fun i => τ i • e i) z) =
      φ (fun i => z i + σ i • e i) - ∑ I ∈ properNE ι, φ (I.piecewise (fun i => σ i • e i) z) := by
  obtain ⟨c0⟩ := ‹Nonempty ι›
  have ho : Orth ρ β e z := ⟨hz, hz1, he1, he2, he3⟩
  have hσne := ne_zero_of_prod_eq_one hσ
  have key : ∀ T : Finset ι, T ⊆ Finset.univ.erase c0 → ∃ τ' : ι → ZMod p, (∀ i, τ' i ≠ 0) ∧ ∏ i, τ' i = 1 ∧
      (∀ i ∈ T, τ' i = σ i) ∧ (∀ i, i ∉ T → i ≠ c0 → τ' i = τ i) ∧
      Fval φ (fun i => τ' i • e i) z = Fval φ (fun i => τ i • e i) z := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨τ, ne_zero_of_prod_eq_one hτ, hτ, by simp, fun i _ _ => rfl, rfl⟩
    | insert j T hj ih =>
      intro hsub
      obtain ⟨τ', hne', hprod', hT1, hT2, hF⟩ := ih (fun a ha => hsub (Finset.mem_insert_of_mem ha))
      have hjc : j ≠ c0 := fun h => (Finset.mem_erase.1 (hsub (Finset.mem_insert_self _ _))).1 h
      have hTc : ∀ i ∈ T, i ≠ c0 := fun i hi => (Finset.mem_erase.1 (hsub (Finset.mem_insert_of_mem hi))).1
      set δ : ZMod p := σ j / τ' j with hδdef
      set η : ZMod p := τ' j / σ j with hηdef
      have hδ : δ ≠ 0 := div_ne_zero (hσne j) (hne' j)
      have hη : η ≠ 0 := div_ne_zero (hne' j) (hσne j)
      have hδη : δ * η = 1 := by
        rw [hδdef, hηdef]; field_simp [hσne j, hne' j]
      have hO : Orth ρ β (fun i => τ' i • e i) z := Orth.smul hρ ho τ' hprod'
      have hk : 2 ≤ Fintype.card ι := by
        have := Finset.card_le_univ (sPair j c0)
        rwa [Finset.card_pair hjc] at this
      have ha : 10 * m + 9 ≤ (m + 1) * 2 ^ (Fintype.card ι + 2) := by
        have h16 : 16 ≤ 2 ^ (Fintype.card ι + 2) := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (Fintype.card ι + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      have hiv : ∀ μ : Fin m → ZMod p, (∀ i, ¬ (j ∈ β.supp i ∧ c0 ∈ β.supp i) → μ i = 0) →
          ‖innerAvg ρ β μ j c0 (fun i => z i + τ' i • e i)‖ ≤
            ((p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)))⁻¹ := by
        intro μ hμ
        have h := he4 j c0 hjc (fun i => -τ' i) (fun i _ _ => neg_ne_zero.2 (hne' i)) μ hμ
        have e1 : (fun i => z i - (-τ' i) • e i) = fun i => z i + τ' i • e i := by
          funext i; simp [neg_smul]
        rwa [e1] at h
      obtain ⟨u, v, hgrid⟩ := exists_gridData hρ hO hjc ha hiv
      have hS := splitData_of_hD hρ hφ hjc (z j) (-(τ' j • e j)) u (z c0) (τ' c0 • e c0) v
        (hD_of_grid hρ hjc hgrid)
      have hpair := pair_step hρ hφ hO hjc hδ hη hδη hS
      have hsc : ∀ i, scVec j c0 δ η i ≠ 0 := scVec_ne hjc hδ hη
      refine ⟨fun i => scVec j c0 δ η i * τ' i, fun i => mul_ne_zero (hsc i) (hne' i), ?_, ?_, ?_, ?_⟩
      · rw [Finset.prod_mul_distrib, prod_scVec hjc, hprod', hδη, mul_one]
      · intro i hi
        by_cases hij : i = j
        · subst hij
          simp [scVec, hδdef, hne' i]
        · have hiT : i ∈ T := (Finset.mem_insert.1 hi).resolve_left hij
          have hic := hTc i hiT
          simp [scVec, hij, hic, hT1 i hiT]
      · intro i hi hic
        have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
        simp [scVec, hij, hic, hT2 i hiT hic]
      · have e1 : (fun i => (scVec j c0 δ η i * τ' i) • e i) = fun i => scVec j c0 δ η i • (τ' i • e i) := by
          funext i; rw [smul_smul]
        rw [e1, hpair, hF]
  obtain ⟨τ', hne', hprod', hT1, hT2, hF⟩ := key (Finset.univ.erase c0) subset_rfl
  have hc0 : τ' c0 = σ c0 := by
    have h1 := Finset.mul_prod_erase Finset.univ τ' (Finset.mem_univ c0)
    have h2 := Finset.mul_prod_erase Finset.univ σ (Finset.mem_univ c0)
    have h3 : ∏ i ∈ Finset.univ.erase c0, τ' i = ∏ i ∈ Finset.univ.erase c0, σ i :=
      Finset.prod_congr rfl fun i hi => hT1 i hi
    have hP : ∏ i ∈ Finset.univ.erase c0, σ i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => hσne i
    rw [h3] at h1
    rw [hprod'] at h1
    rw [hσ] at h2
    exact mul_right_cancel₀ hP (h1.trans h2.symm)
  have hτσ : τ' = σ := by
    funext i
    by_cases hi : i = c0
    · subst hi; exact hc0
    · exact hT1 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  rw [hτσ] at hF
  exact hF.symm

end RestrictedAPInverse.Extension
