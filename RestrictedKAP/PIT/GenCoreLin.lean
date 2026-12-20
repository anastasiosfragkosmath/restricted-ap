module

public import RestrictedKAP.PIT.GenThm14Bridge

/-!
# `CoreStmt`: linear algebra for the cleaning ([G, Proposition 7.3])

* `exists_pivots` : a subspace `T` of a coordinate space has a set `R` of *pivot* coordinates,
  `dim T ≤ |R|`, with a dual family in `T` (`τ_k = δ` on `R`); pivots are chosen in a priority
  set `P` first, so that the dual vector of a pivot outside `P` vanishes on `P`.  This is the
  coordinate form of the choice of complements `𝒪'_A ⊕ 𝒩'_A ⊕ T = 𝒪_A ⊕ 𝒩_A` with
  `T_𝒪 = T ∩ 𝒪_A` in the proof of [G, Proposition 7.3].

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module

section Pivots

variable {F γ : Type} [Field F] [Fintype γ] [DecidableEq γ]

theorem exists_pivots_aux (P : γ → Prop) : ∀ (n : ℕ) (T : Submodule F (γ → F)),
    finrank F T = n → ∃ R : Finset γ, finrank F T ≤ R.card ∧
      ∀ k ∈ R, ∃ τ ∈ T, (∀ a ∈ R, τ a = if a = k then 1 else 0) ∧
        (¬ P k → ∀ b, P b → τ b = 0) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT
    by_cases hbot : T = ⊥
    · subst hbot
      exact ⟨∅, by simp, by simp⟩
    -- a nonzero vector and a coordinate, in the priority set if possible
    have hex : ∃ τ0 ∈ T, ∃ a, τ0 a ≠ 0 ∧ (¬ P a → ∀ τ ∈ T, ∀ b, P b → τ b = 0) := by
      by_cases hP : ∃ τ ∈ T, ∃ b, P b ∧ τ b ≠ 0
      · obtain ⟨τ, hτ, b, hb, hne⟩ := hP
        exact ⟨τ, hτ, b, hne, fun h => absurd hb h⟩
      · push_neg at hP
        obtain ⟨τ, hτ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨a, ha⟩ : ∃ a, τ a ≠ 0 := by
          by_contra h
          push_neg at h
          exact hne (funext h)
        exact ⟨τ, hτ, a, ha, fun _ τ' hτ' b hb => hP τ' hτ' b hb⟩
    obtain ⟨τ0, hτ0, a, ha, hPa⟩ := hex
    set T' : Submodule F (γ → F) := T ⊓ LinearMap.ker (LinearMap.proj a : (γ → F) →ₗ[F] F)
      with hT'
    have hT'le : T' ≤ T := inf_le_left
    have hT'a : ∀ τ ∈ T', τ a = 0 := fun τ hτ => by
      have := hτ.2
      simpa using this
    have hlt : T' < T := by
      refine lt_of_le_of_ne hT'le fun h => ?_
      exact ha (hT'a τ0 (h ▸ hτ0))
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨R', hR', hdual⟩ := ih (finrank F T') (hT ▸ hfin) T' rfl
    choose! τ' hτ'mem hτ'δ hτ'P using hdual
    have haR' : a ∉ R' := by
      intro h
      have h1 := hτ'δ a h a h
      rw [if_pos rfl, hT'a _ (hτ'mem a h)] at h1
      exact zero_ne_one h1
    -- `T ≤ T' ⊔ span {τ0}`
    have hsup : T ≤ T' ⊔ Submodule.span F {τ0} := by
      intro τ hτ
      have e : τ = (τ - (τ a * (τ0 a)⁻¹) • τ0) + (τ a * (τ0 a)⁻¹) • τ0 := by abel
      rw [e]
      refine Submodule.add_mem_sup ⟨T.sub_mem hτ (T.smul_mem _ hτ0), ?_⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hcard : finrank F T ≤ finrank F T' + 1 := by
      have h1 := Submodule.finrank_mono hsup
      have h2 := Submodule.finrank_add_le_finrank_add_finrank T' (Submodule.span F {τ0})
      have h3 : finrank F (Submodule.span F {τ0}) ≤ 1 :=
        (finrank_span_le_card ({τ0} : Set (γ → F))).trans (by simp)
      omega
    set τa : γ → F := (τ0 a)⁻¹ • τ0 - ∑ k ∈ R', ((τ0 a)⁻¹ * τ0 k) • τ' k with hτa
    have hτaT : τa ∈ T :=
      T.sub_mem (T.smul_mem _ hτ0) (T.sum_mem fun k hk => T.smul_mem _ (hT'le (hτ'mem k hk)))
    have hτaa : τa a = 1 := by
      simp only [hτa, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun k hk => by rw [hT'a _ (hτ'mem k hk), mul_zero], sub_zero]
      exact inv_mul_cancel₀ ha
    have hτaR : ∀ k' ∈ R', τa k' = 0 := by
      intro k' hk'
      simp only [hτa, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [Finset.sum_eq_single k' (fun k hk hne => by
        rw [hτ'δ k hk k' hk', if_neg (Ne.symm hne), mul_zero])
        (fun h => absurd hk' h), hτ'δ k' hk' k' hk', if_pos rfl, mul_one, sub_self]
    refine ⟨insert a R', by rw [Finset.card_insert_of_notMem haR']; omega, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk'
    · refine ⟨τa, hτaT, fun b hb => ?_, fun hP b hb => ?_⟩
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · rw [if_pos rfl, hτaa]
        · rw [if_neg (by rintro rfl; exact haR' hb'), hτaR b hb']
      · exact hPa hP τa hτaT b hb
    · refine ⟨τ' k, hT'le (hτ'mem k hk'), fun b hb => ?_, hτ'P k hk'⟩
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · rw [if_neg (by rintro rfl; exact haR' hk'), hT'a _ (hτ'mem k hk')]
      · exact hτ'δ k hk' b hb'

/-- **Pivots.**  See the header. -/
theorem exists_pivots (P : γ → Prop) (T : Submodule F (γ → F)) :
    ∃ R : Finset γ, finrank F T ≤ R.card ∧
      ∀ k ∈ R, ∃ τ ∈ T, (∀ a ∈ R, τ a = if a = k then 1 else 0) ∧
        (¬ P k → ∀ b, P b → τ b = 0) :=
  exists_pivots_aux P _ T rfl

end Pivots

end RestrictedKAP.PIT.Gen14
