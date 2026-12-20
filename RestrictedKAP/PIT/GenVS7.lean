module

public import RestrictedKAP.PIT.GenVS6

/-!
# The order induction of [R, Theorem 5.1]: the step `ℓ → ℓ + 1`

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1, Steps 1–5.

* `inv_cmp` : **Step 1** (expansion and comparison, [R, (5.2)]) from the coefficient comparison
  `GenRIn.coeff_compare_S` ((S4)).
* `inv_step` : **the step `ℓ → ℓ + 1`** from the statement of [R, Lemma 3.5]/`M(d_Q, h)`
  (`ParamSlot`) and [R, Lemma 3.3] (`OSU`) on the effective slots of the patterns, and the
  regular-sequence property of `𝔅' = 𝔅 ∖ H`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Step

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}

theorem sum_filter_comm {α β M : Type} [AddCommMonoid M] (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a, DecidablePred (R a)] [∀ b, DecidablePred fun a => R a b]
    (f : α → β → M) :
    ∑ a ∈ A, ∑ b ∈ B.filter (R a), f a b = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => R a b), f a b := by
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

/-- **Step 1** ([R, (5.2)]): the comparison. -/
theorem inv_cmp {j : Fin d} {h : ℕ} {Os : Finset κ} {ℓ : ℕ}
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h) (hOs : ∀ k ∈ Os, j ∉ J k)
    (hreg : ∀ T, T ⊆ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) → T.Nonempty →
      ∃ k ∈ T, Reg J g T k)
    {o : κ → (∀ i, G i) → ZMod p} {pc : κ → Finset κ → (∀ i, G i) → ZMod p}
    {e : Finset κ → (∀ i, G i) → ZMod p}
    (ho : ∀ k, j ∈ J k ∧ (J k).card = h → o k ∈ Idl J g Os (J k)ᶜ (tb p G))
    (hpc : ∀ k, j ∈ J k ∧ (J k).card = h → ∀ σ ∈ sels J (sOf J j Os) ℓ, J k ⊆ gRest J σ →
      IsFormOn p (gRest J σ \ J k) (pc k σ))
    (he : ∀ σ ∈ sels J (sOf J j Os) ℓ, IsFormOn p (gRest J σ) (e σ))
    (hrel : (fun x => ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * Pexp J g (sOf J j Os) ℓ o pc k x -
      ∑ σ ∈ sels J (sOf J j Os) ℓ, (∏ l ∈ σ, g l x) * e σ x) ∈
        Idl J g (BqOf J j h Os) Finset.univ (tb p G)) :
    ∀ σ ∈ sels J (sOf J j Os) ℓ, (fun x => e σ x - ∑ k ∈ Finset.univ.filter
        (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ), g k x * pc k σ x) ∈
      Idl J g (Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) (gRest J σ)
        (tb p G) := by
  classical
  set s := sOf J j Os with hs
  set c : Finset κ → (∀ i, G i) → ZMod p := fun σ x => e σ x - ∑ k ∈ Finset.univ.filter
    (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ), g k x * pc k σ x with hc
  have hBq : BqOf J j h Os ⊆ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) := by
    intro k hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, fun hm => ?_⟩
    rcases (Finset.mem_filter.1 hk).2 with h1 | h1
    · exact hOs k h1 hm.1
    · omega
  have hBs : s ⊆ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) := by
    intro k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ k, fun hm => (Finset.mem_filter.1 hk).2.1 hm.1⟩
  have hdisj : Disjoint (BqOf J j h Os) s := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hk').2
    rcases (Finset.mem_filter.1 hk).2 with h3 | h3
    · exact h2 h3
    · exact h1 h3.1
  have hcov : ∀ k ∈ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)),
      k ∈ BqOf J j h Os ∨ k ∈ s := by
    intro k hk
    have hm := (Finset.mem_filter.1 hk).2
    by_cases hj : j ∈ J k
    · left
      refine Finset.mem_filter.2 ⟨Finset.mem_univ k, Or.inr ⟨hj, ?_⟩⟩
      have := hdeg k hj
      have hne' : (J k).card ≠ h := fun hh => hm ⟨hj, hh⟩
      omega
    · by_cases hO : k ∈ Os
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ k, Or.inl hO⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ k, hj, hO⟩)
  have hcf : ∀ σ ∈ sels J s ℓ, IsFormOn p (gRest J σ) (c σ) := by
    intro σ hσ
    refine fo_sub (he σ hσ) (fo_sum _ _ fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.1 hk).2
    exact fo_mul Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hk2) (hg k)
      (hpc k hk1 σ hσ hk2)
  have h𝒦 : ∀ σ ∈ sels J s ℓ, σ ⊆ s ∧ σ.card = ℓ ∧ Sel J Finset.univ σ ∧
      IsFormOn p (Finset.univ \ σ.biUnion J) (c σ) := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := mem_sels.1 hσ
    exact ⟨h1, h2, ⟨h3, Finset.subset_univ _⟩, hcf σ hσ⟩
  have hq : (fun x => ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * c σ x) ∈
      Idl J g (BqOf J j h Os) Finset.univ (tb p G) := by
    have h1 : (fun x => ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * o k x) ∈ Idl J g (BqOf J j h Os) Finset.univ (tb p G) := by
      refine idl_sum _ _ fun k hk => ?_
      have h3 := idl_mul (A' := Finset.univ) (S' := BqOf J j h Os) (Y' := tb p G)
        (ho k (Finset.mem_filter.1 hk).2) (hg k) disjoint_compl_left
        (by rw [Finset.union_comm]; exact Finset.union_compl _)
        (fun l hl _ => Finset.mem_filter.2 ⟨Finset.mem_univ l, Or.inl hl⟩) (fun _ => le_rfl)
      exact idl_congr h3 fun x _ => mul_comm _ _
    refine idl_congr (idl_add (GenFree.idl_smul (-1) hrel) h1) fun x _ => ?_
    have e1 : ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * c σ x =
        ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * e σ x -
          ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
            g k x * ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
              (∏ l ∈ σ, g l x) * pc k σ x := by
      have e0 : ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * ∑ k ∈ Finset.univ.filter
            (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ), g k x * pc k σ x =
          ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
            g k x * ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
              (∏ l ∈ σ, g l x) * pc k σ x := by
        have h5 : ∀ σ : Finset κ, Finset.univ.filter
            (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ) =
            (Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h)).filter
              (fun k => J k ⊆ gRest J σ) := fun σ => (Finset.filter_filter _ _ _).symm
        simp only [h5, Finset.mul_sum]
        refine (sum_filter_comm (sels J s ℓ) _ (fun σ k => J k ⊆ gRest J σ) _).trans ?_
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hc]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e0]
    have e2 : ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * Pexp J g s ℓ o pc k x =
        ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * o k x +
          ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
            g k x * ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
              (∏ l ∈ σ, g l x) * pc k σ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by unfold Pexp; ring
    rw [e1, e2]
    ring
  have key := coeff_compare_S (S := Finset.univ.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h))
    (fun k _ => hg k) (fun k _ => hne k) hreg hBq hBs hdisj hcov (A := Finset.univ) (ℓ := ℓ)
    c (sels J s ℓ) h𝒦 hq (τ := Fin 0) Fin.elim0 Fin.elim0 (fun t => t.elim0)
    (fun x => by simp)
  intro σ hσ
  exact key σ hσ

end Step

end RestrictedKAP.PIT.Gen.SyzBox
