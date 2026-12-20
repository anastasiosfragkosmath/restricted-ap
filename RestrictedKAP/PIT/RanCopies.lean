module

public import RestrictedKAP.PIT.RanSteps

/-!
# Sum of `n` independent copies of a random subspace (finite probability)

Proof of `RestrictedKAP.PIT.RanSteps.independent_copies_sum` via the product weight.
-/

@[expose] public section

namespace RestrictedKAP.PIT.RanSteps.Copies

open RestrictedKAP.PIT.CommonFactors Classical

theorem independent_copies_sum_proof {p : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]
    (μ : RandomSubspace p Λ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ν : RandomSubspace p Λ,
      (∀ K ∈ ν.supp, ∃ f : Fin n → Submodule (ZMod p) Λ, (∀ i, f i ∈ μ.supp) ∧
        K = ⨆ i, f i ∧ ∀ a ∈ K, ∃ x : Fin n → Λ, (∀ i, x i ∈ f i) ∧ a = ∑ i, x i) ∧
      ∀ E F : Set (Submodule (ZMod p) Λ),
        (∀ f : Fin n → Submodule (ZMod p) Λ, (∀ i, f i ∈ μ.supp) → (⨆ i, f i) ∈ F →
          ∀ i, f i ∈ E) → ν.prob F ≤ μ.prob E ^ n := by
  clear hn
  set s : Finset (Submodule (ZMod p) Λ) := μ.weight.support with hs
  set A : Finset (Fin n → Submodule (ZMod p) Λ) := Fintype.piFinset (fun _ => s) with hA
  let P : (Fin n → Submodule (ZMod p) Λ) → ℝ := fun f => ∏ i, μ.weight (f i)
  have hP0 : ∀ f, 0 ≤ P f := fun f => Finset.prod_nonneg fun i _ => μ.nonneg _
  have hmemA : ∀ f ∈ A, ∀ i, f i ∈ μ.supp := by
    intro f hf i
    have := (Fintype.mem_piFinset.1 hf) i
    simpa [hs, RandomSubspace.supp] using this
  have hsum1 : ∑ K ∈ s, μ.weight K = 1 := by
    have := μ.sum_eq_one
    simpa [Finsupp.sum, hs] using this
  have hPsum : ∑ f ∈ A, P f = 1 := by
    have := Finset.prod_univ_sum (fun _ : Fin n => s) (fun _ K => μ.weight K)
    simp only [hsum1, Finset.prod_const_one] at this
    exact this.symm
  let T : Finset (Submodule (ZMod p) Λ) := A.image (fun f => ⨆ i, f i)
  let w : Submodule (ZMod p) Λ → ℝ := fun S => ∑ f ∈ A, if (⨆ i, f i) = S then P f else 0
  have hw0 : ∀ S, 0 ≤ w S := fun S =>
    Finset.sum_nonneg fun f _ => by split_ifs; exacts [hP0 f, le_rfl]
  have hwT : ∀ S, w S ≠ 0 → S ∈ T := by
    intro S hS
    obtain ⟨f, hf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    have : (⨆ i, f i) = S := by by_contra h; exact hne (if_neg h)
    exact Finset.mem_image.2 ⟨f, hf, this⟩
  have key : ∀ g : Submodule (ZMod p) Λ → ℝ,
      ∑ S ∈ T, w S * g S = ∑ f ∈ A, P f * g (⨆ i, f i) := by
    intro g
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    have hT : (⨆ i, f i) ∈ T := Finset.mem_image.2 ⟨f, hf, rfl⟩
    rw [Finset.sum_eq_single (⨆ i, f i)]
    · simp
    · intro S _ hS; simp [hS.symm]
    · intro h; exact absurd hT h
  let W : Submodule (ZMod p) Λ →₀ ℝ := Finsupp.onFinset T w hwT
  have hW : ∀ S, W S = w S := fun S => rfl
  have hWsupp : W.support ⊆ T := Finsupp.support_onFinset_subset
  have hone : W.sum (fun _ x => x) = 1 := by
    have h1 := key (fun _ => 1)
    simp only [mul_one, hPsum] at h1
    simp only [Finsupp.sum]
    rw [← h1]
    exact Finset.sum_subset hWsupp (fun S _ hS => by simpa using hS) |>.trans (by
      apply Finset.sum_congr rfl; intro S _; exact hW S)
  refine ⟨⟨W, fun S => by rw [hW]; exact hw0 S, hone⟩, ?_, ?_⟩
  · intro K hK
    have hK' : w K ≠ 0 := hK
    obtain ⟨f, hf, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK'
    have hfK : (⨆ i, f i) = K := by by_contra h; exact hne (if_neg h)
    refine ⟨f, hmemA f hf, hfK.symm, ?_⟩
    intro a ha
    rw [← hfK, Submodule.mem_iSup_iff_exists_finsupp] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    refine ⟨fun i => c i, hc, ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  · intro E F hEF
    have hprob : (⟨W, fun S => by rw [hW]; exact hw0 S, hone⟩ : RandomSubspace p Λ).prob F
        = ∑ S ∈ T, w S * (if S ∈ F then 1 else 0) := by
      rw [prob_eq_sum _ T hWsupp F]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp [hW]
    rw [hprob, key]
    have hE : μ.prob E ^ n = ∑ f ∈ A, if (∀ i, f i ∈ E) then P f else 0 := by
      have h1 : μ.prob E = ∑ K ∈ s, if K ∈ E then μ.weight K else 0 :=
        prob_eq_sum μ s le_rfl E
      have := Finset.prod_univ_sum (fun _ : Fin n => s)
        (fun _ K => if K ∈ E then μ.weight K else 0)
      rw [h1, ← Fin.prod_const n, this]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.prod_ite_zero]
      simp [P]
    rw [hE]
    apply Finset.sum_le_sum
    intro f hf
    by_cases hF : (⨆ i, f i) ∈ F
    · rw [if_pos (fun i => hEF f (hmemA f hf) hF i)]
      simp [hF]
    · simp only [hF, ite_false, mul_zero]
      split_ifs
      exacts [hP0 f, le_rfl]


end RestrictedKAP.PIT.RanSteps.Copies
