module

public import RestrictedKAP.PIT.GenSyzBoxEff

/-!
# The syzygy bound on a box, part 3: the one-sided presentation on the effective slots

[U] = `halving_UH.tex`, the step `ℓ → ℓ + 1` of the proof of Theorem 3.1, in coordinates.
No `sorry`.

* `SyzBox.EffLE J s Q ε N` : the family `(ε σ)` (`σ` a selection with pattern `Q`) is a sum of at
  most `N` effective products.
* `SyzBox.Xof` : the multilinear form on the effective slots of a family; `Xof_Phi` (its
  coordinates), `pr_Xof` (partition rank from the effective rank), `idl_Xof` (it lies in the ideal
  of the list `𝔖_Q` if the coordinates lie in `(𝔖)_{R_Q}`), `slope_eff` (the slopes of `𝔖_Q`).
* `SyzBox.eff_os` : **[R, Lemma 3.3] on the effective slots, in coordinates**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

section Eff

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {Q : Finset (Finset (Fin d))} {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}
  {s : Finset κ}

/-- **Effective rank `≤ N`** of a family indexed by the selections with pattern `Q`. -/
def EffLE (J : κ → Finset (Fin d)) (s : Finset κ) (Q : Finset (Finset (Fin d)))
    (ε : Finset κ → (∀ i, G i) → ZMod p) (N : ℝ) : Prop :=
  ∃ (n : ℕ) (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
    (β γ : Fin n → Finset κ → (∀ i, G i) → ZMod p),
    (n : ℝ) ≤ N ∧
    (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
      ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
      (∀ σ, IsFormOn p (D₁ b) (β b σ)) ∧ ∀ σ, IsFormOn p (rest Q \ D₁ b) (γ b σ)) ∧
    ∀ σ ∈ selOf J s Q, ∀ x,
      ε σ x = ∑ b, β b (σ.filter fun k => J k ∈ Q₁ b) x * γ b (σ.filter fun k => J k ∉ Q₁ b) x

theorem effLE_of_fintype {B : Type} [Fintype B] {ε : Finset κ → (∀ i, G i) → ZMod p} {N : ℝ}
    (Q₁ : B → Finset (Finset (Fin d))) (D₁ : B → Finset (Fin d))
    (β γ : B → Finset κ → (∀ i, G i) → ZMod p) (hN : (Fintype.card B : ℝ) ≤ N)
    (h : ∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
      ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
      (∀ σ, IsFormOn p (D₁ b) (β b σ)) ∧ ∀ σ, IsFormOn p (rest Q \ D₁ b) (γ b σ))
    (hε : ∀ σ ∈ selOf J s Q, ∀ x,
      ε σ x = ∑ b, β b (σ.filter fun k => J k ∈ Q₁ b) x *
        γ b (σ.filter fun k => J k ∉ Q₁ b) x) : EffLE J s Q ε N :=
  ⟨Fintype.card B, fun j => Q₁ ((Fintype.equivFin B).symm j),
    fun j => D₁ ((Fintype.equivFin B).symm j), fun j => β ((Fintype.equivFin B).symm j),
    fun j => γ ((Fintype.equivFin B).symm j), hN, fun j => h _, fun σ hσ x => by
      rw [hε σ hσ x]
      exact (Equiv.sum_comp (Fintype.equivFin B).symm (fun b =>
        β b (σ.filter fun k => J k ∈ Q₁ b) x * γ b (σ.filter fun k => J k ∉ Q₁ b) x)).symm⟩

theorem EffLE.mono {ε : Finset κ → (∀ i, G i) → ZMod p} {N N' : ℝ} (h : EffLE J s Q ε N)
    (hN : N ≤ N') : EffLE J s Q ε N' := by
  obtain ⟨n, Q₁, D₁, β, γ, hn, h1, h2⟩ := h
  exact ⟨n, Q₁, D₁, β, γ, hn.trans hN, h1, h2⟩

/-! ### Sets of effective slots -/

theorem disj_v_up (R : Finset (Fin d)) (Q₁ : Finset (Finset (Fin d))) (D : Finset (Fin d)) :
    Disjoint (vS Q R Q₁) (upS Q R D) := by
  rw [Finset.disjoint_left]
  intro i' h1 h2
  cases i' with
  | inl A => exact not_mem_upS_inl A h2
  | inr i => exact not_mem_vS_inr i h1

theorem compl_eff {R : Finset (Fin d)} {Q₁ : Finset (Finset (Fin d))} {D₁ : Finset (Fin d)} :
    vS Q R (Q \ Q₁) ∪ upS Q R (R \ D₁) = (vS Q R Q₁ ∪ upS Q R D₁)ᶜ := by
  ext i'
  cases i' with
  | inl A =>
    simp only [Finset.mem_union, Finset.mem_compl, mem_vS_inl, not_mem_upS_inl, or_false,
      Finset.mem_sdiff, A.2, true_and]
  | inr i =>
    simp only [Finset.mem_union, Finset.mem_compl, mem_upS_inr, not_mem_vS_inr, false_or,
      Finset.mem_sdiff, i.2, true_and]

theorem univ_sdiff_up {R : Finset (Fin d)} (D : Finset (Fin d)) :
    vS Q R Q ∪ upS Q R (R \ D) = Finset.univ \ upS Q R D := by
  ext i'
  cases i' with
  | inl A =>
    simp only [Finset.mem_union, mem_vS_inl, not_mem_upS_inl, or_false,
      Finset.mem_sdiff, A.2, Finset.mem_univ, not_false_eq_true, and_self]
  | inr i =>
    simp only [Finset.mem_union, mem_upS_inr, not_mem_vS_inr, false_or,
      Finset.mem_sdiff, i.2, true_and, Finset.mem_univ]

/-! ### Selections with a pattern -/

theorem selOf_mem_Q {σ : Finset κ} (hσ : σ ∈ selOf J s Q) : ∀ k ∈ σ, J k ∈ Q := fun k hk =>
  (mem_selOf.1 hσ).2.2 ▸ Finset.mem_image_of_mem J hk

theorem selOf_card {σ : Finset κ} (hσ : σ ∈ selOf J s Q) : σ.card = Q.card := by
  obtain ⟨-, h2, h3⟩ := mem_selOf.1 hσ
  rw [← h3, Finset.card_image_of_injOn h2]

theorem selOf_eq_of_sub {σ σ' : Finset κ} (hσ : σ ∈ selOf J s Q) (hσ' : σ' ∈ selOf J s Q)
    (h : σ' ⊆ σ) : σ' = σ :=
  Finset.eq_of_subset_of_card_le h (by rw [selOf_card hσ, selOf_card hσ'])

/-! ### The form on the effective slots of a family -/

/-- The multilinear form on the effective slots of the family `e`. -/
def Xof (J : κ → Finset (Fin d)) (s : Finset κ) (Q : Finset (Finset (Fin d)))
    (e : Finset κ → (∀ i, G i) → ZMod p) (x' : ∀ i', EG p G κ Q (rest Q) i') : ZMod p :=
  ∑ σ ∈ selOf J s Q, mon J σ x' * e σ (Psi x')

theorem Xof_Phi {e : Finset κ → (∀ i, G i) → ZMod p} {σ : Finset κ} (hσ : σ ∈ selOf J s Q)
    (he : IsFormOn p (rest Q) (e σ)) (x : ∀ i, G i) :
    Xof J s Q e (Phi p Q (rest Q) J σ x) = e σ x := by
  unfold Xof
  rw [Finset.sum_eq_single σ]
  · rw [mon_Phi (selOf_mem_Q hσ), if_pos (Finset.Subset.refl _), one_mul,
      form_Psi_Phi he (Finset.Subset.refl _)]
  · intro σ' hσ' hne
    rw [mon_Phi (selOf_mem_Q hσ'), if_neg (fun h => hne (selOf_eq_of_sub hσ hσ' h)), zero_mul]
  · intro h
    exact absurd hσ h

theorem pr_Xof {e : Finset κ → (∀ i, G i) → ZMod p} {n : ℕ}
    (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
    (β γ : Fin n → Finset κ → (∀ i, G i) → ZMod p)
    (h : ∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
      ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
      (∀ σ, IsFormOn p (D₁ b) (β b σ)) ∧ ∀ σ, IsFormOn p (rest Q \ D₁ b) (γ b σ))
    (hε : ∀ σ ∈ selOf J s Q, ∀ x,
      e σ x = ∑ b, β b (σ.filter fun k => J k ∈ Q₁ b) x *
        γ b (σ.filter fun k => J k ∉ Q₁ b) x) :
    PartitionRankLE p (Xof J s Q e) n := by
  classical
  refine ⟨n, le_rfl, fun b => vS Q (rest Q) (Q₁ b) ∪ upS Q (rest Q) (D₁ b),
    fun b x' => ∑ σ₁ ∈ selOf J s (Q₁ b), mon J σ₁ x' * β b σ₁ (Psi x'),
    fun b x' => ∑ σ₂ ∈ selOf J s (Q \ Q₁ b), mon J σ₂ x' * γ b σ₂ (Psi x'),
    fun b => ⟨?_, ?_, ?_, ?_⟩, fun x' => ?_⟩
  · rcases (h b).2.2.1 with ⟨A, hA⟩ | ⟨i, hi⟩
    · exact ⟨Sum.inl ⟨A, (h b).1 hA⟩, Finset.mem_union_left _ (mem_vS_inl.2 hA)⟩
    · exact ⟨Sum.inr ⟨i, (h b).2.1 hi⟩, Finset.mem_union_right _ (mem_upS_inr.2 hi)⟩
  · rw [← compl_eff]
    rcases (h b).2.2.2.1 with ⟨A, hA⟩ | ⟨i, hi⟩
    · exact ⟨Sum.inl ⟨A, (Finset.mem_sdiff.1 hA).1⟩, Finset.mem_union_left _ (mem_vS_inl.2 hA)⟩
    · exact ⟨Sum.inr ⟨i, (Finset.mem_sdiff.1 hi).1⟩,
        Finset.mem_union_right _ (mem_upS_inr.2 hi)⟩
  · refine fo_sum _ _ fun σ₁ hσ₁ => ?_
    obtain ⟨-, h2, h3⟩ := mem_selOf.1 hσ₁
    exact fo_mul (disj_v_up _ _ _) rfl (fo_mon h2 h3 (h b).1)
      (fo_up ((h b).2.2.2.2.1 σ₁) (h b).2.1)
  · refine fo_sum _ _ fun σ₂ hσ₂ => ?_
    obtain ⟨-, h2, h3⟩ := mem_selOf.1 hσ₂
    exact fo_mul (disj_v_up _ _ _) compl_eff (fo_mon h2 h3 Finset.sdiff_subset)
      (fo_up ((h b).2.2.2.2.2 σ₂) Finset.sdiff_subset)
  · unfold Xof
    have h1 : ∀ σ ∈ selOf J s Q, mon J σ x' * e σ (Psi x') =
        ∑ b, (mon J (σ.filter fun k => J k ∈ Q₁ b) x' *
            β b (σ.filter fun k => J k ∈ Q₁ b) (Psi x')) *
          (mon J (σ.filter fun k => J k ∉ Q₁ b) x' *
            γ b (σ.filter fun k => J k ∉ Q₁ b) (Psi x')) := by
      intro σ hσ
      rw [hε σ hσ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hm : mon J σ x' = mon J (σ.filter fun k => J k ∈ Q₁ b) x' *
          mon J (σ.filter fun k => J k ∉ Q₁ b) x' :=
        (Finset.prod_filter_mul_prod_filter_not σ (fun k => J k ∈ Q₁ b) _).symm
      rw [hm]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 := sum_selOf_union J s (Finset.disjoint_sdiff (s := Q₁ b) (t := Q))
      (fun σ₁ => mon J σ₁ x' * β b σ₁ (Psi x')) (fun σ₂ => mon J σ₂ x' * γ b σ₂ (Psi x'))
    rw [Finset.union_sdiff_of_subset (h b).1] at h2
    exact h2

theorem idl_Xof (hg : ∀ k, IsFormOn p (J k) (g k)) {e : Finset κ → (∀ i, G i) → ZMod p}
    (he : ∀ σ ∈ selOf J s Q, e σ ∈ Idl J g Finset.univ (rest Q) (tb p G)) :
    Xof J s Q e ∈ Idl (fun k => upS Q (rest Q) (J k))
      (fun k (x' : ∀ i', EG p G κ Q (rest Q) i') => g k (Psi x'))
      (Finset.univ.filter fun k => J k ⊆ rest Q) Finset.univ
      (tb p (EG p G κ Q (rest Q))) := by
  classical
  have hex : ∀ σ, ∃ ψ : κ → (∀ i, G i) → ZMod p, σ ∈ selOf J s Q →
      ((∀ k, J k ⊆ rest Q → IsFormOn p (rest Q \ J k) (ψ k)) ∧
        ∀ x, e σ x = ∑ k ∈ Finset.univ.filter (fun k => J k ⊆ rest Q), g k x * ψ k x) := by
    intro σ
    by_cases hσ : σ ∈ selOf J s Q
    · obtain ⟨ψ, h1, h2⟩ := he σ hσ
      exact ⟨ψ, fun _ => ⟨fun k hk => h1 k (Finset.mem_univ k) hk,
        fun x => h2 x (onS_top _ _)⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hσ⟩
  choose ψ hψ using hex
  refine idl_of_finset (Finset.univ.filter fun k => J k ⊆ rest Q) id
    (fun k x' => ∑ σ ∈ selOf J s Q, mon J σ x' * ψ σ k (Psi x')) (fun k hk => ?_)
    (fun x' _ => ?_)
  · have hkR : J k ⊆ rest Q := (Finset.mem_filter.1 hk).2
    refine ⟨hk, Finset.subset_univ _, fo_sum _ _ fun σ hσ => ?_⟩
    obtain ⟨-, h2, h3⟩ := mem_selOf.1 hσ
    exact fo_mul (disj_v_up _ _ _) (univ_sdiff_up _) (fo_mon h2 h3 (Finset.Subset.refl _))
      (fo_up ((hψ σ hσ).1 k hkR) Finset.sdiff_subset)
  · unfold Xof
    have h1 : ∀ σ ∈ selOf J s Q, mon J σ x' * e σ (Psi x') =
        ∑ k ∈ Finset.univ.filter (fun k => J k ⊆ rest Q),
          g k (Psi x') * (mon J σ x' * ψ σ k (Psi x')) := by
      intro σ hσ
      rw [(hψ σ hσ).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [id]
    rw [Finset.mul_sum]

/-- The slopes of the list `𝔖_Q` on the effective slots ([G, Lemma 3.2(a)]). -/
theorem slope_eff (hg : ∀ k, IsFormOn p (J k) (g k)) (h2 : ∀ k, 2 ≤ (J k).card) {L : ℝ}
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (A' : Finset (ES Q (rest Q))) :
    Slope (fun k => upS Q (rest Q) (J k))
      (fun k (x' : ∀ i', EG p G κ Q (rest Q) i') => g k (Psi x'))
      (Finset.univ.filter fun k => J k ⊆ rest Q) A' (tb p (EG p G κ Q (rest Q))) L := by
  classical
  intro W hW hpos
  have hWne : W ≠ ⊥ := by
    rintro rfl
    simp at hpos
  obtain ⟨c₀, hc₀, hc₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hk₀ : ∃ k₀, c₀ k₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hc₀ne (funext hcon)
  obtain ⟨k₀, hk₀⟩ := hk₀
  have hk₀' : k₀ ∈ (Finset.univ.filter fun k => J k ⊆ rest Q) ∧
      upS Q (rest Q) (J k₀) = A' := by
    by_contra hcon
    exact hk₀ (hW c₀ hc₀ k₀ hcon)
  have hk₀R : J k₀ ⊆ rest Q := (Finset.mem_filter.1 hk₀'.1).2
  have hA' : A' = upS Q (rest Q) (J k₀) := hk₀'.2.symm
  have hW' : ∀ c ∈ W, ∀ k, ¬ (k ∈ (Finset.univ : Finset κ) ∧ J k = J k₀) → c k = 0 := by
    intro c hc k hk
    by_contra hne
    have h1 : k ∈ (Finset.univ.filter fun k => J k ⊆ rest Q) ∧
        upS Q (rest Q) (J k) = A' := by
      by_contra hcon
      exact hne (hW c hc k hcon)
    apply hk
    refine ⟨Finset.mem_univ k, ?_⟩
    have h3 := congrArg dnS (h1.2.trans hA')
    rwa [dnS_upS (Finset.mem_filter.1 h1.1).2, dnS_upS hk₀R] at h3
  obtain ⟨c, hc, hr⟩ := hsl (J k₀) (h2 k₀) W hW' hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  obtain ⟨β', ε', hβ', hε', he'⟩ := hrel
  obtain ⟨ψ', hψ', hβx⟩ := hβ'
  refine ⟨fun x => β' (Phi p Q (rest Q) J ∅ x), fun x => ε' (Phi p Q (rest Q) J ∅ x), ?_, ?_,
    fun x _ => ?_⟩
  · refine idl_of_finset
      (((Finset.univ.filter fun k => J k ⊆ rest Q).filter
        fun k => upS Q (rest Q) (J k) ⊂ A').filter fun k => upS Q (rest Q) (J k) ⊆ A') id
      (fun k x => ψ' k (Phi p Q (rest Q) J ∅ x)) (fun k hk => ?_) (fun x _ => ?_)
    · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk3, hk4⟩ := Finset.mem_filter.1 hk1
      have hkR : J k ⊆ rest Q := (Finset.mem_filter.1 hk3).2
      have hsub : J k ⊆ J k₀ := by
        have h3 : dnS (upS Q (rest Q) (J k)) ⊆ dnS A' := by
          intro i hi
          obtain ⟨h, hi'⟩ := mem_dnS.1 hi
          exact mem_dnS.2 ⟨h, hk2 hi'⟩
        rwa [dnS_upS hkR, hA', dnS_upS hk₀R] at h3
      have hne : J k ≠ J k₀ := by
        intro h
        apply hk4.ne
        rw [hA', h]
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ k, Finset.ssubset_iff_subset_ne.2
        ⟨hsub, hne⟩⟩, hsub, ?_⟩
      have h4 := fo_down (J := J) (hψ' k hk1 hk2) ∅
      rw [dnS_sdiff, hA', dnS_upS hk₀R, dnS_upS hkR] at h4
      exact h4
    · beta_reduce
      rw [hβx _ (onS_top _ _)]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk3, hk4⟩ := Finset.mem_filter.1 hk1
      have hkR : J k ⊆ rest Q := (Finset.mem_filter.1 hk3).2
      simp only [id]
      rw [form_Psi_Phi (hg k) hkR]
  · obtain ⟨r', hr', S, β, γ, hS, hx⟩ := hε'
    refine ⟨r', hr', fun j => dnS (S j), fun j x => β j (Phi p Q (rest Q) J ∅ x),
      fun j x => γ j (Phi p Q (rest Q) J ∅ x),
      fun j => ⟨?_, ?_, ?_, fo_down (hS j).2.2.2.1 ∅, ?_⟩, fun x => hx _⟩
    · intro i hi
      obtain ⟨h, hi'⟩ := mem_dnS.1 hi
      have h1 := (hS j).1 hi'
      rw [hA'] at h1
      exact mem_upS_inr.1 h1
    · obtain ⟨i', hi'⟩ := (hS j).2.1
      have h1 := (hS j).1 hi'
      rw [hA'] at h1
      cases i' with
      | inl A => exact absurd h1 (not_mem_upS_inl A)
      | inr i => exact ⟨i.1, mem_dnS.2 ⟨i.2, hi'⟩⟩
    · obtain ⟨i', hi'⟩ := (hS j).2.2.1
      obtain ⟨hi'1, hi'2⟩ := Finset.mem_sdiff.1 hi'
      rw [hA'] at hi'1
      cases i' with
      | inl A => exact absurd hi'1 (not_mem_upS_inl A)
      | inr i =>
        refine ⟨i.1, Finset.mem_sdiff.2 ⟨mem_upS_inr.1 hi'1, fun h3 => ?_⟩⟩
        obtain ⟨_, h4⟩ := mem_dnS.1 h3
        exact hi'2 h4
    · have h4 := fo_down (J := J) (hS j).2.2.2.2 ∅
      rw [dnS_sdiff, hA', dnS_upS hk₀R] at h4
      exact h4
  · have h1 := he' (Phi p Q (rest Q) J ∅ x) (onS_top _ _)
    beta_reduce at h1
    rw [← h1]
    beta_reduce
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k => J k ⊆ rest Q))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [form_Psi_Phi (hg k) (Finset.mem_filter.1 hk).2]
    · intro k _ hk
      have : c k = 0 := by
        by_contra hne
        have h1 : k ∈ (Finset.univ.filter fun k => J k ⊆ rest Q) ∧
            upS Q (rest Q) (J k) = A' := by
          by_contra hcon
          exact hne (hW c hc k hcon)
        exact hk h1.1
      rw [this, zero_mul]

end Eff

end RestrictedKAP.PIT.Gen.SyzBox
