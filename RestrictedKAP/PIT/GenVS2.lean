module

public import RestrictedKAP.PIT.GenVS1

/-!
# The virtual slots of [R, §4]: the list `𝔅_Q` on the effective slots; substitution

Reference: [R] = `thm14_reinsertion.tex`, §4 (Definition 4.1, Lemma 4.2, Lemma 4.3 (S1), (S2)).

The effective slots of a pattern `Q` are those of `GenSyzBoxEff.lean` (`ES Q (rest Q)`, virtual
slot spaces `κ → 𝔽_p`).  The list `𝔅_Q` is `(JE Q J, gE p Q g, SE Q J)`: the generators with
support in `R_Q = rest Q`, as forms on the effective slots.

* `card_upS`, `unInd_eff`, `slope_eff'` : **[R, Lemma 4.2(a)]** for lists with unaries.
* `idl_Xof'`, `idl_dn` : **[R, Lemma 4.2(c)]** in coordinates (both directions).
* `Xof_sub_mul`, `fo_Xof` : the form on the effective slots of a family.
* `sub_tp` : **[R, Lemma 4.3 (S1), (S2)]**: the substitution of a product of two forms on
  complementary effective slots is a product of two forms on complementary real slots.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Eff

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {Q : Finset (Finset (Fin d))} {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p}
  {s : Finset κ}

/-- The supports of `𝔅_Q` on the effective slots. -/
abbrev JE (Q : Finset (Finset (Fin d))) (J : κ → Finset (Fin d)) : κ → Finset (ES Q (rest Q)) :=
  fun k => upS Q (rest Q) (J k)

/-- The forms of `𝔅_Q` on the effective slots. -/
abbrev gE (p : ℕ) (Q : Finset (Finset (Fin d))) (g : κ → (∀ i, G i) → ZMod p) :
    κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p :=
  fun k x' => g k (Psi x')

/-- The active set of `𝔅_Q`: the generators with support in `R_Q`. -/
abbrev SE (Q : Finset (Finset (Fin d))) (J : κ → Finset (Fin d)) : Finset κ :=
  Finset.univ.filter fun k => J k ⊆ rest Q

theorem card_upS {R D : Finset (Fin d)} (hD : D ⊆ R) : (upS Q R D).card = D.card := by
  have e : upS Q R D = (D.subtype (· ∈ R)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext i'
    cases i' with
    | inl A => simp [not_mem_upS_inl]
    | inr i => simp [mem_upS_inr]
  rw [e, Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem (fun i hi => hD hi)]

theorem compl_upS (D : Finset (Fin d)) :
    (upS Q (rest Q) D)ᶜ = vS Q (rest Q) Q ∪ upS Q (rest Q) (rest Q \ D) := by
  rw [univ_sdiff_up, Finset.compl_eq_univ_sdiff]

theorem dnS_compl_upS {D : Finset (Fin d)} (hD : D ⊆ rest Q) :
    dnS (upS Q (rest Q) D)ᶜ = rest Q \ D := by
  rw [dnS_compl, dnS_upS hD]

/-- **[R, Lemma 4.2(a)]**: the unaries of `𝔅_Q` are independent. -/
theorem unInd_eff (hg : ∀ k, IsFormOn p (J k) (g k))
    (hU : UnInd J g Finset.univ (tb p G)) :
    UnInd (JE Q J) (gE p Q g) (SE Q J) (tb p (EG p G κ Q (rest Q))) := by
  intro i' c hc h0
  cases i' with
  | inl A =>
    intro k
    by_contra hne
    have h1 : k ∈ SE Q J ∧ JE Q J k = {Sum.inl A} := by
      by_contra hcon
      exact hne (hc k hcon)
    have h2 : (Sum.inl A : ES Q (rest Q)) ∈ JE Q J k := by
      rw [h1.2]
      exact Finset.mem_singleton_self _
    exact not_mem_upS_inl A h2
  | inr i =>
    have hcS : ∀ k, c k ≠ 0 → J k ⊆ rest Q ∧ J k = {i.1} := by
      intro k hne
      have h1 : k ∈ SE Q J ∧ JE Q J k = {Sum.inr i} := by
        by_contra hcon
        exact hne (hc k hcon)
      have hkR : J k ⊆ rest Q := (Finset.mem_filter.1 h1.1).2
      refine ⟨hkR, ?_⟩
      have h3 := congrArg dnS h1.2
      rw [dnS_upS hkR] at h3
      rw [h3]
      ext i0
      rw [mem_dnS, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h4⟩
        have := Finset.mem_singleton.1 h4
        exact congrArg Subtype.val (Sum.inr_injective this)
      · rintro rfl
        exact ⟨i.2, Finset.mem_singleton_self _⟩
    refine hU i.1 c (fun k hk => ?_) (fun x _ => ?_)
    · by_contra hne
      exact hk ⟨Finset.mem_univ k, (hcS k hne).2⟩
    · have h1 := h0 (Phi p Q (rest Q) J ∅ x) (onS_top _ _)
      rw [← h1]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (SE Q J))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        dsimp only [gE]
        rw [form_Psi_Phi (hg k) (Finset.mem_filter.1 hk).2]
      · intro k _ hk
        have : c k = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, (hcS k hne).1⟩)
        rw [this, zero_mul]

/-- **[R, Lemma 4.2(a)]**: the slopes of `𝔅_Q` on the effective slots are those of `𝔅`
(lists with unaries). -/
theorem slope_eff' (hg : ∀ k, IsFormOn p (J k) (g k)) {L : ℝ}
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (A' : Finset (ES Q (rest Q))) (hcA : 2 ≤ A'.card) :
    Slope (JE Q J) (gE p Q g) (SE Q J) A' (tb p (EG p G κ Q (rest Q))) L := by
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
  have hcard2 : 2 ≤ (J k₀).card := by
    rw [← card_upS (Q := Q) hk₀R, ← hA']
    exact hcA
  obtain ⟨c, hc, hr⟩ := hsl (J k₀) hcard2 W hW' hpos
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
      dsimp only [gE]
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
      dsimp only [gE]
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

/-- **[R, Lemma 4.2(c)]**, from coordinates: if the coordinates of a family lie in `(T)_{R_Q}`,
its form on the effective slots lies in the ideal of the generators of `T` in `𝔅_Q`. -/
theorem idl_Xof' (hg : ∀ k, IsFormOn p (J k) (g k)) {T : Finset κ}
    {e : Finset κ → (∀ i, G i) → ZMod p}
    (he : ∀ σ ∈ selOf J s Q, e σ ∈ Idl J g T (rest Q) (tb p G)) :
    Xof J s Q e ∈ Idl (JE Q J) (gE p Q g) (T.filter fun k => J k ⊆ rest Q) Finset.univ
      (tb p (EG p G κ Q (rest Q))) := by
  classical
  have hex : ∀ σ, ∃ ψ : κ → (∀ i, G i) → ZMod p, σ ∈ selOf J s Q →
      ((∀ k ∈ T, J k ⊆ rest Q → IsFormOn p (rest Q \ J k) (ψ k)) ∧
        ∀ x, e σ x = ∑ k ∈ T.filter (fun k => J k ⊆ rest Q), g k x * ψ k x) := by
    intro σ
    by_cases hσ : σ ∈ selOf J s Q
    · obtain ⟨ψ, h1, h2⟩ := he σ hσ
      exact ⟨ψ, fun _ => ⟨h1, fun x => h2 x (onS_top _ _)⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hσ⟩
  choose ψ hψ using hex
  refine idl_of_finset (T.filter fun k => J k ⊆ rest Q) id
    (fun k x' => ∑ σ ∈ selOf J s Q, mon J σ x' * ψ σ k (Psi x')) (fun k hk => ?_)
    (fun x' _ => ?_)
  · obtain ⟨hkT, hkR⟩ := Finset.mem_filter.1 hk
    refine ⟨hk, Finset.subset_univ _, fo_sum _ _ fun σ hσ => ?_⟩
    obtain ⟨-, h2, h3⟩ := mem_selOf.1 hσ
    exact fo_mul (disj_v_up _ _ _) (univ_sdiff_up _) (fo_mon h2 h3 (Finset.Subset.refl _))
      (fo_up ((hψ σ hσ).1 k hkT hkR) Finset.sdiff_subset)
  · unfold Xof
    have h1 : ∀ σ ∈ selOf J s Q, mon J σ x' * e σ (Psi x') =
        ∑ k ∈ T.filter (fun k => J k ⊆ rest Q),
          g k (Psi x') * (mon J σ x' * ψ σ k (Psi x')) := by
      intro σ hσ
      rw [(hψ σ hσ).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [id]
    rw [Finset.mul_sum]

/-- **[R, Lemma 4.2(c)]**, to coordinates: an element of the ideal of `𝔅_Q`, at the points of a
selection, lies in the ideal of `𝔅`. -/
theorem idl_dn (hg : ∀ k, IsFormOn p (J k) (g k)) {T' : Finset κ}
    (hT' : ∀ k ∈ T', J k ⊆ rest Q) {A' : Finset (ES Q (rest Q))}
    {F : (∀ i', EG p G κ Q (rest Q) i') → ZMod p}
    (hF : F ∈ Idl (JE Q J) (gE p Q g) T' A' (tb p (EG p G κ Q (rest Q)))) (τ : Finset κ) :
    (fun x => F (Phi p Q (rest Q) J τ x)) ∈ Idl J g T' (dnS A') (tb p G) := by
  classical
  obtain ⟨ψ, hψ, hx⟩ := hF
  refine idl_of_finset (T'.filter fun k => JE Q J k ⊆ A') id
    (fun k x => ψ k (Phi p Q (rest Q) J τ x)) (fun k hk => ?_) (fun x _ => ?_)
  · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have hkR := hT' k hk1
    refine ⟨hk1, (upS_sub_iff hkR _).1 hk2, ?_⟩
    have h4 := fo_down (J := J) (hψ k hk1 hk2) τ
    rw [dnS_sdiff, dnS_upS hkR] at h4
    exact h4
  · beta_reduce
    rw [hx _ (onS_top _ _)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [id]
    dsimp only [gE]
    rw [form_Psi_Phi (hg k) (hT' k (Finset.mem_filter.1 hk).1)]

theorem Xof_sub_mul (e : Finset κ → (∀ i, G i) → ZMod p) (K : Finset κ)
    (f : κ → Finset κ → (∀ i, G i) → ZMod p) (x' : ∀ i', EG p G κ Q (rest Q) i') :
    Xof J s Q (fun σ x => e σ x - ∑ k ∈ K, g k x * f k σ x) x' =
      Xof J s Q e x' - ∑ k ∈ K, g k (Psi x') * Xof J s Q (f k) x' := by
  unfold Xof
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring

theorem fo_Xof {D : Finset (Fin d)} (hD : D ⊆ rest Q) {f : Finset κ → (∀ i, G i) → ZMod p}
    (hf : ∀ σ ∈ selOf J s Q, IsFormOn p D (f σ)) :
    IsFormOn p (vS Q (rest Q) Q ∪ upS Q (rest Q) D) (Xof J s Q f) := by
  show IsFormOn p _ (fun x' => ∑ σ ∈ selOf J s Q, mon J σ x' * f σ (Psi x'))
  refine fo_sum _ _ fun σ hσ => ?_
  obtain ⟨-, h2, h3⟩ := mem_selOf.1 hσ
  exact fo_mul (disj_v_up _ _ _) rfl (fo_mon h2 h3 (Finset.Subset.refl _)) (fo_up (hf σ hσ) hD)

theorem isPat_sub {Q Q' : Finset (Finset (Fin d))} (hpat : IsPat Q) (h : Q' ⊆ Q) : IsPat Q' :=
  Set.PairwiseDisjoint.subset hpat (Finset.coe_subset.2 h)

theorem selOf_biUnion {Q : Finset (Finset (Fin d))} {σ : Finset κ} (hσ : σ ∈ selOf J s Q) :
    σ.biUnion J = Q.biUnion id := by
  rw [← (mem_selOf.1 hσ).2.2, Finset.image_biUnion]
  rfl

/-- **[R, Lemma 4.3 (S1), (S2)]**: the substitution of a product `β_k γ` of forms on complementary
effective slots (inside the complement of `I ⊆ R_Q`) is a product `β₀_k γ₀` of forms on
complementary real slots (inside `I^c`). -/
theorem sub_tp (hg : ∀ k, IsFormOn p (J k) (g k)) (hpat : IsPat Q) (hQne : ∀ A ∈ Q, A.Nonempty)
    {I : Finset (Fin d)} (hI : I ⊆ rest Q) {C : Finset (ES Q (rest Q))}
    (hC : C ⊆ (upS Q (rest Q) I)ᶜ) (hCne : C.Nonempty)
    {β : κ → (∀ i', EG p G κ Q (rest Q) i') → ZMod p}
    {γ : (∀ i', EG p G κ Q (rest Q) i') → ZMod p}
    (hβ : ∀ k, IsFormOn p ((upS Q (rest Q) I)ᶜ \ C) (β k)) (hγ : IsFormOn p C γ) :
    ∃ (C₀ : Finset (Fin d)) (β₀ : κ → (∀ i, G i) → ZMod p) (γ₀ : (∀ i, G i) → ZMod p),
      C₀.Nonempty ∧ C₀ ⊆ Iᶜ ∧ (∀ k, IsFormOn p (Iᶜ \ C₀) (β₀ k)) ∧ IsFormOn p C₀ γ₀ ∧
      ∀ k x, ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) *
          (β k (Phi p Q (rest Q) J σ x) * γ (Phi p Q (rest Q) J σ x)) = β₀ k x * γ₀ x := by
  classical
  set Q₂ := dnQ C with hQ₂
  have hQ₂Q : Q₂ ⊆ Q := dnQ_sub C
  have hrestdisj : ∀ A ∈ Q, ∀ i ∈ A, i ∉ rest Q := by
    intro A hA i hi hr
    exact (Finset.mem_sdiff.1 hr).2 (Finset.mem_biUnion.2 ⟨A, hA, hi⟩)
  have hpd : ∀ Q' : Finset (Finset (Fin d)), Q' ⊆ Q → ∀ σ ∈ selOf J s Q',
      (σ : Set κ).PairwiseDisjoint J := fun Q' hQ' σ hσ =>
    (gSel_of_selOf (isPat_sub hpat hQ') hσ).2.2
  refine ⟨dnS C ∪ Q₂.biUnion id,
    fun k x => ∑ σ₁ ∈ selOf J s (Q \ Q₂), (∏ l ∈ σ₁, g l x) * β k (Phi p Q (rest Q) J σ₁ x),
    fun x => ∑ σ₂ ∈ selOf J s Q₂, (∏ l ∈ σ₂, g l x) * γ (Phi p Q (rest Q) J σ₂ x),
    ?_, ?_, fun k => ?_, ?_, fun k x => ?_⟩
  · obtain ⟨i', hi'⟩ := hCne
    cases i' with
    | inl A =>
      have hA2 : A.1 ∈ Q₂ := mem_dnQ.2 ⟨A.2, hi'⟩
      obtain ⟨i, hi⟩ := hQne A.1 A.2
      exact ⟨i, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨A.1, hA2, hi⟩)⟩
    | inr i => exact ⟨i.1, Finset.mem_union_left _ (mem_dnS.2 ⟨i.2, hi'⟩)⟩
  · intro i hi
    rw [Finset.mem_compl]
    intro hiI
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨hR, h1⟩ := mem_dnS.1 h
      exact Finset.mem_compl.1 (hC h1) (mem_upS_inr.2 hiI)
    · obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.1 h
      exact hrestdisj A (hQ₂Q hA) i hiA (hI hiI)
  · refine fo_sum _ _ fun σ₁ hσ₁ => ?_
    have h1 := fo_prod (g := g) (K := σ₁) (fun l _ => hg l) (hpd _ Finset.sdiff_subset σ₁ hσ₁)
    rw [selOf_biUnion hσ₁] at h1
    have h2 := fo_down (J := J) (hβ k) σ₁
    rw [dnS_sdiff, dnS_compl_upS hI] at h2
    refine fo_mul ?_ ?_ h1 h2
    · rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.1 hi
      exact hrestdisj A (Finset.mem_sdiff.1 hA).1 i hiA
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).1
    · ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_biUnion, id]
      constructor
      · rintro (⟨A, hA, hiA⟩ | ⟨⟨hR, hI'⟩, hC'⟩)
        · have hAQ := hA.1
          refine ⟨fun hiI => hrestdisj A hAQ i hiA (hI hiI), ?_⟩
          rintro (h | ⟨A', hA', hiA'⟩)
          · exact hrestdisj A hAQ i hiA (dnS_sub _ h)
          · have hne : A ≠ A' := fun e => hA.2 (e ▸ hA')
            exact Finset.disjoint_left.1 (hpat (Finset.mem_coe.2 hAQ)
              (Finset.mem_coe.2 (hQ₂Q hA')) hne) hiA hiA'
        · exact ⟨hI', fun h => h.elim hC' fun ⟨A', hA', hiA'⟩ =>
            hrestdisj A' (hQ₂Q hA') i hiA' hR⟩
      · rintro ⟨hI', hn⟩
        by_cases hR : i ∈ rest Q
        · exact Or.inr ⟨⟨hR, hI'⟩, fun h => hn (Or.inl h)⟩
        · have : i ∈ Q.biUnion id := by
            by_contra hcon
            exact hR (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hcon⟩)
          obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.1 this
          exact Or.inl ⟨A, ⟨hA, fun hA2 => hn (Or.inr ⟨A, hA2, hiA⟩)⟩, hiA⟩
  · refine fo_sum _ _ fun σ₂ hσ₂ => ?_
    have h1 := fo_prod (g := g) (K := σ₂) (fun l _ => hg l) (hpd _ hQ₂Q σ₂ hσ₂)
    rw [selOf_biUnion hσ₂] at h1
    have h2 := fo_down (J := J) hγ σ₂
    refine fo_mul ?_ (Finset.union_comm _ _) h1 h2
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.1 hi
    exact hrestdisj A (hQ₂Q hA) i hiA (dnS_sub _ hi')
  · have h2 := sum_selOf_union J s (Finset.disjoint_sdiff (s := Q₂) (t := Q))
      (fun σ₂ => (∏ l ∈ σ₂, g l x) * γ (Phi p Q (rest Q) J σ₂ x))
      (fun σ₁ => (∏ l ∈ σ₁, g l x) * β k (Phi p Q (rest Q) J σ₁ x))
    rw [Finset.union_sdiff_of_subset hQ₂Q] at h2
    rw [mul_comm, ← h2]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hm : ∏ l ∈ σ, g l x = (∏ l ∈ σ.filter fun k => J k ∈ Q₂, g l x) *
        ∏ l ∈ σ.filter fun k => J k ∉ Q₂, g l x :=
      (Finset.prod_filter_mul_prod_filter_not σ (fun k => J k ∈ Q₂) _).symm
    have e1 : γ (Phi p Q (rest Q) J σ x) =
        γ (Phi p Q (rest Q) J (σ.filter fun k => J k ∈ Q₂) x) := by
      refine Phi_agree hγ (fun A hA hAC k' => ?_) x
      have hAq : A ∈ Q₂ := mem_dnQ.2 ⟨hA, hAC⟩
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hAq⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
    have e2 : β k (Phi p Q (rest Q) J σ x) =
        β k (Phi p Q (rest Q) J (σ.filter fun k => J k ∉ Q₂) x) := by
      refine Phi_agree (hβ k) (fun A hA hAC k' => ?_) x
      have hAq : A ∉ Q₂ := by
        intro h
        obtain ⟨_, h3⟩ := mem_dnQ.1 h
        exact (Finset.mem_sdiff.1 hAC).2 h3
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ hAq⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
    rw [hm, e1, e2]
    ring

end Eff

end RestrictedKAP.PIT.Gen.SyzBox
