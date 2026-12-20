module

public import RestrictedKAP.PIT.GenCoreCapT

/-!
# `CoreStmt`: capture in the internal language from `CapAdjoin`

`capI_of_capAdjoin` : `CapAdjoin.CapAdjoin p q L C` (the adjoining form of the relative capture at
arity `q`, on the slots `Fin q` and whole spaces; `CapAdjoin.lean`) gives `CapI p ι q L C` for
every type of slots `ι`: capture at a support `A` of size `q`, on a box `K` (the transport of
[G, Remark 2.3(f)]: the `q` slots of `A` with the spaces `K i`).  The new unary factors of
`CapAdjoin` cut the sub-box `K'`; the other new factors are the new forms.

`capI_of_stmt` : the same from `CapAdjoinStmt p q`, with existential constants.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_ker cdim_inf_self')

set_option maxHeartbeats 3200000 in
/-- **Capture on a support of size `q` from the adjoining form at arity `q`.** -/
theorem capI_of_capAdjoin {p q : ℕ} [Fact p.Prime] {L C : ℝ}
    (h : CapAdjoin.CapAdjoin p q L C) (ι : Type) [DecidableEq ι] : CapI p ι q L C := by
  classical
  intro G _ _ _ θ _ J g S K A hA hg hsz hsl t f r hf hrel
  obtain ⟨π, hπ⟩ := exists_proj K
  -- the slots
  set eqv : ↥A ≃ Fin q := A.equivFinOfCardEq hA with heqv
  set e : Fin q → ι := fun a => (eqv.symm a).1 with he_def
  have he : Function.Injective e := fun a b hab => eqv.symm.injective (Subtype.ext hab)
  have heA : ∀ a, e a ∈ A := fun a => (eqv.symm a).2
  have hAe : ∀ i ∈ A, ∃ a, e a = i := fun i hi => ⟨eqv ⟨i, hi⟩, by simp [he_def]⟩
  have himg : ∀ I : Finset (Fin q), I.image e ⊆ A := fun I i hi => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi
    exact heA a
  letI : ∀ a, Fintype (K (e a)) := fun a => Fintype.ofFinite _
  -- the old list on the `q` slots
  set S₀ : Finset θ := S.filter fun k => J k ⊂ A with hS₀
  set m₀ : ℕ := S₀.card with hm₀
  set enum : Fin m₀ ≃ ↥S₀ := S₀.equivFin.symm with henum
  set kk : Fin m₀ → θ := fun j => (enum j).1 with hkk
  have hkS : ∀ j, kk j ∈ S ∧ J (kk j) ⊂ A := fun j => Finset.mem_filter.1 (enum j).2
  have hsumS₀ : ∀ F : θ → ZMod p, ∑ k ∈ S₀, F k = ∑ j, F (kk j) := by
    intro F
    rw [← Finset.sum_coe_sort S₀ F]
    exact (Equiv.sum_comp enum fun k : ↥S₀ => F k.1).symm
  set J₀ : Fin m₀ → Finset (Fin q) := fun j => preT e (J (kk j)) with hJ₀
  set φ₀ : Fin m₀ → (∀ a, K (e a)) → ZMod p := fun j y => g (kk j) (upT e y) with hφ₀
  have hJ₀img : ∀ j, (J₀ j).image e = J (kk j) := fun j => image_preT hAe (hkS j).2.subset
  have hJ₀card : ∀ j, (J₀ j).card = (J (kk j)).card := fun j =>
    card_preT he hAe (hkS j).2.subset
  have hup : ∀ (B : Finset ι) (y : ∀ a, K (e a)), OnS B K (upT e y) :=
    fun B y i _ => upT_mem he y i
  -- (a) proper factors
  have hP : CommonFactors.ProperFactors p J₀ φ₀ := by
    intro j
    refine ⟨Finset.card_pos.1 (by rw [hJ₀card]; have := hsz _ (hkS j).1; omega), ?_,
      fo_pull he (hg _ (hkS j).1)⟩
    have h1 : J₀ j ⊂ Finset.univ := by
      rw [← preT_univ (e := e) (A := A) heA]
      exact preT_ssubset he hAe (Finset.Subset.refl _) (hkS j).2
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact h1.ne
  -- (b) no unaries
  have hU : CommonFactors.UnaryIndependent p J₀ φ₀ := by
    intro a c hc _ j
    by_contra hne
    have h1 := hJ₀card j
    rw [hc j hne, Finset.card_singleton] at h1
    have := hsz _ (hkS j).1
    omega
  -- extension of labels by zero
  set ext0 : (Fin m₀ → ZMod p) →ₗ[ZMod p] (θ → ZMod p) := LinearMap.pi fun k =>
    if hk : k ∈ S₀ then LinearMap.proj (enum.symm ⟨k, hk⟩) else 0 with hext0
  have hext0k : ∀ c j, ext0 c (kk j) = c j := by
    intro c j
    simp only [hext0, LinearMap.pi_apply]
    rw [dif_pos (enum j).2]
    simp [hkk]
  have hext0out : ∀ c k, k ∉ S₀ → ext0 c k = 0 := by
    intro c k hk
    simp only [hext0, LinearMap.pi_apply]
    rw [dif_neg hk]
    rfl
  have hext0inj : Function.Injective ext0 := by
    intro c c' hcc
    funext j
    rw [← hext0k c j, ← hext0k c' j, hcc]
  have hlab : ∀ (c : Fin m₀ → ZMod p) (x : ∀ i, G i),
      ∑ k ∈ S, ext0 c k * g k x = ∑ j, c j * g (kk j) x := by
    intro c x
    rw [← Finset.sum_subset (Finset.filter_subset _ _ : S₀ ⊆ S)
      (fun k _ hk => by rw [hext0out c k hk, zero_mul]), hsumS₀]
    exact Finset.sum_congr rfl fun j _ => by rw [hext0k]
  -- (c) slopes
  have hsl' : ∀ I : Finset (Fin q), 2 ≤ I.card → I ⊂ Finset.univ →
      CommonFactors.HasSlope p J₀ φ₀ I L := by
    intro I hI2 hIu W' hW' hpos
    set A' : Finset ι := I.image e with hA'
    have hA'A : A' ⊂ A := by
      refine ⟨himg I, fun hsub => hIu.2 fun a _ => ?_⟩
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (hsub (heA a))
      exact he hab ▸ hb
    have hA'card : 2 ≤ A'.card := by rw [hA', Finset.card_image_of_injective _ he]; exact hI2
    have hA'e : ∀ i ∈ A', ∃ a, e a = i := fun i hi => hAe i (hA'A.1 hi)
    have hJA' : ∀ j, J₀ j = I → J (kk j) = A' := fun j hj => by rw [← hJ₀img j, hj]
    set W : Submodule (ZMod p) (θ → ZMod p) := W'.map ext0 with hW
    have hfr : finrank (ZMod p) W = finrank (ZMod p) W' :=
      (Submodule.equivMapOfInjective ext0 hext0inj W').finrank_eq.symm
    have hWA : ∀ c ∈ W, ∀ k, ¬ (k ∈ S ∧ J k = A') → c k = 0 := by
      intro c hc k hk
      obtain ⟨c', hc', rfl⟩ := Submodule.mem_map.1 hc
      by_cases hkS₀ : k ∈ S₀
      · have hkj : kk (enum.symm ⟨k, hkS₀⟩) = k := by simp [hkk]
        rw [← hkj, hext0k]
        by_contra hne
        exact hk ⟨(Finset.mem_filter.1 hkS₀).1, by
          have := hJA' _ (hW' c' hc' _ hne)
          rwa [hkj] at this⟩
      · exact hext0out c' k hkS₀
    obtain ⟨c, hc, hr⟩ := hsl A' hA'A hA'card W hWA (by rw [hfr]; exact hpos)
    obtain ⟨c', hc', rfl⟩ := Submodule.mem_map.1 hc
    refine ⟨c', hc', fun k hk hrr => ?_⟩
    have hlt := hr k ?_
    · rw [hfr] at hlt
      linarith
    obtain ⟨E', ⟨k', hk', Sp, β, γ, hprod, hE'⟩, ψ', hψ', hid⟩ := hrr
    have hfilt : ∀ j ∈ (Finset.univ.filter fun j => J₀ j ⊂ I),
        J (kk j) ⊂ A' := by
      intro j hj
      have h1 : J₀ j ⊂ I := (Finset.mem_filter.1 hj).2
      rw [← hJ₀img j, hA']
      refine ⟨Finset.image_subset_image h1.1, fun hsub => h1.2 fun a ha => ?_⟩
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem e ha))
      exact he hab ▸ hb
    refine ⟨fun x => ∑ j ∈ (Finset.univ.filter fun j => J₀ j ⊂ I),
        g (kk j) x * ψ' j (dnT π e x), fun x => E' (dnT π e x), ?_, ?_, fun x hx => ?_⟩
    · refine idl_of_finset (Finset.univ.filter fun j => J₀ j ⊂ I) kk
        (fun j x => ψ' j (dnT π e x)) (fun j hj => ?_) (fun x _ => rfl)
      refine ⟨Finset.mem_filter.2 ⟨(hkS j).1, hfilt j hj⟩, (hfilt j hj).subset, ?_⟩
      have h1 := fo_push he π (hψ' j hj)
      rwa [Finset.image_sdiff _ _ he, hJ₀img j] at h1
    · refine ⟨k', hk', fun s => (Sp s).image e, fun s x => β s (dnT π e x),
        fun s x => γ s (dnT π e x), fun s => ?_, fun x => hE' _⟩
      obtain ⟨h1, h2, h3, h4⟩ := hprod s
      refine ⟨Finset.image_subset_image h2.1, h1.image e, ?_, fo_push he π h3, ?_⟩
      · rw [← Finset.image_sdiff _ _ he]
        refine Finset.Nonempty.image ?_ e
        rw [Finset.sdiff_nonempty]
        exact h2.2
      · have h5 := fo_push he π h4
        rwa [Finset.image_sdiff _ _ he] at h5
    · have h1 := hid (dnT π e x)
      beta_reduce at h1
      have h2 : ∀ j, c' j * φ₀ j (dnT π e x) = c' j * g (kk j) x := by
        intro j
        by_cases hj : c' j = 0
        · rw [hj, zero_mul, zero_mul]
        · congr 1
          refine eval_upT_dnT he hπ (hg _ (hkS j).1) (fun i hi => hAe i ((hkS j).2.1 hi)) x ?_
          rw [hJA' j (hW' c' hc' j hj)]
          exact hx
      have h3 : ∀ j ∈ (Finset.univ.filter fun j => J₀ j ⊂ I),
          φ₀ j (dnT π e x) * ψ' j (dnT π e x) = g (kk j) x * ψ' j (dnT π e x) := by
        intro j hj
        congr 1
        exact eval_upT_dnT he hπ (hg _ (hkS j).1) (fun i hi => hAe i ((hkS j).2.1 hi)) x
          (hx.mono (hfilt j hj).subset fun _ => le_rfl)
      rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_congr rfl h3] at h1
      beta_reduce
      rw [hlab, ← h1]
      ring
  -- (d) the pencil
  set T : (Fin t → ZMod p) → (∀ a, K (e a)) → ZMod p := fun a y =>
    ∑ s, a s * f s (upT e y) with hT
  have hTp : CommonFactors.IsTensorPencil p T := by
    refine ⟨fun a b y => ?_, fun a => ?_⟩
    · simp only [hT, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · have h1 : IsFormOn p (preT e A) (fun y : ∀ a, K (e a) => ∑ s, a s * f s (upT e y)) :=
        fo_sum _ _ fun s _ => fo_smul (a s) (fo_pull he (hf s))
      rwa [preT_univ heA] at h1
  -- (e) relative ranks
  have hrel' : ∀ a, CommonFactors.RelRankLE p J₀ φ₀ (T a) r := by
    intro a
    obtain ⟨β, ε, ⟨ψ, hψ, hβ⟩, ⟨r', hr', Sp, b1, b2, hprod, hε⟩, hx⟩ := hrel a
    refine ⟨fun y => ε (upT e y), ⟨r', hr', fun s => preT e (Sp s), fun s y => b1 s (upT e y),
      fun s y => b2 s (upT e y), fun s => ?_, fun y => hε _⟩,
      fun j y => ψ (kk j) (upT e y), fun j _ => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hprod s
      refine ⟨?_, ?_, fo_pull he h4, ?_⟩
      · obtain ⟨i, hi⟩ := h2
        obtain ⟨a', rfl⟩ := hAe i (h1 hi)
        exact ⟨a', mem_preT.2 hi⟩
      · rw [← preT_univ (e := e) (A := A) heA]
        refine preT_ssubset he hAe (Finset.Subset.refl _) ⟨h1, fun hsub => ?_⟩
        obtain ⟨i, hi⟩ := h3
        exact (Finset.mem_sdiff.1 hi).2 (hsub (Finset.mem_sdiff.1 hi).1)
      · have h6 := fo_pull (K := K) he h5
        rwa [preT_sdiff, preT_univ heA] at h6
    · have h1 := fo_pull (K := K) he (hψ (kk j) (enum j).2 (hkS j).2.subset)
      rwa [preT_sdiff, preT_univ heA] at h1
    · have h1 := hx (upT e y) (hup A y)
      have h2 := hβ (upT e y) (hup A y)
      have h3 : (S.filter fun k => J k ⊂ A).filter (fun k => J k ⊆ A) = S₀ := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun k _ => ⟨fun h' => h'.1, fun h' => ⟨h', h'.subset⟩⟩
      rw [h3, hsumS₀] at h2
      beta_reduce at h1 ⊢
      show T a y - ε (upT e y) = _
      rw [show T a y = ∑ s, a s * f s (upT e y) from rfl, h1, h2]
      ring
  -- capture
  obtain ⟨m₁, J₁, φ₁, hm₁, hP₁, hcap⟩ := h (fun a => K (e a)) (Fin t → ZMod p) T hTp m₀ J₀ φ₀
    hP hU hsl' r hrel'
  -- the unary new factors cut the sub-box
  set Ui : ι → Finset (Fin m₁) := fun i =>
    Finset.univ.filter fun j => ∃ a, J₁ j = {a} ∧ e a = i with hUi
  have hUform : ∀ i (j : ↥(Ui i)), IsFormOn p {i} (fun x : ∀ i, G i => φ₁ j.1 (dnT π e x)) := by
    intro i j
    obtain ⟨a, ha, rfl⟩ := (Finset.mem_filter.1 j.2).2
    have h1 := fo_push he π (hP₁ j.1).2.2
    rwa [ha, Finset.image_singleton] at h1
  set μ : ∀ i, G i →ₗ[ZMod p] (↥(Ui i) → ZMod p) := fun i =>
    LinearMap.pi fun j => slotL (hUform i j) with hμ
  set K' : Bx p G := fun i => K i ⊓ LinearMap.ker (μ i) with hK'
  have hK'K : ∀ i, K' i ≤ K i := fun i => inf_le_left
  have hUdisj : ∀ i i', i ≠ i' → Disjoint (Ui i) (Ui i') := by
    intro i i' hii
    rw [Finset.disjoint_left]
    intro j h1 h2
    obtain ⟨a, ha, rfl⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨a', ha', rfl⟩ := (Finset.mem_filter.1 h2).2
    rw [ha] at ha'
    exact hii (congrArg e (Finset.singleton_injective ha'))
  have hcd : ∀ i, cdim (K i) (K' i) ≤ (Ui i).card := by
    intro i
    rw [hK', cdim_inf_self', cdim_ker]
    have h1 := Submodule.finrank_le ((K i).map (μ i))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    exact h1
  -- the other new factors
  set P2 : Fin m₁ → Prop := fun j => 2 ≤ (J₁ j).card with hP2
  set m : ℕ := Fintype.card {j // P2 j} with hm
  set en : Fin m ≃ {j // P2 j} := (Fintype.equivFin _).symm with hen
  set Jm : Fin m → Finset ι := fun s => (J₁ (en s).1).image e with hJm
  set gm : Fin m → (∀ i, G i) → ZMod p := fun s x => φ₁ (en s).1 (dnT π e x) with hgm
  have hJmA : ∀ s, Jm s ⊂ A := by
    intro s
    refine ⟨himg _, fun hsub => ?_⟩
    obtain ⟨a, ha⟩ := (hP₁ (en s).1).2.1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (hsub (heA a))
    exact Finset.mem_compl.1 ha (he hab ▸ hb)
  have hcompl : ∀ B' : Finset (Fin q), (B'ᶜ).image e = A \ B'.image e := by
    intro B'
    rw [Finset.compl_eq_univ_sdiff, Finset.image_sdiff _ _ he]
    congr 1
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ heA a, fun hi => hAe i hi⟩
  refine ⟨K', m, Jm, gm, hK'K, fun i hi => ?_, fun s => ⟨hJmA s, ?_, fo_push he π
    (hP₁ (en s).1).2.2⟩, ?_, fun s => ?_⟩
  · -- outside `A`
    have hemp : IsEmpty ↥(Ui i) := by
      refine ⟨fun j => ?_⟩
      obtain ⟨a, _, rfl⟩ := (Finset.mem_filter.1 j.2).2
      exact hi (heA a)
    refine le_antisymm (hK'K i) fun v hv => ⟨hv, ?_⟩
    exact LinearMap.mem_ker.2 (funext fun j => (hemp.false j).elim)
  · rw [hJm, Finset.card_image_of_injective _ he]
    exact (en s).2
  · -- the count
    have h1 : ∑ i ∈ A, cdim (K i) (K' i) ≤ ∑ i ∈ A, (Ui i).card :=
      Finset.sum_le_sum fun i _ => hcd i
    have h2 : ∑ i ∈ A, (Ui i).card = (A.biUnion Ui).card :=
      (Finset.card_biUnion fun i _ i' _ hii => hUdisj i i' hii).symm
    have h3 : A.biUnion Ui ⊆ Finset.univ.filter fun j => ¬ P2 j := by
      intro j hj
      obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.1 hj
      obtain ⟨a, ha, _⟩ := (Finset.mem_filter.1 hji).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [hP2, ha, Finset.card_singleton]
      omega
    have h4 : m = (Finset.univ.filter fun j => P2 j).card := Fintype.card_subtype _
    have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m₁)))
      (fun j => P2 j)
    rw [Finset.card_univ, Fintype.card_fin] at h5
    have h6 := Finset.card_le_card h3
    have h7 : ∑ i ∈ A, cdim (K i) (K' i) + m ≤ m₁ := by omega
    have h8 : ((∑ i ∈ A, cdim (K i) (K' i) : ℕ) : ℝ) + (m : ℝ) ≤ (m₁ : ℝ) := by
      exact_mod_cast h7
    linarith
  · -- the ideal
    obtain ⟨Ψ, hΨ, hTid⟩ := hcap (Pi.single s 1)
    have hTs : ∀ y, T (Pi.single s 1) y = f s (upT e y) := by
      intro y
      simp only [hT]
      rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [Pi.single_eq_of_ne hs', zero_mul])
        (fun h' => absurd (Finset.mem_univ _) h'), Pi.single_eq_same, one_mul]
    refine idl_of_finset (θ := Fin m₀ ⊕ Fin m) Finset.univ
      (Sum.elim (fun j => Sum.inl (kk j)) (fun s' => Sum.inr s'))
      (Sum.elim (fun j x => Ψ (Fin.castAdd m₁ j) (dnT π e x))
        (fun s' x => Ψ (Fin.natAdd m₀ (en s').1) (dnT π e x))) (fun u _ => ?_) (fun x hx => ?_)
    · rcases u with j | s'
      · refine ⟨Finset.inl_mem_disjSum.2 (enum j).2, (hkS j).2.subset, ?_⟩
        have h1 := fo_push he π (hΨ (Fin.castAdd m₁ j))
        rw [Fin.append_left, hcompl, hJ₀img] at h1
        exact h1
      · refine ⟨Finset.inr_mem_disjSum.2 (Finset.mem_univ _), (hJmA s').subset, ?_⟩
        have h1 := fo_push he π (hΨ (Fin.natAdd m₀ (en s').1))
        rw [Fin.append_right, hcompl] at h1
        exact h1
    · have hxK : OnS A K x := fun i hi => hK'K i (hx i hi)
      have h1 : f s x = T (Pi.single s 1) (dnT π e x) := by
        rw [hTs]
        exact (eval_upT_dnT he hπ (hf s) hAe x hxK).symm
      rw [h1, hTid, Fin.sum_univ_add, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.append_left]
        show g (kk j) (upT e (dnT π e x)) * _ = g (kk j) x * _
        rw [eval_upT_dnT he hπ (hg _ (hkS j).1) (fun i hi => hAe i ((hkS j).2.1 hi)) x
          (hxK.mono (hkS j).2.subset fun _ => le_rfl)]
        rfl
      · have h2 : ∀ j, ¬ P2 j → φ₁ j (dnT π e x) = 0 := by
          intro j hj
          have h3 : (J₁ j).card = 1 := by
            have := Finset.card_pos.2 (hP₁ j).1
            simp only [hP2] at hj
            omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h3
          have hjU : j ∈ Ui (e a) := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, rfl⟩
          have h4 : μ (e a) (x (e a)) = 0 := (hx (e a) (heA a)).2
          have h5 := congrFun h4 ⟨j, hjU⟩
          simp only [hμ, LinearMap.pi_apply, Pi.zero_apply] at h5
          rw [slotL_eq] at h5
          exact h5
        have h3 : ∑ j : Fin m₁, Fin.append φ₀ φ₁ (Fin.natAdd m₀ j) (dnT π e x) *
            Ψ (Fin.natAdd m₀ j) (dnT π e x) =
            ∑ j ∈ Finset.univ.filter (fun j => P2 j), φ₁ j (dnT π e x) *
              Ψ (Fin.natAdd m₀ j) (dnT π e x) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.append_right]
          by_cases hj : P2 j
          · rw [if_pos hj]
          · rw [if_neg hj, h2 j hj, zero_mul]
        rw [h3, Finset.sum_subtype (Finset.univ.filter fun j => P2 j) (p := P2)
          (fun j => by simp)]
        exact (Equiv.sum_comp en fun j : {j // P2 j} => φ₁ j.1 (dnT π e x) *
          Ψ (Fin.natAdd m₀ j.1) (dnT π e x)).symm

/-- Capture in the internal language from `CapAdjoinStmt p q`. -/
theorem capI_of_stmt {p q : ℕ} [Fact p.Prime] (h : CapAdjoin.CapAdjoinStmt p q) :
    ∃ L C : ℝ, 0 < C ∧ ∀ (ι : Type) [DecidableEq ι], CapI p ι q L C := by
  obtain ⟨L, C, hC, h⟩ := h
  exact ⟨L, C, hC, fun ι _ => capI_of_capAdjoin h ι⟩

end RestrictedKAP.PIT.Gen14
