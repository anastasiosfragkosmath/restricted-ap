module

public import RestrictedKAP.PIT.GenThm14Peel

/-!
# Theorem 1.4 at general arity: generators of degree `d - 1` ([G, Theorem 5.3])

Reference: [G] = `thm14_general.tex`, Theorem 5.3 (the general form of (B3)).

* `pr_fix` : fixing one slot of a form of partition rank `≤ w` outside the kernel of its unary
  factors in that slot gives partition rank `≤ w` on the other slots; the unary factors number at
  most `w` in total (for `d ≥ 3`).
* `step2` : Step 2 of the proof (one top support).
* `top_degree` : **[G, Theorem 5.3]**: `M_{d-2}(d, h')` for `2 ≤ h' ≤ d - 2` implies
  `M_{d-1}(d, h)` for `2 ≤ h ≤ d - 1`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_ker cdim_sub cdim_anti cdim_inf_self
  cdim_inf_self' cdim_chain)

section Aux

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ} {A : Finset ι}
  {Y : Bx p G}

theorem idl_neg {α : (∀ i, G i) → ZMod p} (h : α ∈ Idl J g S A Y) :
    (fun x => - α x) ∈ Idl J g S A Y := by
  obtain ⟨ψ, hψ, hα⟩ := h
  refine ⟨fun k x => - ψ k x, fun k hk hkA => fo_neg (hψ k hk hkA), fun x hx => ?_⟩
  beta_reduce
  rw [hα x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem exists_compl_singleton [Fintype ι] {B : Finset ι}
    (h : B.card + 1 = Fintype.card ι) : ∃ i, B = {i}ᶜ := by
  have h1 : Bᶜ.card = 1 := by
    have := Finset.card_add_card_compl B
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  exact ⟨i, by rw [← hi, compl_compl]⟩

theorem card_compl_singleton [Fintype ι] (i : ι) :
    ({i}ᶜ : Finset ι).card + 1 = Fintype.card ι := by
  have := Finset.card_add_card_compl ({i} : Finset ι)
  simp at this
  omega

/-- Dimension of the image of a subspace cut by `|κ'|` functionals. -/
theorem finrank_map_cut {E E' κ' : Type} [AddCommGroup E] [Module (ZMod p) E] [Fintype E]
    [AddCommGroup E'] [Module (ZMod p) E'] [Fintype κ'] (V : Submodule (ZMod p) E)
    (θ : E →ₗ[ZMod p] E') (ν : E →ₗ[ZMod p] (κ' → ZMod p)) :
    finrank (ZMod p) ↥(V.map θ) ≤
      finrank (ZMod p) ↥((V ⊓ LinearMap.ker ν).map θ) + Fintype.card κ' := by
  have h1 := cdim_ker V θ
  have h2 := cdim_ker (V ⊓ LinearMap.ker ν) θ
  have h3 := cdim_sub V (LinearMap.ker θ) (LinearMap.ker ν)
  have h4 : cdim V ((LinearMap.ker θ ⊓ V) ⊔ (LinearMap.ker ν ⊓ V)) ≤
      cdim V (LinearMap.ker ν ⊓ V) := cdim_anti V le_sup_right
  rw [cdim_inf_self] at h4
  have h5 := cdim_ker V ν
  have h6 : finrank (ZMod p) ↥(V.map ν) ≤ Fintype.card κ' := by
    have := Submodule.finrank_le (V.map ν)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

end Aux

section PrFix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- **Fixing a slot of a form of small partition rank** ([G, Theorem 5.3], Step 2, first item).
For `d ≥ 3` and `pr E ≤ w` there are functionals `ν i` on the slots, at most `w` in total, such
that for `y ∈ ker ν i` the form `E(y, ·)` has partition rank `≤ w` on the slots `≠ i`. -/
theorem pr_fix (hd : 3 ≤ Fintype.card ι) {E : (∀ i, G i) → ZMod p} {w : ℕ}
    (hE : PartitionRankLE p E w) :
    ∃ (κ' : ι → Type) (_ : ∀ i, Fintype (κ' i)) (ν : ∀ i, G i →ₗ[ZMod p] (κ' i → ZMod p)),
      ∑ i, Fintype.card (κ' i) ≤ w ∧
      ∀ (i : ι) (y : G i), ν i y = 0 →
        PartitionRankOnLE p {i}ᶜ (fun z => E (Function.update z i y)) w := by
  classical
  obtain ⟨w', hw', Ie, β, γ, hI, hEx⟩ := hE
  set bad : ι → Fin w' → Prop := fun i e => Ie e = {i} ∨ (Ie e)ᶜ = {i} with hbad
  have hγf : ∀ i e, bad i e → ¬ Ie e = {i} → IsFormOn p {i} (γ e) := fun i e hb hn =>
    fo_congr (hb.resolve_left hn) (hI e).2.2.2
  set ν : ∀ i, G i →ₗ[ZMod p] ({e : Fin w' // bad i e} → ZMod p) := fun i =>
    LinearMap.pi fun q => if h : Ie q.1 = {i} then slotL (fo_congr h (hI q.1).2.2.1)
      else slotL (hγf i q.1 q.2 h) with hν
  refine ⟨fun i => {e : Fin w' // bad i e}, fun i => inferInstance, ν, ?_, ?_⟩
  · -- at most one slot per product
    have h1 : ∀ i, Fintype.card {e : Fin w' // bad i e} =
        ∑ e : Fin w', if bad i e then 1 else 0 := by
      intro i
      rw [Fintype.card_subtype, Finset.card_filter]
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ e : Fin w', (∑ i : ι, if bad i e then 1 else 0) ≤ 1 := by
      intro e
      rw [← Finset.card_filter]
      refine Finset.card_le_one.2 fun i hi i' hi' => ?_
      have hi := (Finset.mem_filter.1 hi).2
      have hi' := (Finset.mem_filter.1 hi').2
      have hc := Finset.card_add_card_compl (Ie e)
      rcases hi with h | h <;> rcases hi' with h' | h'
      · exact Finset.singleton_injective (h.symm.trans h')
      · have h1 : (Ie e).card = 1 := by rw [h]; simp
        have h2 : (Ie e)ᶜ.card = 1 := by rw [h']; simp
        omega
      · have h1 : (Ie e).card = 1 := by rw [h']; simp
        have h2 : (Ie e)ᶜ.card = 1 := by rw [h]; simp
        omega
      · exact Finset.singleton_injective (h.symm.trans h')
    calc ∑ e : Fin w', ∑ i : ι, (if bad i e then 1 else 0) ≤ ∑ e : Fin w', 1 :=
          Finset.sum_le_sum fun e _ => h2 e
      _ = w' := by simp
      _ ≤ w := hw'
  · intro i y hy
    have hbadz : ∀ e, bad i e → ∀ z : ∀ i, G i,
        β e (Function.update z i y) * γ e (Function.update z i y) = 0 := by
      intro e hb z
      have h0 := congrFun hy ⟨e, hb⟩
      simp only [hν, LinearMap.pi_apply, Pi.zero_apply] at h0
      by_cases h : Ie e = {i}
      · rw [dif_pos h] at h0
        have := slotL_eq (fo_congr h (hI e).2.2.1) (Function.update z i y)
        rw [Function.update_self, h0] at this
        rw [← this, zero_mul]
      · rw [dif_neg h] at h0
        have := slotL_eq (hγf i e hb h) (Function.update z i y)
        rw [Function.update_self, h0] at this
        rw [← this, mul_zero]
    refine prOn_of_fintype (σ := {e : Fin w' // ¬ bad i e}) {i}ᶜ (fun q => Ie q.1 \ {i})
      (fun q z => β q.1 (Function.update z i y)) (fun q z => γ q.1 (Function.update z i y))
      (fun q => ?_) (fun z => ?_) ((Fintype.card_subtype_le _).trans (by simpa using hw'))
    · obtain ⟨hne, hnec, hβ, hγ⟩ := hI q.1
      have hq := q.2
      simp only [hbad, not_or] at hq
      have hset : (Ie q.1)ᶜ \ {i} = {i}ᶜ \ (Ie q.1 \ {i}) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton]
        tauto
      refine ⟨?_, ?_, ?_, fo_fix hβ i y, fo_congr hset (fo_fix hγ i y)⟩
      · intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
        simpa using hj.2
      · rw [Finset.sdiff_nonempty]
        intro hsub
        rcases Finset.subset_singleton_iff.1 hsub with h | h
        · exact hne.ne_empty h
        · exact hq.1 h
      · rw [← hset, Finset.sdiff_nonempty]
        intro hsub
        rcases Finset.subset_singleton_iff.1 hsub with h | h
        · exact hnec.ne_empty h
        · exact hq.2 h
    · beta_reduce
      rw [hEx]
      have : ∑ e : Fin w', β e (Function.update z i y) * γ e (Function.update z i y) =
          ∑ e ∈ Finset.univ.filter (fun e => ¬ bad i e),
            β e (Function.update z i y) * γ e (Function.update z i y) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hb : bad i e
        · rw [if_neg (not_not.2 hb), hbadz e hb z]
        · rw [if_pos hb]
      rw [this]
      exact Finset.sum_subtype _ (fun e => by simp) _

end PrFix

section Step2

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}

/-- **[G, Theorem 5.3], Step 2.**  For `y ∈ Y_i` such that `E(y, ·)` has partition rank `≤ w` on
the other slots, the label `θ_i(y)` at the top support `[d] ∖ {i}` has, on the box `M` of the
kernels of the `θ`, relative rank `≤ w + n`, `n` the number of tuple products of the lower
generators on `M`. -/
theorem step2 (hg : ∀ k ∈ S, IsFormOn p (J k) (g k))
    (hsz : ∀ k ∈ S, 2 ≤ (J k).card ∧ (J k).card ≤ Fintype.card ι - 1)
    {a : κ → (∀ i, G i) → ZMod p} (ha : ∀ k ∈ S, IsFormOn p (J k)ᶜ (a k))
    {Y M : Bx p G} (hMY : ∀ i, M i ≤ Y i) {E : (∀ i, G i) → ZMod p}
    (hrel : ∀ x, OnS Finset.univ Y x → ∑ k ∈ S, g k x * a k x = E x)
    (θ : ∀ i, G i →ₗ[ZMod p] (κ → ZMod p))
    (hθ1 : ∀ i k, k ∈ S → J k = {i}ᶜ → ∀ x : ∀ i, G i, θ i (x i) k = a k x)
    (hθ0 : ∀ i k (y : G i), ¬ (k ∈ S ∧ J k = {i}ᶜ) → θ i y k = 0)
    (hMθ : ∀ i, ∀ y ∈ M i, θ i y = 0)
    (r : Finset ι → ℕ)
    (htrk : ∀ I, TrkLE J g (S.filter fun k => (J k).card ≤ Fintype.card ι - 2) I M
      ((S.filter fun k => (J k).card ≤ Fintype.card ι - 2).filter fun k => J k = I) a (r I))
    (i : ι) (y : G i) (hy : y ∈ Y i) {w : ℕ}
    (hEy : PartitionRankOnLE p {i}ᶜ (fun z => E (Function.update z i y)) w) :
    RelLE J g S {i}ᶜ M (fun z => ∑ k ∈ S, θ i y k * g k z)
      (w + ∑ I ∈ (S.filter fun k => (J k).card ≤ Fintype.card ι - 2).image J, r I) := by
  classical
  set d := Fintype.card ι with hd
  set Sl := S.filter (fun k => (J k).card ≤ d - 2) with hSl
  set S3 := Sl.filter (fun k => i ∉ J k) with hS3
  set S4 := Sl.filter (fun k => i ∈ J k) with hS4
  have hSlS : Sl ⊆ S := Finset.filter_subset _ _
  have hS4l : S4 ⊆ Sl := Finset.filter_subset _ _
  have hAcard : ({i}ᶜ : Finset ι).card + 1 = d := card_compl_singleton i
  have hlow_ss : ∀ l ∈ Sl, ∀ B : Finset ι, J l ⊆ B → B ⊆ {i}ᶜ → J l ⊂ {i}ᶜ := by
    intro l hl B h1 h2
    refine Finset.ssubset_iff_subset_ne.2 ⟨h1.trans h2, fun h => ?_⟩
    have := (Finset.mem_filter.1 hl).2
    have h3 := (hsz l (hSlS hl)).1
    rw [h] at this h3
    omega
  choose r' hr' Cc b γ Q hCc hQ hP using htrk
  -- the three kinds of terms
  set F3 : (∀ i, G i) → ZMod p := fun z =>
    ∑ k ∈ S3, g k z * a k (Function.update z i y) with hF3
  set F4 : (∀ i, G i) → ZMod p := fun z =>
    ∑ k ∈ S4, Q (J k) k z * g k (Function.update z i y) with hF4
  set PP : (∀ i, G i) → ZMod p := fun z => ∑ I ∈ S4.image J, ∑ s : Fin (r' I),
    γ I s z * ∑ k ∈ S4.filter (fun k => J k = I), g k (Function.update z i y) * b I s k z
    with hPP
  have hF3i : F3 ∈ Idl J g (S.filter (fun k => J k ⊂ {i}ᶜ)) {i}ᶜ M := by
    refine idl_of_finset S3 id (fun k z => a k (Function.update z i y)) (fun k hk => ?_)
      (fun z _ => rfl)
    obtain ⟨hkl, hki⟩ := Finset.mem_filter.1 hk
    have hsub : J k ⊆ {i}ᶜ := fun j hj => by
      simp only [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact hki hj
    refine ⟨Finset.mem_filter.2 ⟨hSlS hkl, hlow_ss k hkl _ hsub (Finset.Subset.refl _)⟩, hsub,
      fo_congr ?_ (fo_fix (ha k (hSlS hkl)) i y)⟩
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton, id]
    tauto
  have hF4i : F4 ∈ Idl J g (S.filter (fun k => J k ⊂ {i}ᶜ)) {i}ᶜ M := by
    refine idl_sum _ _ fun k hk => ?_
    obtain ⟨hkl, hki⟩ := Finset.mem_filter.1 hk
    have hIc : (J k)ᶜ ⊆ {i}ᶜ := fun j hj => by
      simp only [Finset.mem_compl, Finset.mem_singleton] at hj ⊢
      rintro rfl
      exact hj hki
    refine idl_mul (hQ (J k) k (Finset.mem_filter.2 ⟨hkl, rfl⟩)) (fo_fix (hg k (hSlS hkl)) i y)
      (Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_compl_left) ?_
      (fun l hl hlk => Finset.mem_filter.2 ⟨hSlS hl, hlow_ss l hl _ hlk hIc⟩)
      (fun _ => le_rfl)
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · rintro rfl
        exact h1 hki
      · exact h2
    · intro h1
      by_cases h2 : j ∈ J k
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl h2
  have hPPr : PartitionRankOnLE p {i}ᶜ PP (∑ I ∈ Sl.image J, r I) := by
    refine prOn_of_fintype (σ := Σ I : ↥(S4.image J), Fin (r' I.1)) {i}ᶜ
      (fun q => Cc q.1.1 q.2) (fun q => γ q.1.1 q.2)
      (fun q z => ∑ k ∈ S4.filter (fun k => J k = q.1.1),
        g k (Function.update z i y) * b q.1.1 q.2 k z)
      (fun q => ?_) (fun z => (sum_sigma_coe (S4.image J) r' (fun I s =>
        γ I s z * ∑ k ∈ S4.filter (fun k => J k = I),
          g k (Function.update z i y) * b I s k z)).symm) ?_
    · obtain ⟨k, hk, hkI⟩ := Finset.mem_image.1 q.1.2
      obtain ⟨hkl, hki⟩ := Finset.mem_filter.1 hk
      obtain ⟨h5, h6, h7, h8⟩ := hCc q.1.1 q.2
      have hiI : i ∈ (q.1.1 : Finset ι) := hkI ▸ hki
      have hcard : 2 ≤ (q.1.1 : Finset ι).card := hkI ▸ (hsz k (hSlS hkl)).1
      have hCA : Cc q.1.1 q.2 ⊆ {i}ᶜ := fun j hj => by
        have := h6 hj
        simp only [Finset.mem_compl, Finset.mem_singleton] at this ⊢
        rintro rfl
        exact this hiI
      refine ⟨hCA, h5, ?_, h8, fo_sum _ _ fun k' hk' => ?_⟩
      · obtain ⟨j, hj, hji⟩ : ∃ j ∈ (q.1.1 : Finset ι), j ≠ i := by
          by_contra hcon
          push Not at hcon
          have : (q.1.1 : Finset ι) ⊆ {i} := fun j hj => by simpa using hcon j hj
          have := Finset.card_le_card this
          simp at this
          omega
        refine ⟨j, Finset.mem_sdiff.2 ⟨by simpa using hji, fun h9 => ?_⟩⟩
        have := h6 h9
        rw [Finset.mem_compl] at this
        exact this hj
      · obtain ⟨hk'4, hk'I⟩ := Finset.mem_filter.1 hk'
        have hdj : Disjoint (J k' \ {i}) ((q.1.1 : Finset ι)ᶜ \ Cc q.1.1 q.2) := by
          rw [hk'I]
          exact Finset.disjoint_of_subset_left Finset.sdiff_subset
            (Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_compl_right)
        refine fo_mul hdj ?_ (fo_fix (hg k' (hSlS (hS4l hk'4))) i y) (h7 k')
        rw [hk'I]
        ext j
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro (⟨h9, h10⟩ | ⟨h9, h10⟩)
          · exact ⟨h10, fun h11 => by
              have := h6 h11
              rw [Finset.mem_compl] at this
              exact this h9⟩
          · exact ⟨by rintro rfl; exact h9 hiI, h10⟩
        · rintro ⟨h9, h10⟩
          by_cases h11 : j ∈ (q.1.1 : Finset ι)
          · exact Or.inl ⟨h11, h9⟩
          · exact Or.inr ⟨h11, h10⟩
    · rw [card_sigma_coe]
      calc ∑ I ∈ S4.image J, r' I ≤ ∑ I ∈ S4.image J, r I :=
            Finset.sum_le_sum fun I _ => hr' I
        _ ≤ ∑ I ∈ Sl.image J, r I :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_image hS4l)
  refine ⟨fun z => - F3 z + - F4 z, fun z => E (Function.update z i y) + - PP z,
    idl_add (idl_neg hF3i) (idl_neg hF4i), prOn_add hEy (prOn_neg hPPr), fun z hz => ?_⟩
  -- the identity at the point `x = (y, z)`
  set x : ∀ i, G i := Function.update z i y with hx
  have hxY : OnS Finset.univ Y x := by
    intro j _
    by_cases hji : j = i
    · subst hji
      rw [hx, Function.update_self]
      exact hy
    · rw [hx, Function.update_of_ne hji]
      exact hMY j (hz j (by simpa using hji))
  have hxj : ∀ j, j ≠ i → x j = z j := fun j hji => Function.update_of_ne hji _ _
  have hgz : ∀ k, k ∈ S → i ∉ J k → g k x = g k z := fun k hk hki =>
    fo_update_out (hg k hk) hki z y
  have h0 := hrel x hxY
  have hsplit : ∑ k ∈ S, g k x * a k x = ∑ k ∈ S.filter (fun k => ¬ (J k).card ≤ d - 2),
      g k x * a k x + (∑ k ∈ S4, g k x * a k x + ∑ k ∈ S3, g k x * a k x) := by
    rw [Finset.sum_filter_add_sum_filter_not Sl (fun k => i ∈ J k),
      add_comm, Finset.sum_filter_add_sum_filter_not S (fun k => (J k).card ≤ d - 2)]
  -- top generators
  have h1 : ∑ k ∈ S.filter (fun k => ¬ (J k).card ≤ d - 2), g k x * a k x =
      ∑ k ∈ S, θ i y k * g k z := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => (J k).card ≤ d - 2)
      (fun k => θ i y k * g k z)]
    have hz0 : ∑ k ∈ S.filter (fun k => (J k).card ≤ d - 2), θ i y k * g k z = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hθ0 i k y fun h => ?_, zero_mul]
      have := (Finset.mem_filter.1 hk).2
      have h3 := (hsz k h.1).1
      rw [h.2] at this h3
      omega
    rw [hz0, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkS, hkc⟩ := Finset.mem_filter.1 hk
    obtain ⟨i', hi'⟩ := exists_compl_singleton (B := J k) (by
      have := (hsz k hkS).2
      have := (hsz k hkS).1
      omega)
    by_cases hii : i' = i
    · subst hii
      have hki : i' ∉ J k := by rw [hi']; simp
      rw [hgz k hkS hki, ← hθ1 i' k hkS hi' x, hx, Function.update_self]
      ring
    · have : a k x = 0 := by
        rw [← hθ1 i' k hkS hi' x, hxj i' hii, hMθ i' _ (hz i' (by simpa using hii))]
        rfl
      rw [this, mul_zero, hθ0 i k y fun h => ?_, zero_mul]
      have := hi'.symm.trans h.2
      exact hii (Finset.singleton_injective (compl_injective this))
  -- lower generators missing `i`
  have h3 : ∑ k ∈ S3, g k x * a k x = F3 z := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkl, hki⟩ := Finset.mem_filter.1 hk
    rw [hgz k (hSlS hkl) hki]
  -- lower generators through `i`
  have h4 : ∑ k ∈ S4, g k x * a k x = F4 z + PP z := by
    have e1 : ∀ k ∈ S4, g k x * a k x = Q (J k) k z * g k x +
        ∑ s, γ (J k) s z * (g k x * b (J k) s k z) := by
      intro k hk
      obtain ⟨hkl, hki⟩ := Finset.mem_filter.1 hk
      have hak : a k x = a k z := fo_update_out (ha k (hSlS hkl)) (by simpa using hki) z y
      have hzI : OnS (J k)ᶜ M z := fun j hj => hz j (by
        simp only [Finset.mem_compl, Finset.mem_singleton] at hj ⊢
        rintro rfl
        exact hj hki)
      rw [hak, hP (J k) k (Finset.mem_filter.2 ⟨hkl, rfl⟩) z hzI, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
    congr 1
    rw [hPP]
    beta_reduce
    rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := S4.image J)
      (fun k hk => Finset.mem_image_of_mem J hk)]
    refine Finset.sum_congr rfl fun I _ => ?_
    have : ∑ k ∈ S4.filter (fun k => J k = I), ∑ s, γ (J k) s z * (g k x * b (J k) s k z) =
        ∑ k ∈ S4.filter (fun k => J k = I), ∑ s, γ I s z * (g k x * b I s k z) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hk
      rfl
    rw [this, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
  beta_reduce
  rw [← h1]
  linear_combination h0 - hsplit - h3 - h4

end Step2

end RestrictedKAP.PIT.Gen14
