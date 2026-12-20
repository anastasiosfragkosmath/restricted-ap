module

public import RestrictedKAP.PIT.GenPS1

/-!
# The parameter-slot lemma: Step 1 (the pointwise statement)

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.5, Step 1.

* `ps_pointwise` : in the situation of [R, Lemma 3.5] there are at most `w` functionals `ν` on
  the generator-free slot `i₀` such that for every `x ∈ ker ν` and every support `I ∌ i₀` of
  size `h` through `j`, the tuple `(P_k(x))_{J_k = I}` (slot `i₀` fixed to `x`) is, on the slots
  `I^c ∖ {i₀}`, a trivial tuple plus `≤ C w` tuple products.  This is `M(d-1, h)` on the slots
  `≠ i₀` (transported to `Fin (d-1)`), at zero codimension.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenPS
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree RestrictedKAP.PIT.GenRIn
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_top)

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1600000 in
/-- **[R, Lemma 3.5], Step 1.** -/
theorem ps_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} (h1 : 1 ≤ h)
    (hh : h + 2 ≤ Fintype.card ι) {C ϑ : ℝ} (hC : 0 ≤ C)
    (hM : MFull p (Fin (Fintype.card ι - 1)) h C ϑ)
    (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι) (g : κ → (∀ i, G i) → ZMod p)
    (S : Finset κ) (j i₀ : ι) (P : κ → (∀ i, G i) → ZMod p) (E : (∀ i, G i) → ZMod p) (w : ℕ)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hne : ∀ k ∈ S, (J k).Nonempty)
    {L : ℝ} (hL : ϑ ≤ L) (hsl : ∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L)
    (hdeg : ∀ k ∈ S, j ∈ J k → (J k).card ≤ h) (hij : i₀ ≠ j) (hi₀ : ∀ k ∈ S, i₀ ∉ J k)
    (hP : ∀ k ∈ S, j ∈ J k → (J k).card = h → IsFormOn p (J k)ᶜ (P k))
    (hE : PartitionRankLE p E w)
    (hrel : (fun x => ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x - E x) ∈
      Idl J g (S.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) Finset.univ (tb p G)) :
    ∃ (κ' : Type) (_ : Fintype κ') (ν : G i₀ →ₗ[ZMod p] (κ' → ZMod p)),
      Fintype.card κ' ≤ w ∧
      ∀ x, ν x = 0 → ∀ I : Finset ι, j ∈ I → I.card = h → i₀ ∉ I →
        ∃ (r' : ℕ) (_ : (r' : ℝ) ≤ C * w) (Cs : Fin r' → Finset ι)
          (b : Fin r' → κ → (∀ i, G i) → ZMod p) (γ : Fin r' → (∀ i, G i) → ZMod p)
          (Q : κ → (∀ i, G i) → ZMod p),
          (∀ s, (Cs s).Nonempty ∧ Cs s ⊆ Iᶜ.erase i₀ ∧
            (∀ k, IsFormOn p (Iᶜ.erase i₀ \ Cs s) (b s k)) ∧ IsFormOn p (Cs s) (γ s)) ∧
          (∀ k ∈ S.filter (fun k => J k = I), Q k ∈ Idl J g S (Iᶜ.erase i₀) (tb p G)) ∧
          ∀ k ∈ S.filter (fun k => J k = I), ∀ z,
            P k (Function.update z i₀ x) = Q k z + ∑ s, b s k z * γ s z := by
  classical
  set d := Fintype.card ι with hd
  obtain ⟨κ', fκ', ν, hνcard, hν⟩ := pr_fix (by omega) hE
  refine ⟨κ' i₀, fκ' i₀, ν i₀, ?_, ?_⟩
  · exact (Finset.single_le_sum (f := fun i => Fintype.card (κ' i)) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i₀)).trans hνcard
  intro x hx I hjI hIc hi₀I
  -- the slots other than `i₀`
  have hcard : (Finset.univ.erase i₀ : Finset ι).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  set eqv : ↥(Finset.univ.erase i₀ : Finset ι) ≃ Fin (d - 1) :=
    (Finset.univ.erase i₀).equivFinOfCardEq hcard with heqv
  set e : Fin (d - 1) → ι := fun a => (eqv.symm a).1 with he_def
  have he : Function.Injective e := fun a b hab => eqv.symm.injective (Subtype.ext hab)
  have hrange : ∀ i, i ≠ i₀ → ∃ a, e a = i := fun i hi =>
    ⟨eqv ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩⟩, by
      simp only [he_def, Equiv.symm_apply_apply]⟩
  have hnei : ∀ a, e a ≠ i₀ := fun a => (Finset.mem_erase.1 (eqv.symm a).2).1
  have hJ : ∀ k ∈ S, ∀ i ∈ J k, ∃ a, e a = i := fun k hk i hi =>
    hrange i fun e => hi₀ k hk (e ▸ hi)
  have hcp : ∀ k ∈ S, (preT e (J k)).card = (J k).card := fun k hk =>
    card_preT he (hJ k hk) (Finset.Subset.refl _)
  have hcompl : ∀ B : Finset ι, preT e (Bᶜ \ {i₀}) = (preT e B)ᶜ := by
    intro B
    ext a
    simp only [mem_preT, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, hnei a⟩⟩
  obtain ⟨π, hπ⟩ := exists_proj (tb p G)
  letI : ∀ a, Fintype ↥(tb p G (e a)) := fun a => Fintype.ofFinite _
  obtain ⟨ψ, hψ, hrelx⟩ := hrel
  set pt : (∀ a, tb p G (e a)) → ∀ i, G i := fun y => Function.update (upT e y) i₀ x with hpt
  set a' : κ → (∀ a, tb p G (e a)) → ZMod p := fun k y =>
    if j ∈ J k ∧ (J k).card = h then P k (pt y) else - ψ k (pt y) with ha'
  have ha'pos : ∀ k, (j ∈ J k ∧ (J k).card = h) → a' k = fun y => P k (pt y) := by
    intro k hk
    funext y
    simp only [ha']
    rw [if_pos hk]
  have ha'neg : ∀ k, ¬ (j ∈ J k ∧ (J k).card = h) → a' k = fun y => - ψ k (pt y) := by
    intro k hk
    funext y
    simp only [ha']
    rw [if_neg hk]
  obtain ⟨j', hj'⟩ := hrange j (Ne.symm hij)
  have hcardle : ∀ k ∈ S, (J k).card + 2 ≤ d := by
    intro k hk
    by_cases hjk : j ∈ J k
    · have := hdeg k hk hjk
      omega
    · have hsub : J k ⊆ (Finset.univ.erase i₀).erase j := fun i hi =>
        Finset.mem_erase.2 ⟨fun e => hjk (e ▸ hi),
          Finset.mem_erase.2 ⟨fun e => hi₀ k hk (e ▸ hi), Finset.mem_univ i⟩⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
        hcard] at h2
      omega
  obtain ⟨r, hr1, hr2⟩ := hM (fun a => ↥(tb p G (e a))) κ (Jt e J) (gt e g) S (fun _ => ⊤)
    (fun _ => L) j' a' (fun y => E (pt y)) w
    (fun k hk => fo_pull (K := tb p G) he (hg k hk))
    (fun k hk => ⟨by
        obtain ⟨i, hi⟩ := hne k hk
        obtain ⟨a, ha⟩ := hJ k hk i hi
        exact ⟨a, mem_preT.2 (ha ▸ hi)⟩, by
        intro huniv
        have h3 := hcp k hk
        have h4 := hcardle k hk
        have h5 : (preT e (J k)).card = d - 1 := by
          show (Jt e J k).card = d - 1
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        omega⟩)
    (fun _ => hL)
    (fun A' hA' => slope_pull he hπ hg hJ (hsl _ (by
      rwa [Finset.card_image_of_injective _ he])))
    (fun k hk hjk => by
      show (preT e (J k)).card ≤ h
      rw [hcp k hk]
      exact hdeg k hk (hj' ▸ mem_preT.1 hjk))
    (fun k hk => by
      by_cases hc : j ∈ J k ∧ (J k).card = h
      · rw [ha'pos k hc]
        have h3 := fo_pull (K := tb p G) he (fo_fix (hP k hk hc.1 hc.2) i₀ x)
        rw [hcompl] at h3
        exact h3
      · rw [ha'neg k hc]
        have h4 : IsFormOn p (J k)ᶜ (ψ k) := by
          have := hψ k (Finset.mem_filter.2 ⟨hk, hc⟩) (Finset.subset_univ _)
          rwa [← Finset.compl_eq_univ_sdiff] at this
        have h3 := fo_pull (K := tb p G) he (fo_fix h4 i₀ x)
        rw [hcompl] at h3
        exact fo_neg h3)
    (pr_pull he (B := {i₀}ᶜ) (fun i => by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact ⟨fun hi => hrange i hi, fun ⟨a, ha⟩ => ha ▸ hnei a⟩) (hν i₀ x hx))
    (fun y _ => by
      have h3 := hrelx (pt y) (onS_top _ _)
      beta_reduce at h3
      rw [Finset.filter_true_of_mem (fun k _ => Finset.subset_univ _)] at h3
      have hgk : ∀ k ∈ S, gt e g k y = g k (pt y) := fun k hk =>
        (fo_update_out (hg k hk) (hi₀ k hk) (upT e y) x).symm
      rw [← Finset.sum_filter_add_sum_filter_not S (fun k => j ∈ J k ∧ (J k).card = h)]
      have e1 : ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), gt e g k y * a' k y =
          ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k (pt y) * P k (pt y) :=
        Finset.sum_congr rfl fun k hk => by
          obtain ⟨hkS, hc⟩ := Finset.mem_filter.1 hk
          rw [hgk k hkS, ha'pos k hc]
      have e2 : ∑ k ∈ S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)), gt e g k y * a' k y =
          - ∑ k ∈ S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)), g k (pt y) * ψ k (pt y) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => by
          obtain ⟨hkS, hc⟩ := Finset.mem_filter.1 hk
          rw [hgk k hkS, ha'neg k hc]
          ring
      rw [e1, e2, ← h3]
      ring)
  simp only [cdim_top, Finset.sum_const_zero, Nat.cast_zero, zero_mul, add_zero] at hr2
  -- the support
  have hIrange : ∀ i ∈ I, ∃ a, e a = i := fun i hi => hrange i fun e => hi₀I (e ▸ hi)
  have hj'I : j' ∈ preT e I := mem_preT.2 (hj'.symm ▸ hjI)
  have hcI : (preT e I).card = h := by
    rw [card_preT he hIrange (Finset.Subset.refl _), hIc]
  by_cases hT : (S.filter (fun k => J k = I)).Nonempty
  swap
  · exact ⟨0, by simpa using mul_nonneg hC (Nat.cast_nonneg w), Fin.elim0, Fin.elim0, Fin.elim0,
      fun _ _ => 0, fun s => s.elim0, fun k hk => absurd ⟨k, hk⟩ hT,
      fun k hk => absurd ⟨k, hk⟩ hT⟩
  obtain ⟨k₁, hk₁⟩ := hT
  obtain ⟨hk₁S, hk₁I⟩ := Finset.mem_filter.1 hk₁
  have hmemI : preT e I ∈ (S.filter fun k => j' ∈ Jt e J k ∧ (Jt e J k).card = h).image
      (Jt e J) := by
    refine Finset.mem_image.2 ⟨k₁, Finset.mem_filter.2 ⟨hk₁S, ?_, ?_⟩, ?_⟩
    · show j' ∈ preT e (J k₁)
      rw [hk₁I]; exact hj'I
    · show (preT e (J k₁)).card = h
      rw [hk₁I]; exact hcI
    · show preT e (J k₁) = preT e I
      rw [hk₁I]
  have hrI : ((r (preT e I) : ℕ) : ℝ) ≤ C * w := by
    refine le_trans ?_ hr2
    exact_mod_cast Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hmemI
  obtain ⟨r0, h0, C', b', γ', Q', hC', hQ', hP'⟩ := hr1 (preT e I) hj'I hcI
  have himg : ((preT e I)ᶜ).image e = Iᶜ.erase i₀ := by
    have h3 : (preT e I)ᶜ = preT e (Iᶜ.erase i₀) := by
      ext a
      simp only [Finset.mem_compl, mem_preT, Finset.mem_erase]
      exact ⟨fun h => ⟨hnei a, h⟩, fun h => h.2⟩
    rw [h3]
    exact image_preT (A := Iᶜ.erase i₀) (fun i hi => hrange i (Finset.mem_erase.1 hi).1)
      (Finset.Subset.refl _)
  have hTsub : ∀ k ∈ S.filter (fun k => J k = I), k ∈ S.filter (fun k => Jt e J k = preT e I) :=
    fun k hk => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_filter.2 ⟨h3, ?_⟩
      show preT e (J k) = preT e I
      rw [h4]
  refine ⟨r0, le_trans (by exact_mod_cast h0) hrI, fun s => (C' s).image e,
    fun s k z => b' s k (dnT π e z), fun s z => γ' s (dnT π e z),
    fun k z => Q' k (dnT π e z), fun s => ?_, fun k hk => ?_, fun k hk z => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hC' s
    refine ⟨c1.image e, ?_, fun k => ?_, fo_push he π c4⟩
    · rw [← himg]
      exact Finset.image_subset_image c2
    · have := fo_push he π (c3 k)
      rwa [Finset.image_sdiff _ _ he, himg] at this
  · have := idl_push he hπ hg hJ (hQ' k (hTsub k hk))
    rwa [himg] at this
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
    have hc : j ∈ J k ∧ (J k).card = h := by rw [h4]; exact ⟨hjI, hIc⟩
    have h5 := hP' k (hTsub k hk) (dnT π e z) (fun _ _ => Submodule.mem_top)
    rw [ha'pos k hc] at h5
    rw [← h5]
    exact (eval_upT_dnT he hπ (fo_fix (hP k h3 hc.1 hc.2) i₀ x)
      (fun i hi => hrange i (by
        have := (Finset.mem_sdiff.1 hi).2
        simpa using this)) z (onS_top _ _)).symm

end RestrictedKAP.PIT.GenPS
