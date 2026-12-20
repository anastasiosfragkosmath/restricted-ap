module

public import RestrictedKAP.PIT.GenStmts

/-!
# Lemma N at general arity `d` ([H, Lemma 4.4])

Generalization of `Thm14.S5.lemmaN` (`Thm14S5OutN.lean`): `LemmaNStmt p d` for every `d`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Ledger (idl gens GenLE gen_mem idl_mono mul_mem_idl
  idl_le_of_genLE)
open RestrictedKAP.PIT.RanSteps.High (wlen)
open RestrictedKAP.PIT.Thm14.S5 (extI extI_inj extI_supp extI_sum extI_apply wlen_grade
  idl_vanish idl_restrict idl_split idl_indexed exists_new)

section N

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ m' : ℕ}
  {J₀ : Fin m₀ → Finset (Fin d)} {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}
  {J' : Fin m' → Finset (Fin d)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

/-- **The new generators of the grade `I`**: a set `NI` of generators of `𝔏'` of grade `I` such
that every generator of `𝔏'` of grade `I` is a combination of the old generators of grade `I`,
of `NI` and of the ideal of the smaller grades of `𝔏'`; `|NI| + q_I ≤ q'_I + z_I`, where `z_I`
is the dimension of the space `Z` of the labels of grade `I` of `𝔏₀` which fall into the ideal of
the smaller grades of `𝔏'`. -/
theorem grade_new (hle : GenLE p (gens J₀ φ₀) (gens J' φ')) (I : Finset (Fin d)) :
    ∃ (NI : Finset (Fin m')) (Z : Submodule (ZMod p) ({j // J₀ j = I} → ZMod p)),
      (∀ k ∈ NI, J' k = I) ∧
      (∀ c, c ∈ Z ↔ (∑ j : {j // J₀ j = I}, c j • φ₀ j.1) ∈
        idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I) ∧
      (∀ k, J' k = I → φ' k ∈ idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I ⊔
        Submodule.span (ZMod p) (Set.range fun j : {j // J₀ j = I} => φ₀ j.1) ⊔
        Submodule.span (ZMod p) ((fun k => φ' k) '' (NI : Set (Fin m')))) ∧
      NI.card + Fintype.card {j // J₀ j = I} ≤ Fintype.card {k // J' k = I} + finrank (ZMod p) Z := by
  classical
  have ha : ∀ j : {j // J₀ j = I}, φ₀ j.1 ∈ idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I ⊔
      Submodule.span (ZMod p) (Set.range fun k : {k // J' k = I} => φ' k.1) := by
    intro j
    have h1 : φ₀ j.1 ∈ idl p (gens J' φ') (J₀ j.1) := hle (J₀ j.1, φ₀ j.1) ⟨j.1, rfl⟩
    have e := j.2
    rw [e] at h1
    have h2 := idl_split (gens J' φ') I h1
    rw [sup_comm] at h2
    refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono ?_) _) h2
    rintro f ⟨g, ⟨k, rfl⟩, hgI, rfl⟩
    exact ⟨⟨k, hgI⟩, rfl⟩
  obtain ⟨𝒩, Z, hZ, hsp, hc⟩ := exists_new (idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I)
    (fun j : {j // J₀ j = I} => φ₀ j.1) (fun k : {k // J' k = I} => φ' k.1) ha
  refine ⟨𝒩.map (Function.Embedding.subtype _), Z, fun k hk => ?_, hZ, fun k hk => ?_, ?_⟩
  · obtain ⟨k', -, rfl⟩ := Finset.mem_map.1 hk
    exact k'.2
  · have h := hsp ⟨k, hk⟩
    refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono ?_) _) h
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨k'.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨k', hk', rfl⟩), rfl⟩
  · rw [Finset.card_map]
    exact hc

/-- **Lemma N** (§5 of `Thm14S5.lean`): few new generators.  If `𝔏₀` is strong at
`L₀ ≥ 12 ω²`, `ω ≥ 1`, and `𝔏'` is a list of proper factors which dominates `𝔏₀` with
`wlen ω 𝔏' ≤ wlen ω 𝔏₀ + W`, then all generators of `𝔏'` lie in the ideal (on their own
supports) of `𝔏₀` and of a set `𝒩` of at most `2 W` generators of `𝔏'`. -/
theorem lemmaN_gen {L₀ ω W : ℝ} (hω : 1 ≤ ω) (hL : 2 ^ (d + 1) * ω ^ (d - 2) ≤ L₀)
    (hs : StrongList p L₀ J₀ φ₀) (hP' : ProperFactors p J' φ')
    (hle : GenLE p (gens J₀ φ₀) (gens J' φ')) (hw : wlen ω J' ≤ wlen ω J₀ + W) :
    ∃ 𝒩 : Finset (Fin m'), (𝒩.card : ℝ) ≤ 2 * W ∧
      GenLE p (gens J' φ') (gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m'))) := by
  classical
  choose NI Z hNI hZ hsp hcard using grade_new (φ₀ := φ₀) (φ' := φ') hle
  set 𝒩 : Finset (Fin m') := Finset.univ.biUnion NI with h𝒩
  set S : Set (Finset (Fin d) × ((∀ i, G i) → ZMod p)) :=
    gens J₀ φ₀ ∪ (fun k => (J' k, φ' k)) '' (𝒩 : Set (Fin m')) with hS
  have hmem𝒩 : ∀ I, ∀ k ∈ NI I, k ∈ 𝒩 := fun I k hk =>
    Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, hk⟩
  have hgrade : ∀ k ∈ 𝒩, k ∈ NI (J' k) := by
    intro k hk
    obtain ⟨I, -, hkI⟩ := Finset.mem_biUnion.1 hk
    rw [hNI I k hkI]
    exact hkI
  -- the ideal of the smaller grades of `𝔏'`
  have hLow : ∀ I, (∀ I' ⊂ I, ∀ k, J' k = I' → φ' k ∈ idl p S I') →
      idl p {g | g ∈ gens J' φ' ∧ g.1 ⊂ I} I ≤ idl p {g | g ∈ S ∧ g.1 ⊂ I} I := by
    intro I ih
    refine Submodule.span_le.2 ?_
    rintro f ⟨g, ⟨⟨k, rfl⟩, hgs⟩, hgI, ψ, hψ, rfl⟩
    have h1 := idl_restrict (J' k) (ih _ hgs k rfl)
    have h2 : idl p {g | g ∈ S ∧ g.1 ⊆ J' k} (J' k) ≤ idl p {g | g ∈ S ∧ g.1 ⊂ I} (J' k) :=
      idl_mono (S := {g | g ∈ S ∧ g.1 ⊆ J' k}) (S' := {g | g ∈ S ∧ g.1 ⊂ I})
        (fun g hg => ⟨hg.1, lt_of_le_of_lt hg.2 hgs⟩) _
    exact mul_mem_idl hgI (h2 h1) hψ
  have claim : ∀ I, ∀ k, J' k = I → φ' k ∈ idl p S I := by
    intro I
    induction I using Finset.strongInduction with
    | H I ih =>
      intro k hk
      have h := hsp I k hk
      refine (sup_le (sup_le ?_ ?_) ?_ : _ ≤ idl p S I) h
      · exact (hLow I ih).trans (idl_mono (S := {g | g ∈ S ∧ g.1 ⊂ I}) (S' := S)
          (fun g hg => hg.1) I)
      · refine Submodule.span_le.2 ?_
        rintro f ⟨j, rfl⟩
        have h1 : φ₀ j.1 ∈ idl p S (J₀ j.1) :=
          gen_mem (p := p) (S := S) (g := (J₀ j.1, φ₀ j.1)) (Or.inl ⟨j.1, rfl⟩)
        have e := j.2
        rw [e] at h1
        exact h1
      · refine Submodule.span_le.2 ?_
        rintro f ⟨k', hk', rfl⟩
        have hk'' := Finset.mem_coe.1 hk'
        have h1 : φ' k' ∈ idl p S (J' k') :=
          gen_mem (p := p) (S := S) (g := (J' k', φ' k'))
            (Or.inr ⟨k', Finset.mem_coe.2 (hmem𝒩 I k' hk''), rfl⟩)
        rw [hNI I k' hk''] at h1
        exact h1
  refine ⟨𝒩, ?_, ?_⟩
  swap
  · rintro g ⟨k, rfl⟩
    exact claim _ k rfl
  -- the count
  have hP₀ := hs.1
  have hω0 : (0 : ℝ) ≤ ω := by linarith
  -- slopes
  have hz1 : ∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ →
      L₀ * (finrank (ZMod p) (Z I) : ℝ) ≤ ((𝒩.filter (fun k => J' k ⊂ I)).card : ℝ) := by
    intro I hI2 hIu
    by_cases hpos : 0 < finrank (ZMod p) (Z I)
    swap
    · rw [Nat.eq_zero_of_not_pos hpos]
      simp
    by_contra hlt
    push Not at hlt
    have hfr : finrank (ZMod p) ((Z I).map (extI (p := p) J₀ I)) = finrank (ZMod p) (Z I) :=
      (Submodule.equivMapOfInjective _ (extI_inj J₀ I) (Z I)).finrank_eq.symm
    obtain ⟨c, hc, hno⟩ := hs.2.2 I hI2 hIu ((Z I).map (extI (p := p) J₀ I))
      (by
        rintro c ⟨c', -, rfl⟩ j hj
        exact extI_supp J₀ I c' j hj)
      (by rw [hfr]; exact hpos)
    obtain ⟨c', hc', rfl⟩ := hc
    have hmem := hLow I (fun I' _ => claim I') ((hZ I c').1 hc')
    let f : {j : Fin m₀ // J₀ j ⊂ I} ⊕ {k : Fin m' // k ∈ 𝒩.filter (fun k => J' k ⊂ I)} →
        Finset (Fin d) × ((∀ i, G i) → ZMod p) :=
      Sum.elim (fun j => (J₀ j.1, φ₀ j.1)) (fun k => (J' k.1, φ' k.1))
    have hsub : {g | g ∈ S ∧ g.1 ⊂ I} ⊆ Set.range f := by
      rintro g ⟨hg | hg, hgI⟩
      · obtain ⟨j, rfl⟩ := hg
        exact ⟨Sum.inl ⟨j, hgI⟩, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := hg
        exact ⟨Sum.inr ⟨k, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hk, hgI⟩⟩, rfl⟩
    obtain ⟨ψ, hψ, heq⟩ := idl_indexed f (idl_mono hsub I hmem)
    have hrel : RelRankOnLE p I (Finset.univ.filter fun j => J₀ j ⊂ I) J₀ φ₀
        (fun x => ∑ j, extI (p := p) J₀ I c' j * φ₀ j x)
        (𝒩.filter (fun k => J' k ⊂ I)).card := by
      refine ⟨fun x => ∑ k : {k : Fin m' // k ∈ 𝒩.filter (fun k => J' k ⊂ I)},
        φ' k.1 x * ψ (Sum.inr k) x, ?_, ?_⟩
      · have hq : ∀ k : {k : Fin m' // k ∈ 𝒩.filter (fun k => J' k ⊂ I)},
            (J' k.1).Nonempty ∧ J' k.1 ⊂ I ∧ IsFormOn p (J' k.1) (φ' k.1) ∧
              IsFormOn p (I \ J' k.1) (ψ (Sum.inr k)) :=
          fun k => ⟨(hP' k.1).1, (Finset.mem_filter.1 k.2).2, (hP' k.1).2.2, hψ (Sum.inr k)⟩
        refine RanSteps.Three.prOn_of_fintype I (fun k => J' k.1) (fun k => φ' k.1)
          (fun k => ψ (Sum.inr k)) hq (fun x => rfl) ?_
        rw [Fintype.card_coe]
      · refine ⟨fun j => if h : J₀ j ⊂ I then ψ (Sum.inl ⟨j, h⟩) else fun _ => 0,
          fun j hj => ?_, fun x => ?_⟩
        · beta_reduce
          rw [dif_pos (Finset.mem_filter.1 hj).2]
          exact hψ (Sum.inl ⟨j, (Finset.mem_filter.1 hj).2⟩)
        · beta_reduce
          rw [extI_sum, heq x, Fintype.sum_sum_type]
          simp only [f, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right]
          rw [Finset.sum_subtype (Finset.univ.filter fun j => J₀ j ⊂ I) (p := fun j => J₀ j ⊂ I)
            (by simp)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [dif_pos j.2]
    refine hno _ ?_ (by convert hrel)
    rw [hfr]
    exact hlt.le
  have hz0 : ∀ I : Finset (Fin d), ¬ (2 ≤ I.card ∧ I ⊂ Finset.univ) →
      finrank (ZMod p) (Z I) = 0 := by
    intro I hI
    by_cases hA : IsEmpty {j // J₀ j = I}
    · have h1 := Submodule.finrank_le (Z I)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at h1
      omega
    · rw [not_isEmpty_iff] at hA
      obtain ⟨⟨j, hj⟩⟩ := hA
      have hne : I.Nonempty := hj ▸ (hP₀ j).1
      have hcn : Iᶜ.Nonempty := hj ▸ (hP₀ j).2.1
      have hIu : I ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        rintro rfl
        simp at hcn
      have hc1 : I.card = 1 := by
        have := Finset.card_pos.2 hne
        have : ¬ 2 ≤ I.card := fun h => hI ⟨h, hIu⟩
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc1
      have hbot : Z {i} = ⊥ := by
        rw [eq_bot_iff]
        intro c hc
        rw [Submodule.mem_bot]
        have h1 := (hZ {i} c).1 hc
        have h2 : ∀ x, ∑ j, extI (p := p) J₀ {i} c j * φ₀ j x = 0 := by
          intro x
          rw [extI_sum]
          refine idl_vanish (fun g hg hgi => ?_) h1
          obtain ⟨⟨k, rfl⟩, hgs⟩ := hg
          have h3 : J' k = ∅ := Finset.ssubset_singleton_iff.1 hgs
          have h4 := (hP' k).1
          rw [h3] at h4
          simp at h4
        have h5 := hs.2.1 i (extI (p := p) J₀ {i} c) (fun j hj => extI_supp J₀ {i} c j hj) h2
        exact extI_inj J₀ {i} (by
          rw [map_zero]
          funext j
          exact h5 j)
      rw [hbot, finrank_bot]
  -- sums
  set 𝒢 : Finset (Finset (Fin d)) :=
    Finset.univ.filter (fun I : Finset (Fin d) => 2 ≤ I.card ∧ I ⊂ Finset.univ) with h𝒢
  have hw1 : ∀ I : Finset (Fin d), (1 : ℝ) ≤ ω ^ (I.card - 1) := fun I => one_le_pow₀ hω
  have hcard𝒩 : 𝒩.card = ∑ I : Finset (Fin d), (NI I).card := by
    rw [h𝒩]
    refine Finset.card_biUnion (fun I _ I' _ hII => ?_)
    show Disjoint (NI I) (NI I')
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hII ((hNI I k hk).symm.trans (hNI I' k hk'))
  have hA : (𝒩.card : ℝ) ≤ ∑ I : Finset (Fin d), ω ^ (I.card - 1) * ((NI I).card : ℝ) := by
    rw [hcard𝒩]
    push_cast
    refine Finset.sum_le_sum (fun I _ => ?_)
    have h0 : (0 : ℝ) ≤ ((NI I).card : ℝ) := Nat.cast_nonneg _
    nlinarith [hw1 I]
  have hB : ∑ I : Finset (Fin d), ω ^ (I.card - 1) * ((NI I).card : ℝ) ≤
      ∑ I : Finset (Fin d), ω ^ (I.card - 1) *
        ((Fintype.card {k // J' k = I} : ℝ) - (Fintype.card {j // J₀ j = I} : ℝ) +
          (finrank (ZMod p) (Z I) : ℝ)) := by
    refine Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left ?_ (by linarith [hw1 I]))
    have := hcard I
    have h' : ((NI I).card : ℝ) + (Fintype.card {j // J₀ j = I} : ℝ) ≤
        (Fintype.card {k // J' k = I} : ℝ) + (finrank (ZMod p) (Z I) : ℝ) := by
      exact_mod_cast this
    linarith
  have hC : ∑ I : Finset (Fin d), ω ^ (I.card - 1) *
        ((Fintype.card {k // J' k = I} : ℝ) - (Fintype.card {j // J₀ j = I} : ℝ) +
          (finrank (ZMod p) (Z I) : ℝ)) =
      wlen ω J' - wlen ω J₀ +
        ∑ I : Finset (Fin d), ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) := by
    rw [wlen_grade, wlen_grade, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    ring
  have hD : ∑ I : Finset (Fin d), ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) ≤
      ω ^ (d - 2) * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) := by
    have e : ∑ I : Finset (Fin d), ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) =
        ∑ I ∈ 𝒢, ω ^ (I.card - 1) * (finrank (ZMod p) (Z I) : ℝ) := by
      rw [h𝒢]
      refine (Finset.sum_filter_of_ne (fun I _ hne => ?_)).symm
      by_contra hI
      exact hne (by rw [hz0 I hI]; simp)
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hIu := (Finset.mem_filter.1 hI).2.2
    have h4 : I.card < d := by
      have := Finset.card_lt_card hIu
      simpa using this
    have h5 := (Finset.mem_filter.1 hI).2.1
    exact pow_le_pow_right₀ hω (by omega)
  have hE : L₀ * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) ≤ 2 ^ d * (𝒩.card : ℝ) := by
    rw [Finset.mul_sum]
    have h1 : ∑ I ∈ 𝒢, L₀ * (finrank (ZMod p) (Z I) : ℝ) ≤
        ∑ I ∈ 𝒢, ((𝒩.filter (fun k => J' k ⊂ I)).card : ℝ) :=
      Finset.sum_le_sum (fun I hI => hz1 I (Finset.mem_filter.1 hI).2.1 (Finset.mem_filter.1 hI).2.2)
    have h2 : ∑ I ∈ 𝒢, (𝒩.filter (fun k => J' k ⊂ I)).card ≤ 2 ^ d * 𝒩.card := by
      calc ∑ I ∈ 𝒢, (𝒩.filter (fun k => J' k ⊂ I)).card
          = ∑ I ∈ 𝒢, ∑ k ∈ 𝒩, (if J' k ⊂ I then 1 else 0) :=
            Finset.sum_congr rfl (fun I _ => Finset.card_filter _ _)
        _ = ∑ k ∈ 𝒩, ∑ I ∈ 𝒢, (if J' k ⊂ I then 1 else 0) := Finset.sum_comm
        _ = ∑ k ∈ 𝒩, (𝒢.filter (fun I => J' k ⊂ I)).card :=
            Finset.sum_congr rfl (fun k _ => (Finset.card_filter _ _).symm)
        _ ≤ ∑ k ∈ 𝒩, 2 ^ d := Finset.sum_le_sum (fun k _ => by
            calc (𝒢.filter (fun I => J' k ⊂ I)).card ≤ (Finset.univ : Finset (Finset (Fin d))).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = 2 ^ d := by simp)
        _ = 2 ^ d * 𝒩.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : (∑ I ∈ 𝒢, ((𝒩.filter (fun k => J' k ⊂ I)).card : ℝ)) ≤ 2 ^ d * (𝒩.card : ℝ) := by
      exact_mod_cast h2
    linarith
  have hF : 2 ^ (d + 1) * ω ^ (d - 2) * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) ≤
      L₀ * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) :=
    mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg (fun I _ => Nat.cast_nonneg _))
  have hY : (0 : ℝ) < 2 ^ d := by positivity
  have hX : 2 * (ω ^ (d - 2) * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ)) ≤ (𝒩.card : ℝ) := by
    have h1 : (2 ^ d : ℝ) * (2 * (ω ^ (d - 2) * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ))) ≤
        (2 ^ d : ℝ) * (𝒩.card : ℝ) := by
      have e : (2 ^ d : ℝ) * (2 * (ω ^ (d - 2) * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ))) =
          2 ^ (d + 1) * ω ^ (d - 2) * ∑ I ∈ 𝒢, (finrank (ZMod p) (Z I) : ℝ) := by
        rw [pow_succ]; ring
      rw [e]
      exact hF.trans hE
    exact le_of_mul_le_mul_left h1 hY
  linarith

end N

/-- **Lemma N at every arity `d`** ([H, Lemma 4.4]). -/
theorem lemmaNStmt (p d : ℕ) [Fact p.Prime] : LemmaNStmt p d := by
  intro G _ _ _ m₀ J₀ φ₀ m' J' φ' L₀ ω W hω hL hs hP hle hw
  exact lemmaN_gen hω hL hs hP hle hw

end RestrictedKAP.PIT.Gen
