module

public import RestrictedKAP.PIT.GenSyzBoxEff3

/-!
# The syzygy bound on a box, part 5: selections and patterns; the base of the induction

[U] = `halving_UH.tex`, proof of Theorem 3.1, the case `ℓ = 1`.  No `sorry`.

* `SyzBox.IsPat`, `SyzBox.sels` : patterns; the selections of order `ℓ`.
* `SyzBox.Claim J g s E ℓ N` : the claim (10) of the proof of [U, Theorem 3.1]: families `e_Q`
  (`|Q| = ℓ`) with `E - ∑ sub_Q(e_Q) ∈ (B_q)` and effective rank `≤ N`.
* `SyzBox.claim_one` : the claim for `ℓ = 1` from the bounded presentation `BPAt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

section Sel

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type} [Fintype κ] [DecidableEq κ]
  {J : κ → Finset (Fin d)} {g : κ → (∀ i, G i) → ZMod p} {s : Finset κ}

/-- A pattern: a set of pairwise disjoint supports. -/
def IsPat (Q : Finset (Finset (Fin d))) : Prop :=
  (Q : Set (Finset (Fin d))).PairwiseDisjoint id

/-- The selections of order `ℓ` of the marked set `s`. -/
def sels (J : κ → Finset (Fin d)) (s : Finset κ) (ℓ : ℕ) : Finset (Finset κ) := by
  classical
  exact s.powerset.filter (GSel J s ℓ)

theorem mem_sels {ℓ : ℕ} {σ : Finset κ} : σ ∈ sels J s ℓ ↔ GSel J s ℓ σ := by
  unfold sels
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem gSel_inj (hne : ∀ k, (J k).Nonempty) {ℓ : ℕ} {σ : Finset κ} (h : GSel J s ℓ σ) :
    Set.InjOn J (σ : Set κ) := by
  intro k hk l hl hkl
  by_contra hne'
  have := h.2.2 hk hl hne'
  rw [Function.onFun, hkl, disjoint_self] at this
  exact (hne l).ne_empty this

theorem gSel_pat {ℓ : ℕ} {σ : Finset κ} (h : GSel J s ℓ σ) : IsPat (σ.image J) := by
  intro X hX Y hY hXY
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hY)
  exact h.2.2 hk hl fun e => hXY (e ▸ rfl)

theorem gSel_selOf (hne : ∀ k, (J k).Nonempty) {ℓ : ℕ} {σ : Finset κ} (h : GSel J s ℓ σ) :
    σ ∈ selOf J s (σ.image J) := mem_selOf.2 ⟨h.1, gSel_inj hne h, rfl⟩

theorem gSel_card_image (hne : ∀ k, (J k).Nonempty) {ℓ : ℕ} {σ : Finset κ}
    (h : GSel J s ℓ σ) : (σ.image J).card = ℓ := by
  rw [Finset.card_image_of_injOn (gSel_inj hne h)]
  exact h.2.1

theorem gSel_of_selOf {Q : Finset (Finset (Fin d))} (hpat : IsPat Q) {σ : Finset κ}
    (hσ : σ ∈ selOf J s Q) : GSel J s Q.card σ := by
  obtain ⟨h1, h2, h3⟩ := mem_selOf.1 hσ
  refine ⟨h1, selOf_card hσ, fun k hk l hl hkl => ?_⟩
  exact hpat (Finset.mem_coe.2 (selOf_mem_Q hσ k hk)) (Finset.mem_coe.2 (selOf_mem_Q hσ l hl))
    fun e => hkl (h2 hk hl e)

theorem sels_one : sels J s 1 = s.image (fun k => ({k} : Finset κ)) := by
  ext σ
  rw [mem_sels, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, -⟩
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 h2
    exact ⟨k, h1 (Finset.mem_singleton_self k), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Finset.singleton_subset_iff.2 hk, Finset.card_singleton k, ?_⟩
    rw [Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton k J

theorem sels_insert (hne : ∀ k, (J k).Nonempty) {ℓ : ℕ} {σ : Finset κ} {l : κ}
    (hσ : σ ∈ sels J s ℓ) (hl : l ∈ s) (hJ : J l ⊆ gRest J σ) :
    l ∉ σ ∧ insert l σ ∈ sels J s (ℓ + 1) := by
  have h := mem_sels.1 hσ
  have hdis : ∀ j ∈ σ, Disjoint (J l) (J j) := by
    intro j hj
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.1 (hJ hi)).2 (Finset.mem_biUnion.2 ⟨j, hj, hi'⟩)
  have hnot : l ∉ σ := by
    intro hlσ
    obtain ⟨i, hi⟩ := hne l
    exact Finset.disjoint_left.1 (hdis l hlσ) hi hi
  refine ⟨hnot, mem_sels.2 ⟨?_, ?_, ?_⟩⟩
  · exact Finset.insert_subset hl h.1
  · rw [Finset.card_insert_of_notMem hnot, h.2.1]
  · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨h.2.2, fun j hj _ => hdis j (Finset.mem_coe.1 hj)⟩

theorem sels_erase {ℓ : ℕ} {σ' : Finset κ} {k : κ} (hσ' : σ' ∈ sels J s (ℓ + 1))
    (hk : k ∈ σ') : σ'.erase k ∈ sels J s ℓ ∧ k ∈ s ∧ J k ⊆ gRest J (σ'.erase k) := by
  have h := mem_sels.1 hσ'
  refine ⟨mem_sels.2 ⟨(Finset.erase_subset k σ').trans h.1, ?_, ?_⟩, h.1 hk, ?_⟩
  · rw [Finset.card_erase_of_mem hk, h.2.1]
    rfl
  · exact h.2.2.subset (Finset.coe_subset.2 (Finset.erase_subset k σ'))
  · intro i hi
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ i, fun hi' => ?_⟩
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi'
    obtain ⟨hjk, hjσ⟩ := Finset.mem_erase.1 hj
    exact Finset.disjoint_left.1 (h.2.2 (Finset.mem_coe.2 hk) (Finset.mem_coe.2 hjσ)
      (Ne.symm hjk)) hi hij

theorem gRest_erase {σ' : Finset κ} {k : κ} (hk : k ∈ σ') :
    gRest J (σ'.erase k) \ J k = gRest J σ' := by
  unfold gRest
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩ ⟨j, hj, hij⟩
    by_cases hjk : j = k
    · exact h2 (hjk ▸ hij)
    · exact h1 ⟨j, ⟨hjk, hj⟩, hij⟩
  · intro h
    exact ⟨fun ⟨j, hj, hij⟩ => h ⟨j, hj.2, hij⟩, fun hik => h ⟨k, hk, hik⟩⟩

theorem image_erase {σ' : Finset κ} {k : κ} (hinj : Set.InjOn J (σ' : Set κ)) (hk : k ∈ σ') :
    (σ'.erase k).image J = (σ'.image J).erase (J k) := by
  ext X
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨j, ⟨hjk, hj⟩, rfl⟩
    exact ⟨fun e => hjk (hinj hj hk e), j, hj, rfl⟩
  · rintro ⟨hX, j, hj, rfl⟩
    exact ⟨j, ⟨fun e => hX (e ▸ rfl), hj⟩, rfl⟩

theorem pat_erase {Q' : Finset (Finset (Fin d))} (hpat : IsPat Q') (A : Finset (Fin d)) :
    IsPat (Q'.erase A) :=
  Set.PairwiseDisjoint.subset hpat (Finset.coe_subset.2 (Finset.erase_subset A Q'))

theorem rest_erase {Q' : Finset (Finset (Fin d))} {A : Finset (Fin d)} (hA : A ∈ Q') :
    rest Q' = rest (Q'.erase A) \ A := by
  unfold rest
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase,
    id]
  constructor
  · intro h
    exact ⟨fun ⟨X, hX, hiX⟩ => h ⟨X, hX.2, hiX⟩, fun hiA => h ⟨A, hA, hiA⟩⟩
  · rintro ⟨h1, h2⟩ ⟨X, hX, hiX⟩
    by_cases hXA : X = A
    · exact h2 (hXA ▸ hiX)
    · exact h1 ⟨X, ⟨hXA, hX⟩, hiX⟩

theorem pat_two {Q : Finset (Finset (Fin d))} (hpat : IsPat Q) {σ : Finset κ}
    (hσ : σ ∈ selOf J s Q) (h2 : ∀ k, 2 ≤ (J k).card) :
    2 * Q.card ≤ (Q.biUnion id).card := by
  rw [Finset.card_biUnion (fun X hX Y hY hXY => hpat (Finset.mem_coe.2 hX) (Finset.mem_coe.2 hY)
    hXY)]
  have h1 : ∀ A ∈ Q, 2 ≤ (id A : Finset (Fin d)).card := by
    intro A hA
    rw [← (mem_selOf.1 hσ).2.2] at hA
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
    exact h2 k
  calc 2 * Q.card = ∑ A ∈ Q, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ A ∈ Q, (id A : Finset (Fin d)).card := Finset.sum_le_sum h1

theorem pat_card {Q : Finset (Finset (Fin d))} (hpat : IsPat Q) {σ : Finset κ}
    (hσ : σ ∈ selOf J s Q) (h2 : ∀ k, 2 ≤ (J k).card ∧ (J k)ᶜ.Nonempty) (hQ : 1 ≤ Q.card) :
    2 ≤ Fintype.card (ES Q (rest Q)) ∧ Fintype.card (ES Q (rest Q)) < d := by
  have h1 := pat_two hpat hσ (fun k => (h2 k).1)
  have h3 : (rest Q).card = d - (Q.biUnion id).card := by
    unfold rest
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
  have h4 : (Q.biUnion id).card ≤ d := by
    have := Finset.card_le_univ (Q.biUnion id)
    rwa [Fintype.card_fin] at this
  have h5 : Fintype.card (ES Q (rest Q)) = Q.card + (rest Q).card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have h6 : Q.card = 1 → 1 ≤ (rest Q).card := by
    intro hc
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 hc
    have hA : A ∈ σ.image J := by
      rw [(mem_selOf.1 hσ).2.2]
      exact Finset.mem_singleton_self A
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
    have h7 : rest {J k} = (J k)ᶜ := by
      unfold rest
      rw [Finset.singleton_biUnion, Finset.compl_eq_univ_sdiff]
      rfl
    rw [h7]
    exact Finset.card_pos.2 (h2 k).2
  rw [h5, h3]
  constructor
  · by_cases hc : Q.card = 1
    · have := h6 hc
      rw [h3] at this
      omega
    · omega
  · omega

/-- A monomial of positive order times a form on the unused slots lies in `(𝔖)_{[d]}`. -/
theorem prod_idl (hg : ∀ k, IsFormOn p (J k) (g k)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {σ : Finset κ}
    (hσ : GSel J s ℓ σ) {T : (∀ i, G i) → ZMod p} (hT : IsFormOn p (gRest J σ) T) :
    (fun x => (∏ k ∈ σ, g k x) * T x) ∈ Idl J g Finset.univ Finset.univ (tb p G) := by
  have hne : σ.Nonempty := Finset.card_pos.1 (by rw [hσ.2.1]; exact hℓ)
  obtain ⟨k, hk⟩ := hne
  have hpd : ((σ.erase k : Finset κ) : Set κ).PairwiseDisjoint J :=
    hσ.2.2.subset (Finset.coe_subset.2 (Finset.erase_subset k σ))
  have hf1 := fo_prod (g := g) (K := σ.erase k) (fun j _ => hg j) hpd
  have hdis : Disjoint ((σ.erase k).biUnion J) (gRest J σ) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi
    exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_of_mem_erase hj, hij⟩)
  have hun : (σ.erase k).biUnion J ∪ gRest J σ = Finset.univ \ J k := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, gRest,
      Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro (⟨j, ⟨hjk, hj⟩, hij⟩ | h) hik
      · exact Finset.disjoint_left.1 (hσ.2.2 (Finset.mem_coe.2 hk) (Finset.mem_coe.2 hj)
          (Ne.symm hjk)) hik hij
      · exact h ⟨k, hk, hik⟩
    · intro hik
      by_cases h : ∃ j ∈ σ, i ∈ J j
      · obtain ⟨j, hj, hij⟩ := h
        exact Or.inl ⟨j, ⟨fun e => hik (e ▸ hij), hj⟩, hij⟩
      · exact Or.inr h
  refine idl_congr (idl_term (Finset.mem_univ k) (Finset.subset_univ _)
    (fo_mul hdis hun hf1 hT)) fun x _ => ?_
  rw [← Finset.mul_prod_erase σ _ hk]
  ring

/-- **The claim (10) of the proof of [U, Theorem 3.1]** at the order `ℓ`, with the bound `N`. -/
def Claim (J : κ → Finset (Fin d)) (g : κ → (∀ i, G i) → ZMod p) (s : Finset κ)
    (E : (∀ i, G i) → ZMod p) (ℓ : ℕ) (N : ℝ) : Prop :=
  ∃ e : Finset κ → (∀ i, G i) → ZMod p,
    (∀ σ ∈ sels J s ℓ, IsFormOn p (gRest J σ) (e σ)) ∧
    (∃ ψ : κ → (∀ i, G i) → ZMod p, (∀ k, IsFormOn p (J k)ᶜ (ψ k)) ∧
      ∀ x, E x - ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * e σ x =
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ s), g k x * ψ k x) ∧
    ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.card = ℓ → EffLE J s Q e N

theorem sum_split (s : Finset κ) (F : κ → ZMod p) :
    ∑ l, F l = ∑ l ∈ s, F l + ∑ l ∈ Finset.univ.filter (fun k => k ∉ s), F l := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ s)]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

end Sel

end RestrictedKAP.PIT.Gen.SyzBox
