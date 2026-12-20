module

public import RestrictedKAP.PIT.GenVS7

/-!
# The order induction of [R, Theorem 5.1]: the step `ℓ → ℓ + 1`

Reference: [R] = `thm14_reinsertion.tex`, proof of Theorem 5.1, Steps 1–5.

* `inv_step` : **the step `ℓ → ℓ + 1`**: `Inv ℓ N ρ` gives
  `Inv (ℓ + 1) (d C_OS (1 + C_M) N) (ρ + K (C_M + C_OS (1 + C_M)) N)`, `K` the number of sets of
  subsets of `[d]`, from the statement of [R, Lemma 3.5]/`M(d_Q, h)` (`ParamSlot`) and
  [R, Lemma 3.3] (`OSU`) on the effective slots of the patterns, and the regular-sequence
  property of `𝔅' = 𝔅 ∖ H`.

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

/-- **The step `ℓ → ℓ + 1`** of the proof of [R, Theorem 5.1]. -/
theorem inv_step {j : Fin d} {h : ℕ} {Os : Finset κ} {P : κ → (∀ i, G i) → ZMod p} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {L CM COS N ρ : ℝ} (hCM : 0 ≤ CM) (hCOS : 0 ≤ COS) (hN : 0 ≤ N)
    (hg : ∀ k, IsFormOn p (J k) (g k)) (hne : ∀ k, (J k).Nonempty)
    (hUI : UnInd J g Finset.univ (tb p G))
    (hsl : ∀ A : Finset (Fin d), 2 ≤ A.card → Slope J g Finset.univ A (tb p G) L)
    (hdeg : ∀ k, j ∈ J k → (J k).card ≤ h) (hOs : ∀ k ∈ Os, j ∉ J k)
    (hreg : ∀ T, T ⊆ Finset.univ.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) → T.Nonempty →
      ∃ k ∈ T, Reg J g T k)
    (hPS : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
      j ∈ rest Q → (∃ k, (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q) →
      ParamSlot p (ES Q (rest Q)) h L CM)
    (hOS : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
      OSU p (ES Q (rest Q)) L COS)
    (hinv : Inv J g j h Os P ℓ N ρ) :
    Inv J g j h Os P (ℓ + 1) (d * (COS * ((1 + CM) * N)))
      (ρ + (Fintype.card (Finset (Finset (Fin d))) : ℝ) * ((CM + COS * (1 + CM)) * N)) := by
  classical
  obtain ⟨o, pc, e, ho, hpc, he, hrel, hEff, htrk⟩ := hinv
  set s := sOf J j Os with hs
  have hsS : ∀ k ∈ s, j ∉ J k ∧ k ∉ Os := fun k hk => (Finset.mem_filter.1 hk).2
  have hM : (0 : ℝ) ≤ COS * ((1 + CM) * N) :=
    mul_nonneg hCOS (mul_nonneg (by linarith) hN)
  have hcN : (0 : ℝ) ≤ (CM + COS * (1 + CM)) * N :=
    mul_nonneg (add_nonneg hCM (mul_nonneg hCOS (by linarith))) hN
  have hpatσ : ∀ σ ∈ sels J s ℓ, IsPat (σ.image J) ∧ (σ.image J).card = ℓ ∧
      σ ∈ selOf J s (σ.image J) := fun σ hσ =>
    ⟨gSel_pat (mem_sels.1 hσ), gSel_card_image hne (mem_sels.1 hσ),
      gSel_selOf hne (mem_sels.1 hσ)⟩
  have hselsOf : ∀ Q : Finset (Finset (Fin d)), IsPat Q → Q.card = ℓ → ∀ σ ∈ selOf J s Q,
      σ ∈ sels J s ℓ ∧ gRest J σ = rest Q := fun Q hpat hcard σ hσ =>
    ⟨mem_sels.2 (hcard ▸ gSel_of_selOf hpat hσ), gRest_eq (mem_selOf.1 hσ).2.2⟩
  have hQfacts : ∀ Q : Finset (Finset (Fin d)), ∀ σ ∈ selOf J s Q,
      (∀ A ∈ Q, A.Nonempty) ∧ j ∈ rest Q := by
    intro Q σ hσ
    obtain ⟨h1, h2, h3⟩ := mem_selOf.1 hσ
    constructor
    · intro A hA
      rw [← h3] at hA
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA
      exact hne k
    · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ j, fun hj => ?_⟩
      obtain ⟨A, hA, hjA⟩ := Finset.mem_biUnion.1 hj
      rw [← h3] at hA
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hA
      exact (hsS k (h1 hk)).1 hjA
  -- Step 1
  have hcmp := inv_cmp hg hne hdeg hOs hreg ho hpc he hrel
  -- Steps 2, 3 for every pattern
  have hdata : ∀ Q : Finset (Finset (Fin d)), ∃ (pf : κ → Finset κ → (∀ i, G i) → ZMod p)
      (n : ℕ) (Q₁ : Fin n → Finset (Finset (Fin d))) (D₁ : Fin n → Finset (Fin d))
      (c : Fin n → κ → Finset κ → (∀ i, G i) → ZMod p)
      (Γ : Fin n → Finset κ → (∀ i, G i) → ZMod p), IsPat Q → Q.card = ℓ →
      ((∀ k, (j ∈ J k ∧ (J k).card = h) → J k ⊆ rest Q → ∀ σ ∈ selOf J s Q,
        (fun x => pc k σ x - pf k σ x) ∈ Idl J g Finset.univ (rest Q \ J k) (tb p G)) ∧
      (n : ℝ) ≤ COS * ((1 + CM) * N) ∧
      (∀ b, Q₁ b ⊆ Q ∧ D₁ b ⊆ rest Q ∧ ((Q₁ b).Nonempty ∨ (D₁ b).Nonempty) ∧
        ((Q \ Q₁ b).Nonempty ∨ (rest Q \ D₁ b).Nonempty) ∧
        (∀ k τ, J k ⊆ D₁ b → IsFormOn p (D₁ b \ J k) (c b k τ)) ∧
        ∀ τ, IsFormOn p (rest Q \ D₁ b) (Γ b τ)) ∧
      (∀ σ ∈ selOf J s Q, ∀ x, e σ x - ∑ k ∈ Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ rest Q), g k x * pf k σ x =
        ∑ b, (∑ l ∈ Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h) ∧ J l ⊆ D₁ b),
            g l x * c b l (σ.filter fun k => J k ∈ Q₁ b) x) *
          Γ b (σ.filter fun k => J k ∉ Q₁ b) x) ∧
      ∀ I, j ∈ I → I.card = h → I ⊆ rest Q → ∃ r : ℕ, (r : ℝ) ≤ (CM + COS * (1 + CM)) * N ∧
        TrkLE J g ∅ I (tb p G) (Finset.univ.filter fun k => J k = I)
          (fun k x => ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) * pf k σ x) r) := by
    intro Q
    by_cases hQ : IsPat Q ∧ Q.card = ℓ ∧ (selOf J s Q).Nonempty
    · obtain ⟨hpat, hcard, σ₀, hσ₀⟩ := hQ
      have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hQne', hjR⟩ := hQfacts Q σ₀ hσ₀
      obtain ⟨pf, n, Q₁, D₁, c, Γ, h1, h2, h3, h4, h5⟩ := pat_step (s := s) hpat hQne' hQne hCM
        hCOS hjR (hPS Q hpat hQne hQne' hjR) (hOS Q hpat hQne hQne') hg hne hUI hsl hdeg e pc
        (fun σ hσ => by
          have := he σ (hselsOf Q hpat hcard σ hσ).1
          rwa [(hselsOf Q hpat hcard σ hσ).2] at this)
        (fun k hk hkR σ hσ => by
          have := hpc k hk σ (hselsOf Q hpat hcard σ hσ).1
            (by rw [(hselsOf Q hpat hcard σ hσ).2]; exact hkR)
          rwa [(hselsOf Q hpat hcard σ hσ).2] at this)
        (hEff Q hpat hcard)
        (fun σ hσ => by
          have := hcmp σ (hselsOf Q hpat hcard σ hσ).1
          rwa [(hselsOf Q hpat hcard σ hσ).2] at this)
      exact ⟨pf, n, Q₁, D₁, c, Γ, fun _ _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · refine ⟨fun _ _ _ => 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun hpat hcard => ?_⟩
      have hemp : selOf J s Q = ∅ := by
        by_contra hcon
        exact hQ ⟨hpat, hcard, Finset.nonempty_of_ne_empty hcon⟩
      refine ⟨fun k _ _ σ hσ => ?_, by simpa using hM, fun b => b.elim0, fun σ hσ => ?_,
        fun I _ _ _ => ⟨0, by simpa using hcN, ?_⟩⟩
      · rw [hemp] at hσ
        exact absurd hσ (Finset.notMem_empty _)
      · rw [hemp] at hσ
        exact absurd hσ (Finset.notMem_empty _)
      · refine trk_ext (trk_zero (P := fun _ _ => 0) fun k _ => idl_zero) fun k _ x => ?_
        rw [hemp, Finset.sum_empty]
  choose pfQ nQ Q₁Q D₁Q cQ ΓQ hQd using hdata
  -- Step 5: the coefficients of the generators
  obtain ⟨T, hT2, hT3, hT1, hEff'⟩ := rhs_step (s := s) (g := g) hne (ℓ := ℓ) hM
    (fun k => j ∈ J k ∧ (J k).card = h) nQ Q₁Q D₁Q cQ ΓQ
    (fun Q hpat hcard => ⟨(hQd Q hpat hcard).2.1, (hQd Q hpat hcard).2.2.1⟩)
  have hR : ∀ σ ∈ sels J s ℓ, ∀ x, e σ x - ∑ k ∈ Finset.univ.filter
        (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ),
        g k x * pfQ (σ.image J) k σ x =
      ∑ l ∈ Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h)), g l x * T σ l x := by
    intro σ hσ x
    obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
    rw [← hT1 σ hσ x, ← (hQd _ hpat hcard).2.2.2.1 σ hsel x, gRest_eq rfl]
  -- the trivial tuples `p - p♭`
  have hUex : ∀ k σ, ∃ ψ : κ → (∀ i, G i) → ZMod p, (j ∈ J k ∧ (J k).card = h) →
      σ ∈ sels J s ℓ → J k ⊆ gRest J σ →
      ((∀ l, J l ⊆ gRest J σ \ J k → IsFormOn p ((gRest J σ \ J k) \ J l) (ψ l)) ∧
        ∀ x, pc k σ x - pfQ (σ.image J) k σ x =
          ∑ l ∈ Finset.univ.filter (fun l => J l ⊆ gRest J σ \ J k), g l x * ψ l x) := by
    intro k σ
    by_cases hc : (j ∈ J k ∧ (J k).card = h) ∧ σ ∈ sels J s ℓ ∧ J k ⊆ gRest J σ
    · obtain ⟨hk, hσ, hkR⟩ := hc
      obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ hσ
      have h1 := (hQd _ hpat hcard).1 k hk (by rw [← gRest_eq rfl]; exact hkR) σ hsel
      rw [← gRest_eq (rfl : σ.image J = σ.image J)] at h1
      obtain ⟨ψ, h2, h3⟩ := h1
      exact ⟨ψ, fun _ _ _ => ⟨fun l hl => h2 l (Finset.mem_univ l) hl,
        fun x => h3 x (onS_top _ _)⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose U hU' using hUex
  -- the new data
  set o' : κ → (∀ i, G i) → ZMod p := fun k x => o k x +
    ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ), (∏ l ∈ σ, g l x) *
      ∑ l ∈ Os.filter (fun l => J l ⊆ gRest J σ \ J k), g l x * U k σ l x with ho'
  set pc' : κ → Finset κ → (∀ i, G i) → ZMod p :=
    fun k σ' x => ∑ l ∈ σ', U k (σ'.erase l) l x with hpc'
  set e' : Finset κ → (∀ i, G i) → ZMod p :=
    fun σ' x => ∑ l ∈ σ', T (σ'.erase l) l x with he'
  -- the identity for the new tuples
  have hstar : ∀ k, (j ∈ J k ∧ (J k).card = h) → ∀ x,
      Pexp J g s (ℓ + 1) o' pc' k x = Pexp J g s ℓ o pc k x -
        ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
          (∏ l ∈ σ, g l x) * pfQ (σ.image J) k σ x := by
    intro k hk x
    have h1 : ∀ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
        (∏ l ∈ σ, g l x) * pc k σ x - (∏ l ∈ σ, g l x) * pfQ (σ.image J) k σ x =
        (∏ l ∈ σ, g l x) * ∑ l ∈ Os.filter (fun l => J l ⊆ gRest J σ \ J k),
            g l x * U k σ l x +
          ∑ l ∈ s.filter (fun l => J l ⊆ gRest J σ \ J k),
            (∏ l ∈ σ, g l x) * (g l x * U k σ l x) := by
      intro σ hσ
      obtain ⟨hσ1, hσ2⟩ := Finset.mem_filter.1 hσ
      have h2 := (hU' k σ hk hσ1 hσ2).2 x
      have h3 := sum_scalar_split (J := J) (j := j) hOs
        (fun l => if J l ⊆ gRest J σ \ J k then g l x * U k σ l x else 0) (fun l hjl => by
          rw [if_neg]
          intro hsub
          exact (Finset.mem_sdiff.1 (hsub hjl)).2 hk.1)
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at h3
      rw [← mul_sub, h2, h3, mul_add, Finset.mul_sum (s := s.filter _)]
    unfold Pexp
    have h4 := sels_reindex (s := s) hne ℓ (J k) (fun σ l => U k σ l x) (fun k => g k x)
    have h5 : ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
        ((∏ l ∈ σ, g l x) * pc k σ x - (∏ l ∈ σ, g l x) * pfQ (σ.image J) k σ x) =
        ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
          (∏ l ∈ σ, g l x) * ∑ l ∈ Os.filter (fun l => J l ⊆ gRest J σ \ J k),
            g l x * U k σ l x +
        ∑ σ' ∈ (sels J s (ℓ + 1)).filter (fun σ' => J k ⊆ gRest J σ'),
          ∑ l ∈ σ', (∏ k ∈ σ', g k x) * U k (σ'.erase l) l x := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, h4]
    rw [Finset.sum_sub_distrib] at h5
    have h6 : ∑ σ' ∈ (sels J s (ℓ + 1)).filter (fun σ' => J k ⊆ gRest J σ'),
        (∏ l ∈ σ', g l x) * pc' k σ' x =
        ∑ σ' ∈ (sels J s (ℓ + 1)).filter (fun σ' => J k ⊆ gRest J σ'),
          ∑ l ∈ σ', (∏ k ∈ σ', g k x) * U k (σ'.erase l) l x :=
      Finset.sum_congr rfl fun σ' _ => by rw [hpc', Finset.mul_sum]
    rw [h6, ho']
    linear_combination -h5
  refine ⟨o', pc', e', fun k hk => ?_, fun k hk σ' hσ' hkR => ?_, fun σ' hσ' => ?_, ?_,
    hEff', fun I hjI hcI => ?_⟩
  · -- (1) the new `o`
    refine idl_add (ho k hk) (idl_sum _ _ fun σ hσ => ?_)
    obtain ⟨hσ1, hσ2⟩ := Finset.mem_filter.1 hσ
    refine idl_of_finset (Os.filter (fun l => J l ⊆ gRest J σ \ J k)) id
      (fun l x => (∏ l ∈ σ, g l x) * U k σ l x) (fun l hl => ?_) (fun x _ => ?_)
    · obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine ⟨hl1, fun i hi => Finset.mem_compl.2 (Finset.mem_sdiff.1 (hl2 hi)).2, ?_⟩
      have h1 := fo_prod (g := g) (K := σ) (fun l _ => hg l) (mem_sels.1 hσ1).2.2
      have h2 := (hU' k σ hk hσ1 hσ2).1 l hl2
      refine fo_mul ?_ (biU_union_aux hσ2 (hl2.trans Finset.sdiff_subset)) h1 h2
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).1).2 hi
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [id]; ring
  · -- (2) the new `p`
    refine fo_sum _ _ fun l hl => ?_
    have h3 := sels_erase hσ' hl
    have hgr := gRest_erase (J := J) hl
    have hkR' : J k ⊆ gRest J (σ'.erase l) := by
      rw [← hgr] at hkR
      exact hkR.trans Finset.sdiff_subset
    have hJl : J l ⊆ gRest J (σ'.erase l) \ J k := by
      intro i hi
      refine Finset.mem_sdiff.2 ⟨h3.2.2 hi, fun hik => ?_⟩
      have := hkR hik
      rw [← hgr] at this
      exact (Finset.mem_sdiff.1 this).2 hi
    have h4 := (hU' k (σ'.erase l) hk h3.1 hkR').1 l hJl
    rwa [sdiff_right_comm, hgr] at h4
  · -- (3) the new right-hand sides
    refine fo_sum _ _ fun k hk => ?_
    have h1 := hT2 _ (sels_erase hσ' hk).1 k
    rwa [gRest_erase hk] at h1
  · -- (4) the relation
    have hBqm : ∀ l ∈ BqOf J j h Os, ¬ (j ∈ J l ∧ (J l).card = h) := by
      intro l hl hm
      rcases (Finset.mem_filter.1 hl).2 with h1 | h1
      · exact hOs l h1 hm.1
      · omega
    have h1 : (fun x => ∑ l ∈ BqOf J j h Os, g l x *
        ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * T σ l x) ∈
        Idl J g (BqOf J j h Os) Finset.univ (tb p G) := by
      refine idl_of_finset (BqOf J j h Os) id
        (fun l x => ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * T σ l x)
        (fun l hl => ⟨hl, Finset.subset_univ _, fo_sum _ _ fun σ hσ => ?_⟩) (fun x _ => rfl)
      by_cases hlR : J l ⊆ gRest J σ
      · refine fo_mul ?_ (biU_union_aux2 hlR)
          (fo_prod (g := g) (K := σ) (fun k _ => hg k) (mem_sels.1 hσ).2.2) (hT2 σ hσ l)
        rw [Finset.disjoint_left]
        intro i hi hi'
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).2 hi
      · exact fo_ext (fo_zero _) fun x => by rw [hT3 σ hσ l hlR x, mul_zero]
    refine idl_congr (idl_add hrel h1) fun x _ => ?_
    -- the swap of the sums over `k ∈ H` and `σ`
    have e0 : ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
          (∏ l ∈ σ, g l x) * pfQ (σ.image J) k σ x =
        ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * ∑ k ∈ Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ),
            g k x * pfQ (σ.image J) k σ x := by
      have h5 : ∀ σ : Finset κ, Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ) =
          (Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h)).filter
            (fun k => J k ⊆ gRest J σ) := fun σ => (Finset.filter_filter _ _ _).symm
      simp only [h5, Finset.mul_sum]
      symm
      refine (sum_filter_comm (sels J s ℓ) _ (fun σ k => J k ⊆ gRest J σ) _).trans ?_
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have e1 : ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
        g k x * Pexp J g s (ℓ + 1) o' pc' k x =
        ∑ k ∈ Finset.univ.filter (fun k => j ∈ J k ∧ (J k).card = h),
          g k x * Pexp J g s ℓ o pc k x -
        ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * ∑ k ∈ Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ),
            g k x * pfQ (σ.image J) k σ x := by
      rw [← e0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk => by
        rw [hstar k (Finset.mem_filter.1 hk).2 x]
        ring
    -- the right-hand sides
    have e2 : ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * ∑ k ∈ Finset.univ.filter
          (fun k => (j ∈ J k ∧ (J k).card = h) ∧ J k ⊆ gRest J σ),
            g k x * pfQ (σ.image J) k σ x =
        ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * e σ x -
          ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) *
            ∑ l ∈ Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h)),
              g l x * T σ l x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ hσ => by
        rw [← hR σ hσ x]
        ring
    have e3 : ∀ σ ∈ sels J s ℓ,
        ∑ l ∈ Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h)), g l x * T σ l x =
        ∑ l ∈ BqOf J j h Os, g l x * T σ l x +
          ∑ l ∈ s.filter (fun l => J l ⊆ gRest J σ), g l x * T σ l x := by
      intro σ hσ
      have hsp : Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h)) =
          BqOf J j h Os ∪ s := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, BqOf, hs,
          sOf]
        have := hdeg l
        have := hOs l
        constructor
        · intro hm
          by_cases hjl : j ∈ J l
          · left
            right
            refine ⟨hjl, ?_⟩
            have h7 := hdeg l hjl
            have h8 : (J l).card ≠ h := fun hh => hm ⟨hjl, hh⟩
            omega
          · by_cases hO : l ∈ Os
            · exact Or.inl (Or.inl hO)
            · exact Or.inr ⟨hjl, hO⟩
        · rintro ((h7 | h7) | h7) hm
          · exact hOs l h7 hm.1
          · omega
          · exact h7.1 hm.1
      have hdj : Disjoint (BqOf J j h Os) s := by
        rw [Finset.disjoint_left]
        intro k hk hk'
        obtain ⟨h7, h8⟩ := (Finset.mem_filter.1 hk').2
        rcases (Finset.mem_filter.1 hk).2 with h9 | h9
        · exact h8 h9
        · exact h7 h9.1
      rw [hsp, Finset.sum_union hdj]
      congr 1
      refine (Finset.sum_filter_of_ne fun l _ hne0 => ?_).symm
      by_contra hcon
      exact hne0 (by rw [hT3 σ hσ l hcon x, mul_zero])
    have e4 : ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) *
          ∑ l ∈ Finset.univ.filter (fun l => ¬ (j ∈ J l ∧ (J l).card = h)), g l x * T σ l x =
        ∑ l ∈ BqOf J j h Os, g l x * ∑ σ ∈ sels J s ℓ, (∏ k ∈ σ, g k x) * T σ l x +
          ∑ σ' ∈ sels J s (ℓ + 1), (∏ l ∈ σ', g l x) * e' σ' x := by
      have h7 := sels_reindex0 (s := s) hne ℓ (fun σ l => T σ l x) (fun k => g k x)
      have h8 : ∑ σ' ∈ sels J s (ℓ + 1), (∏ l ∈ σ', g l x) * e' σ' x =
          ∑ σ' ∈ sels J s (ℓ + 1), ∑ l ∈ σ', (∏ k ∈ σ', g k x) * T (σ'.erase l) l x :=
        Finset.sum_congr rfl fun σ' _ => by rw [he', Finset.mul_sum]
      rw [h8, ← h7, Finset.sum_congr rfl fun σ hσ => by rw [e3 σ hσ, mul_add],
        Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => by ring
      · exact Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
    rw [e1, e2, e4]
    ring
  · -- (6) the tuple products
    obtain ⟨r₀, hr₀, htr₀⟩ := htrk I hjI hcI
    set 𝒬 : Finset (Finset (Finset (Fin d))) :=
      Finset.univ.filter (fun Q => IsPat Q ∧ Q.card = ℓ ∧ I ⊆ rest Q) with h𝒬
    have hrQ : ∀ Q : Finset (Finset (Fin d)), ∃ r : ℕ, Q ∈ 𝒬 →
        ((r : ℝ) ≤ (CM + COS * (1 + CM)) * N ∧
        TrkLE J g ∅ I (tb p G) (Finset.univ.filter fun k => J k = I)
          (fun k x => ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) * pfQ Q k σ x) r) := by
      intro Q
      by_cases hQ : Q ∈ 𝒬
      · obtain ⟨hpat, hcard, hIR⟩ := (Finset.mem_filter.1 hQ).2
        obtain ⟨r, h1, h2⟩ := (hQd Q hpat hcard).2.2.2.2 I hjI hcI hIR
        exact ⟨r, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hQ⟩
    choose rQ hrQ' using hrQ
    have hsum := trk_sum 𝒬 (fun Q k x => ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) * pfQ Q k σ x) rQ
      (fun Q hQ => (hrQ' Q hQ).2)
    refine ⟨r₀ + ∑ Q ∈ 𝒬, rQ Q, ?_, trk_ext (trk_add htr₀ hsum) fun k hk x => ?_⟩
    · push_cast
      have h1 : ∑ Q ∈ 𝒬, (rQ Q : ℝ) ≤ 𝒬.card • ((CM + COS * (1 + CM)) * N) :=
        Finset.sum_le_card_nsmul _ _ _ fun Q hQ => (hrQ' Q hQ).1
      have h2 : (𝒬.card : ℝ) ≤ Fintype.card (Finset (Finset (Fin d))) :=
        Nat.cast_le.2 (Finset.card_le_univ _)
      rw [nsmul_eq_mul] at h1
      have h3 := mul_le_mul_of_nonneg_right h2 hcN
      linarith
    · have hkI : J k = I := (Finset.mem_filter.1 hk).2
      have hkm : j ∈ J k ∧ (J k).card = h := ⟨hkI ▸ hjI, hkI ▸ hcI⟩
      beta_reduce
      rw [hstar k hkm x]
      have hre : ∑ σ ∈ (sels J s ℓ).filter (fun σ => J k ⊆ gRest J σ),
          (∏ l ∈ σ, g l x) * pfQ (σ.image J) k σ x =
          ∑ Q ∈ 𝒬, ∑ σ ∈ selOf J s Q, (∏ l ∈ σ, g l x) * pfQ Q k σ x := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => σ.image J) (t := 𝒬)]
        · refine Finset.sum_congr rfl fun Q hQ => ?_
          obtain ⟨hpat, hcard, hIR⟩ := (Finset.mem_filter.1 hQ).2
          refine Finset.sum_congr ?_ fun σ hσ => ?_
          · ext σ
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩
              exact mem_selOf.2 ⟨(mem_sels.1 h1).1, gSel_inj hne (mem_sels.1 h1), h3⟩
            · intro hσ
              obtain ⟨h1, h2⟩ := hselsOf Q hpat hcard σ hσ
              exact ⟨⟨h1, by rw [h2, hkI]; exact hIR⟩, (mem_selOf.1 hσ).2.2⟩
          · rw [(mem_selOf.1 hσ).2.2]
        · intro σ hσ
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
          obtain ⟨hpat, hcard, hsel⟩ := hpatσ σ h1
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hpat, hcard, ?_⟩
          rw [← gRest_eq rfl, ← hkI]
          exact h2
      rw [hre]
      ring

end Step

end RestrictedKAP.PIT.Gen.SyzBox
