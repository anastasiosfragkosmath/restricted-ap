module

public import RestrictedAPInverse.Combinatorics.AbsgRich

/-!
# [QPU4genab] Claim `absBSGarithrich`

The claim `absBSGarithrich` with its steps (seven-tuples, Cauchy-Schwarz in the difference variables,
fourteen-tuples, the pairs property, and the transitivity closure)
(arXiv:2601.01682/genu4.tex L1336-L1352), for `X = G`, `K = 1`.

The graph `Π` (`PiGraph P`) has the edges `{x, x'}` with `P x x'` or `P x' x`. Walks of length 6 in `Π` are
tuples `z : Fin 7 → G`; each step is oriented forward (`P (z i) (z (i+1))`) or backward, and some orientation
pattern `ε` is shared by at least `1/64` of the walks (this replaces the symmetrisation of `P` in the source).
Passing to the consecutive differences, Cauchy-Schwarz gives many pairs `(z, z')` of `ε`-walks with the same
differences, hence `z' = z - δ` for the constant `δ = z 0 - z' 0`. Property `ppairsproperty` of `P`, the
symmetries (S2), (S3) and the chain lemma turn a quadruple `(z 0, z' 0, z 6, z' 6)` with many such pairs into a
quadruple of `𝒬₃₆`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A : Finset G} {Q : ℕ → Set (G × G × G × G)} {c c' : ℝ}

/-- **QPU4genab.absBSGarithrich** ([QPU4genab] L1336-L1352, `X = G`, `K = 1`): if `B₁, B₂` are dense sets with at
least `κ N^5` walks of length 6 in `Π` between any `b ∈ B₁`, `b' ∈ B₂`, the pairs of `P` with equal difference
form quadruples of `𝒬₆`, and `c' ≤ (β₁ β₂ κ)² / 2^{13} / 10`, then there are at least
`(β₁ β₂ κ)² / 2^{13} · N³` additive quadruples of `𝒬₃₆` in `B₁ × B₁ × B₂ × B₂`. -/
theorem AbsgSetup.rich_claim (h : AbsgSetup A Q c c') (P : G → G → Prop)
    (hPQ : ∀ x x' y y', P x x' → P y y' → x - x' = y - y' → (x, x', y, y') ∈ Q 6)
    (B₁ B₂ : Finset G) (κ β₁ β₂ : ℝ) (hκ : 0 < κ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hs₁ : β₁ * (Fintype.card G : ℝ) ≤ #B₁) (hs₂ : β₂ * (Fintype.card G : ℝ) ≤ #B₂)
    (hwalk : ∀ b ∈ B₁, ∀ b' ∈ B₂,
      κ * (Fintype.card G : ℝ) ^ 5 ≤ (#((PiGraph P).finsetWalkLength 6 b b') : ℝ))
    (hc' : c' ≤ (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 / 10) :
    (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 * (Fintype.card G : ℝ) ^ 3 ≤
      #(univ.filter fun q : G × G × G × G =>
        q ∈ Q 36 ∧ q.1 ∈ B₁ ∧ q.2.1 ∈ B₁ ∧ q.2.2.1 ∈ B₂ ∧ q.2.2.2 ∈ B₂) := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast h.card_pos
  set Wall : Finset (Fin 7 → G) := univ.filter fun z => z 0 ∈ B₁ ∧ z (Fin.last 6) ∈ B₂ ∧
    ∀ i : Fin 6, (PiGraph P).Adj (z i.castSucc) (z i.succ) with hWall
  -- (1) many walk tuples
  have hS : β₁ * β₂ * κ * N ^ 7 ≤ #Wall := by
    have hfib := card_eq_sum_card_fiberwise (s := Wall) (t := B₁ ×ˢ B₂)
      (f := fun z : Fin 7 → G => (z 0, z (Fin.last 6))) (by
        intro z hz
        simp only [Finset.mem_coe, hWall, mem_filter, mem_univ, true_and] at hz
        exact mem_product.2 ⟨hz.1, hz.2.1⟩)
    have hfibeq : ∀ p ∈ B₁ ×ˢ B₂, (Wall.filter fun z => (z 0, z (Fin.last 6)) = p) =
        chainSet (PiGraph P).Adj 6 p.1 p.2 := by
      intro p hp
      rw [mem_product] at hp
      ext z
      simp only [hWall, chainSet, mem_filter, mem_univ, true_and, Prod.ext_iff]
      constructor
      · rintro ⟨⟨_, _, hs⟩, h1, h2⟩
        exact ⟨h1, h2, hs⟩
      · rintro ⟨h1, h2, hs⟩
        exact ⟨⟨h1 ▸ hp.1, h2 ▸ hp.2, hs⟩, h1, h2⟩
    have hterm : ∀ p ∈ B₁ ×ˢ B₂, κ * N ^ 5 ≤ (#(Wall.filter fun z => (z 0, z (Fin.last 6)) = p) : ℝ) := by
      intro p hp
      rw [hfibeq p hp, ← card_walks_eq_chain]
      rw [mem_product] at hp
      exact hwalk _ hp.1 _ hp.2
    have hsum : (#(B₁ ×ˢ B₂) : ℝ) * (κ * N ^ 5) ≤ #Wall := by
      have := sum_le_sum (s := B₁ ×ˢ B₂) (f := fun _ => κ * N ^ 5)
        (g := fun p => (#(Wall.filter fun z => (z 0, z (Fin.last 6)) = p) : ℝ)) hterm
      rw [sum_const, nsmul_eq_mul] at this
      refine this.trans ?_
      exact_mod_cast hfib.symm.le
    have hprod : β₁ * β₂ * N ^ 2 ≤ (#(B₁ ×ˢ B₂) : ℝ) := by
      rw [card_product]; push_cast
      calc β₁ * β₂ * N ^ 2 = (β₁ * N) * (β₂ * N) := by ring
        _ ≤ _ := mul_le_mul hs₁ hs₂ (by positivity) (Nat.cast_nonneg _)
    have : 0 ≤ κ * N ^ 5 := by positivity
    calc β₁ * β₂ * κ * N ^ 7 = (β₁ * β₂ * N ^ 2) * (κ * N ^ 5) := by ring
      _ ≤ (#(B₁ ×ˢ B₂) : ℝ) * (κ * N ^ 5) := mul_le_mul_of_nonneg_right hprod this
      _ ≤ _ := hsum
  -- (2) a common orientation pattern
  have hpat : ∃ ε : Fin 6 → Bool, (#Wall : ℝ) / 64 ≤ #(oriWalks P B₁ B₂ ε) := by
    have hsub : Wall ⊆ univ.biUnion (oriWalks P B₁ B₂) := by
      intro z hz
      simp only [hWall, mem_filter, mem_univ, true_and] at hz
      simp only [mem_biUnion, mem_univ, true_and]
      refine ⟨fun i => decide (P (z i.castSucc) (z i.succ)), ?_⟩
      simp only [oriWalks, mem_filter, mem_univ, true_and]
      refine ⟨hz.1, hz.2.1, fun i => ?_⟩
      by_cases hP : P (z i.castSucc) (z i.succ)
      · simp [hP]
      · have := (hz.2.2 i).2
        simp [hP]
        tauto
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : (#Wall : ℝ) ≤ ∑ ε, (#(oriWalks P B₁ B₂ ε) : ℝ) := by exact_mod_cast h1
    obtain ⟨ε, -, hε⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin 6 → Bool))) (by simp)
      (f := fun _ => (#Wall : ℝ) / 64) (g := fun ε => (#(oriWalks P B₁ B₂ ε) : ℝ)) (by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        calc (64 : ℝ) * (#Wall / 64) = #Wall := by ring
          _ ≤ _ := h2)
    exact ⟨ε, hε⟩
  obtain ⟨ε, hWcard⟩ := hpat
  set W := oriWalks P B₁ B₂ ε with hW
  -- (3) Cauchy-Schwarz over the difference sequences
  set PP : Finset ((Fin 7 → G) × (Fin 7 → G)) := (W ×ˢ W).filter fun p => difSeq p.1 = difSeq p.2 with hPP
  have hCS : (#W : ℝ) ^ 2 ≤ N ^ 6 * #PP := by
    have := card_sq_le_card_pairs W difSeq
    simpa [Fintype.card_fun, hN] using this
  -- (4) pairs of walks give quadruples
  set Qd : Finset (G × G × G × G) := univ.filter fun q => q.1 - q.2.1 = q.2.2.1 - q.2.2.2 with hQd
  have hQdcard : (#Qd : ℝ) ≤ N ^ 3 := by
    have : #Qd ≤ #(univ : Finset (G × G × G)) := by
      refine card_le_card_of_injOn (fun q => (q.1, q.2.1, q.2.2.1)) (fun _ _ => mem_univ _) ?_
      intro q hq q' hq' hqq
      simp only [hQd, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq hq'
      simp only [Prod.mk.injEq] at hqq
      obtain ⟨h1, h2, h3⟩ := hqq
      have : q.2.2.2 = q'.2.2.2 := by
        have e1 : q.2.2.2 = q.2.2.1 - (q.1 - q.2.1) := by rw [hq]; abel
        have e2 : q'.2.2.2 = q'.2.2.1 - (q'.1 - q'.2.1) := by rw [hq']; abel
        rw [e1, e2, h1, h2, h3]
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 this))
    have h2 : (#Qd : ℝ) ≤ (#(univ : Finset (G × G × G)) : ℝ) := by exact_mod_cast this
    have h3 : (#(univ : Finset (G × G × G)) : ℝ) = N ^ 3 := by
      simp [card_univ, hN]; ring
    linarith
  let qm : (Fin 7 → G) × (Fin 7 → G) → G × G × G × G :=
    fun p => (p.1 0, p.2 0, p.1 (Fin.last 6), p.2 (Fin.last 6))
  have hconst : ∀ p ∈ PP, ∀ j : Fin 7, p.1 j - p.2 j = p.1 0 - p.2 0 := by
    intro p hp
    simp only [hPP, mem_filter] at hp
    exact diff_const 6 p.1 p.2 (fun i => congrFun hp.2 i)
  have hmapQd : ∀ p ∈ PP, qm p ∈ Qd := by
    intro p hp
    have h6 := hconst p hp (Fin.last 6)
    simp only [hQd, qm, mem_filter, mem_univ, true_and]
    exact h6.symm
  have hPPsum : (#PP : ℝ) = ∑ q ∈ Qd, (#(PP.filter fun p => qm p = q) : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := PP) (t := Qd) (f := qm) hmapQd
  -- (5) each fibre is bounded by a chain count
  have hfibchain : ∀ q ∈ Qd, #(PP.filter fun p => qm p = q) ≤
      (relMat (pairRel Q 6 (q.1 - q.2.1)) ^ 6) q.2.1 q.2.2.2 := by
    intro q hq
    rw [relMat_pow_apply]
    refine card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · intro p hp
      simp only [coe_filter, Set.mem_setOf_eq] at hp
      obtain ⟨hpPP, hpq⟩ := hp
      have hpPP' := hpPP
      simp only [hPP, mem_filter, mem_product, hW, oriWalks, mem_univ, true_and] at hpPP'
      obtain ⟨⟨⟨hz1_0, hz1_6, hz1⟩, ⟨hz2_0, hz2_6, hz2⟩⟩, hdif⟩ := hpPP'
      have hqm : p.1 0 = q.1 ∧ p.2 0 = q.2.1 ∧ p.1 (Fin.last 6) = q.2.2.1 ∧
          p.2 (Fin.last 6) = q.2.2.2 := by
        rw [← hpq]; simp [qm]
      have hconst' := hconst p hpPP
      simp only [chainSet, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      refine ⟨hqm.2.1, hqm.2.2.2, fun i => ?_⟩
      have hδ : q.1 - q.2.1 = p.1 0 - p.2 0 := by rw [hqm.1, hqm.2.1]
      have hz1' : p.1 i.castSucc = p.2 i.castSucc + (q.1 - q.2.1) := by
        rw [hδ, ← hconst' i.castSucc]; abel
      have hz2' : p.1 i.succ = p.2 i.succ + (q.1 - q.2.1) := by
        rw [hδ, ← hconst' i.succ]; abel
      have hdi : p.1 i.castSucc - p.1 i.succ = p.2 i.castSucc - p.2 i.succ := congrFun hdif i
      have hsym := h.symm 6 (by norm_num) (by norm_num)
      unfold pairRel
      rw [← hz1', ← hz2']
      have hi1 := hz1 i
      have hi2 := hz2 i
      by_cases hε : ε i = true
      · rw [if_pos hε] at hi1 hi2
        have hq6 := hPQ _ _ _ _ hi1 hi2 hdi
        exact (hsym _ _ _ _ hq6).2.2
      · rw [if_neg hε] at hi1 hi2
        have hdi' : p.1 i.succ - p.1 i.castSucc = p.2 i.succ - p.2 i.castSucc := by
          rw [← neg_sub, hdi, neg_sub]
        have hq6 := hPQ _ _ _ _ hi1 hi2 hdi'
        have h2' := (hsym _ _ _ _ hq6).2.1
        exact (hsym _ _ _ _ h2').2.2
    · intro p hp p' hp' hpp
      simp only [coe_filter, Set.mem_setOf_eq] at hp hp'
      have hc1 := hconst p hp.1
      have hc2 := hconst p' hp'.1
      have hq1 : p.1 0 - p.2 0 = q.1 - q.2.1 := by
        have := congrArg (fun r : G × G × G × G => r.1 - r.2.1) hp.2
        simpa [qm] using this
      have hq2 : p'.1 0 - p'.2 0 = q.1 - q.2.1 := by
        have := congrArg (fun r : G × G × G × G => r.1 - r.2.1) hp'.2
        simpa [qm] using this
      have hpp' : p.2 = p'.2 := hpp
      refine Prod.ext ?_ hpp'
      funext j
      have e1 : p.1 j = p.2 j + (p.1 0 - p.2 0) := by rw [← hc1 j]; abel
      have e2 : p'.1 j = p'.2 j + (p'.1 0 - p'.2 0) := by rw [← hc2 j]; abel
      rw [e1, e2, hq1, hq2, hpp']
  have hfibN : ∀ q ∈ Qd, (#(PP.filter fun p => qm p = q) : ℝ) ≤ N ^ 5 := by
    intro q hq
    have h1 := (hfibchain q hq).trans (relMat_pow_succ_le (pairRel Q 6 (q.1 - q.2.1)) 5 q.2.1 q.2.2.2)
    have h2 : ((#(PP.filter fun p => qm p = q) : ℕ) : ℝ) ≤ ((Fintype.card G ^ 5 : ℕ) : ℝ) :=
      Nat.cast_le.2 h1
    simpa [hN] using h2
  set θ : ℝ := (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 with hθ
  have hθpos : 0 < θ := by positivity
  set Good := Qd.filter fun q => θ * N ^ 5 ≤ (#(PP.filter fun p => qm p = q) : ℝ) with hGood
  have hgood : ∀ q ∈ Good, q ∈ Q 36 ∧ q.1 ∈ B₁ ∧ q.2.1 ∈ B₁ ∧ q.2.2.1 ∈ B₂ ∧ q.2.2.2 ∈ B₂ := by
    intro q hq
    rw [hGood, mem_filter] at hq
    obtain ⟨hqQd, hqθ⟩ := hq
    have hfibpos : 0 < (#(PP.filter fun p => qm p = q) : ℝ) := lt_of_lt_of_le (by positivity) hqθ
    have hne : (PP.filter fun p => qm p = q).Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast hfibpos
    obtain ⟨p, hp⟩ := hne
    rw [mem_filter] at hp
    obtain ⟨hpPP, hpq⟩ := hp
    simp only [hPP, mem_filter, mem_product, hW, oriWalks, mem_univ, true_and] at hpPP
    obtain ⟨⟨⟨h10, h16, _⟩, ⟨h20, h26, _⟩⟩, _⟩ := hpPP
    have hqm : p.1 0 = q.1 ∧ p.2 0 = q.2.1 ∧ p.1 (Fin.last 6) = q.2.2.1 ∧
        p.2 (Fin.last 6) = q.2.2.2 := by
      rw [← hpq]; simp [qm]
    refine ⟨?_, hqm.1 ▸ h10, hqm.2.1 ▸ h20, hqm.2.2.1 ▸ h16, hqm.2.2.2 ▸ h26⟩
    have hdiff : q.1 - q.2.1 = q.2.2.1 - q.2.2.2 := (mem_filter.1 hqQd).2
    have hch := h.chain_from_Q 6 (by norm_num) 6 (by norm_num) (q.1 - q.2.1) (θ / 2) (by positivity)
      5 (by norm_num) q.2.1 q.2.2.2 (by
        have h5 : (θ / 2 + ((5 : ℕ) : ℝ) * c') * N ^ 5 ≤ θ * N ^ 5 := by
          have : ((5 : ℕ) : ℝ) * c' ≤ θ / 2 := by push_cast; rw [hθ]; linarith
          have : 0 ≤ N ^ 5 := by positivity
          nlinarith
        refine h5.trans (hqθ.trans ?_)
        have := hfibchain q hqQd
        exact_mod_cast this)
    have e1 : q.2.1 + (q.1 - q.2.1) = q.1 := by abel
    have e2 : q.2.2.2 + (q.1 - q.2.1) = q.2.2.1 := by rw [hdiff]; abel
    rw [e1, e2] at hch
    simpa using hch
  set T : ℝ := (β₁ * β₂ * κ) ^ 2 / 2 ^ 12 * N ^ 8 with hT
  have hPPT : T ≤ #PP := by
    have h1 : β₁ * β₂ * κ * N ^ 7 / 64 ≤ #W := by linarith [hS, hWcard]
    have hS0 : 0 ≤ β₁ * β₂ * κ * N ^ 7 / 64 := by positivity
    have h2 : (β₁ * β₂ * κ * N ^ 7 / 64) ^ 2 ≤ (#W : ℝ) ^ 2 := pow_le_pow_left₀ hS0 h1 2
    have h3 : N ^ 6 * T ≤ N ^ 6 * #PP := by
      have : N ^ 6 * T = (β₁ * β₂ * κ * N ^ 7 / 64) ^ 2 := by rw [hT]; ring
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hsplit := sum_filter_add_sum_filter_not Qd
    (fun q => θ * N ^ 5 ≤ (#(PP.filter fun p => qm p = q) : ℝ))
    (fun q => (#(PP.filter fun p => qm p = q) : ℝ))
  have hG : ∑ q ∈ Good, (#(PP.filter fun p => qm p = q) : ℝ) ≤ #Good * N ^ 5 := by
    have := sum_le_sum (s := Good) (f := fun q => (#(PP.filter fun p => qm p = q) : ℝ))
      (g := fun _ => N ^ 5) (fun q hq => hfibN q (mem_filter.1 hq).1)
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hB : ∑ q ∈ Qd.filter (fun q => ¬ θ * N ^ 5 ≤ (#(PP.filter fun p => qm p = q) : ℝ)),
      (#(PP.filter fun p => qm p = q) : ℝ) ≤ θ * N ^ 8 := by
    have h1 := sum_le_sum (s := Qd.filter (fun q => ¬ θ * N ^ 5 ≤ (#(PP.filter fun p => qm p = q) : ℝ)))
      (f := fun q => (#(PP.filter fun p => qm p = q) : ℝ)) (g := fun _ => θ * N ^ 5)
      (fun q hq => (not_le.1 (mem_filter.1 hq).2).le)
    rw [sum_const, nsmul_eq_mul] at h1
    refine h1.trans ?_
    have h2 : (#(Qd.filter (fun q => ¬ θ * N ^ 5 ≤ (#(PP.filter fun p => qm p = q) : ℝ))) : ℝ) ≤ N ^ 3 := by
      refine le_trans ?_ hQdcard
      exact_mod_cast card_filter_le _ _
    have h3 : 0 ≤ θ * N ^ 5 := by positivity
    calc _ ≤ N ^ 3 * (θ * N ^ 5) := mul_le_mul_of_nonneg_right h2 h3
      _ = θ * N ^ 8 := by ring
  have hGoodcard : θ * N ^ 3 ≤ #Good := by
    have h1 : T ≤ #Good * N ^ 5 + θ * N ^ 8 := by
      have : (#PP : ℝ) = ∑ q ∈ Good, (#(PP.filter fun p => qm p = q) : ℝ) +
          ∑ q ∈ Qd.filter (fun q => ¬ θ * N ^ 5 ≤ (#(PP.filter fun p => qm p = q) : ℝ)),
            (#(PP.filter fun p => qm p = q) : ℝ) := by
        rw [hPPsum]; exact hsplit.symm
      linarith
    have hTθ : T = 2 * (θ * N ^ 8) := by rw [hT, hθ]; ring
    have : θ * N ^ 3 * N ^ 5 ≤ #Good * N ^ 5 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  refine hGoodcard.trans ?_
  have : #Good ≤ #(univ.filter fun q : G × G × G × G =>
      q ∈ Q 36 ∧ q.1 ∈ B₁ ∧ q.2.1 ∈ B₁ ∧ q.2.2.1 ∈ B₂ ∧ q.2.2.2 ∈ B₂) := by
    refine card_le_card fun q hq => ?_
    simp only [mem_filter, mem_univ, true_and]
    exact hgood q hq
  exact_mod_cast this

end RestrictedAPInverse.Combinatorics
