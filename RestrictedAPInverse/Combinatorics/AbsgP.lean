module

public import RestrictedAPInverse.Combinatorics.AbsgSetup

/-!
# [QPU4genab] Theorem 4.1, first half: the set `P` of pairs

The good pairs and difference pigeonhole, the graphs `Γ_d`, the path lemma for each `d`, the sixtuples chain claim
(with its base case and inductive step) and the symmetric set `P`
(arXiv:2601.01682/genu4.tex L1304-L1330), for `X = G`, `K = 1`, with the amended constants: the 6-path lemma gives `2^{-37} c^{11} n^5` walks.

* A pair of pairs `((x + d, x), (y + d, y))` is *good* if `(x + d, x, y + d, y) ∈ 𝒬₁`; `pairCount d` counts them.
* `D` is the set of nonzero `d` with at least `c N² / 4` good pairs of pairs (pigeonhole, `card_D`).
* `Gam d` is the graph on `G` whose edges are the good pairs of pairs of difference `d` (vertices outside
  `A ∩ (A - d)` are isolated). By the 6-path lemma it contains `P_d` with many 6-walks between its vertices.
* The chain lemma gives `(x+d, x, y+d, y) ∈ 𝒬₆` for all `x, y ∈ P_d` (Claim `sixtupleschainclaim`).
* `P x x'` means `x - x' ∈ D` and `x' ∈ P_{x - x'}`. Unlike the source, `P` is not symmetrised; instead the
  second half works with the orientation patterns of walks in the undirected graph with edges `P ∪ P⁻¹`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A : Finset G} {Q : ℕ → Set (G × G × G × G)} {c c' : ℝ}

/-- The number of good pairs of pairs of difference `d`: `#{(x, y) | (x + d, x, y + d, y) ∈ Q₁}`
(the source's `π(d)`, [QPU4genab] L1304). -/
noncomputable def pairCount (Q : ℕ → Set (G × G × G × G)) (d : G) : ℕ :=
  #(univ.filter fun p : G × G => (p.1 + d, p.1, p.2 + d, p.2) ∈ Q 1)

lemma pairCount_le (Q : ℕ → Set (G × G × G × G)) (d : G) :
    pairCount Q d ≤ Fintype.card G * Fintype.card G := by
  unfold pairCount
  calc _ ≤ #(univ : Finset (G × G)) := card_le_card (filter_subset _ _)
    _ = _ := by simp

lemma AbsgSetup.ncard_eq_sum (h : AbsgSetup A Q c c') :
    ((Q 1).ncard : ℝ) = ∑ d, (pairCount Q d : ℝ) := by
  set T : Finset (G × G × G) := univ.filter fun x => (x.2.1 + x.1, x.2.1, x.2.2 + x.1, x.2.2) ∈ Q 1
    with hT
  have hinj : Function.Injective (fun x : G × G × G => (x.2.1 + x.1, x.2.1, x.2.2 + x.1, x.2.2)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3, h4⟩ := hxy
    have : x.1 = y.1 := by
      have := h1; rw [h2] at this; exact add_left_cancel this
    exact Prod.ext this (Prod.ext h2 h4)
  have hQ : Q 1 = ↑(T.image fun x : G × G × G => (x.2.1 + x.1, x.2.1, x.2.2 + x.1, x.2.2)) := by
    ext q
    obtain ⟨a₁, a₂, a₃, a₄⟩ := q
    simp only [coe_image, coe_filter, hT, Set.mem_image, Set.mem_setOf_eq, mem_univ, true_and,
      Prod.exists, Prod.mk.injEq]
    constructor
    · intro hq
      have hadd := (h.quad 1 le_rfl (by norm_num) _ hq).2.2.2.2
      simp only at hadd
      refine ⟨a₁ - a₂, a₂, a₄, ?_, by abel, rfl, ?_, rfl⟩
      · have : a₂ + (a₁ - a₂) = a₁ := by abel
        have h3 : a₄ + (a₁ - a₂) = a₃ := by
          have : a₃ = a₁ + a₄ - a₂ := by rw [hadd]; abel
          rw [this]; abel
        rw [this, h3]; exact hq
      · have : a₄ + (a₁ - a₂) = a₃ := by
          have : a₃ = a₁ + a₄ - a₂ := by rw [hadd]; abel
          rw [this]; abel
        exact this
    · rintro ⟨d, x, y, hmem, h1, h2, h3, h4⟩
      rw [← h1, ← h2, ← h3, ← h4]
      exact hmem
  have hcard : (Q 1).ncard = #T := by
    rw [hQ, Set.ncard_coe_finset, card_image_of_injective _ hinj]
  have hsum : #T = ∑ d, pairCount Q d := by
    rw [hT, card_filter]
    rw [show (univ : Finset (G × G × G)) = (univ : Finset G) ×ˢ (univ : Finset (G × G)) from rfl,
      sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [pairCount, card_filter]
  rw [hcard, hsum]
  push_cast
  rfl

/-- The set of useful differences. -/
noncomputable def diffSet (Q : ℕ → Set (G × G × G × G)) (c : ℝ) : Finset G :=
  univ.filter fun d => d ≠ 0 ∧ c * (Fintype.card G : ℝ) ^ 2 / 4 ≤ pairCount Q d

/-- **Good pairs and difference pigeonhole** ([QPU4genab] L1304-L1305, `X = G`, `K = 1`):
`|D| ≥ c N / 2`, where `D` is the set of nonzero `d` with at least `c N² / 4` good pairs of pairs. -/
lemma AbsgSetup.card_diffSet (h : AbsgSetup A Q c c') :
    c * (Fintype.card G : ℝ) / 2 ≤ #(diffSet Q c) := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast h.card_pos
  have hc := h.hc
  have hcN : 8 ≤ c * N := by
    have := h.hN
    rw [div_le_iff₀ hc] at this
    linarith
  have hsum := h.ncard_eq_sum
  have h1 : c * N ^ 3 ≤ ∑ d, (pairCount Q d : ℝ) := by rw [← hsum]; exact h.large
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset G)
    (fun d => d ≠ 0 ∧ c * N ^ 2 / 4 ≤ pairCount Q d) (fun d => (pairCount Q d : ℝ))
  have hD : ∑ d ∈ univ.filter (fun d => d ≠ 0 ∧ c * N ^ 2 / 4 ≤ pairCount Q d), (pairCount Q d : ℝ) ≤
      #(diffSet Q c) * N ^ 2 := by
    have : ∀ d ∈ univ.filter (fun d => d ≠ 0 ∧ c * N ^ 2 / 4 ≤ pairCount Q d),
        (pairCount Q d : ℝ) ≤ N ^ 2 := by
      intro d _
      have := pairCount_le Q d
      have : (pairCount Q d : ℝ) ≤ (Fintype.card G : ℝ) * Fintype.card G := by exact_mod_cast this
      nlinarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    rfl
  have hnD : ∑ d ∈ univ.filter (fun d => ¬ (d ≠ 0 ∧ c * N ^ 2 / 4 ≤ pairCount Q d)),
      (pairCount Q d : ℝ) ≤ N * (c * N ^ 2 / 4) + N ^ 2 := by
    have hb : ∀ d ∈ univ.filter (fun d => ¬ (d ≠ 0 ∧ c * N ^ 2 / 4 ≤ pairCount Q d)),
        (pairCount Q d : ℝ) ≤ c * N ^ 2 / 4 + (if d = 0 then N ^ 2 else 0) := by
      intro d hd
      have hd' := (mem_filter.1 hd).2
      by_cases h0 : d = 0
      · rw [if_pos h0]
        have := pairCount_le Q d
        have : (pairCount Q d : ℝ) ≤ (Fintype.card G : ℝ) * Fintype.card G := by exact_mod_cast this
        have : 0 ≤ c * N ^ 2 / 4 := by positivity
        nlinarith
      · rw [if_neg h0]
        have : (pairCount Q d : ℝ) < c * N ^ 2 / 4 := by
          by_contra hge
          push_neg at hge
          exact hd' ⟨h0, hge⟩
        linarith
    refine (sum_le_sum hb).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => by positivity)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp [← hN]
  have h2 : N ^ 2 ≤ c * N ^ 3 / 4 := by
    have : 4 ≤ c * N := by linarith
    nlinarith [sq_nonneg N]
  have h3 : c * N ^ 3 / 2 ≤ #(diffSet Q c) * N ^ 2 := by
    nlinarith
  have hN2 : 0 < N ^ 2 := by positivity
  have : c * N / 2 * N ^ 2 ≤ #(diffSet Q c) * N ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this hN2

/-- The graph `Γ_d` ([QPU4genab] L1306): its edges are the good pairs of pairs of difference `d`
(vertices not in `A ∩ (A - d)` are isolated; loops are removed). -/
def Gam (Q : ℕ → Set (G × G × G × G)) (d : G) : SimpleGraph G where
  Adj u v := u ≠ v ∧ pairRel Q 1 d u v ∧ pairRel Q 1 d v u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma AbsgSetup.Gam_adj_iff (h : AbsgSetup A Q c c') (d u v : G) :
    (Gam Q d).Adj u v ↔ u ≠ v ∧ pairRel Q 1 d u v := by
  refine ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, ?_⟩⟩
  exact (h.symm 1 le_rfl (by norm_num) _ _ _ _ h'.2).1

lemma card_walks_Gam_le (Q : ℕ → Set (G × G × G × G)) (d x y : G) :
    #((Gam Q d).finsetWalkLength 6 x y) ≤ (relMat (pairRel Q 1 d) ^ 6) x y := by
  rw [card_walks_eq_pow]
  have : (Gam Q d).adjMatrix ℕ = relMat (Gam Q d).Adj := by
    ext u v
    simp [SimpleGraph.adjMatrix_apply, relMat]
  rw [this]
  exact relMat_pow_mono _ _ (fun u v h => h.2.1) 6 x y

/-- **The graphs `Γ_d`** ([QPU4genab] L1306-L1307, `X = G`, `K = 1`): for `d` with at least
`c N² / 4` good pairs of pairs, `Γ_d` has at least `c N² / 16` edges (as `N ≥ 8 c⁻¹`). -/
lemma AbsgSetup.card_edge_Gam (h : AbsgSetup A Q c c') (d : G)
    (hd : c * (Fintype.card G : ℝ) ^ 2 / 4 ≤ pairCount Q d) :
    c / 16 * (Fintype.card G : ℝ) ^ 2 ≤ #(Gam Q d).edgeFinset := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast h.card_pos
  have hc := h.hc
  have hcN : 8 ≤ c * N := by
    have := h.hN
    rw [div_le_iff₀ hc] at this
    linarith
  have h2 := (Gam Q d).two_mul_card_edgeFinset
  have hsub : (univ.filter fun p : G × G => (p.1 + d, p.1, p.2 + d, p.2) ∈ Q 1) ⊆
      (univ.filter fun p : G × G => (Gam Q d).Adj p.1 p.2) ∪ (univ : Finset G).diag := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_diag] at hp ⊢
    by_cases hpp : p.1 = p.2
    · right; exact hpp
    · left; exact (h.Gam_adj_iff d p.1 p.2).2 ⟨hpp, hp⟩
  have hcard : pairCount Q d ≤ #(univ.filter fun p : G × G => (Gam Q d).Adj p.1 p.2) +
      Fintype.card G := by
    calc pairCount Q d ≤ #((univ.filter fun p : G × G => (Gam Q d).Adj p.1 p.2) ∪
          (univ : Finset G).diag) := card_le_card hsub
      _ ≤ _ := by
        refine (card_union_le _ _).trans ?_
        rw [diag_card, card_univ]
  have hcardR : (pairCount Q d : ℝ) ≤ (#(univ.filter fun p : G × G => (Gam Q d).Adj p.1 p.2) : ℝ) + N := by
    rw [hN]; exact_mod_cast hcard
  have h2R : 2 * (#(Gam Q d).edgeFinset : ℝ) = #(univ.filter fun p : G × G => (Gam Q d).Adj p.1 p.2) := by
    exact_mod_cast h2
  have : N * 1 ≤ c * N ^ 2 / 8 := by nlinarith
  nlinarith

/-- **Path lemma for each `d`, sixtuples chain claim and the symmetric set `P`**
([QPU4genab] L1308-L1330, `X = G`, `K = 1`, amended constants): there is a set `P` of ordered pairs `(x, x')` of
elements of `A`, with `x ≠ x'`, at least `c² N² / 2^{10}` of them, such that any two pairs of `P` with the same
difference form a quadruple of `𝒬₆`, provided `c' ≤ 2^{-37} (c/16)^{11} / 10`. -/
theorem AbsgSetup.exists_P (h : AbsgSetup A Q c c')
    (hc'θ : c' ≤ 1 / 2 ^ 37 * (c / 16) ^ 11 / 10) :
    ∃ P : G → G → Prop, (∀ x x', P x x' → x ∈ A ∧ x' ∈ A ∧ x ≠ x') ∧
      (∀ x x' y y', P x x' → P y y' → x - x' = y - y' → (x, x', y, y') ∈ Q 6) ∧
      c ^ 2 / 2 ^ 10 * (Fintype.card G : ℝ) ^ 2 ≤ #(univ.filter fun p : G × G => P p.1 p.2) := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast h.card_pos
  have hc := h.hc
  set D := diffSet Q c with hD
  have hex : ∀ d ∈ D, ∃ X : Finset G, 1 / 2 ^ 5 * (c / 16) * N ≤ #X ∧
      ∀ x ∈ X, ∀ y ∈ X, 1 / 2 ^ 37 * (c / 16) ^ 11 * N ^ 5 ≤ (#((Gam Q d).finsetWalkLength 6 x y) : ℝ) := by
    intro d hd
    have hd' : c * N ^ 2 / 4 ≤ pairCount Q d := (mem_filter.1 hd).2.2
    exact gowerspathssingle (Gam Q d) (Fintype.card G) rfl (c / 16) (by positivity)
      (h.card_edge_Gam d hd')
  choose! X hXsize hXwalk using hex
  set θw : ℝ := 1 / 2 ^ 37 * (c / 16) ^ 11 with hθw
  have hθpos : 0 < θw := by positivity
  -- chain counts between vertices of `X d`
  have hchain : ∀ d ∈ D, ∀ x ∈ X d, ∀ y ∈ X d,
      θw * N ^ 5 ≤ ((relMat (pairRel Q 1 d) ^ 6) x y : ℝ) := by
    intro d hd x hx y hy
    refine (hXwalk d hd x hx y hy).trans ?_
    exact_mod_cast card_walks_Gam_le Q d x y
  have hmem : ∀ d ∈ D, ∀ x ∈ X d, x ∈ A ∧ x + d ∈ A := by
    intro d hd x hx
    have h1 := hchain d hd x hx x hx
    have h2 : 0 < ((relMat (pairRel Q 1 d) ^ (5 + 1)) x x : ℝ) :=
      lt_of_lt_of_le (by positivity) h1
    obtain ⟨w, hw⟩ := exists_step_left (pairRel Q 1 d) 5 x x (by exact_mod_cast h2)
    have hq := h.quad 1 le_rfl (by norm_num) _ hw
    simp only at hq
    exact ⟨hq.2.1, hq.1⟩
  have hQ6 : ∀ d ∈ D, ∀ x ∈ X d, ∀ y ∈ X d, (x + d, x, y + d, y) ∈ Q 6 := by
    intro d hd x hx y hy
    have h1 := hchain d hd x hx y hy
    have := h.chain_from_Q 1 le_rfl 6 (by norm_num) d (θw / 2) (by positivity) 5 (by norm_num) x y (by
      have h5 : (θw / 2 + ((5 : ℕ) : ℝ) * c') * N ^ 5 ≤ θw * N ^ 5 := by
        have : ((5 : ℕ) : ℝ) * c' ≤ θw / 2 := by push_cast; rw [hθw]; linarith
        have : 0 ≤ N ^ 5 := by positivity
        nlinarith
      exact h5.trans h1)
    simpa using this
  refine ⟨fun x x' => x - x' ∈ D ∧ x' ∈ X (x - x'), ?_, ?_, ?_⟩
  · rintro x x' ⟨hD1, hD2⟩
    have hne : x - x' ≠ 0 := (mem_filter.1 hD1).2.1
    have := hmem _ hD1 _ hD2
    refine ⟨?_, this.1, fun hxx => hne (by rw [hxx, sub_self])⟩
    have h2 := this.2
    rwa [show x' + (x - x') = x by abel] at h2
  · rintro x x' y y' ⟨hD1, hD2⟩ ⟨hD3, hD4⟩ hdiff
    have hy' : y' ∈ X (x - x') := by rw [hdiff]; exact hD4
    have := hQ6 _ hD1 _ hD2 y' hy'
    rw [show x' + (x - x') = x by abel, hdiff, show y' + (y - y') = y by abel] at this
    exact this
  · -- counting
    have hinj : Set.InjOn (fun z : (Σ _ : G, G) => (z.2 + z.1, z.2)) (D.sigma X : Finset (Σ _ : G, G)) := by
      rintro ⟨d, x⟩ _ ⟨d', x'⟩ _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      subst h2
      have : d = d' := add_left_cancel h1
      subst this
      rfl
    have hmaps : ∀ z ∈ (D.sigma X : Finset (Σ _ : G, G)),
        (fun z : (Σ _ : G, G) => (z.2 + z.1, z.2)) z ∈ univ.filter fun p : G × G =>
          p.1 - p.2 ∈ D ∧ p.2 ∈ X (p.1 - p.2) := by
      rintro ⟨d, x⟩ hz
      rw [mem_sigma] at hz
      simp only [mem_filter, mem_univ, true_and, add_sub_cancel_left]
      exact hz
    have hle := card_le_card_of_injOn _ hmaps hinj
    rw [card_sigma] at hle
    have hsum : (#D : ℝ) * (1 / 2 ^ 5 * (c / 16) * N) ≤ ∑ d ∈ D, (#(X d) : ℝ) := by
      have := sum_le_sum (s := D) (f := fun _ => 1 / 2 ^ 5 * (c / 16) * N) (g := fun d => (#(X d) : ℝ))
        (fun d hd => hXsize d hd)
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hleR : ∑ d ∈ D, (#(X d) : ℝ) ≤
        #(univ.filter fun p : G × G => p.1 - p.2 ∈ D ∧ p.2 ∈ X (p.1 - p.2)) := by
      exact_mod_cast hle
    have hDc := h.card_diffSet
    have : c ^ 2 / 2 ^ 10 * N ^ 2 ≤ (#D : ℝ) * (1 / 2 ^ 5 * (c / 16) * N) := by
      have h1 : c * N / 2 * (1 / 2 ^ 5 * (c / 16) * N) ≤ (#D : ℝ) * (1 / 2 ^ 5 * (c / 16) * N) :=
        mul_le_mul_of_nonneg_right hDc (by positivity)
      have : c * N / 2 * (1 / 2 ^ 5 * (c / 16) * N) = c ^ 2 / 2 ^ 10 * N ^ 2 := by ring
      linarith
    refine this.trans (hsum.trans ?_)
    convert hleR using 3
    ext p
    simp

end RestrictedAPInverse.Combinatorics
