module

public import RestrictedAPInverse.Combinatorics.EvenCase
public import RestrictedAPInverse.Combinatorics.OddDegenerate

/-!
# [QPU4] The 6-path lemma

The odd vertex removal and the 6-path lemma of [QPU4] (arXiv:2410.08966v2/main.tex
L282-L288) and of [QPU4genab] (arXiv:2601.01682/genu4.tex L1299), with amended constants. "Path of length 6" is a walk of length 6 (`SimpleGraph.finsetWalkLength 6`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_edgeFinset_le_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ Fintype.card V * Fintype.card V := by
  have := G.card_edgeFinset_le_card_choose_two
  refine this.trans ?_
  rw [Nat.choose_two_right]
  calc Fintype.card V * (Fintype.card V - 1) / 2 ≤ Fintype.card V * (Fintype.card V - 1) :=
        Nat.div_le_self _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Deleting a vertex `w` removes at most `|V| - 1` edges. -/
lemma card_edgeFinset_le_comap (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (G' : SimpleGraph {v : V // v ≠ w}) [DecidableRel G'.Adj]
    (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x.1 y.1) :
    #G.edgeFinset ≤ #G'.edgeFinset + (Fintype.card V - 1) := by
  have h1 := G.two_mul_card_edgeFinset
  have h2 := G'.two_mul_card_edgeFinset
  set P := (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2
  set P' := (univ : Finset ({v : V // v ≠ w} × {v : V // v ≠ w})).filter fun p => G'.Adj p.1 p.2
  set N := G.neighborFinset w
  have hsub : P ⊆ P'.image (Prod.map Subtype.val Subtype.val) ∪ (({w} ×ˢ N) ∪ (N ×ˢ {w})) := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := by simpa [P] using hp
    by_cases h1 : p.1 = w
    · refine mem_union_right _ (mem_union_left _ ?_)
      rw [mem_product]
      exact ⟨by simp [h1], by simpa [N, h1] using hadj⟩
    by_cases h2 : p.2 = w
    · refine mem_union_right _ (mem_union_right _ ?_)
      rw [mem_product]
      exact ⟨by simpa [N, h2] using hadj.symm, by simp [h2]⟩
    · refine mem_union_left _ (mem_image.2 ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), ?_, rfl⟩)
      simp [P', hG', hadj]
  have hcard := card_le_card hsub
  have hdeg : #N ≤ Fintype.card V - 1 := by
    have := G.degree_lt_card_verts w
    have h2 : #N = G.degree w := G.card_neighborFinset_eq_degree w
    omega
  have hc2 : #(P'.image (Prod.map Subtype.val Subtype.val) ∪ (({w} ×ˢ N) ∪ (N ×ˢ {w}))) ≤
      #P' + (#N + #N) := by
    refine (card_union_le _ _).trans ?_
    refine add_le_add card_image_le ?_
    refine (card_union_le _ _).trans ?_
    simp [card_product]
  omega

/-- **Odd vertex removal** (arXiv:2410.08966v2/main.tex L287):
for odd `n = |V| ≥ 3` with `c n > 2` and at least `c n²` edges, deleting a vertex leaves a graph on `n - 1`
vertices with at least `(c/2)(n-1)²` edges; the even case with parameter `c/2` gives `X` with
`|X| ≥ 2^{-5} c n` and at least `2^{-37} c^{11} n^5` walks of length 6 between any two members. -/
theorem odd_vertex_removal (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = n) (hodd : Odd n) (hn3 : 3 ≤ n) (c : ℝ) (hc : 0 < c) (hcn : 2 < c * n)
    (hE : c * (n : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ X : Finset V, 1 / 2 ^ 5 * c * n ≤ (#X : ℝ) ∧
      ∀ x ∈ X, ∀ y ∈ X, 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤
        (#(G.finsetWalkLength 6 x y) : ℝ) := by
  have hVne : Nonempty V := by
    rw [← Fintype.card_pos_iff, hn]; omega
  obtain ⟨w⟩ := hVne
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph {v : V // v ≠ w}, ∀ x y, G'.Adj x y ↔ G.Adj x.1 y.1 :=
    ⟨G.comap Subtype.val, fun _ _ => Iff.rfl⟩
  letI : DecidableRel G'.Adj := fun x y => decidable_of_iff _ (hG' x y).symm
  have hcardV' : Fintype.card {v : V // v ≠ w} = n - 1 := by
    have := Fintype.card_subtype_compl (fun v : V => v = w)
    simpa [hn] using this
  have hn1 : Even (n - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hedges : (n : ℝ) ^ 2 * c - n + 1 ≤ #G'.edgeFinset := by
    have h := card_edgeFinset_le_comap G w G' hG'
    rw [hn] at h
    have h' : (#G.edgeFinset : ℝ) ≤ #G'.edgeFinset + ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    linarith
  have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hE' : c / 2 * ((n - 1 : ℕ) : ℝ) ^ 2 ≤ #G'.edgeFinset := by
    rw [hn1R]
    nlinarith
  obtain ⟨X', hX'1, hX'2⟩ := even_case G' (n - 1) hcardV' hn1 (c / 2) (by positivity) hE'
  refine ⟨X'.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rw [card_map]
    rw [hn1R] at hX'1
    nlinarith
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    have hmono : #(G'.finsetWalkLength 6 x' y') ≤
        #(G.finsetWalkLength 6 (x'.1) (y'.1)) := by
      let f : G' →g G := ⟨Subtype.val, fun h => (hG' _ _).1 h⟩
      refine card_le_card_of_injOn (fun p => (p.map f : G.Walk x'.1 y'.1)) ?_ ?_
      · intro p hp
        have hp' : p.length = 6 := SimpleGraph.mem_finsetWalkLength_iff.1 (mem_coe.1 hp)
        exact SimpleGraph.mem_finsetWalkLength_iff.2 (by simpa using hp')
      · intro p _ q _ hpq
        exact SimpleGraph.Walk.map_injective_of_injective Subtype.val_injective _ _ hpq
    have h1 := hX'2 x' hx' y' hy'
    have h2 : (#(G'.finsetWalkLength 6 x' y') : ℝ) ≤ #(G.finsetWalkLength 6 (x'.1) (y'.1)) := by
      exact_mod_cast hmono
    rw [hn1R] at h1
    have h3 : (n : ℝ) / 2 ≤ n - 1 := by linarith
    have h4 : ((n : ℝ) / 2) ^ 5 ≤ ((n : ℝ) - 1) ^ 5 :=
      pow_le_pow_left₀ (by positivity) h3 5
    have hc11 : 0 ≤ c ^ 11 := by positivity
    have h5 : 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 =
        1 / 2 ^ 21 * (c / 2) ^ 11 * ((n : ℝ) / 2) ^ 5 := by ring
    show 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤ (#(G.finsetWalkLength 6 x'.1 y'.1) : ℝ)
    have h6 : 1 / 2 ^ 21 * (c / 2) ^ 11 * ((n : ℝ) / 2) ^ 5 ≤
        1 / 2 ^ 21 * (c / 2) ^ 11 * ((n : ℝ) - 1) ^ 5 := by
      apply mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith

/-- **6-path lemma of [QPU4]** (arXiv:2410.08966v2/main.tex L282-L288): a graph on `n`
vertices with at least `c n²` edges has a vertex set `X` with `|X| ≥ 2^{-5} c n` and at least
`2^{-37} c^{11} n^5` walks of length 6 between any two vertices of `X`. The hypothesis `0 < c` is implicit
in the source. -/
theorem gowerspathssingle (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = n) (c : ℝ) (hc : 0 < c) (hE : c * (n : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ X : Finset V, 1 / 2 ^ 5 * c * n ≤ (#X : ℝ) ∧
      ∀ x ∈ X, ∀ y ∈ X, 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤
        (#(G.finsetWalkLength 6 x y) : ℝ) := by
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨X, h1, h2⟩ := even_case G n hn heven c hc hE
    refine ⟨X, ?_, fun x hx y hy => ?_⟩
    · have : 0 ≤ c * n := by positivity
      linarith
    · have := h2 x hx y hy
      have h0 : 0 ≤ c ^ 11 * (n : ℝ) ^ 5 := by positivity
      have : 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤ 1 / 2 ^ 21 * c ^ 11 * (n : ℝ) ^ 5 := by
        nlinarith
      linarith
  · have hn1 : 1 ≤ n := hodd.pos
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : (#G.edgeFinset : ℝ) ≤ (n : ℝ) * n := by
      have := card_edgeFinset_le_sq G
      rw [hn] at this
      exact_mod_cast this
    have hc1 : c ≤ 1 := by
      have : c * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    by_cases hcn : c * n ≤ 2
    · have hpos : (0 : ℝ) < #G.edgeFinset := lt_of_lt_of_le (by positivity) hE
      have hedge : ∃ x y, G.Adj x y := by
        by_contra hno
        push_neg at hno
        have : G.edgeFinset = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp [hno x y]
        rw [this] at hpos
        simp at hpos
      obtain ⟨x, X, hX, h1, h2⟩ := odd_degenerate_case G n hn hodd c hc hE hcn hedge
      exact ⟨X, h1, h2⟩
    · push_neg at hcn
      have hn3 : 3 ≤ n := by
        by_contra h
        push_neg at h
        have : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
        nlinarith
      exact odd_vertex_removal G n hn hodd hn3 c hc hcn hE

/-- **6-path lemma of [QPU4genab]** (arXiv:2601.01682/genu4.tex L1299):
the 6-path lemma restated in [QPU4genab] ([newU4] Lemma 6); the statement is that of
the 6-path lemma of [QPU4], from which it is derived. -/
theorem QPU4genab_gowerspathssingle (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = n) (c : ℝ) (hc : 0 < c) (hE : c * (n : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ X : Finset V, 1 / 2 ^ 5 * c * n ≤ (#X : ℝ) ∧
      ∀ x ∈ X, ∀ y ∈ X, 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤
        (#(G.finsetWalkLength 6 x y) : ℝ) :=
  gowerspathssingle G n hn c hc hE

end RestrictedAPInverse.Combinatorics
