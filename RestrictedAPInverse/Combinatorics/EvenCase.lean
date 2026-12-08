module

public import RestrictedAPInverse.Combinatorics.DependentRandomChoice
public import RestrictedAPInverse.Combinatorics.Bipartition
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# [QPU4] 6-path lemma, even case

Application of dependent random choice to the bipartite graph, concatenation of paths, and the even case
(arXiv:2410.08966v2/main.tex L285), with amended constants (dependent random choice with `c^5`).

"Path" means walk (repeated vertices allowed): paths of length 6 are counted by `G.finsetWalkLength 6`, and
paths of length 3 in the bipartite graph by `walks3`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Dependent random choice for the bipartite graph** (arXiv:2410.08966v2/main.tex L285): dependent random choice applied to the bipartite graph between `V₁` and `V₁ᶜ`
(both of size `m`) with at least `2 c m²` edges, with parameter `2c`. -/
theorem apply_gowerspaths_bipartite (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ : Finset V)
    (m : ℕ) (hV₁ : #V₁ = m) (hV₂ : #V₁ᶜ = m) (c : ℝ) (hc : 0 < c)
    (hE : 2 * c * (m : ℝ) ^ 2 ≤ #((V₁ ×ˢ V₁ᶜ).filter fun p => G.Adj p.1 p.2)) :
    ∃ A' ⊆ V₁, ∃ B' ⊆ V₁ᶜ, c * (2 * m) / 8 ≤ (#A' : ℝ) ∧ c * (2 * m) / 8 ≤ (#B' : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        1 / 2 ^ 7 * c ^ 5 * (m : ℝ) ^ 2 ≤ (walks3 G.Adj V₁ V₁ᶜ a b : ℝ) := by
  obtain ⟨A', hA', B', hB', h1, h2, h3⟩ :=
    gowerspaths G.Adj V₁ V₁ᶜ m hV₁ hV₂ (2 * c) (by positivity) hE
  refine ⟨A', hA', B', hB', by linarith, by linarith, fun a ha b hb => ?_⟩
  have := h3 a ha b hb
  calc 1 / 2 ^ 7 * c ^ 5 * (m : ℝ) ^ 2 = 1 / 2 ^ 12 * (2 * c) ^ 5 * (m : ℝ) ^ 2 := by ring
    _ ≤ _ := this

lemma card_walks_eq_pow (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (u v : V) :
    #(G.finsetWalkLength n u v) = (G.adjMatrix ℕ ^ n) u v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, G.card_set_walk_length_eq]
  rfl

lemma walks3_le_pow_three (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (a b : V) :
    walks3 G.Adj A B a b ≤ (G.adjMatrix ℕ ^ 3) a b := by
  have h3 : (G.adjMatrix ℕ ^ 3) a b = ∑ y, ∑ x, (G.adjMatrix ℕ) a x * (G.adjMatrix ℕ) x y *
      (G.adjMatrix ℕ) y b := by
    rw [pow_succ, pow_two, Matrix.mul_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply, sum_mul]
  rw [h3, walks3, card_filter, sum_product]
  calc ∑ a₁ ∈ A, ∑ b₁ ∈ B, (if G.Adj a b₁ ∧ G.Adj a₁ b₁ ∧ G.Adj a₁ b then 1 else 0)
      ≤ ∑ a₁ ∈ (univ : Finset V), ∑ b₁ ∈ B, (if G.Adj a b₁ ∧ G.Adj a₁ b₁ ∧ G.Adj a₁ b then 1 else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ a₁ ∈ (univ : Finset V), ∑ b₁ ∈ (univ : Finset V),
          (if G.Adj a b₁ ∧ G.Adj a₁ b₁ ∧ G.Adj a₁ b then 1 else 0) :=
        sum_le_sum fun a₁ _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = ∑ y, ∑ x, (G.adjMatrix ℕ) a x * (G.adjMatrix ℕ) x y * (G.adjMatrix ℕ) y b := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        simp only [SimpleGraph.adjMatrix_apply, G.adj_comm y x]
        by_cases h1 : G.Adj a x <;> by_cases h2 : G.Adj x y <;> by_cases h3 : G.Adj y b <;>
          simp [h1, h2, h3]

/-- **Concatenating paths** (arXiv:2410.08966v2/main.tex L285): if `A'`, `B'` are as in the previous step (`#B' ≥ c n / 8`, with `n = 2m`, and at least
`2^{-7} c^5 m²` three-walks between any `a ∈ A'`, `b ∈ B'`) then any two `a, a' ∈ A'` are joined by at least
`2^{-21} c^{11} n^5` walks of length 6, by concatenating through each `b ∈ B'`. -/
theorem concatenate_paths (G : SimpleGraph V) [DecidableRel G.Adj] (V₁ : Finset V) (m : ℕ)
    (c : ℝ) (hc : 0 < c) (A' B' : Finset V) (hB' : c * (2 * m) / 8 ≤ (#B' : ℝ))
    (hpaths : ∀ a ∈ A', ∀ b ∈ B',
      1 / 2 ^ 7 * c ^ 5 * (m : ℝ) ^ 2 ≤ (walks3 G.Adj V₁ V₁ᶜ a b : ℝ)) :
    ∀ a ∈ A', ∀ a' ∈ A',
      1 / 2 ^ 21 * c ^ 11 * ((2 * m : ℕ) : ℝ) ^ 5 ≤ (#(G.finsetWalkLength 6 a a') : ℝ) := by
  intro a ha a' ha'
  set M := G.adjMatrix ℕ with hM
  have hsymm : ∀ x y, (M ^ 3) x y = (M ^ 3) y x := fun x y =>
    ((G.isSymm_adjMatrix (α := ℕ)).pow 3).apply y x
  have h6 : ∑ b ∈ B', (M ^ 3) a b * (M ^ 3) a' b ≤ #(G.finsetWalkLength 6 a a') := by
    rw [card_walks_eq_pow, show 6 = 3 + 3 from rfl, pow_add, Matrix.mul_apply]
    calc ∑ b ∈ B', (M ^ 3) a b * (M ^ 3) a' b
        = ∑ b ∈ B', (M ^ 3) a b * (M ^ 3) b a' := by
          refine sum_congr rfl fun b _ => ?_
          rw [hsymm a' b]
      _ ≤ ∑ b, (M ^ 3) a b * (M ^ 3) b a' :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have h6R : (∑ b ∈ B', ((M ^ 3) a b : ℝ) * ((M ^ 3) a' b : ℝ)) ≤ #(G.finsetWalkLength 6 a a') := by
    exact_mod_cast h6
  set P : ℝ := 1 / 2 ^ 7 * c ^ 5 * (m : ℝ) ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hterm : ∀ b ∈ B', P * P ≤ ((M ^ 3) a b : ℝ) * ((M ^ 3) a' b : ℝ) := by
    intro b hb
    have h1 : P ≤ ((M ^ 3) a b : ℝ) :=
      (hpaths a ha b hb).trans (by exact_mod_cast walks3_le_pow_three G V₁ V₁ᶜ a b)
    have h2 : P ≤ ((M ^ 3) a' b : ℝ) :=
      (hpaths a' ha' b hb).trans (by exact_mod_cast walks3_le_pow_three G V₁ V₁ᶜ a' b)
    exact mul_le_mul h1 h2 hP0 (hP0.trans h1)
  have hsum : (#B' : ℝ) * (P * P) ≤ ∑ b ∈ B', ((M ^ 3) a b : ℝ) * ((M ^ 3) a' b : ℝ) := by
    have := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hPP : 0 ≤ P * P := mul_self_nonneg P
  have h8 : c * (2 * m) / 8 * (P * P) ≤ (#B' : ℝ) * (P * P) := mul_le_mul_of_nonneg_right hB' hPP
  have h9 : 1 / 2 ^ 21 * c ^ 11 * ((2 * m : ℕ) : ℝ) ^ 5 = c * (2 * m) / 8 * (P * P) := by
    rw [hP]; push_cast; ring
  rw [h9]
  linarith

/-- **Even case** (arXiv:2410.08966v2/main.tex L285): for
even `n = |V|` and a graph with at least `c n²` edges there is `X` with `|X| ≥ c n / 8` and at least
`2^{-21} c^{11} n^5` walks of length 6 between any two vertices of `X`. -/
theorem even_case (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (hn : Fintype.card V = n)
    (heven : Even n) (c : ℝ) (hc : 0 < c) (hE : c * (n : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ X : Finset V, c * n / 8 ≤ (#X : ℝ) ∧
      ∀ x ∈ X, ∀ y ∈ X, 1 / 2 ^ 21 * c ^ 11 * (n : ℝ) ^ 5 ≤ (#(G.finsetWalkLength 6 x y) : ℝ) := by
  obtain ⟨m, hm⟩ := heven
  have hV : Fintype.card V = 2 * m := by omega
  obtain ⟨S, hS, hcross⟩ := balancedBipartition G m hV c (by rw [hn]; exact hE)
  have hSc : #Sᶜ = m := by
    rw [card_compl, hV, hS]; omega
  have hnm : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  have hcross' : 2 * c * (m : ℝ) ^ 2 ≤ #((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) := by
    rw [hV] at hcross
    have : c / 2 * ((2 * m : ℕ) : ℝ) ^ 2 = 2 * c * (m : ℝ) ^ 2 := by push_cast; ring
    linarith
  obtain ⟨A', hA', B', hB', h1, h2, h3⟩ := apply_gowerspaths_bipartite G S m hS hSc c hc hcross'
  refine ⟨A', ?_, ?_⟩
  · rw [hnm]; exact h1
  · intro x hx y hy
    have := concatenate_paths G S m c hc A' B' h2 h3 x hx y hy
    rw [hnm]
    have h5 : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
    rw [h5] at this
    exact this

end RestrictedAPInverse.Combinatorics
