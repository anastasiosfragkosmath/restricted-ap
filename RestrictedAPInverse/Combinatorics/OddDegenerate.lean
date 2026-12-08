module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# [QPU4] 6-path lemma, odd case with `c n ≤ 2`: take `X = {x}`

Odd degenerate case of the 6-path lemma of [QPU4] (arXiv:2410.08966v2/main.tex L286). "Path of length 6" is
read as a walk of length 6 (`SimpleGraph.finsetWalkLength 6`): repeated vertices are allowed, as the source
needs (the closed walk `x, y, x, y, x, y, x`).
-/

@[expose] public section

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Odd degenerate case** (arXiv:2410.08966v2/main.tex L286): `n` odd, `c n ≤ 2`, and an edge `x y` exists. Then `X = {x}` has size at least
`2^{-5} c n` and at least `2^{-37} c^{11} n^5` walks of length 6 join any two of its vertices (that is, `x`
to `x`; at least one such walk exists). The remaining reduction ("we may assume `cn > 2` and `n > 1`")
is carried by the consumers of this step. -/
theorem odd_degenerate_case (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = n) (_hodd : Odd n) (c : ℝ) (hc : 0 < c)
    (hE : c * (n : ℝ) ^ 2 ≤ #G.edgeFinset) (hcn : c * n ≤ 2)
    (hedge : ∃ x y, G.Adj x y) :
    ∃ x : V, ∃ X : Finset V, X = {x} ∧ 1 / 2 ^ 5 * c * n ≤ #X ∧
      ∀ u ∈ X, ∀ v ∈ X, 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤ #(G.finsetWalkLength 6 u v) := by
  obtain ⟨x, y, hxy⟩ := hedge
  refine ⟨x, {x}, rfl, ?_, ?_⟩
  · have h1 : (#({x} : Finset V) : ℝ) = 1 := by simp
    rw [h1]
    have : 1 / (2 : ℝ) ^ 5 * c * n = 1 / 2 ^ 5 * (c * n) := by ring
    rw [this]
    nlinarith
  · intro u hu v hv
    rw [mem_singleton] at hu hv
    rw [hu, hv]
    have hn0 : 0 < n := by
      rw [← hn]
      exact Fintype.card_pos_iff.2 ⟨x⟩
    have hcard : (1 : ℝ) ≤ #(G.finsetWalkLength 6 x x) := by
      have hmem : (SimpleGraph.Walk.cons hxy (.cons hxy.symm (.cons hxy (.cons hxy.symm
          (.cons hxy (.cons hxy.symm .nil)))))) ∈ G.finsetWalkLength 6 x x := by
        rw [SimpleGraph.mem_finsetWalkLength_iff]
        rfl
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
    have hle : #G.edgeFinset ≤ n * n := by
      have := G.card_edgeFinset_le_card_choose_two
      rw [hn] at this
      refine this.trans ?_
      rw [Nat.choose_two_right]
      calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hc1 : c ≤ 1 := by
      have : c * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by
        have h2 : (#G.edgeFinset : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hle
        nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h5 : (c * n) ^ 5 ≤ 2 ^ 5 := by
      apply pow_le_pow_left₀ (by positivity) hcn
    have hc4 : c ^ 6 ≤ 1 := pow_le_one₀ hc.le hc1
    have : c ^ 11 * (n : ℝ) ^ 5 = c ^ 6 * (c * n) ^ 5 := by ring
    have h6 : c ^ 11 * (n : ℝ) ^ 5 ≤ 32 := by
      rw [this]
      have : 0 ≤ (c * n) ^ 5 := by positivity
      nlinarith
    have : 1 / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 ≤ 1 := by
      have : (1 : ℝ) / 2 ^ 37 * c ^ 11 * (n : ℝ) ^ 5 = 1 / 2 ^ 37 * (c ^ 11 * (n : ℝ) ^ 5) := by ring
      rw [this]
      nlinarith
    linarith

end RestrictedAPInverse.Combinatorics
