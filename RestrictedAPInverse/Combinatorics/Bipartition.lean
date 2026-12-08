module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# [QPU4] 6-path lemma, even case: a balanced bipartition keeps at least half of the edges

Random balanced bipartition step of [QPU4] (arXiv:2410.08966v2/main.tex L285; the source does not prove it, it is proved here):
for `n = 2m` and a graph with at least `c n²` edges, some balanced partition `V = V₁ ∪ V₂`
(`|V₁| = |V₂| = m`) has at least `(c/2) n² = 2 c m²` edges between `V₁` and `V₂`.

The source computes the probability `m/n = 1/2`, which is that of a fixed vertex lying in `V₁`. The crossing
probability of an edge is `m/(2m-1) ≥ 1/2`. Here the averaging is done over the `(2m choose m)` balanced subsets:
an ordered adjacent pair `(x, y)` has `x ∈ S`, `y ∉ S` in exactly `(2m-2 choose m-1)` of them, and
`4 (2m-2 choose m-1) ≥ (2m choose m)`.
-/

@[expose] public section

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subsets of size `j + 1` that contain `x` and avoid `y` number `(|V| - 2).choose j`. -/
lemma card_subsets_contain_avoid (x y : V) (hxy : x ≠ y) (j : ℕ) :
    #((powersetCard (j + 1) (univ : Finset V)).filter fun S => x ∈ S ∧ y ∉ S) =
      (Fintype.card V - 2).choose j := by
  have hW : #(((univ : Finset V).erase x).erase y) = Fintype.card V - 2 := by
    rw [card_erase_of_mem (by simp [hxy.symm]), card_erase_of_mem (by simp)]
    simp
    omega
  rw [← hW, ← card_powersetCard]
  refine card_nbij' (fun S => S.erase x) (fun T => insert x T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    simp only [Finset.mem_coe, mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [mem_erase, mem_univ, and_true] at hz ⊢
      refine ⟨?_, hz.1⟩
      rintro rfl
      exact hS.2.2 hz.2
    · rw [card_erase_of_mem hS.2.1]
      omega
  · intro T hT
    simp only [Finset.mem_coe, mem_powersetCard] at hT
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    have hxT : x ∉ T := fun h => by simpa using hT.1 h
    have hyT : y ∉ T := fun h => by simpa using hT.1 h
    refine ⟨?_, mem_insert_self _ _, ?_⟩
    · rw [card_insert_of_notMem hxT, hT.2]
    · simp only [mem_insert, not_or]
      exact ⟨hxy.symm, hyT⟩
  · intro S hS
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    exact insert_erase hS.2.1
  · intro T hT
    simp only [Finset.mem_coe, mem_powersetCard] at hT
    have hxT : x ∉ T := fun h => by simpa using hT.1 h
    exact erase_insert hxT

/-- `choose (2j + 2) (j + 1) ≤ 4 choose (2j) j`. -/
lemma choose_two_mul_add_two_le (j : ℕ) :
    (2 * j + 2).choose (j + 1) ≤ 4 * (2 * j).choose j := by
  have h1 : (2 * j + 2).choose (j + 1) = 2 * (2 * j + 1).choose j := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 from rfl, Nat.choose_succ_succ,
      Nat.choose_symm_of_eq_add (n := 2 * j + 1) (a := j + 1) (b := j) (by omega)]
    ring
  have h2 : (2 * j + 1).choose j * (j + 1) = (2 * j).choose j * (2 * j + 1) := by
    have := Nat.choose_mul_succ_eq (2 * j) j
    have h3 : 2 * j + 1 - j = j + 1 := by omega
    rw [h3] at this
    linarith
  have h4 : (2 * j + 1).choose j ≤ 2 * (2 * j).choose j := by
    refine Nat.le_of_mul_le_mul_right (c := j + 1) ?_ (Nat.succ_pos j)
    rw [h2]
    nlinarith [Nat.zero_le ((2 * j).choose j)]
  omega

/-- **Random balanced bipartition** (arXiv:2410.08966v2/main.tex L285): if `|V| = 2m`
and `G` has at least `c n²` edges (`n = |V|`), then some `S` with `|S| = m` (so `|Sᶜ| = m` too) has at
least `(c/2) n² = 2 c m²` edges between `S` and `Sᶜ`. The crossing edges are the adjacent pairs
`(x, y) ∈ S × Sᶜ`; each crossing edge is counted once. -/
theorem balancedBipartition (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (hV : Fintype.card V = 2 * m) (c : ℝ)
    (hE : c * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ S : Finset V, #S = m ∧
      c / 2 * (Fintype.card V : ℝ) ^ 2 ≤ #((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨∅, by simp, ?_⟩
    simp [hV]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  set T : Finset (Finset V) := powersetCard (j + 1) (univ : Finset V) with hT
  have hTne : T.Nonempty := powersetCard_nonempty.2 (by simp; omega)
  set P : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2 with hP
  have hPcard : #P = 2 * #G.edgeFinset := (G.two_mul_card_edgeFinset).symm
  have hcross : ∀ S : Finset V, #((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) =
      ∑ p ∈ P, if p.1 ∈ S ∧ p.2 ∉ S then 1 else 0 := by
    intro S
    rw [← card_filter]
    congr 1
    ext p
    simp [hP, and_comm]
  have hsum : ∑ S ∈ T, #((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) =
      #P * (Fintype.card V - 2).choose j := by
    simp_rw [hcross]
    rw [sum_comm]
    have : ∀ p ∈ P, (∑ S ∈ T, if p.1 ∈ S ∧ p.2 ∉ S then 1 else 0) =
        (Fintype.card V - 2).choose j := by
      intro p hp
      have hne : p.1 ≠ p.2 := by
        have : G.Adj p.1 p.2 := by simpa [hP] using hp
        exact this.ne
      rw [← card_filter, hT, card_subsets_contain_avoid p.1 p.2 hne j]
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  have hTcard : #T ≤ 4 * (Fintype.card V - 2).choose j := by
    rw [hT, card_powersetCard, card_univ, hV]
    have := choose_two_mul_add_two_le j
    rw [show 2 * (j + 1) - 2 = 2 * j by omega]
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    exact this
  have hmain : (#T : ℝ) * (c / 2 * (Fintype.card V : ℝ) ^ 2) ≤
      ∑ S ∈ T, (#((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) : ℝ) := by
    have hs : (∑ S ∈ T, (#((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) : ℝ)) =
        (#P : ℝ) * ((Fintype.card V - 2).choose j : ℕ) := by
      exact_mod_cast hsum
    rw [hs, hPcard]
    have h4 : (#T : ℝ) ≤ 4 * (((Fintype.card V - 2).choose j : ℕ) : ℝ) := by
      exact_mod_cast hTcard
    push_cast
    have hk : (0 : ℝ) ≤ (((Fintype.card V - 2).choose j : ℕ) : ℝ) := Nat.cast_nonneg _
    have he : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ (#T : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg he (sub_nonneg.2 h4), mul_nonneg hT0 (sub_nonneg.2 hE)]
  obtain ⟨S, hS, hle⟩ := exists_le_of_sum_le hTne
    (f := fun _ => c / 2 * (Fintype.card V : ℝ) ^ 2)
    (g := fun S => (#((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2) : ℝ))
    (by simpa [sum_const, nsmul_eq_mul] using hmain)
  refine ⟨S, ?_, hle⟩
  have := (mem_powersetCard.1 (hT ▸ hS)).2
  exact this

end RestrictedAPInverse.Combinatorics
