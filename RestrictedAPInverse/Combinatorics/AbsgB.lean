module

public import RestrictedAPInverse.Combinatorics.AbsgRichClaim

/-!
# [QPU4genab] Theorem 4.1: the set `B` (6-path lemma applied to `Π`)

The second path lemma of [QPU4genab] Theorem 4.1 ([QPU4genab] L1332-L1334, `X = G`, `K = 1`): the graph `Π` with
edges `P ∪ P⁻¹` has at least `c² N² / 2^{11}` edges, so the 6-path lemma gives `B ⊆ A` with
`|B| ≥ 2^{-5} (c²/2^{11}) N` and at least `2^{-37} (c²/2^{11})^{11} N^5` walks of length 6 in `Π` between
any two vertices of `B`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A : Finset G} {Q : ℕ → Set (G × G × G × G)} {c c' : ℝ}

/-- **Second path lemma** (with the symmetric set `P`). -/
theorem AbsgSetup.exists_B (h : AbsgSetup A Q c c') (hc'θ : c' ≤ 1 / 2 ^ 37 * (c / 16) ^ 11 / 10) :
    ∃ (P : G → G → Prop) (B : Finset G),
      (∀ x x' y y', P x x' → P y y' → x - x' = y - y' → (x, x', y, y') ∈ Q 6) ∧ B ⊆ A ∧
      1 / 2 ^ 5 * (c ^ 2 / 2 ^ 11) * (Fintype.card G : ℝ) ≤ #B ∧
      ∀ b ∈ B, ∀ b' ∈ B, 1 / 2 ^ 37 * (c ^ 2 / 2 ^ 11) ^ 11 * (Fintype.card G : ℝ) ^ 5 ≤
        (#((PiGraph P).finsetWalkLength 6 b b') : ℝ) := by
  obtain ⟨P, hPA, hPQ, hPcount⟩ := h.exists_P hc'θ
  have hc := h.hc
  have h2 := (PiGraph P).two_mul_card_edgeFinset
  have hsub : (univ.filter fun p : G × G => P p.1 p.2) ⊆
      univ.filter fun p : G × G => (PiGraph P).Adj p.1 p.2 := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(hPA _ _ hp).2.2, Or.inl hp⟩
  have hle : (#(univ.filter fun p : G × G => P p.1 p.2) : ℝ) ≤ 2 * #(PiGraph P).edgeFinset := by
    have : #(univ.filter fun p : G × G => P p.1 p.2) ≤ 2 * #(PiGraph P).edgeFinset := by
      rw [h2]; exact card_le_card hsub
    exact_mod_cast this
  have hE : c ^ 2 / 2 ^ 11 * (Fintype.card G : ℝ) ^ 2 ≤ #(PiGraph P).edgeFinset := by
    have : c ^ 2 / 2 ^ 10 * (Fintype.card G : ℝ) ^ 2 ≤ 2 * #(PiGraph P).edgeFinset :=
      hPcount.trans hle
    nlinarith
  obtain ⟨B, hB1, hB2⟩ := gowerspathssingle (PiGraph P) (Fintype.card G) rfl (c ^ 2 / 2 ^ 11)
    (by positivity) hE
  refine ⟨P, B, hPQ, ?_, hB1, hB2⟩
  intro b hb
  have hN := h.card_pos
  have hpos : 0 < ((relMat (PiGraph P).Adj ^ (5 + 1)) b b : ℝ) := by
    have := hB2 b hb b hb
    rw [card_walks_eq_chain, ← relMat_pow_apply] at this
    refine lt_of_lt_of_le ?_ this
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast hN
    positivity
  obtain ⟨w, hw⟩ := exists_step_left (PiGraph P).Adj 5 b b (by exact_mod_cast hpos)
  rcases hw.2 with hP | hP
  · exact (hPA _ _ hP).1
  · exact (hPA _ _ hP).2.1

end RestrictedAPInverse.Combinatorics
