module

public import RestrictedAPInverse.Combinatorics.AbsgP

/-!
# Auxiliary counting for Claim `absBSGarithrich` ([QPU4genab] L1336-L1352)

* `sum_card_fiber_sq`: `∑_d |W_d|² = #{(a, b) ∈ W² | g a = g b}` (the Cauchy-Schwarz bookkeeping).
* `card_sq_le_card_pairs`: `|W|² ≤ |β| · #{(a, b) ∈ W² | g a = g b}`.
* `diff_const`: two tuples with the same consecutive differences differ by a constant.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {α β : Type*} [DecidableEq β] [Fintype β]

lemma sum_card_fiber_sq (W : Finset α) (g : α → β) :
    ∑ d : β, (#(W.filter fun a => g a = d)) ^ 2 = #((W ×ˢ W).filter fun p => g p.1 = g p.2) := by
  rw [card_eq_sum_card_fiberwise (s := (W ×ˢ W).filter fun p => g p.1 = g p.2) (t := univ)
    (f := fun p => g p.1) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun d _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  aesop

/-- Cauchy-Schwarz: `|W|² ≤ |β| · #{(a, b) ∈ W² | g a = g b}`. -/
lemma card_sq_le_card_pairs (W : Finset α) (g : α → β) :
    ((#W : ℝ)) ^ 2 ≤ Fintype.card β * #((W ×ˢ W).filter fun p => g p.1 = g p.2) := by
  have h1 : (#W : ℝ) = ∑ d : β, (#(W.filter fun a => g a = d) : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := W) (t := univ) (f := g) (fun _ _ => mem_univ _)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset β))
    (f := fun d => (#(W.filter fun a => g a = d) : ℝ))
  rw [← h1, card_univ] at h2
  have h3 : ∑ d : β, (#(W.filter fun a => g a = d) : ℝ) ^ 2 =
      #((W ×ˢ W).filter fun p => g p.1 = g p.2) := by
    exact_mod_cast sum_card_fiber_sq W g
  rw [h3] at h2
  exact h2

variable {G : Type*} [AddCommGroup G]

/-- Tuples with the same consecutive differences differ by a constant. -/
lemma diff_const (n : ℕ) (z z' : Fin (n + 1) → G)
    (h : ∀ i : Fin n, z i.castSucc - z i.succ = z' i.castSucc - z' i.succ) :
    ∀ j : Fin (n + 1), z j - z' j = z 0 - z' 0 := by
  intro j
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => rfl
  | succ j ih =>
    have := h ⟨j, by omega⟩
    have h2 := ih (by omega)
    simp only [Fin.castSucc_mk, Fin.succ_mk] at this
    have : z ⟨j + 1, hj⟩ - z' ⟨j + 1, hj⟩ = z ⟨j, by omega⟩ - z' ⟨j, by omega⟩ := by
      rw [sub_eq_sub_iff_sub_eq_sub] at this
      rw [this]
    rw [this, h2]

end RestrictedAPInverse.Combinatorics
