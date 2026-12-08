module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.Card

/-!
# Halving selection (helper)

The combinatorial core of `Mil26.phase1step2prop#iteration` ([Mil26] L1295-L1296): if each index `j ∈ J` is "killed" by at
least half of the elements of a nonempty finite set `Ω` (the random pairs `(P, π)`), then a short list of elements kills all of
`J`. This is a helper only: it does not by itself prove the corresponding step of `phase1step2prop`, which also needs
the probability bound for the random pair.
-/

@[expose] public section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Halving

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]

/-- If every `j ∈ J` is "killed" by at least half of a nonempty finite set `Ω` of choices, then some `ω` kills at
least half of `J`. -/
lemma exists_kill_half [Nonempty Ω] (Kill : Ω → ι → Prop) [∀ ω j, Decidable (Kill ω j)] (J : Finset ι)
    (h : ∀ j ∈ J, Fintype.card Ω ≤ 2 * (Finset.univ.filter fun ω => Kill ω j).card) :
    ∃ ω, J.card ≤ 2 * (J.filter fun j => Kill ω j).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ ω : Ω, (J.filter fun j => Kill ω j).card =
      ∑ j ∈ J, (Finset.univ.filter fun ω => Kill ω j).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have h1 : ∑ ω : Ω, 2 * (J.filter fun j => Kill ω j).card < ∑ ω : Ω, J.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => (hcon ω)
  have h2 : ∑ _j ∈ J, Fintype.card Ω ≤ ∑ j ∈ J, 2 * (Finset.univ.filter fun ω => Kill ω j).card :=
    Finset.sum_le_sum h
  rw [← Finset.mul_sum, hsum] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h1 h2
  rw [← Finset.mul_sum] at h2
  nlinarith

/-- **Halving selection** (the combinatorial core of `Mil26.phase1step2prop#iteration`, [Mil26] L1295-L1296): if every
`j ∈ J` is killed by at least half of the elements of the nonempty finite set `Ω`, there are `ω₁, …, ω_ℓ` with
`ℓ ≤ ⌊log₂ |J|⌋ + 1` such that every `j ∈ J` is killed by some `ω_i`. (The printed bound `ℓ ≤ log₂ m` is off by one:
for `|J| = 1` one choice is needed.) -/
theorem halving_cover [Nonempty Ω] (Kill : Ω → ι → Prop) [∀ ω j, Decidable (Kill ω j)] :
    ∀ (J : Finset ι), (∀ j ∈ J, Fintype.card Ω ≤ 2 * (Finset.univ.filter fun ω => Kill ω j).card) →
      ∃ L : List Ω, L.length ≤ Nat.log 2 J.card + 1 ∧ ∀ j ∈ J, ∃ ω ∈ L, Kill ω j := by
  intro J
  induction' hJ : J.card using Nat.strong_induction_on with n ih generalizing J
  intro h
  by_cases hne : J.Nonempty
  · obtain ⟨ω, hω⟩ := exists_kill_half Kill J h
    set J' := J.filter fun j => ¬ Kill ω j with hJ'
    have hcard : J.card = (J.filter fun j => Kill ω j).card + J'.card := by
      rw [hJ']; exact (Finset.card_filter_add_card_filter_not _).symm
    have hJ'le : 2 * J'.card ≤ J.card := by omega
    have hJpos : 0 < J.card := Finset.card_pos.2 hne
    have hlt : J'.card < n := by omega
    by_cases hJ'e : J'.card = 0
    · rw [Finset.card_eq_zero] at hJ'e
      refine ⟨[ω], by simp, ?_⟩
      intro j hj
      refine ⟨ω, List.mem_singleton_self _, ?_⟩
      by_contra hk
      have : j ∈ J' := by rw [hJ']; simp [hj, hk]
      rw [hJ'e] at this
      simp at this
    · obtain ⟨L, hL, hcov⟩ := ih J'.card hlt J' rfl fun j hj => h j (Finset.mem_filter.1 hj).1
      refine ⟨ω :: L, ?_, ?_⟩
      · rw [List.length_cons, ← hJ]
        have : Nat.log 2 J'.card + 1 ≤ Nat.log 2 J.card := by
          have h2 : 2 * J'.card ≤ J.card := hJ'le
          have := Nat.log_mono_right (b := 2) h2
          rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)] at this
          omega
        omega
      · intro j hj
        by_cases hk : Kill ω j
        · exact ⟨ω, List.mem_cons_self, hk⟩
        · obtain ⟨ω', hω', hk'⟩ := hcov j (by rw [hJ']; simp [hj, hk])
          exact ⟨ω', List.mem_cons_of_mem _ hω', hk'⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨[], by simp, by simp⟩

end Halving

end RestrictedAPInverse.Mil26F
