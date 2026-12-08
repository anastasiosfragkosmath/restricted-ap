module

public import RestrictedAPInverse.Mil26F.Phase3AvgCount
public import RestrictedAPInverse.Mil26F.Phase3AvgMarkov
public import RestrictedAPInverse.Mil26F.Phase3AvgMarg

/-!
# [Mil26] `inductivemlbogstep`, averaging choice: the simultaneous Markov choice

The averaging of the proof of Proposition `inductivemlbogstep` (arXiv:2609.33733v2/multihom2.tex L1612-L1617) in the repaired form
(`D₀ + 1` Markov events and a single sample point, no random index sets), as an abstract counting statement.

The sample space is `Ω = (Fin (2 D₀) → G₀ × G₀)`, the point `ω = (x_i, y_i)_{i < 2D₀}`. Given the bad sets

* `Bs a u`: the triple `(a, u = (x, y))` is bad on its own (failure of the hypotheses of `tau_exists`);
* `Bp a u v`: the pair `(a, u), (a, v)` is bad (failure of the hypotheses of `tau_agree`);
* `BP a x x₁`: the per-step event (the quadruple `(x + a, x, x₁, x₁ + a)` is not respected);
* `BT dd a u` for `2 ≤ dd ≤ D₀`: the `2dd`-tuple `(a_i, u_i)_{i < 2dd}` is bad (failure of the hypotheses of `tau_alt_sum_zero`),

with total counts `β_s |G₀|³`, `β_p |G₀|⁵`, `β_P |G₀|³`, `β_T |G₀|^{6dd-1}` (the outputs of `Phase3AvgPartner`, `Phase3AvgTuple`,
`MLBogData.card_not_respTriple`), `avg_choice` finds one `ω` such that simultaneously

* the set of `a` bad for some `u = ω_i` or some pair `(ω_0, ω_j)`, `j ≠ 0`, has at most `(D₀ + 1) · 2D₀(β_s + β_p)|G₀|` elements;
* the set of pairs `(a, x)` with `BP a x (ω_0).1` has at most `(D₀ + 1) β_P |G₀|²` elements;
* for each `dd ∈ [2, D₀]` the set of `a`-tuples `a ∈ G₀^{2dd}` with `∑ (-1)^i a_i = 0` and `BT dd a (ω_{[2dd]})` has at most
  `(D₀ + 1) β_T |G₀|^{2dd-1}` elements.

Only the pairs `(0, j)` are used (all the maps `τ_{a,x_j,y_j}` are compared with `τ_{a,x_0,y_0}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Choice

open Classical

variable {G0 : Type} [AddCommGroup G0] [Fintype G0]

/-- The indicator of a proposition. -/
def avgInd (P : Prop) : ℝ := if P then 1 else 0

lemma avgInd_nonneg (P : Prop) : 0 ≤ avgInd P := by unfold avgInd; split_ifs <;> norm_num

lemma avgInd_or_le (P Q : Prop) : avgInd (P ∨ Q) ≤ avgInd P + avgInd Q := by
  have := avgInd_nonneg P
  have := avgInd_nonneg Q
  unfold avgInd at *
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma avgInd_exists_le {ι : Type} [Fintype ι] (P : ι → Prop) : avgInd (∃ i, P i) ≤ ∑ i, avgInd (P i) := by
  by_cases h : ∃ i, P i
  · have hex : avgInd (∃ i, P i) = 1 := by simp [avgInd, h]
    obtain ⟨i, hi⟩ := h
    have : avgInd (P i) ≤ ∑ j, avgInd (P j) :=
      Finset.single_le_sum (f := fun j => avgInd (P j)) (fun j _ => avgInd_nonneg _) (Finset.mem_univ i)
    have h1 : avgInd (P i) = 1 := by simp [avgInd, hi]
    rw [hex]; linarith
  · simp only [avgInd, h, ite_false]
    exact Finset.sum_nonneg fun j _ => avgInd_nonneg _

lemma card_filter_eq_sum_avgInd {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) = ∑ x, avgInd (P x) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold avgInd
  by_cases h : P x <;> simp [h]

omit [AddCommGroup G0] in
lemma avg_card_pair : (Fintype.card (G0 × G0) : ℝ) = (Fintype.card G0 : ℝ) * (Fintype.card G0 : ℝ) := by
  rw [Fintype.card_prod]; push_cast; ring

/-- The first statistic: `a` is bad for a single chosen pair, or for a pair `(0, j)`. -/
lemma avg_sum_stat0 {D0 : ℕ} (hD : 1 ≤ D0) (Bs : G0 → G0 × G0 → Prop) (Bp : G0 → G0 × G0 → G0 × G0 → Prop)
    {βs βp : ℝ}
    (hs : ((Finset.univ.filter fun e : G0 × (G0 × G0) => Bs e.1 e.2).card : ℝ) ≤
        βs * (Fintype.card G0 : ℝ) ^ 3)
    (hp : ((Finset.univ.filter fun e : G0 × (G0 × G0) × (G0 × G0) => Bp e.1 e.2.1 e.2.2).card : ℝ) ≤
        βp * (Fintype.card G0 : ℝ) ^ 5) :
    ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0,
      avgInd ((∃ i, Bs a (ω i)) ∨ ∃ j : Fin (2 * D0), j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)) ≤
      (2 * D0 * (βs + βp) * (Fintype.card G0 : ℝ)) * (Fintype.card (Fin (2 * D0) → G0 × G0) : ℝ) := by
  set N : ℝ := (Fintype.card G0 : ℝ) with hN
  set N' : ℝ := (Fintype.card (G0 × G0) : ℝ) with hN'
  have hNN : N' = N * N := avg_card_pair
  have hcard : (Fintype.card (Fin (2 * D0) → G0 × G0) : ℝ) = N' ^ (2 * D0) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hs' : ∑ a : G0, ∑ u : G0 × G0, avgInd (Bs a u) ≤ βs * N ^ 3 := by
    rw [card_filter_eq_sum_avgInd, Fintype.sum_prod_type] at hs
    exact hs
  have hp' : ∑ a : G0, ∑ u : G0 × G0, ∑ v : G0 × G0, avgInd (Bp a u v) ≤ βp * N ^ 5 := by
    rw [card_filter_eq_sum_avgInd, Fintype.sum_prod_type] at hp
    simpa [Fintype.sum_prod_type] using hp
  -- pointwise bound
  have hpt : ∀ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0,
      avgInd ((∃ i, Bs a (ω i)) ∨ ∃ j : Fin (2 * D0), j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)) ≤
      ∑ a : G0, ((∑ i : Fin (2 * D0), avgInd (Bs a (ω i))) +
        ∑ j : Fin (2 * D0), avgInd (j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j))) := by
    intro ω
    refine Finset.sum_le_sum fun a _ => ?_
    exact (avgInd_or_le _ _).trans (add_le_add (avgInd_exists_le _) (avgInd_exists_le _))
  refine (Finset.sum_le_sum fun ω _ => hpt ω).trans ?_
  simp only [Finset.sum_add_distrib]
  have hD0 : 2 * D0 - 1 + 1 = 2 * D0 := by omega
  have e1 : ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0, ∑ i : Fin (2 * D0), avgInd (Bs a (ω i)) ≤
      (2 * D0 : ℝ) * (N' ^ (2 * D0 - 1) * (βs * N ^ 3)) := by
    have c1 : ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0, ∑ i : Fin (2 * D0), avgInd (Bs a (ω i)) =
        ∑ i : Fin (2 * D0), ∑ a : G0, ∑ ω : Fin (2 * D0) → G0 × G0, avgInd (Bs a (ω i)) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
    rw [c1]
    have c2 : ∀ (i : Fin (2 * D0)) (a : G0), ∑ ω : Fin (2 * D0) → G0 × G0, avgInd (Bs a (ω i)) =
        N' ^ (2 * D0 - 1) * ∑ u : G0 × G0, avgInd (Bs a u) := fun i a =>
      avgSum_coord (by omega) i (fun u => avgInd (Bs a u))
    have hNn : 0 ≤ N' ^ (2 * D0 - 1) := by rw [hNN]; positivity
    have c3 : ∀ i : Fin (2 * D0), ∑ a : G0, ∑ ω : Fin (2 * D0) → G0 × G0, avgInd (Bs a (ω i)) ≤
        N' ^ (2 * D0 - 1) * (βs * N ^ 3) := by
      intro i
      simp only [c2]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs' hNn
    calc _ ≤ ∑ _i : Fin (2 * D0), N' ^ (2 * D0 - 1) * (βs * N ^ 3) := Finset.sum_le_sum fun i _ => c3 i
      _ = _ := by simp
  have e2 : ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0,
      ∑ j : Fin (2 * D0), avgInd (j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)) ≤
      (2 * D0 : ℝ) * (N' ^ (2 * D0 - 2) * (βp * N ^ 5)) := by
    have c1 : ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0,
        ∑ j : Fin (2 * D0), avgInd (j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)) =
        ∑ j : Fin (2 * D0), ∑ a : G0, ∑ ω : Fin (2 * D0) → G0 × G0,
          avgInd (j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
    rw [c1]
    have hNn : 0 ≤ N' ^ (2 * D0 - 2) := by rw [hNN]; positivity
    have c2 : ∀ (j : Fin (2 * D0)) (a : G0), ∑ ω : Fin (2 * D0) → G0 × G0,
        avgInd (j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)) ≤
        N' ^ (2 * D0 - 2) * ∑ u : G0 × G0, ∑ v : G0 × G0, avgInd (Bp a u v) := by
      intro j a
      by_cases hj : j.val = 0
      · simp only [avgInd, hj, ne_eq, not_true_eq_false, false_and, ite_false, Finset.sum_const_zero]
        refine mul_nonneg hNn (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => avgInd_nonneg _)
      · have := avgSum_pair (G := G0 × G0) (n' := 2 * D0) (by omega) j hj (fun u v => avgInd (Bp a u v))
        refine le_trans (Finset.sum_le_sum fun ω _ => ?_) this.le
        simp only [avgInd, hj, ne_eq, not_false_eq_true, true_and]
        exact le_rfl
    calc _ ≤ ∑ j : Fin (2 * D0), ∑ a : G0, N' ^ (2 * D0 - 2) * ∑ u : G0 × G0, ∑ v : G0 × G0, avgInd (Bp a u v) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => c2 j a
      _ = ∑ _j : Fin (2 * D0), N' ^ (2 * D0 - 2) * ∑ a : G0, ∑ u : G0 × G0, ∑ v : G0 × G0, avgInd (Bp a u v) := by
          simp [← Finset.mul_sum]
      _ ≤ ∑ _j : Fin (2 * D0), N' ^ (2 * D0 - 2) * (βp * N ^ 5) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left hp' hNn
      _ = _ := by simp
  rw [hcard]
  have hA : N' ^ (2 * D0 - 1) * (βs * N ^ 3) = βs * N * N' ^ (2 * D0) := by
    have : N' ^ (2 * D0) = N' ^ (2 * D0 - 1) * (N * N) := by rw [← hNN, ← pow_succ, hD0]
    rw [this]; ring
  have hB : N' ^ (2 * D0 - 2) * (βp * N ^ 5) = βp * N * N' ^ (2 * D0) := by
    have : N' ^ (2 * D0) = N' ^ (2 * D0 - 2) * N' ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this, hNN]; ring
  rw [hA] at e1
  rw [hB] at e2
  nlinarith [e1, e2]

/-- The second statistic: the pairs `(a, x)` with `BP a x x₁` for the first chosen point `(x₁, y₁)`. -/
lemma avg_sum_stat1 {D0 : ℕ} (hD : 1 ≤ D0) (BP : G0 → G0 → G0 → Prop) {βP : ℝ}
    (hP : ((Finset.univ.filter fun e : G0 × G0 × G0 => BP e.1 e.2.1 e.2.2).card : ℝ) ≤
        βP * (Fintype.card G0 : ℝ) ^ 3) :
    ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0, ∑ x : G0, avgInd (BP a x (ω ⟨0, by omega⟩).1) ≤
      (βP * (Fintype.card G0 : ℝ) ^ 2) * (Fintype.card (Fin (2 * D0) → G0 × G0) : ℝ) := by
  set N : ℝ := (Fintype.card G0 : ℝ) with hN
  set N' : ℝ := (Fintype.card (G0 × G0) : ℝ) with hN'
  have hNN : N' = N * N := avg_card_pair
  have hcard : (Fintype.card (Fin (2 * D0) → G0 × G0) : ℝ) = N' ^ (2 * D0) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hP' : ∑ a : G0, ∑ x : G0, ∑ x1 : G0, avgInd (BP a x x1) ≤ βP * N ^ 3 := by
    rw [card_filter_eq_sum_avgInd, Fintype.sum_prod_type] at hP
    simpa [Fintype.sum_prod_type] using hP
  have c1 : ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : G0, ∑ x : G0, avgInd (BP a x (ω ⟨0, by omega⟩).1) =
      ∑ a : G0, ∑ x : G0, ∑ ω : Fin (2 * D0) → G0 × G0, avgInd (BP a x (ω ⟨0, by omega⟩).1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [c1]
  have c2 : ∀ a x : G0, ∑ ω : Fin (2 * D0) → G0 × G0, avgInd (BP a x (ω ⟨0, by omega⟩).1) =
      N' ^ (2 * D0 - 1) * (N * ∑ x1 : G0, avgInd (BP a x x1)) := by
    intro a x
    rw [avgSum_coord (G := G0 × G0) (n' := 2 * D0) (by omega) ⟨0, by omega⟩ (fun u => avgInd (BP a x u.1))]
    congr 2
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    exact (Finset.mul_sum _ _ _).symm
  simp only [c2]
  have hNn : 0 ≤ N' ^ (2 * D0 - 1) * N := by rw [hNN]; positivity
  have : ∑ a : G0, ∑ x : G0, N' ^ (2 * D0 - 1) * (N * ∑ x1 : G0, avgInd (BP a x x1)) =
      (N' ^ (2 * D0 - 1) * N) * ∑ a : G0, ∑ x : G0, ∑ x1 : G0, avgInd (BP a x x1) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => ?_
    ring
  rw [this, hcard]
  have hA : N' ^ (2 * D0) = N' ^ (2 * D0 - 1) * (N * N) := by
    rw [← hNN, ← pow_succ]; congr 1; omega
  calc _ ≤ (N' ^ (2 * D0 - 1) * N) * (βP * N ^ 3) := mul_le_mul_of_nonneg_left hP' hNn
    _ = _ := by rw [hA]; ring

/-- The statistics of the tuples: for `1 ≤ dd ≤ D0` the first `2 dd` chosen points. -/
lemma avg_sum_statT {D0 dd : ℕ} (hdd : dd ≤ D0) (h1 : 1 ≤ dd)
    (BT : (Fin (2 * dd) → G0) → (Fin (2 * dd) → G0 × G0) → Prop) {βT : ℝ}
    (hT : ((Finset.univ.filter fun e : (Fin (2 * dd) → G0) × (Fin (2 * dd) → G0 × G0) =>
          altSum e.1 = 0 ∧ BT e.1 e.2).card : ℝ) ≤ βT * (Fintype.card G0 : ℝ) ^ (6 * dd - 1)) :
    ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : Fin (2 * dd) → G0,
      avgInd (altSum a = 0 ∧ BT a (fun i => ω (Fin.castLE (by omega) i))) ≤
      (βT * (Fintype.card G0 : ℝ) ^ (2 * dd - 1)) * (Fintype.card (Fin (2 * D0) → G0 × G0) : ℝ) := by
  set N : ℝ := (Fintype.card G0 : ℝ) with hN
  set N' : ℝ := (Fintype.card (G0 × G0) : ℝ) with hN'
  have hNN : N' = N * N := avg_card_pair
  have hcard : (Fintype.card (Fin (2 * D0) → G0 × G0) : ℝ) = N' ^ (2 * D0) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hT' : ∑ a : Fin (2 * dd) → G0, ∑ u : Fin (2 * dd) → G0 × G0, avgInd (altSum a = 0 ∧ BT a u) ≤
      βT * N ^ (6 * dd - 1) := by
    rw [card_filter_eq_sum_avgInd, Fintype.sum_prod_type] at hT
    exact hT
  have c1 : ∑ ω : Fin (2 * D0) → G0 × G0, ∑ a : Fin (2 * dd) → G0,
      avgInd (altSum a = 0 ∧ BT a (fun i => ω (Fin.castLE (by omega) i))) =
      ∑ a : Fin (2 * dd) → G0, ∑ ω : Fin (2 * D0) → G0 × G0,
      avgInd (altSum a = 0 ∧ BT a (fun i => ω (Fin.castLE (by omega) i))) := Finset.sum_comm
  rw [c1]
  have c2 : ∀ a : Fin (2 * dd) → G0, ∑ ω : Fin (2 * D0) → G0 × G0,
      avgInd (altSum a = 0 ∧ BT a (fun i => ω (Fin.castLE (by omega) i))) =
      N' ^ (2 * D0 - 2 * dd) * ∑ u : Fin (2 * dd) → G0 × G0, avgInd (altSum a = 0 ∧ BT a u) := fun a =>
    avgSum_castLE (G := G0 × G0) (n := 2 * dd) (n' := 2 * D0) (by omega) (fun u => avgInd (altSum a = 0 ∧ BT a u))
  simp only [c2, ← Finset.mul_sum]
  have hNn : 0 ≤ N' ^ (2 * D0 - 2 * dd) := by rw [hNN]; positivity
  rw [hcard]
  have hA : N' ^ (2 * D0) = N' ^ (2 * D0 - 2 * dd) * N ^ (4 * dd) := by
    have : N' ^ (2 * D0) = N' ^ (2 * D0 - 2 * dd) * N' ^ (2 * dd) := by rw [← pow_add]; congr 1; omega
    rw [this, hNN, ← pow_two, ← pow_mul, ← pow_mul]
    congr 2; ring
  have hB : N ^ (2 * dd - 1) * N ^ (4 * dd) = N ^ (6 * dd - 1) := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ N' ^ (2 * D0 - 2 * dd) * (βT * N ^ (6 * dd - 1)) := mul_le_mul_of_nonneg_left hT' hNn
    _ = _ := by rw [hA, ← hB]; ring

/-- **The averaging choice of `x_{[2D₀]}, y_{[2D₀]}`** ([Mil26] L1612-L1617: `D₀ + 1` Markov events, simultaneously);
see the module docstring for the meaning of the bad sets. -/
theorem avg_choice {D0 : ℕ} (hD : 1 ≤ D0) (Bs : G0 → G0 × G0 → Prop) (Bp : G0 → G0 × G0 → G0 × G0 → Prop)
    (BP : G0 → G0 → G0 → Prop) (BT : ∀ dd : ℕ, (Fin (2 * dd) → G0) → (Fin (2 * dd) → G0 × G0) → Prop)
    {βs βp βP βT : ℝ} (hs0 : 0 < βs) (hp0 : 0 < βp) (hP0 : 0 < βP) (hT0 : 0 < βT)
    (hs : ((Finset.univ.filter fun e : G0 × (G0 × G0) => Bs e.1 e.2).card : ℝ) ≤ βs * (Fintype.card G0 : ℝ) ^ 3)
    (hp : ((Finset.univ.filter fun e : G0 × (G0 × G0) × (G0 × G0) => Bp e.1 e.2.1 e.2.2).card : ℝ) ≤
        βp * (Fintype.card G0 : ℝ) ^ 5)
    (hP : ((Finset.univ.filter fun e : G0 × G0 × G0 => BP e.1 e.2.1 e.2.2).card : ℝ) ≤
        βP * (Fintype.card G0 : ℝ) ^ 3)
    (hT : ∀ dd : ℕ, 2 ≤ dd → dd ≤ D0 →
      ((Finset.univ.filter fun e : (Fin (2 * dd) → G0) × (Fin (2 * dd) → G0 × G0) =>
          altSum e.1 = 0 ∧ BT dd e.1 e.2).card : ℝ) ≤ βT * (Fintype.card G0 : ℝ) ^ (6 * dd - 1)) :
    ∃ ω : Fin (2 * D0) → G0 × G0,
      ((Finset.univ.filter fun a : G0 => (∃ i, Bs a (ω i)) ∨
          ∃ j : Fin (2 * D0), j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j)).card : ℝ) ≤
        (D0 + 1) * (2 * D0 * (βs + βp) * (Fintype.card G0 : ℝ)) ∧
      ((Finset.univ.filter fun e : G0 × G0 => BP e.1 e.2 (ω ⟨0, by omega⟩).1).card : ℝ) ≤
        (D0 + 1) * (βP * (Fintype.card G0 : ℝ) ^ 2) ∧
      ∀ (dd : ℕ) (_h2 : 2 ≤ dd) (_h3 : dd ≤ D0),
        ((Finset.univ.filter fun a : Fin (2 * dd) → G0 => altSum a = 0 ∧
            BT dd a (fun i => ω (Fin.castLE (by omega) i))).card : ℝ) ≤
          (D0 + 1) * (βT * (Fintype.card G0 : ℝ) ^ (2 * dd - 1)) := by
  set N : ℝ := (Fintype.card G0 : ℝ) with hN
  have hN0 : 0 < N := by
    have : 0 < Fintype.card G0 := Fintype.card_pos
    rw [hN]; exact_mod_cast this
  have hD0 : (0 : ℝ) < D0 := by exact_mod_cast hD
  let f : Fin (D0 + 1) → (Fin (2 * D0) → G0 × G0) → ℝ := fun i ω =>
    if i.val = 0 then ∑ a : G0, avgInd ((∃ j, Bs a (ω j)) ∨
        ∃ j : Fin (2 * D0), j.val ≠ 0 ∧ Bp a (ω ⟨0, by omega⟩) (ω j))
    else if i.val = 1 then ∑ a : G0, ∑ x : G0, avgInd (BP a x (ω ⟨0, by omega⟩).1)
    else ∑ a : Fin (2 * i.val) → G0, avgInd (altSum a = 0 ∧
        BT i.val a (fun j => ω (Fin.castLE (by have := i.isLt; omega) j)))
  let B : Fin (D0 + 1) → ℝ := fun i =>
    if i.val = 0 then 2 * D0 * (βs + βp) * N else if i.val = 1 then βP * N ^ 2 else βT * N ^ (2 * i.val - 1)
  have hf : ∀ i ω, 0 ≤ f i ω := by
    intro i ω
    simp only [f]
    split_ifs
    · exact Finset.sum_nonneg fun a _ => avgInd_nonneg _
    · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => avgInd_nonneg _
    · exact Finset.sum_nonneg fun a _ => avgInd_nonneg _
  have hB : ∀ i, 0 < B i := by
    intro i
    simp only [B]
    split_ifs
    · positivity
    · positivity
    · positivity
  have hsum : ∀ i, ∑ ω, f i ω ≤ B i * Fintype.card (Fin (2 * D0) → G0 × G0) := by
    intro i
    simp only [f, B]
    by_cases h0 : i.val = 0
    · simp only [h0, ite_true]
      exact avg_sum_stat0 hD Bs Bp hs hp
    · by_cases h1 : i.val = 1
      · simp only [h1, ite_true]
        exact avg_sum_stat1 hD BP hP
      · simp only [h0, h1, ite_false]
        have := i.isLt
        exact avg_sum_statT (by omega) (by omega) (BT i.val) (hT i.val (by omega) (by omega))
  obtain ⟨ω, hω⟩ := exists_point_all_le f B hf hB hsum
  refine ⟨ω, ?_, ?_, ?_⟩
  · have := hω ⟨0, by omega⟩
    simp only [f, B, Fintype.card_fin] at this
    rw [card_filter_eq_sum_avgInd]
    simpa using this
  · have := hω ⟨1, by omega⟩
    simp only [f, B, Fintype.card_fin] at this
    rw [card_filter_eq_sum_avgInd, Fintype.sum_prod_type]
    simpa using this
  · intro dd h2 h3
    have := hω ⟨dd, by omega⟩
    simp only [f, B, Fintype.card_fin] at this
    rw [card_filter_eq_sum_avgInd]
    have h4 : ¬ dd = 0 := by omega
    have h5 : ¬ dd = 1 := by omega
    simp only [h4, h5, ite_false] at this
    push_cast at this
    exact this

end Choice

end RestrictedAPInverse.Mil26F
