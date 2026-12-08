module

public import RestrictedAPInverse.Mil26F.Phase3TauAlt

/-!
# [Mil26] `inductivemlbogstep`, averaging choice: counting

First counting step of the averaging of the proof of Proposition `inductivemlbogstep`
(arXiv:2609.33733v2/multihom2.tex L1612-L1617).

* `MLBogData.RespHyp`: the respectedness hypothesis of the proposition (L1496-L1498): for every `d' ∈ {2..2 D₀}` at least
  `(1 - ε)|G₀|^{2d'-1}` additive `2d'`-tuples of points of `X` are variety-respected;
* `MLBogData.RespTriple`: the triple `(a, x, y)` has `x + a, x, y + a, y ∈ X` and the quadruple `(x + a, x, y, y + a)`
  (in this order) variety-respected;
* `MLBogData.card_not_respTriple`: all but `ε|G₀|³` triples satisfy `RespTriple` (the first Markov event).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Count

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

open Classical in
/-- The respectedness hypothesis of Proposition `inductivemlbogstep` ([Mil26] L1496-L1498): for every
`d' ∈ {2, …, 2 D₀}` at least `(1 - ε)|G₀|^{2d'-1}` additive `2d'`-tuples of points of `X` are variety-respected in the
system `(φ_x)`. -/
def MLBogData.RespHyp (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (ε : ℝ)
    (D₀ : ℕ) : Prop :=
  ∀ d' : ℕ, 2 ≤ d' → d' ≤ 2 * D₀ →
    (1 - ε) * (Fintype.card G₀ : ℝ) ^ (2 * d' - 1) ≤
      (((Finset.univ : Finset (Fin (2 * d') → G₀)).filter fun q =>
        altSum q = 0 ∧ (∀ j, q j ∈ X) ∧ d.Resp φ q).card : ℝ)

open Classical in
/-- The triples `(a, x, y)` with `x + a, x, y + a, y ∈ X` and the quadruple `(x + a, x, y, y + a)` variety-respected. -/
def MLBogData.RespTriple (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (t : G₀ × G₀ × G₀) : Prop :=
  t.2.1 + t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 + t.1 ∈ X ∧ t.2.2 ∈ X ∧
    d.Resp φ ![t.2.1 + t.1, t.2.1, t.2.2, t.2.2 + t.1]

open Classical in
/-- **Counting the respected quadruples** (in this order): all but `ε|G₀|³` triples satisfy `RespTriple`. -/
theorem MLBogData.card_not_respTriple (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H)
    (X : Finset G₀) {ε : ℝ} {D₀ : ℕ} (hD : 1 ≤ D₀) (h : d.RespHyp φ X ε D₀) :
    (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t => ¬ d.RespTriple φ X t).card : ℝ) ≤
      ε * (Fintype.card G₀ : ℝ) ^ 3 := by
  have h2 := h 2 le_rfl (by omega)
  set P := (Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t => d.RespTriple φ X t with hP
  set Q := (Finset.univ : Finset (Fin (2 * 2) → G₀)).filter fun q =>
    altSum q = 0 ∧ (∀ j, q j ∈ X) ∧ d.Resp φ q with hQ
  have h3 : ∀ q : Fin (2 * 2) → G₀, altSum q = 0 → q 3 = q 0 - q 1 + q 2 := by
    intro q hs
    have : altSum q = q 0 - q 1 + q 2 - q 3 := by
      simp [altSum, Fin.sum_univ_succ, pow_succ]
      abel
    rw [this] at hs
    exact (sub_eq_zero.1 hs).symm
  have hvec : ∀ q : Fin (2 * 2) → G₀, altSum q = 0 →
      (![q 1 + (q 0 - q 1), q 1, q 2, q 2 + (q 0 - q 1)] : Fin (2 * 2) → G₀) = q := by
    intro q hs
    funext j
    have := h3 q hs
    fin_cases j <;> (simp [this]; try abel)
  have hQP : Q.card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun q => (q 0 - q 1, q 1, q 2)) (fun q hq => ?_)
      (fun q hq q' hq' he => ?_)
    · rw [hQ, Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨-, hs, hX, hR⟩ := hq
      rw [hP, Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have e1 : q 1 + (q 0 - q 1) = q 0 := by abel
      have e2 : q 2 + (q 0 - q 1) = q 3 := by rw [h3 q hs]; abel
      refine ⟨?_, hX 1, ?_, hX 2, ?_⟩
      · show q 1 + (q 0 - q 1) ∈ X
        rw [e1]; exact hX 0
      · show q 2 + (q 0 - q 1) ∈ X
        rw [e2]; exact hX 3
      · show d.Resp φ ![q 1 + (q 0 - q 1), q 1, q 2, q 2 + (q 0 - q 1)]
        rw [hvec q hs]; exact hR
    · rw [hQ, Finset.mem_coe, Finset.mem_filter] at hq hq'
      simp only [Prod.mk.injEq] at he
      obtain ⟨e0, e1, e2⟩ := he
      rw [← hvec q hq.2.1, ← hvec q' hq'.2.1, e0, e1, e2]
  have hcard : ((Finset.univ : Finset (G₀ × G₀ × G₀)).card : ℝ) = (Fintype.card G₀ : ℝ) ^ 3 := by
    simp [Finset.card_univ, Fintype.card_prod]; ring
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (G₀ × G₀ × G₀)))
    (fun t => d.RespTriple φ X t)
  have hs' : ((Finset.univ.filter fun t => ¬ d.RespTriple φ X t).card : ℝ) + (P.card : ℝ) =
      (Fintype.card G₀ : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast (add_comm _ _).trans hsplit
  have hQP' : (Q.card : ℝ) ≤ P.card := by exact_mod_cast hQP
  have : (2 * 2 - 1 : ℕ) = 3 := rfl
  rw [this] at h2
  nlinarith

end Count

end RestrictedAPInverse.Mil26F
