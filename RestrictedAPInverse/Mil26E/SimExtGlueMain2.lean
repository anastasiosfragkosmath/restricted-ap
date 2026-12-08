module

public import RestrictedAPInverse.Mil26E.SimExtGlueMain1

/-!
# [Mil26] §4: the hypothesis of the almost-multilinear extension for the gluing
`glue_hcount`: the per-base-point count required by `almost_multilinear_extension_weak` (at most `ε|G_d|²` pairs of the
slice `V_a²` fail to give a respected triple, for all but `ε|{a_d = 0}|` base points), from the total count
`glue_count_dir` by Markov's inequality (`markov_bad`). The failing pairs are those where one of the three points is
outside the good set `A`, or (if `K`) the pair of slices is not quasirandom.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Main2

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The per-base-point count required by `almost_multilinear_extension_weak` in direction `d`, from the total count
`glue_count_dir` by Markov's inequality (`markov_bad`). `R` is the relation "the three points are in `A` and, if `K`,
the pair of slices is quasirandom". -/
theorem glue_hcount (d : ι) (Wz : Set (∀ i, G i)) (htc : IsTripleClosed Wz) (Gd : (∀ i, G i) → Prop)
    (A : Finset (∀ i, G i)) (hA : ∀ x, x ∈ A ↔ x ∈ Wz ∧ Gd x) (K : Prop)
    (Pg : (∀ i, G i) → G d → G d → Prop) {θ c₁ c₂ ε : ℝ} (hθ : 0 ≤ θ) (hε0 : 0 < ε)
    (hε : 3 * c₁ + θ + c₂ ≤ ε * ε)
    (hS : ((univ.filter fun x : ∀ i, G i => x ∈ Wz ∧ ¬ Gd x).card : ℝ) ≤ c₁ * Fintype.card (∀ i, G i))
    (hTinv : ∀ (y : ∀ i, G i) (t : G d),
      (θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ Pg y ab.1 ab.2).card : ℝ)) ↔
      (θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ Pg (Function.update y d t) ab.1 ab.2).card : ℝ)))
    (hT : ((univ.filter fun y : ∀ i, G i => θ * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d => ¬ Pg y ab.1 ab.2).card : ℝ)).card : ℝ) ≤
        c₂ * Fintype.card (∀ i, G i)) (X : (∀ i, G i) → Prop) :
    ((Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ X a ∧
        ε * (Fintype.card (G d) : ℝ) ^ 2 <
          ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧
            Function.update a d q.2 ∈ Wz ∧
            ¬ ((Function.update a d q.1 ∈ A ∧ Function.update a d q.2 ∈ A ∧
                Function.update a d (q.1 + q.2) ∈ A) ∧ (K → Pg a q.1 q.2))).card : ℝ)).card : ℝ) ≤
      ε * (Finset.univ.filter fun a : ∀ i, G i => a d = 0).card := by
  set g : ℝ := (Fintype.card (G d) : ℝ) with hg
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast Fintype.card_pos
  have hcount := glue_count_dir d Wz htc Gd K Pg hθ hS hTinv hT
  have hfe : ∀ a : ∀ i, G i, (Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧
            Function.update a d q.2 ∈ Wz ∧
            ¬ ((Function.update a d q.1 ∈ A ∧ Function.update a d q.2 ∈ A ∧
                Function.update a d (q.1 + q.2) ∈ A) ∧ (K → Pg a q.1 q.2))) =
      (Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧ Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))) := by
    intro a
    refine Finset.filter_congr fun q _ => ?_
    simp only [hA, and_assoc]
  simp only [hfe]
  set Bd : Finset (∀ i, G i) := univ.filter (fun a : ∀ i, G i => a d = 0) with hBd
  set M : ℝ := (Bd.card : ℝ) with hM
  have hD : 0 < ε * g ^ 2 := by positivity
  have hmk := markov_bad Bd (fun a => ((Finset.univ.filter fun q : G d × G d =>
      Function.update a d q.1 ∈ Wz ∧ Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))).card : ℝ)) (fun a => Nat.cast_nonneg _) (D := g ^ 2) hε0 (by positivity) (M := M)
    (by
      refine hcount.trans ?_
      have : 0 ≤ g ^ 2 * M := by positivity
      nlinarith)
  refine le_trans ?_ hmk
  have hsub : (Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ X a ∧
        ε * g ^ 2 < ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ Wz ∧
            Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))).card : ℝ)) ⊆
      Bd.filter fun a => ε * g ^ 2 < ((Finset.univ.filter fun q : G d × G d =>
          Function.update a d q.1 ∈ Wz ∧ Function.update a d q.2 ∈ Wz ∧
        ¬ ((Function.update a d q.1 ∈ Wz ∧ Gd (Function.update a d q.1)) ∧
          (Function.update a d q.2 ∈ Wz ∧ Gd (Function.update a d q.2)) ∧
          (Function.update a d (q.1 + q.2) ∈ Wz ∧ Gd (Function.update a d (q.1 + q.2))) ∧
          (K → Pg a q.1 q.2))).card : ℝ) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBd] at ha ⊢
    exact ⟨ha.1, ha.2.2⟩
  exact_mod_cast Finset.card_le_card hsub

end Main2

end RestrictedAPInverse.Mil26E
