module

public import RestrictedAPInverse.Multilinear.Variety
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# [Mil26] §4: simultaneous extension, first pieces

Two self-contained pieces of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L879-L929):

* `reduction-to-one-piece` (L893-L894): `IsTripleClosed`, `isTripleClosed_zeroSet` (a multilinear
  variety is closed under additive triples: of three points `x[i := a], x[i := b], x[i := a + b]`, two in `V` give the third)
  and `isMultilinearOn_union` (a map that is multilinear on each of two such sets is multilinear on their union);
* the counting step of `gluing-and-global-extension` in the corrected reading of the hypothesis: `failing_pairs_markov` derives the
  per-base-point hypothesis of `almost-multilinear-maps` (all but `ε|G_{[k]∖{d}}|` base points have at least `(1-ε)|G_d|²`
  respected pairs) from the total count "at most `η|G_d||G_{[k]}|` triples fail" by Markov's inequality, with `ε = √η`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Reduction

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*}
  [AddCommGroup H] {r : ℕ}

/-- A set of points is closed under additive triples in the following sense: if two of the three points
`x[i := a]`, `x[i := b]`, `x[i := a + b]` lie in `S`, so does the third. -/
def IsTripleClosed (S : Set (∀ i, G i)) : Prop :=
  ∀ (i : ι) (x : ∀ j, G j) (a b : G i),
    (Function.update x i a ∈ S → Function.update x i b ∈ S → Function.update x i (a + b) ∈ S) ∧
    (Function.update x i a ∈ S → Function.update x i (a + b) ∈ S → Function.update x i b ∈ S) ∧
    (Function.update x i b ∈ S → Function.update x i (a + b) ∈ S → Function.update x i a ∈ S)

/-- A multilinear variety `{β = 0}` is closed under additive triples ([Mil26] L893-L894: "`U_i` is a multilinear variety so,
owing to `x_d + y_d = z_d`, all three points belong to `U_i`"). -/
theorem isTripleClosed_zeroSet (β : MixedLinearMap p G r) : IsTripleClosed β.zeroSet := by
  intro i x a b
  have key : ∀ j : Fin r, (β.comp j (Function.update x i (a + b)) = β.comp j (Function.update x i a) +
      β.comp j (Function.update x i b)) ∨ (β.comp j (Function.update x i (a + b)) = β.comp j x ∧
      β.comp j (Function.update x i a) = β.comp j x ∧ β.comp j (Function.update x i b) = β.comp j x) := by
    intro j
    by_cases hi : i ∈ β.supp j
    · exact Or.inl ((β.isFormOn j).2 i hi x a b)
    · right
      have h : ∀ c : G i, β.comp j (Function.update x i c) = β.comp j x := fun c =>
        (β.isFormOn j).1 _ _ fun k hk => by
          have : k ≠ i := fun h => hi (h ▸ hk)
          simp [Function.update_of_ne this]
      exact ⟨h _, h _, h _⟩
  refine ⟨fun ha hb j => ?_, fun ha hab j => ?_, fun hb hab j => ?_⟩
  · rcases key j with h | ⟨h1, h2, h3⟩
    · rw [h, ha j, hb j, add_zero]
    · rw [h1, ← h2]; exact ha j
  · rcases key j with h | ⟨h1, h2, h3⟩
    · have := hab j
      rw [h, ha j, zero_add] at this
      exact this
    · rw [h3, ← h2]; exact ha j
  · rcases key j with h | ⟨h1, h2, h3⟩
    · have := hab j
      rw [h, hb j, add_zero] at this
      exact this
    · rw [h2, ← h3]; exact hb j

/-- **`simext-singlestepprop` (`reduction-to-one-piece`)** ([Mil26] L893-L894): a map that is multilinear on each of two
varieties (more generally: sets closed under additive triples) is multilinear on their union: of three points of the union
that differ in one coordinate, two lie in the same piece, hence all three do. -/
theorem isMultilinearOn_union {S₁ S₂ : Set (∀ i, G i)} {f : (∀ i, G i) → H} (h₁ : IsTripleClosed S₁)
    (h₂ : IsTripleClosed S₂) (hf₁ : IsMultilinearOn S₁ f) (hf₂ : IsMultilinearOn S₂ f) :
    IsMultilinearOn (S₁ ∪ S₂) f := by
  intro i x a b ha hb hab
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab
  · exact hf₁ i x a b ha hb hab
  · exact hf₁ i x a b ha hb ((h₁ i x a b).1 ha hb)
  · exact hf₁ i x a b ha ((h₁ i x a b).2.1 ha hab) hab
  · exact hf₂ i x a b ((h₂ i x a b).2.2 hb hab) hb hab
  · exact hf₁ i x a b ((h₁ i x a b).2.2 hb hab) hb hab
  · exact hf₂ i x a b ha ((h₂ i x a b).2.1 ha hab) hab
  · exact hf₂ i x a b ha hb ((h₂ i x a b).1 ha hb)
  · exact hf₂ i x a b ha hb hab

/-- The restriction of a multilinear map to either piece is multilinear (the converse of `isMultilinearOn_union`). -/
theorem isMultilinearOn_union_iff {S₁ S₂ : Set (∀ i, G i)} {f : (∀ i, G i) → H} (h₁ : IsTripleClosed S₁)
    (h₂ : IsTripleClosed S₂) :
    IsMultilinearOn (S₁ ∪ S₂) f ↔ IsMultilinearOn S₁ f ∧ IsMultilinearOn S₂ f :=
  ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
    fun h => isMultilinearOn_union h₁ h₂ h.1 h.2⟩

end Reduction

section Failing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical

/-- Every full point is determined by its base point (`a_d = 0`) and its `d`-coordinate. -/
lemma card_le_card_base_mul (d : ι) :
    Fintype.card (∀ i, G i) ≤ (univ.filter fun a : ∀ i, G i => a d = 0).card * Fintype.card (G d) := by
  rw [← Finset.card_univ (α := G d), ← Finset.card_product, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => (Function.update x d 0, x d)) (fun x _ => ?_) ?_
  · simp
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have := congrArg (fun z => Function.update z d (x d)) h.1
    simp only [Function.update_idem, Function.update_eq_self] at this
    rw [h.2] at this
    simpa using this

/-- **Counting step for `simext-singlestepprop` (`gluing-and-global-extension`)** (the corrected reading of
`almost-multilinear-maps`): if in direction `d` at most `η |G_d| |G|` of the triples `(a, x, y)` (`a` in the set `B` of base
points, `(x, y) ∈ G_d²`) are not respected, then all but `√η` of the base points `a_d = 0` have at least `(1 - √η)|G_d|²`
respected pairs. The per-base-point form is thus derived from the total count by Markov's inequality, `ε = √η`. -/
theorem failing_pairs_markov (d : ι) (B : Finset (∀ i, G i)) (R : (∀ i, G i) → G d → G d → Prop) {η : ℝ}
    (hη : 0 < η)
    (htot : ∑ a ∈ B, ((univ.filter fun q : G d × G d => ¬ R a q.1 q.2).card : ℝ) ≤
      η * Fintype.card (G d) * Fintype.card (∀ i, G i)) :
    ((B.filter fun a => ((univ.filter fun q : G d × G d => R a q.1 q.2).card : ℝ) <
        (1 - Real.sqrt η) * (Fintype.card (G d) : ℝ) ^ 2).card : ℝ) ≤
      Real.sqrt η * (univ.filter fun a : ∀ i, G i => a d = 0).card := by
  set s := Real.sqrt η with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hη
  have hss : s * s = η := Real.mul_self_sqrt hη.le
  set g : ℝ := (Fintype.card (G d) : ℝ) with hg
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hbase : N ≤ (univ.filter fun a : ∀ i, G i => a d = 0).card * g := by
    rw [hN, hg]; exact_mod_cast card_le_card_base_mul d
  set Bad := B.filter fun a => ((univ.filter fun q : G d × G d => R a q.1 q.2).card : ℝ) < (1 - s) * g ^ 2 with hBad
  have hfail : ∀ a ∈ Bad, s * g ^ 2 ≤ ((univ.filter fun q : G d × G d => ¬ R a q.1 q.2).card : ℝ) := by
    intro a ha
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 : ((univ.filter fun q : G d × G d => R a q.1 q.2).card : ℝ) +
        ((univ.filter fun q : G d × G d => ¬ R a q.1 q.2).card : ℝ) = g ^ 2 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (G d × G d))) (fun q => R a q.1 q.2)
      rw [Finset.card_univ, Fintype.card_prod] at this
      rw [hg]; exact_mod_cast (by rw [pow_two]; exact this)
    nlinarith
  have h1 : (Bad.card : ℝ) * (s * g ^ 2) ≤ ∑ a ∈ B, ((univ.filter fun q : G d × G d => ¬ R a q.1 q.2).card : ℝ) := by
    calc (Bad.card : ℝ) * (s * g ^ 2) = ∑ a ∈ Bad, s * g ^ 2 := by simp
      _ ≤ ∑ a ∈ Bad, ((univ.filter fun q : G d × G d => ¬ R a q.1 q.2).card : ℝ) := Finset.sum_le_sum hfail
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h2 : (Bad.card : ℝ) * (s * g ^ 2) ≤ s * s * g * N := by
    have := h1.trans htot
    rw [← hss] at this; linarith
  have h3 : (Bad.card : ℝ) * g ≤ s * N := by
    have : (Bad.card : ℝ) * g * (s * g) ≤ s * N * (s * g) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have h4 : s * N ≤ s * ((univ.filter fun a : ∀ i, G i => a d = 0).card * g) := mul_le_mul_of_nonneg_left hbase hs0.le
  have : (Bad.card : ℝ) * g ≤ (s * (univ.filter fun a : ∀ i, G i => a d = 0).card) * g := by nlinarith
  exact le_of_mul_le_mul_right this hg0

end Failing

end RestrictedAPInverse.Mil26E
