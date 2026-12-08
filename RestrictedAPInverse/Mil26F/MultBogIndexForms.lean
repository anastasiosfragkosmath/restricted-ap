module

public import RestrictedAPInverse.Mil26E.LinSysExtSys
public import RestrictedAPInverse.Mil26F.Phase3LinDefs
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# [Mil26] `multbogstep`: the index sets and the linear system
Random index sets in `multbogstep` ([Mil26] L1645).  The forms of the final stage of `multbogstep` are
indexed by `Fin M`; each `x` uses the index sets `A_x, B_x ⊆ [M]` of size at most `R`.

* `exists_idx`: a set `B ⊆ Fin M` of size at most `n` is the set of the values of a map `σ : Fin n → Option (Fin M)`.
* `exists_linSys`: a system of forms `Φ_i(x, ·)` (additive in `x`, each with a nonempty coordinate set or zero) restricted
  to the indices of `B` (`|B| ≤ n`) is a linear system `α` of exactly `n` components (`LinSys`) with
  `V_x = {α(x, ·) = 0} = {Φ_i(x, ·) = 0 : i ∈ B}`.  (The padding is by zero forms on all coordinates.)
* `exists_mlm`: the same without the variable `x`: a homogeneous mixed-linear map of `n` components.
* `exists_index_sets`: the pigeonhole of the proof of `multbogstep` ([Mil26] L1645), over the `n`-tuples of a set `Q`:
  there are `A₀, B₀` of size at most `n R` such that at least `|Q| (M+1)^{-2 n R}` tuples of `Q` have all their index sets
  `A_x ⊆ A₀`, `B_x ⊆ B₀`.  (Deviation from the printed random choice: a deterministic pigeonhole with the same bound
  `m^{-O(r')}`.)
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBogIdx

open Finset RestrictedAPInverse RestrictedAPInverse.Mil26E

section Idx

variable {M : ℕ}

lemma exists_idx {n : ℕ} (B : Finset (Fin M)) (h : B.card ≤ n) :
    ∃ σ : Fin n → Option (Fin M), (∀ i ∈ B, ∃ j, σ j = some i) ∧ ∀ j i, σ j = some i → i ∈ B := by
  classical
  let e := B.equivFin
  refine ⟨fun j => if hj : j.1 < B.card then some (e.symm ⟨j.1, hj⟩).1 else none, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨(e ⟨i, hi⟩).1, lt_of_lt_of_le (e ⟨i, hi⟩).2 h⟩, ?_⟩
    simp only [(e ⟨i, hi⟩).2, dite_true, Fin.eta, Equiv.symm_apply_apply]
  · intro j i hji
    by_cases hj : j.1 < B.card
    · simp only [hj, dite_true, Option.some.injEq] at hji
      rw [← hji]
      exact (e.symm _).2
    · simp [hj] at hji

/-- The finset of the values of an index map. -/
def valSet {n : ℕ} (σ : Fin n → Option (Fin M)) : Finset (Fin M) := Finset.univ.biUnion fun j => (σ j).toFinset

lemma mem_valSet {n : ℕ} (σ : Fin n → Option (Fin M)) (i : Fin M) : i ∈ valSet σ ↔ ∃ j, σ j = some i := by
  simp [valSet, Option.mem_toFinset]

/-- The number of sets of size at most `n` is at most `(M+1)^n`: they are all value sets of index maps. -/
lemma exists_family (n : ℕ) :
    ∃ F : Finset (Finset (Fin M)), F.card ≤ (M + 1) ^ n ∧ (∀ B ∈ F, B.card ≤ n) ∧
      ∀ B : Finset (Fin M), B.card ≤ n → B ∈ F := by
  classical
  refine ⟨Finset.univ.image fun σ : Fin n → Option (Fin M) => valSet σ, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_pi, Fintype.card_option]
  · intro B hB
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hB
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ j, ((σ j).toFinset).card ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ => by
          cases σ j <;> simp
      _ = n := by simp
  · intro B hB
    obtain ⟨σ, h1, h2⟩ := exists_idx B hB
    refine Finset.mem_image.2 ⟨σ, Finset.mem_univ _, ?_⟩
    ext i
    rw [mem_valSet]
    exact ⟨fun ⟨j, hj⟩ => h2 j i hj, h1 i⟩

end Idx

section Forms

variable {p : ℕ} [Fact p.Prime] {X : Type} [AddCommGroup X] {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {G : ι → Type} [∀ i, AddCommGroup (G i)] {M : ℕ}

open Classical in
/-- The coordinate set of the component `σ j`: the set `J i`, or all coordinates when `J i` is empty (then the form is `0`). -/
def supO (J : Fin M → Finset ι) : Option (Fin M) → Finset ι
  | none => Finset.univ
  | some i => if (J i).Nonempty then J i else Finset.univ

/-- The component `σ j`. -/
def cmpO (Φ : Fin M → X → (∀ i, G i) → ZMod p) : Option (Fin M) → X → (∀ i, G i) → ZMod p
  | none => fun _ _ => 0
  | some i => Φ i

lemma form_cmpO (J : Fin M → Finset ι) (Φ : Fin M → X → (∀ i, G i) → ZMod p)
    (hΦ : ∀ i x, IsFormOn p (J i) (Φ i x)) (hadm : ∀ i x, (J i).Nonempty ∨ ∀ w, Φ i x w = 0) :
    ∀ o : Option (Fin M), ∀ x, IsFormOn p (supO J o) (cmpO Φ o x) := by
  classical
  intro o x
  cases o with
  | none => exact Rank.isFormOn_zero _
  | some i =>
    by_cases hn : (J i).Nonempty
    · simpa [supO, cmpO, hn] using hΦ i x
    · have hz : ∀ x' w, Φ i x' w = 0 := fun x' w => (hadm i x').resolve_left hn w
      have : cmpO Φ (some i) x = fun _ => 0 := funext fun w => hz x w
      rw [this]
      have : supO J (some i) = Finset.univ := by simp [supO, hn]
      rw [this]
      exact Rank.isFormOn_zero _

lemma supO_nonempty (J : Fin M → Finset ι) (o : Option (Fin M)) : (supO J o).Nonempty := by
  classical
  cases o with
  | none => exact Finset.univ_nonempty
  | some i =>
    by_cases hn : (J i).Nonempty
    · simp [supO, hn]
    · simp [supO, hn]

/-- **A system of forms restricted to a set of indices, as a linear system of `n` components.** -/
lemma exists_linSys (J : Fin M → Finset ι) (Φ : Fin M → X → (∀ i, G i) → ZMod p)
    (hΦ : ∀ i x, IsFormOn p (J i) (Φ i x)) (hadd : ∀ i x x' w, Φ i (x + x') w = Φ i x w + Φ i x' w)
    (hadm : ∀ i x, (J i).Nonempty ∨ ∀ w, Φ i x w = 0) (B : Finset (Fin M)) {n : ℕ} (hB : B.card ≤ n) :
    ∃ α : LinSys p X G n, ∀ x w, w ∈ α.zeroSet x ↔ ∀ i ∈ B, Φ i x w = 0 := by
  classical
  obtain ⟨σ, h1, h2⟩ := exists_idx B hB
  have hform := form_cmpO J Φ hΦ hadm
  refine ⟨⟨fun j => supO J (σ j), fun j => cmpO Φ (σ j), fun j => ?_, fun j x => hform (σ j) x,
    fun j x a b => ?_⟩, fun x w => ?_⟩
  · exact supO_nonempty J (σ j)
  · cases σ j with
    | none => simp [cmpO]
    | some i => exact hadd i a b x
  · simp only [LinSys.zeroSet, Set.mem_ofPred_eq]
    constructor
    · intro h i hi
      obtain ⟨j, hj⟩ := h1 i hi
      simpa [hj, cmpO] using h j
    · intro h j
      cases hj : σ j with
      | none => simp [cmpO]
      | some i => exact h i (h2 j i hj)

/-- The variant without the variable: a homogeneous mixed-linear map of `n` components. -/
lemma exists_mlm (J : Fin M → Finset ι) (Φ : Fin M → (∀ i, G i) → ZMod p)
    (hΦ : ∀ i, IsFormOn p (J i) (Φ i)) (hadm : ∀ i, (J i).Nonempty ∨ ∀ w, Φ i w = 0) (B : Finset (Fin M)) {n : ℕ}
    (hB : B.card ≤ n) :
    ∃ W : MixedLinearMap p G n, W.IsHomogeneous ∧ ∀ w, w ∈ W.zeroSet ↔ ∀ i ∈ B, Φ i w = 0 := by
  classical
  obtain ⟨σ, h1, h2⟩ := exists_idx B hB
  have hform := form_cmpO (X := Unit) J (fun i _ => Φ i) (fun i _ => hΦ i) (fun i _ => hadm i)
  refine ⟨⟨fun j => supO J (σ j), fun j => cmpO (X := Unit) (fun i _ => Φ i) (σ j) (), fun j => hform (σ j) ()⟩,
    fun j => supO_nonempty J (σ j), fun w => ?_⟩
  simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    obtain ⟨j, hj⟩ := h1 i hi
    simpa [hj, cmpO] using h j
  · intro h j
    cases hj : σ j with
    | none => simp [cmpO]
    | some i => exact h i (h2 j i hj)

end Forms

section Pigeon

variable {M : ℕ} {Γ : Type} {E : Type} [Fintype E]

open Classical in
/-- **The pigeonhole on the index sets** ([Mil26] L1645).  For a finite set `Q` of tuples `q : E → Γ` and index sets
`A x, B x ⊆ [M]` of size at most `R`, there are `A₀, B₀` of size at most `|E| R` such that at least `|Q| (M+1)^{-2|E|R}`
tuples of `Q` satisfy `A (q e) ⊆ A₀` and `B (q e) ⊆ B₀` for all `e`. -/
lemma exists_index_sets (Q : Finset (E → Γ)) (A B : Γ → Finset (Fin M)) {R : ℕ} (hA : ∀ x, (A x).card ≤ R)
    (hB : ∀ x, (B x).card ≤ R) :
    ∃ A₀ B₀ : Finset (Fin M), A₀.card ≤ Fintype.card E * R ∧ B₀.card ≤ Fintype.card E * R ∧
      (Q.card : ℝ) ≤ ((M : ℝ) + 1) ^ (2 * (Fintype.card E * R)) *
        ((Q.filter fun q => ∀ e, A (q e) ⊆ A₀ ∧ B (q e) ⊆ B₀).card : ℝ) := by
  obtain ⟨F, hFc, hFb, hF⟩ := exists_family (M := M) (Fintype.card E * R)
  let f : (E → Γ) → Finset (Fin M) × Finset (Fin M) := fun q => (Finset.univ.biUnion fun e => A (q e),
    Finset.univ.biUnion fun e => B (q e))
  have hcard : ∀ (S : E → Finset (Fin M)), (∀ e, (S e).card ≤ R) →
      (Finset.univ.biUnion S).card ≤ Fintype.card E * R := by
    intro S hS
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ e, (S e).card ≤ ∑ _e : E, R := Finset.sum_le_sum fun e _ => hS e
      _ = Fintype.card E * R := by simp
  have hmaps : ∀ q ∈ Q, f q ∈ F ×ˢ F := by
    intro q _
    exact Finset.mem_product.2 ⟨hF _ (hcard _ fun e => hA _), hF _ (hcard _ fun e => hB _)⟩
  by_cases hQ : Q.Nonempty
  · have hne : (F ×ˢ F).Nonempty := by
      obtain ⟨q, hq⟩ := hQ
      exact ⟨f q, hmaps q hq⟩
    obtain ⟨y, hy, hyb⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (s := Q) (f := f)
      (t := F ×ˢ F) (w := fun _ => (1 : ℝ)) (b := (Q.card : ℝ) / (F ×ˢ F).card) hmaps hne (by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have : (0 : ℝ) < (F ×ˢ F).card := by exact_mod_cast hne.card_pos
        rw [mul_div_cancel₀ _ this.ne'])
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    refine ⟨y.1, y.2, hFb _ hy1, hFb _ hy2, ?_⟩
    have hsub : (Q.filter fun q => f q = y) ⊆ Q.filter fun q => ∀ e, A (q e) ⊆ y.1 ∧ B (q e) ⊆ y.2 := by
      intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, fun e => ?_⟩
      rw [← hq.2]
      exact ⟨Finset.subset_biUnion_of_mem (fun e => A (q e)) (Finset.mem_univ e),
        Finset.subset_biUnion_of_mem (fun e => B (q e)) (Finset.mem_univ e)⟩
    have hfib : ((Q.card : ℝ) / (F ×ˢ F).card) ≤
        ((Q.filter fun q => ∀ e, A (q e) ⊆ y.1 ∧ B (q e) ⊆ y.2).card : ℝ) := by
      refine hyb.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card hsub
    have hpos : (0 : ℝ) < (F ×ˢ F).card := by exact_mod_cast hne.card_pos
    have hFF : ((F ×ˢ F).card : ℝ) ≤ ((M : ℝ) + 1) ^ (2 * (Fintype.card E * R)) := by
      rw [Finset.card_product, two_mul, pow_add]
      push_cast
      have : (F.card : ℝ) ≤ ((M : ℝ) + 1) ^ (Fintype.card E * R) := by exact_mod_cast hFc
      exact mul_le_mul this this (Nat.cast_nonneg _) (by positivity)
    rw [div_le_iff₀ hpos] at hfib
    exact hfib.trans ((mul_le_mul_of_nonneg_left hFF (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    subst hQ
    exact ⟨∅, ∅, by simp, by simp, by simp⟩

end Pigeon

end RestrictedAPInverse.Mil26F.MultBogIdx
