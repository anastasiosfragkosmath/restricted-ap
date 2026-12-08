module

public import RestrictedAPInverse.Mil26E.DichotomyEnd

/-!
# [Mil26] §3: iterating the induction step of the dichotomy

Source passages (arXiv:2609.33733v2/multihom2.tex L1137-L1210):

* `nonvanishing-or-variety-dichotomy`, extension invariant (L1145-L1151), the iteration: `ExtStep` is the printed
  induction step `𝒫 → 𝒫 ∖ {I}` (for `I` maximal in the down-set `𝒫`) as a hypothesis with explicit constants `Rf`
  (codimension) and `Lf` (formula length), and `ext_invariant_iter` iterates it from `𝒫 = 𝒫[k]` (the base case
  `extInvariant_base`) down to every down-set; `ext_invariant_empty` is the case `𝒫 = ∅` after `2^k` steps.
* `nonvanishing-or-variety-dichotomy` (L1126-L1132): `dichotomy_of_step`, the proposition from the step
  hypothesis (the end of the proof is `zero_or_nonzero_dichotomy`).

Both theorems are *conditional* on `ExtStep` (the steps `claim-independent-points` .. `remove-biased-part`).
The constants are explicit: after `n` steps the codimension bound is `Rf^[n] r` and the formula length is `Lf^[n] 1`, so
`r' = Rf^[2^k] r` and `ℓ = Lf^[2^k] 1` depend only on `r`, `k` and the step constants `Rf`, `Lf`, which are chosen
before the spaces.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Iter

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The induction step of [Mil26] L1153-L1203 as a hypothesis: for a down-set `P` of coordinate sets and `I` maximal in
`P`, the invariant at `P` (codimension bound `r'`, formula length `ℓ`) gives the invariant at `P ∖ {I}` with bounds
`Rf r'` and `Lf ℓ`. -/
def ExtStep {r : ℕ} (W : MixedLinearMap p G r) (H : Type*) [AddCommGroup H] [Module (ZMod p) H]
    (Rf Lf : ℕ → ℕ) : Prop :=
  ∀ (P : Set (Finset ι)) (I : Finset ι), IsLowerSet P → I ∈ P → (∀ J ∈ P, I ⊆ J → J = I) →
    ∀ r' ℓ : ℕ, ExtInvariant W P r' ℓ H → ExtInvariant W (P \ {I}) (Rf r') (Lf ℓ) H

/-- A proper set of coordinate sets has a minimal set outside it. -/
lemma exists_minimal_outside {P : Set (Finset ι)} (hne : P ≠ Set.univ) :
    ∃ J : Finset ι, J ∉ P ∧ ∀ J' ⊂ J, J' ∈ P := by
  have hc : (Pᶜ).Nonempty := by
    by_contra h
    apply hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact h
  obtain ⟨J, hJ, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Finset ι)) Pᶜ hc
  refine ⟨J, hJ, fun J' hJ' => ?_⟩
  by_contra hJ'P
  exact hmin J' hJ'P hJ'

lemma isLowerSet_insert {P : Set (Finset ι)} (hP : IsLowerSet P) {J : Finset ι} (hJ : ∀ J' ⊂ J, J' ∈ P) :
    IsLowerSet (insert J P) := by
  intro x y hyx hx
  rcases hx with rfl | hx
  · rcases eq_or_ne y x with rfl | hne
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hJ y (lt_of_le_of_ne hyx hne))
  · exact Set.mem_insert_of_mem _ (hP hyx hx)

/-- **`nonvanishing-or-variety-dichotomy` (`extension-invariant`)**, the iteration ([Mil26] L1145-L1151, L1155): the
step `ExtStep` applied repeatedly starting from the base case `𝒫 = 𝒫[k]` (`extInvariant_base`): for every down-set `P`
with `m = 2^k - |P|` the invariant holds with bounds `Rf^[m] r` and `Lf^[m] 1`. -/
theorem ext_invariant_iter {r : ℕ} (W : MixedLinearMap p G r) (hW : W.IsHomogeneous) (H : Type*) [AddCommGroup H]
    [Module (ZMod p) H] (Rf Lf : ℕ → ℕ) (hstep : ExtStep W H Rf Lf) :
    ∀ m : ℕ, ∀ P : Set (Finset ι), IsLowerSet P → Fintype.card (Finset ι) - P.ncard = m →
      ExtInvariant W P (Rf^[m] r) (Lf^[m] 1) H := by
  intro m
  induction m with
  | zero =>
    intro P _ hm
    have hP : P = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have := Set.ncard_le_ncard (Set.subset_univ P) (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
      omega
    subst hP
    exact extInvariant_base W hW H
  | succ m ih =>
    intro P hP hm
    have hPne : P ≠ Set.univ := by
      rintro rfl
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hm
      omega
    obtain ⟨J, hJP, hJmin⟩ := exists_minimal_outside hPne
    have hlow := isLowerSet_insert hP hJmin
    have hcard : (insert J P).ncard = P.ncard + 1 := Set.ncard_insert_of_notMem hJP (Set.toFinite _)
    have hle : (insert J P).ncard ≤ Fintype.card (Finset ι) := by
      have := Set.ncard_le_ncard (Set.subset_univ (insert J P)) (Set.toFinite _)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    have h1 := ih (insert J P) hlow (by omega)
    have hmax : ∀ K ∈ insert J P, J ⊆ K → K = J := by
      intro K hK hJK
      rcases hK with rfl | hK
      · rfl
      · exact absurd (hP hJK hK) hJP
    have h2 := hstep (insert J P) J hlow (Set.mem_insert _ _) hmax _ _ h1
    have hset : insert J P \ {J} = P := by
      ext K
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hK | hK, hKJ⟩
        · exact absurd hK hKJ
        · exact hK
      · intro hK
        exact ⟨Or.inr hK, fun h => hJP (h ▸ hK)⟩
    rw [hset] at h2
    simpa only [Function.iterate_succ_apply'] using h2

/-- The invariant at `𝒫 = ∅` after the `2^k` steps ([Mil26] L1205): codimension bound `Rf^[2^k] r`, formula length
`Lf^[2^k] 1`. -/
theorem ext_invariant_empty {r : ℕ} (W : MixedLinearMap p G r) (hW : W.IsHomogeneous) (H : Type*) [AddCommGroup H]
    [Module (ZMod p) H] (Rf Lf : ℕ → ℕ) (hstep : ExtStep W H Rf Lf) :
    ExtInvariant W (∅ : Set (Finset ι)) (Rf^[2 ^ Fintype.card ι] r) (Lf^[2 ^ Fintype.card ι] 1) H := by
  have := ext_invariant_iter W hW H Rf Lf hstep (Fintype.card (Finset ι)) ∅
    (fun _ _ _ h => absurd h (Set.notMem_empty _)) (by simp)
  simpa only [Fintype.card_finset] using this

open Classical in
/-- **`nonvanishing-or-variety-dichotomy`** ([Mil26] L1126-L1132) from the induction step: for a multilinear variety
`W` (homogeneous) of codimension `r` there is a multilinear variety `C ⊆ W` of codimension at most `Rf^[2^k] r`, depending
on `W` only, such that for all multilinear maps `ψ_1, …, ψ_m` on `W` either **(A)** some `x ∈ W` has `ψ_i(x) ≠ 0` for at
least `m / (2^{k+1} ℓ)` maps (`ℓ = Lf^[2^k] 1`), or **(B)** `C ⊆ Z(ψ_i)` for at least `m / 2` maps. -/
theorem dichotomy_of_step {r : ℕ} (W : MixedLinearMap p G r) (hW : W.IsHomogeneous) (H : Type*) [AddCommGroup H]
    [Module (ZMod p) H] (Rf Lf : ℕ → ℕ) (hstep : ExtStep W H Rf Lf) :
    ∃ (s : ℕ) (C : MixedLinearMap p G s), s ≤ Rf^[2 ^ Fintype.card ι] r ∧ C.IsHomogeneous ∧
      C.zeroSet ⊆ W.zeroSet ∧
      ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ i, IsMultilinearOn W.zeroSet (ψ i)) →
        (∃ x ∈ W.zeroSet, (m : ℝ) / (2 ^ (Fintype.card ι + 1) * (Lf^[2 ^ Fintype.card ι] 1 : ℕ)) ≤
            ((univ.filter fun i => ψ i x ≠ 0).card : ℝ)) ∨
        ((m : ℝ) / 2 ≤ ((univ.filter fun i => ∀ x ∈ C.zeroSet, ψ i x = 0).card : ℝ)) :=
  zero_or_nonzero_dichotomy W H (ext_invariant_empty W hW H Rf Lf hstep)

end Iter

end RestrictedAPInverse.Mil26E
