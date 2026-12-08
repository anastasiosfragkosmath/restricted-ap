module

public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §3: the extension invariant and the end of the dichotomy

Source passages (arXiv:2609.33733v2/multihom2.tex L1137-L1210):

* `nonvanishing-or-variety-dichotomy`, extension invariant (L1145-L1151): the invariant `ExtInvariant`, and its base case
  `extInvariant_base` (the case `𝒫 = 𝒫[k]`, `D = C = W`, formulas of length one: "the claim is true for the base case").
  The inductive step of the invariant (the other steps of the dichotomy) is not in this module.
* `nonvanishing-or-variety-dichotomy`, zero or nonzero (L1205-L1210): `zero_or_nonzero_dichotomy`, the end of the
  induction `𝒫 = ∅`: from `ExtInvariant` at `∅`, the variety `C` is independent of the maps, and for every family of
  multilinear maps `ψ_1, …, ψ_m` on `W` either some point `x ∈ W` has `ψ_i(x) ≠ 0` for at least `m/(2^{k+1} ℓ)` maps (A), or
  `C ⊆ Z(ψ_i)` for at least `m/2` maps (B) (`k = |ι|`, `ℓ` the formula length).

Reading of the invariant (`ExtInvariant`). The source says that "most maps `ψ_i` can be extended"; this is read as
"every multilinear map `φ` on `W` has an extension `φ^ext` to `D^𝒫` by a procedure that depends on `W` only" (the formulas
`φ^ext(x) = ∑ λ_j φ(y^{(j)})` are independent of `φ`). The extension procedure is the operator `T`; `D` is a `𝒫`-dependent
mixed-linear map (a `𝒫`-supported variety), `C ⊆ W ∩ D` a variety on which `φ^ext = φ`; the codimensions of `D` and `C` are at most
`r'` (`r^{O(1)}` in the source) and the formulas have length `ℓ`.

Homogeneity requirement: `D` and `C` are required to be homogeneous
(every defining form on a non-empty set of coordinates, the "multilinear variety" reading); without this the invariant is
satisfiable at `P = ∅` for every `W` (`C = {1 = 0}`, `T = 0`, `ℓ = 0`), which made the dichotomy vacuous. Caveat: the
invariant is still satisfiable when `r'` is allowed to exceed `r + dim G_{i₀}`, so the final instance must use a bound `r'` that is
a function of `r, k, p` alone, and `ℓ ≤ L(k)`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Dichotomy

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **`nonvanishing-or-variety-dichotomy` (`extension-invariant`)** ([Mil26] L1145-L1151): for the variety `W = {w = 0}`,
a down-set `P`, a bound `r'` on the codimensions and a formula length `ℓ`: there are a `P`-dependent mixed-linear map `D`
(codimension `s ≤ r'`) and a mixed-linear map `C` (codimension `s' ≤ r'`) with `C ⊆ W ∩ D`, and an extension procedure `T`
(depending on `W` only) with formulas `(y, λ)` of length `ℓ` with points in `W`, such that every multilinear map `φ` on `W`
is extended by `T φ` to a multilinear map on `D`, `T φ = φ` on `C`, and `T φ (x) = ∑_j λ_j(x) φ(y_j(x))` for `x ∈ D`. -/
def ExtInvariant {r : ℕ} (W : MixedLinearMap p G r) (P : Set (Finset ι)) (r' ℓ : ℕ) (H : Type*) [AddCommGroup H]
    [Module (ZMod p) H] : Prop :=
  ∃ (s s' : ℕ) (D : MixedLinearMap p G s) (C : MixedLinearMap p G s'),
    s ≤ r' ∧ s' ≤ r' ∧ D.IsHomogeneous ∧ C.IsHomogeneous ∧ D.IsDependent P ∧
      C.zeroSet ⊆ W.zeroSet ∩ D.zeroSet ∧
    ∃ (T : ((∀ i, G i) → H) → ((∀ i, G i) → H)) (y : (∀ i, G i) → Fin ℓ → (∀ i, G i))
      (lam : (∀ i, G i) → Fin ℓ → ZMod p),
      (∀ x ∈ D.zeroSet, ∀ j, y x j ∈ W.zeroSet) ∧
      ∀ φ : (∀ i, G i) → H, IsMultilinearOn W.zeroSet φ →
        IsMultilinearOn D.zeroSet (T φ) ∧ (∀ x ∈ C.zeroSet, T φ x = φ x) ∧
          ∀ x ∈ D.zeroSet, T φ x = ∑ j, lam x j • φ (y x j)

/-- **Base case of the invariant** ([Mil26] L1147: "the claim is true for the base case `𝒫 = 𝒫[k]`"): with `P` the set of all
coordinate sets, `D = C = W`, `T = id` and formulas of length one (the point itself). -/
theorem extInvariant_base {r : ℕ} (W : MixedLinearMap p G r) (hW : W.IsHomogeneous) (H : Type*) [AddCommGroup H]
    [Module (ZMod p) H] : ExtInvariant W (Set.univ : Set (Finset ι)) r 1 H := by
  refine ⟨r, r, W, W, le_rfl, le_rfl, hW, hW, fun j => Set.mem_univ _, fun x hx => ⟨hx, hx⟩,
    fun φ => φ, fun x _ => x, fun _ _ => 1, fun x hx j => hx, fun φ hφ => ⟨hφ, fun x _ => rfl, fun x _ => ?_⟩⟩
  simp

lemma zeroSet_eq_univ_of_dependent_empty {s : ℕ} (D : MixedLinearMap p G s) (hD : D.IsDependent (∅ : Set (Finset ι))) :
    D.zeroSet = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  intro j
  exact absurd (hD j) (Set.notMem_empty _)

open Classical in
/-- **`nonvanishing-or-variety-dichotomy` (`zero-or-nonzero-dichotomy`)** ([Mil26] L1205-L1210): from the invariant at
`P = ∅` (the extensions are global and every point has a formula of length `ℓ` with points in `W`): there is a mixed-linear
map `C`, of codimension `s ≤ r'` and with `C ⊆ W`, independent of the maps, such that for every family of multilinear maps
`ψ_1, …, ψ_m` on `W`, either **(A)** some `x ∈ W` has `ψ_i(x) ≠ 0` for at least `m / (2^{k+1} ℓ)` indices `i` (`k = |ι|`), or
**(B)** `C ⊆ Z(ψ_i)` for at least `m / 2` indices `i`. -/
theorem zero_or_nonzero_dichotomy {r r' ℓ : ℕ} (W : MixedLinearMap p G r) (H : Type*) [AddCommGroup H]
    [Module (ZMod p) H] (hinv : ExtInvariant W (∅ : Set (Finset ι)) r' ℓ H) :
    ∃ (s : ℕ) (C : MixedLinearMap p G s), s ≤ r' ∧ C.IsHomogeneous ∧ C.zeroSet ⊆ W.zeroSet ∧
      ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ i, IsMultilinearOn W.zeroSet (ψ i)) →
        (∃ x ∈ W.zeroSet, (m : ℝ) / (2 ^ (Fintype.card ι + 1) * ℓ) ≤
            ((univ.filter fun i => ψ i x ≠ 0).card : ℝ)) ∨
        ((m : ℝ) / 2 ≤ ((univ.filter fun i => ∀ x ∈ C.zeroSet, ψ i x = 0).card : ℝ)) := by
  obtain ⟨s, s', D, C, hs, hs', _hDh, hCh, hD, hCsub, T, y, lam, hy, hT⟩ := hinv
  have hDu := zeroSet_eq_univ_of_dependent_empty D hD
  refine ⟨s', C, hs', hCh, fun x hx => (hCsub hx).1, ?_⟩
  intro m ψ hψ
  set ext : Fin m → (∀ i, G i) → H := fun i => T (ψ i) with hext
  have hglob : ∀ i, IsMultilinearOn Set.univ (ext i) := fun i => by
    have := (hT (ψ i) (hψ i)).1
    rwa [hDu] at this
  have hC : ∀ i, ∀ x ∈ C.zeroSet, ext i x = ψ i x := fun i x hx => (hT (ψ i) (hψ i)).2.1 x hx
  have hform : ∀ i x, ext i x = ∑ j, lam x j • ψ i (y x j) := fun i x =>
    (hT (ψ i) (hψ i)).2.2 x (by rw [hDu]; exact Set.mem_univ x)
  have hyW : ∀ x j, y x j ∈ W.zeroSet := fun x j => hy x (by rw [hDu]; exact Set.mem_univ x) j
  by_cases hcase : (m : ℝ) / 2 ≤ ((univ.filter fun i => ∀ x, ext i x = 0).card : ℝ)
  · right
    refine hcase.trans ?_
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro x hx
      rw [← hC i x hx]; exact hi x)
  · left
    have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    set Good : Finset (Fin m) := univ.filter fun i => ∃ x, ext i x ≠ 0 with hGood
    have hZ : ((univ.filter fun i => ∀ x, ext i x = 0).card : ℝ) + Good.card = m := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun i => ∀ x, ext i x = 0)
      have h2 : (univ.filter fun i => ¬ ∀ x, ext i x = 0) = Good := by
        ext i; simp [hGood]
      rw [h2] at this
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hGm : (m : ℝ) / 2 ≤ Good.card := by
      push_cast [not_le] at hcase
      linarith
    -- the non-zero points of each good map
    have hpts : ∀ i ∈ Good, (Fintype.card (∀ i, G i) : ℝ) / 2 ^ Fintype.card ι ≤
        ((univ.filter fun x => ext i x ≠ 0).card : ℝ) := by
      intro i hi
      obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hi).2
      have := nonzeromapslemma (ext i) (hglob i) ⟨x, hx⟩
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hdouble : ∑ i, ((univ.filter fun x => ext i x ≠ 0).card : ℝ) =
        ∑ x, ((univ.filter fun i => ext i x ≠ 0).card : ℝ) := by
      simp only [Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    have hsum1 : (m : ℝ) / 2 * ((Fintype.card (∀ i, G i) : ℝ) / 2 ^ Fintype.card ι) ≤
        ∑ i, ((univ.filter fun x => ext i x ≠ 0).card : ℝ) := by
      calc (m : ℝ) / 2 * ((Fintype.card (∀ i, G i) : ℝ) / 2 ^ Fintype.card ι)
          ≤ Good.card * ((Fintype.card (∀ i, G i) : ℝ) / 2 ^ Fintype.card ι) :=
            mul_le_mul_of_nonneg_right hGm (by positivity)
        _ = ∑ i ∈ Good, ((Fintype.card (∀ i, G i) : ℝ) / 2 ^ Fintype.card ι) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Good, ((univ.filter fun x => ext i x ≠ 0).card : ℝ) := Finset.sum_le_sum hpts
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.cast_nonneg _)
    have hex : ∃ x : ∀ i, G i, (m : ℝ) / 2 / 2 ^ Fintype.card ι ≤
        ((univ.filter fun i => ext i x ≠ 0).card : ℝ) := by
      haveI : Nonempty (∀ i, G i) := ⟨0⟩
      have hne : (univ : Finset (∀ i, G i)).Nonempty := Finset.univ_nonempty
      obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le hne
        (f := fun _ => (m : ℝ) / 2 / 2 ^ Fintype.card ι)
        (g := fun x => ((univ.filter fun i => ext i x ≠ 0).card : ℝ)) (by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hdouble]
          refine le_trans (le_of_eq ?_) hsum1
          ring)
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hex
    -- a formula for `x`
    have hsub : (univ.filter fun i => ext i x ≠ 0) ⊆
        (univ : Finset (Fin ℓ)).biUnion (fun j => univ.filter fun i => ψ i (y x j) ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi ⊢
      by_contra hcon
      push Not at hcon
      apply hi
      rw [hform]
      exact Finset.sum_eq_zero fun j _ => by rw [hcon j, smul_zero]
    have hcard : ((univ.filter fun i => ext i x ≠ 0).card : ℝ) ≤
        ∑ j, ((univ.filter fun i => ψ i (y x j) ≠ 0).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    have hℓ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · exfalso
        subst h
        apply hcase
        have hall : (univ.filter fun i => ∀ x, ext i x = 0) = univ := by
          ext i
          simp [hform]
        rw [hall]
        simp only [Finset.card_univ, Fintype.card_fin]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        linarith
      · exact h
    have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    haveI : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin ℓ))
      (f := fun _ => ((univ.filter fun i => ext i x ≠ 0).card : ℝ) / ℓ)
      (g := fun j => ((univ.filter fun i => ψ i (y x j) ≠ 0).card : ℝ)) (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        refine le_trans (le_of_eq ?_) hcard
        field_simp)
    refine ⟨y x j, hyW x j, ?_⟩
    refine le_trans ?_ hj
    rw [div_le_div_iff₀ (by positivity) hℓr]
    rw [div_div, div_le_iff₀ (by positivity)] at hx
    have h1 : (m : ℝ) ≤ ((univ.filter fun i => ext i x ≠ 0).card : ℝ) * 2 ^ (Fintype.card ι + 1) := by
      rw [pow_succ]; linarith
    calc (m : ℝ) * ℓ ≤ ((univ.filter fun i => ext i x ≠ 0).card : ℝ) * 2 ^ (Fintype.card ι + 1) * ℓ :=
          mul_le_mul_of_nonneg_right h1 hℓr.le
      _ = _ := by ring

end Dichotomy

end RestrictedAPInverse.Mil26E
