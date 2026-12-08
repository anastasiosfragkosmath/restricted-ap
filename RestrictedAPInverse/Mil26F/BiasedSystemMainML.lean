module

public import RestrictedAPInverse.Mil26E.PassStepFull

/-!
# [Mil26] §6: multilinearization and averaging for `biasedsystemmm`

Application of the induction hypothesis in `biasedsystemmm` ([Mil26] L1484-L1486), generic parts.

* `agree_multilinear`: the printed "(`A(x, ·)` is multilinear and equals the multiaffine `Ψ(x, ·)` on a set of density `δ`)
  so we may assume `Ψ` is multilinear in the coordinates `G_{[k-1]}`" (L1485-L1486). Source gap: the cube count
  `E ∏_I 1_S(y_I, z_{I^c}) ≥ (E 1_S)^{2^m}` (`Mil26E.cube_count_le`) and the identity for the multilinear part
  (`Mil26E.multilinPart_univ_sub_eq_mixedDiff`) are used, as in the pass step: for a map `B` additive in every coordinate and a
  multiaffine `Ψ` agreeing with `B` on `S` of density `θ`, the multilinear part of `Ψ` agrees with `B` on at least `θ^{2^m}N` points.
* `exists_popular_fst`: averaging, "by averaging, we find `X' ⊆ X` ...".
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section ML

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H]

lemma isMultiaffine_of_additive {B : (∀ i, G i) → H}
    (hB : ∀ (i : ι) (x : ∀ i, G i) (a b : G i),
      B (Function.update x i (a + b)) = B (Function.update x i a) + B (Function.update x i b)) :
    IsMultiaffine B := by
  intro d x a b c
  have h1 := hB d x (a + b - c) c
  have h2 := hB d x a b
  rw [sub_add_cancel] at h1
  rw [h2] at h1
  rw [eq_sub_iff_add_eq]
  exact h1.symm

lemma multilinPart_univ_of_additive {B : (∀ i, G i) → H}
    (hB : ∀ (i : ι) (x : ∀ i, G i) (a b : G i),
      B (Function.update x i (a + b)) = B (Function.update x i a) + B (Function.update x i b)) (w : ∀ i, G i) :
    multilinPart B Finset.univ w = B w := by
  have h := Mil26E.multilinPart_univ_sub_eq_mixedDiff (isMultiaffine_of_additive hB) w 0
  rw [sub_zero] at h
  rw [h, Mil26E.mixedDiff_of_additive hB w 0, sub_zero]

lemma multilinPart_zero_fun : multilinPart (fun _ : (∀ i, G i) => (0 : H)) Finset.univ = fun _ => 0 := by
  funext w
  unfold multilinPart
  simp

open Classical in
/-- **Multilinearization** ([Mil26] L1485-L1486). `B` additive in every coordinate, `Ψ` multiaffine, `B = Ψ` on `S` with
`|S| ≥ θ N`: the multilinear part of `Ψ` equals `B` on at least `θ^{2^{|ι|}} N` points. -/
theorem agree_multilinear {B Ψ : (∀ i, G i) → H}
    (hB : ∀ (i : ι) (x : ∀ i, G i) (a b : G i),
      B (Function.update x i (a + b)) = B (Function.update x i a) + B (Function.update x i b))
    (hΨ : IsMultiaffine Ψ) (S : Finset (∀ i, G i)) (hS : ∀ w ∈ S, B w = Ψ w) (θ : ℝ) (hθ : 0 ≤ θ)
    (hθS : θ * Fintype.card (∀ i, G i) ≤ S.card) :
    θ ^ 2 ^ Fintype.card ι * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun u : ∀ i, G i => B u = multilinPart Ψ Finset.univ u).card : ℝ) := by
  have hz : IsMultiaffine (fun _ : (∀ i, G i) => (0 : H)) := fun d x a b c => by simp
  have h := Mil26E.card_zero_ge B Ψ (fun _ => 0) (fun _ => 0) (isMultiaffine_of_additive hB) hΨ hz hz S
    (fun w hw => by simp [hS w hw]) θ hθ hθS
  refine le_trans h (le_of_eq ?_)
  congr 2
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, multilinPart_zero_fun, multilinPart_univ_of_additive hB]
  rw [add_zero, sub_zero, sub_eq_zero]

end ML

section Popular

open Classical in
/-- Averaging: if `S ⊆ G₀ × W` has `|S| ≥ δ |G₀||W|` (`δ ≤ 1`) then at least `(δ/2)|G₀|` of the `x` have at least `(δ/2)|W|`
points `(x, w) ∈ S`. -/
theorem exists_popular_fst {G₀ W : Type*} [Fintype G₀] [Fintype W] (S : Finset (G₀ × W)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (hS : δ * ((Fintype.card G₀ : ℝ) * Fintype.card W) ≤ S.card) :
    δ / 2 * (Fintype.card G₀ : ℝ) ≤
      ((Finset.univ.filter fun x : G₀ => δ / 2 * (Fintype.card W : ℝ) ≤ ((S.filter fun q => q.1 = x).card : ℝ)).card : ℝ) := by
  set P := Finset.univ.filter fun x : G₀ => δ / 2 * (Fintype.card W : ℝ) ≤ ((S.filter fun q => q.1 = x).card : ℝ) with hP
  have hsum : (S.card : ℝ) = ∑ x : G₀, ((S.filter fun q => q.1 = x).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext q; simp
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq hq'
      exact hxy ((Finset.mem_filter.1 hq).2.symm.trans (Finset.mem_filter.1 hq').2)
  have hle : ∀ x : G₀, ((S.filter fun q => q.1 = x).card : ℝ) ≤ Fintype.card W := by
    intro x
    have : (S.filter fun q => q.1 = x).card ≤ Fintype.card W := by
      refine Finset.card_le_card_of_injOn (fun q => q.2) (fun q hq => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro q hq q' hq' h
      have h1 := (Finset.mem_filter.1 hq).2
      have h2 := (Finset.mem_filter.1 hq').2
      exact Prod.ext (h1.trans h2.symm) h
    exact_mod_cast this
  have h1 : (S.card : ℝ) ≤ P.card * Fintype.card W + (Fintype.card G₀ : ℝ) * (δ / 2 * Fintype.card W) := by
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : G₀ => δ / 2 * (Fintype.card W : ℝ) ≤ ((S.filter fun q => q.1 = x).card : ℝ))]
    refine add_le_add ?_ ?_
    · calc ∑ x ∈ P, ((S.filter fun q => q.1 = x).card : ℝ) ≤ ∑ _x ∈ P, (Fintype.card W : ℝ) :=
            Finset.sum_le_sum fun x _ => hle x
        _ = P.card * Fintype.card W := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ x ∈ Finset.univ.filter (fun x : G₀ => ¬ δ / 2 * (Fintype.card W : ℝ) ≤ ((S.filter fun q => q.1 = x).card : ℝ)),
            ((S.filter fun q => q.1 = x).card : ℝ) ≤ ∑ _x ∈ Finset.univ.filter
              (fun x : G₀ => ¬ δ / 2 * (Fintype.card W : ℝ) ≤ ((S.filter fun q => q.1 = x).card : ℝ)),
              δ / 2 * (Fintype.card W : ℝ) := Finset.sum_le_sum fun x hx => (not_le.1 (Finset.mem_filter.1 hx).2).le
        _ ≤ ∑ _x : G₀, δ / 2 * (Fintype.card W : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (Fintype.card G₀ : ℝ) * (δ / 2 * Fintype.card W) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hW : (Fintype.card W : ℝ) = 0
  · have hW0 : IsEmpty W := by
      have : Fintype.card W = 0 := by exact_mod_cast hW
      exact Fintype.card_eq_zero_iff.1 this
    have : P = Finset.univ := by
      ext x; simp [hP]
    rw [this]; simp; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G₀)]
  · have hWpos : 0 < (Fintype.card W : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hW)
    have h2 : δ / 2 * ((Fintype.card G₀ : ℝ) * Fintype.card W) ≤ P.card * Fintype.card W := by nlinarith
    have h3 : δ / 2 * (Fintype.card G₀ : ℝ) * Fintype.card W ≤ P.card * Fintype.card W := by nlinarith
    exact le_of_mul_le_mul_right h3 hWpos

end Popular

end RestrictedAPInverse.Mil26F
