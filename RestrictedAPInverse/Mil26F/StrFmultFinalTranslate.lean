module

public import RestrictedAPInverse.Mil26F.ApplyPass

/-!
# [Mil26] §8: fixing the tail and translating by `b`

Translate-average step in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2022-L2027).

`translate_average` takes the outputs of the pass step (`apply_pass`: `X₀`, the multilinear `φ⁽⁰⁾_x`, `t`, `ψ⁽⁰⁾`, `Y_x`, with
`|Y_x| ≥ c₀|G_{[k]}|` and (eqn1) `PetEqn1` on `Y_x`) and the output of `combine-equalities` (a set `𝒜` of `X₀`-tuples of
density `δ` with `Ψ(a, y) = ∑(-1)^i φ⁽⁰⁾_{x_i}(y)` on `δ|G_{[k]}|` points `y`, `a = ∑ (-1)^i x_i`) and returns the tail
`x_1, …, x_{2ℓ-1}` (averaging), the translate `b` (averaging) and the dense set `T` of `(a, y)` with the identity

`Ψ(a, y + b) - φ̃(y + b) = φ(a₀ + a, y + t) + ψ⁽⁰⁾(a₀ + a, y) + ∑_{I ⊊ [k]} φ⁽⁰⁾_{a₀+a}(y_I, b_{I^c})`,

in the form consumed by `multilinearize_close`.

Convention (deviation from the printed text, harmless): alternating sums are those of `Mil26F/Basic.lean` (`altSum`, `altMap`,
indices from `0`, sign `(-1)^i`), so the isolated element is the *first* one (sign `+`), not the last: for the tuple
`(x₀, xs)`, `a = x₀ - altSum xs`, i.e. `x₀ = a₀ + a` with `a₀ = altSum xs` (the corrected sign), and
`φ̃ = -altMap φ⁽⁰⁾ xs`. The printed "averaging" over `x_1, …, x_{2ℓ-1}` is one pigeonhole over the tails, the second
averaging over `b` is the double count `∑_b |T_b| = ∑_a |Y_{a₀+a}| |P_a|`; the density is `δ² c₀`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

section Expand

variable {ι : Type*} [dι : DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {H : Type*}
  [AddCommGroup H]

/-- The multilinear expansion `f(y + b) = ∑_I f(y_I, b_{I^c})` of a map that is additive in every coordinate. -/
lemma isMultilinearOn_expand {f : (∀ i, G i) → H} (hf : IsMultilinearOn Set.univ f) (y b : ∀ i, G i) :
    f (y + b) = ∑ I : Finset ι, f (I.piecewise y b) := by
  let F : MultilinearMap (RingHom.id ℤ) G H :=
    { toFun := f
      map_update_add' := by
        intro inst m i a b
        obtain rfl : inst = dι := Subsingleton.elim _ _
        exact (hf i m a b trivial trivial trivial).symm
      map_update_smul' := by
        intro inst m i c x
        obtain rfl : inst = dι := Subsingleton.elim _ _
        let ψ : G i →+ H := AddMonoidHom.mk' (fun a => f (Function.update m i a)) fun a b =>
          (hf i m a b trivial trivial trivial).symm
        exact map_zsmul ψ c x }
  exact F.map_add_univ y b

end Expand

section Alt

variable {G₀ : Type*} [AddCommGroup G₀] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] {H : Type*} [AddCommGroup H]

lemma altSum_cons {m : ℕ} (x₀ : G₀) (xs : Fin m → G₀) :
    altSum (Fin.cons x₀ xs : Fin (m + 1) → G₀) = x₀ - altSum xs := by
  unfold altSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ, pow_succ, mul_neg,
    mul_one, neg_smul, Finset.sum_neg_distrib]
  abel

lemma altMap_cons {m : ℕ} (φ : G₀ → (∀ i, G i) → H) (x₀ : G₀) (xs : Fin m → G₀) (y : ∀ i, G i) :
    altMap φ (Fin.cons x₀ xs : Fin (m + 1) → G₀) y = φ x₀ y - altMap φ xs y := by
  unfold altMap
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ, pow_succ, mul_neg,
    mul_one, neg_smul, Finset.sum_neg_distrib]
  abel

end Alt

section Main

variable {k m : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type}
  [AddCommGroup H] [Fintype H]

/-- **The translate-average step** ([Mil26] L2022-L2027). Let `A, φ` and the pass-step data `X, φ⁽⁰⁾, t, ψ⁽⁰⁾, Y, c₀`
be given (`hmult`, `hY`: multilinearity, `|Y_x| ≥ c₀ N`, and for `y ∈ Y_x`: `(x, y + t) ∈ A` and (eqn1)). Let `Ψ` and
a set `𝒜` of `(m + 1)`-tuples in `X` (`m + 1 = 2ℓ`) with `δ N₀^{m+1} ≤ |𝒜|` be such that each `x ∈ 𝒜` has at least `δ N`
points `y` with `Ψ(altSum x, y) = altMap φ⁽⁰⁾ x y`. Then there are a tail `xs` in `X` (so that `a₀ = altSum xs`), a point
`b` and a set `T` of at least `δ² c₀ N₀ N` pairs `(a, y)` with `a₀ + a ∈ X`, `(a₀ + a, y + t) ∈ A` and
`Ψ(a, y + b) - φ̃(y + b) = φ(a₀ + a, y + t) + ψ⁽⁰⁾(a₀ + a, y) + ∑_{I ⊊ [k]} φ⁽⁰⁾_{a₀+a}(y_I, b_{I^c})`,
`φ̃ = -altMap φ⁽⁰⁾ xs` (multilinear). -/
theorem translate_average (A : Finset (∀ i, G i)) (φ : (∀ i, G i) → H) (X : Finset (G 0))
    (φ0 : G 0 → (∀ i : Fin k, G i.succ) → H) (t : ∀ i : Fin k, G i.succ) (ψ0 : (∀ i, G i) → H)
    (Y : G 0 → Finset (∀ i : Fin k, G i.succ)) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hmult : ∀ x ∈ X, IsMultilinearOn Set.univ (φ0 x))
    (hY : ∀ x ∈ X, c₀ * Fintype.card (∀ i : Fin k, G i.succ) ≤ (Y x).card ∧
      ∀ y ∈ Y x, (Fin.cons x (y + t) : ∀ i, G i) ∈ A ∧ PetEqn1 φ φ0 t ψ0 x y)
    (Ψ : (∀ i, G i) → H) (𝒜 : Finset (Fin (m + 1) → G 0)) (δ : ℝ) (hδ : 0 < δ)
    (hX : ∀ x ∈ 𝒜, ∀ n, x n ∈ X)
    (hcard : δ * (Fintype.card (G 0) : ℝ) ^ (m + 1) ≤ 𝒜.card)
    (hz : ∀ x ∈ 𝒜, δ * Fintype.card (∀ i : Fin k, G i.succ) ≤
      ((Finset.univ.filter fun y : ∀ i : Fin k, G i.succ =>
        Ψ (Fin.cons (altSum x) y) = altMap φ0 x y).card : ℝ)) :
    ∃ (xs : Fin m → G 0) (b : ∀ i : Fin k, G i.succ) (T : Finset (G 0 × ∀ i : Fin k, G i.succ)),
      (∀ j, xs j ∈ X) ∧ IsMultilinearOn Set.univ (fun y => -altMap φ0 xs y) ∧
      δ ^ 2 * c₀ * ((Fintype.card (G 0) : ℝ) * Fintype.card (∀ i : Fin k, G i.succ)) ≤ T.card ∧
      ∀ q ∈ T, altSum xs + q.1 ∈ X ∧ (Fin.cons (altSum xs + q.1) (q.2 + t) : ∀ i, G i) ∈ A ∧
        Ψ (Fin.cons q.1 (q.2 + b)) - (-altMap φ0 xs (q.2 + b)) =
          φ (Fin.cons (altSum xs + q.1) (q.2 + t)) + ψ0 (Fin.cons (altSum xs + q.1) q.2) +
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
              φ0 (altSum xs + q.1) (I.piecewise q.2 b) := by
  set N0 : ℕ := Fintype.card (G 0) with hN0
  set N : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hN
  have hN0pos : (0 : ℝ) < N0 := by exact_mod_cast Fintype.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  -- the set of good (tuple, y)
  set Pall : Finset ((Fin (m + 1) → G 0) × (∀ i : Fin k, G i.succ)) :=
    (𝒜 ×ˢ (Finset.univ : Finset (∀ i : Fin k, G i.succ))).filter
      (fun q => Ψ (Fin.cons (altSum q.1) q.2) = altMap φ0 q.1 q.2) with hPall
  have hPallcard : δ * N * 𝒜.card ≤ Pall.card := by
    have : (Pall.card : ℝ) = ∑ x ∈ 𝒜, ((Finset.univ.filter fun y : ∀ i : Fin k, G i.succ =>
        Ψ (Fin.cons (altSum x) y) = altMap φ0 x y).card : ℝ) := by
      rw [hPall, Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [this]
    calc δ * N * 𝒜.card = ∑ _x ∈ 𝒜, δ * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => hz x hx
  have hPall2 : δ ^ 2 * N * (N0 : ℝ) ^ (m + 1) ≤ Pall.card := by
    calc δ ^ 2 * N * (N0 : ℝ) ^ (m + 1) = δ * N * (δ * (N0 : ℝ) ^ (m + 1)) := by ring
      _ ≤ δ * N * 𝒜.card := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ _ := hPallcard
  -- pigeonhole on the tail
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin m → G 0, δ ^ 2 * N * N0 ≤
      ((Pall.filter fun q => Fin.tail q.1 = xs).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hsum := Finset.card_eq_sum_card_fiberwise (s := Pall) (t := (Finset.univ : Finset (Fin m → G 0)))
      (f := fun q => Fin.tail q.1) (fun _ _ => Finset.mem_univ _)
    have hne : (Finset.univ : Finset (Fin m → G 0)).Nonempty := Finset.univ_nonempty
    have := Finset.sum_lt_sum_of_nonempty hne (fun xs _ => hcon xs)
    have hc : (Pall.card : ℝ) = ∑ xs : Fin m → G 0, ((Pall.filter fun q => Fin.tail q.1 = xs).card : ℝ) := by
      exact_mod_cast hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    have hcc : (Fintype.card (Fin m → G 0) : ℝ) = (N0 : ℝ) ^ m := by simp [hN0]
    rw [hcc, ← hc] at this
    have : (N0 : ℝ) ^ m * (δ ^ 2 * N * N0) = δ ^ 2 * N * (N0 : ℝ) ^ (m + 1) := by ring
    linarith
  have hxsX : ∀ j, xs j ∈ X := by
    have hpos : 0 < ((Pall.filter fun q => Fin.tail q.1 = xs).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hxs
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    obtain ⟨hq1, htail⟩ := Finset.mem_filter.1 hq
    have hq2 : q.1 ∈ 𝒜 := (Finset.mem_product.1 (Finset.mem_filter.1 hq1).1).1
    intro j
    have := hX q.1 hq2 j.succ
    rw [← htail]
    simpa [Fin.tail] using this
  set a0 : G 0 := altSum xs with ha0
  set P : Finset (G 0 × ∀ i : Fin k, G i.succ) := Finset.univ.filter fun q =>
    (Fin.cons (a0 + q.1) xs : Fin (m + 1) → G 0) ∈ 𝒜 ∧
      Ψ (Fin.cons q.1 q.2) = altMap φ0 (Fin.cons (a0 + q.1) xs : Fin (m + 1) → G 0) q.2 with hP
  have hPcard : δ ^ 2 * N * N0 ≤ P.card := by
    refine le_trans hxs (Nat.cast_le.2 ?_)
    refine Finset.card_le_card_of_injOn (fun q => (q.1 0 - a0, q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq1, htail⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq2, hq3⟩ := Finset.mem_filter.1 hq1
      have hq2' : q.1 ∈ 𝒜 := (Finset.mem_product.1 hq2).1
      have hcons : q.1 = (Fin.cons (q.1 0) xs : Fin (m + 1) → G 0) := by
        conv_lhs => rw [← Fin.cons_self_tail q.1, htail]
      have hs : altSum q.1 = q.1 0 - a0 := by
        have := altSum_cons (q.1 0) xs
        rw [← hcons] at this
        exact this
      have e : a0 + (q.1 0 - a0) = q.1 0 := by abel
      simp only [hP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, e]
      rw [← hcons]
      refine ⟨hq2', ?_⟩
      rw [← hs]
      exact hq3
    · intro q hq q' hq' h
      obtain ⟨hq1, htail⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq1', htail'⟩ := Finset.mem_filter.1 hq'
      simp only [Prod.mk.injEq] at h
      have h0 : q.1 0 = q'.1 0 := sub_left_inj.1 h.1
      have c1 : q.1 = (Fin.cons (q.1 0) xs : Fin (m + 1) → G 0) := by
        conv_lhs => rw [← Fin.cons_self_tail q.1, htail]
      have c2 : q'.1 = (Fin.cons (q'.1 0) xs : Fin (m + 1) → G 0) := by
        conv_lhs => rw [← Fin.cons_self_tail q'.1, htail']
      exact Prod.ext (by rw [c1, c2, h0]) h.2
  set Pa : G 0 → Finset (∀ i : Fin k, G i.succ) := fun a => Finset.univ.filter fun y => (a, y) ∈ P with hPa
  have hPsum : (P.card : ℝ) = ∑ a, ((Pa a).card : ℝ) := by
    rw [hP, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hPa, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [hP]
  have hPaX : ∀ a, (Pa a).Nonempty → a0 + a ∈ X := by
    intro a ⟨y, hy⟩
    have hy' := (Finset.mem_filter.1 hy).2
    have hm := (Finset.mem_filter.1 hy').2.1
    simpa using hX _ hm 0
  set Tb : (∀ i : Fin k, G i.succ) → Finset (G 0 × ∀ i : Fin k, G i.succ) := fun b =>
    Finset.univ.filter fun q => (q.1, q.2 + b) ∈ P ∧ q.2 ∈ Y (a0 + q.1) with hTb
  have hTbsum : ∑ b, ((Tb b).card : ℝ) = ∑ a, ((Y (a0 + a)).card : ℝ) * (Pa a).card := by
    have h1 : ∀ b, ((Tb b).card : ℝ) =
        ∑ a, ∑ y, (if (a, y + b) ∈ P ∧ y ∈ Y (a0 + a) then (1 : ℝ) else 0) := by
      intro b
      rw [hTb, Finset.card_filter]
      push_cast
      rw [Fintype.sum_prod_type]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ y, ∑ b, (if (a, y + b) ∈ P ∧ y ∈ Y (a0 + a) then (1 : ℝ) else 0) =
        if y ∈ Y (a0 + a) then ((Pa a).card : ℝ) else 0 := by
      intro y
      by_cases hy : y ∈ Y (a0 + a)
      · simp only [hy, and_true, if_true]
        have h3 := Equiv.sum_comp (Equiv.addLeft y) (fun y' => if (a, y') ∈ P then (1 : ℝ) else 0)
        simp only [Equiv.coe_addLeft] at h3
        refine h3.trans ?_
        rw [hPa, Finset.card_filter]
        push_cast
        rfl
      · simp [hy]
    simp_rw [h2]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hTbge : (N : ℝ) * (c₀ * P.card) ≤ ∑ b, ((Tb b).card : ℝ) := by
    rw [hTbsum, hPsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hne : (Pa a).Nonempty
    · have := (hY _ (hPaX a hne)).1
      calc (N : ℝ) * (c₀ * (Pa a).card) = (c₀ * N) * (Pa a).card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  obtain ⟨b, hb⟩ : ∃ b, c₀ * P.card ≤ (Tb b).card := by
    by_contra hcon
    push Not at hcon
    have hne : (Finset.univ : Finset (∀ i : Fin k, G i.succ)).Nonempty := Finset.univ_nonempty
    have := Finset.sum_lt_sum_of_nonempty hne (fun b _ => hcon b)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  refine ⟨xs, b, Tb b, hxsX, ?_, ?_, ?_⟩
  · have := isMultilinearOn_altMap φ0 xs (fun i => hmult _ (hxsX i))
    intro i x a b' h1 h2 h3
    simp only
    rw [← neg_add, this i x a b' trivial trivial trivial]
  · calc δ ^ 2 * c₀ * ((N0 : ℝ) * N) = c₀ * (δ ^ 2 * N * N0) := by ring
      _ ≤ c₀ * P.card := mul_le_mul_of_nonneg_left hPcard hc₀.le
      _ ≤ _ := hb
  · intro q hq
    obtain ⟨hq1, hq2⟩ := (Finset.mem_filter.1 hq).2
    obtain ⟨hmem, hΨ⟩ := (Finset.mem_filter.1 hq1).2
    have hxX : a0 + q.1 ∈ X := by simpa using hX _ hmem 0
    obtain ⟨hA, hpet⟩ := (hY _ hxX).2 q.2 hq2
    refine ⟨hxX, hA, ?_⟩
    rw [hΨ, altMap_cons, sub_neg_eq_add, sub_add_cancel,
      isMultilinearOn_expand (hmult _ hxX) q.2 b, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ),
      Finset.piecewise_univ]
    unfold PetEqn1 at hpet
    rw [hpet]

end Main

end RestrictedAPInverse.Mil26F
