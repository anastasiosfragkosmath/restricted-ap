module

public import Mathlib.Algebra.Order.Chebyshev
public import RestrictedAPInverse.Rank.Arrangements
public import RestrictedAPInverse.Rank.Induction

/-!
# Mass of the iterated convolution, counting arrangements, good layer

Claims `claim-conv-mass`, `claim-good-layer` (the averaging step) and
`claim-arrangement-containment` of the proof of Weak ([LukaRank] L655-L679).

* `expect_convSeq_ge` (`claim-conv-mass`): `𝔼 conv_i ⋯ conv_1 S ≥ (𝔼 S)^{2^i}`. Fubini along one coordinate
  (`expect_update_eq`), `𝔼_x dirConv_i g = 𝔼_x (𝔼_w g(x[i := w]))²` (`expect_dirConvR`), then Cauchy-Schwarz
  (`sq_expect_le`); the values are real by `convSeq_conj`.
* `exists_good_point` (`claim-good-layer`, averaging): a point outside the exceptional set where the approximating sum is
  at least `3η`.
* `arrangement_containment` (`claim-arrangement-containment`): if `conv_k ⋯ conv_1 S (x) ≥ 2η` and `S` exceeds `{A = 0}`
  by at most `η / 2^k` of the space, then `A(x) = 0` (parts (i)-(iii) of `lemma-arrangements`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

lemma expect_prod_univ_gen {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M] [Module ℚ≥0 M]
    (f : α × β → M) : 𝔼 z, f z = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

section Fubini

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]

/-- Averaging a function of the full point equals averaging over a re-drawn `i`-th coordinate. -/
lemma expect_update_eq (i : ι) (F : (∀ j, G j) → ℝ) :
    𝔼 x, F x = 𝔼 x, 𝔼 w : G i, F (Function.update x i w) := by
  let e := Equiv.piSplitAt i G
  have h1 : 𝔼 x, F x = 𝔼 z : G i × (∀ j : {j // j ≠ i}, G j), F (e.symm z) :=
    (Fintype.expect_equiv e.symm _ _ (fun x => by simp)).symm
  have h2 : ∀ x, ∀ w, F (Function.update x i w) = F (e.symm (w, (e x).2)) := by
    intro x w
    congr 1
  simp only [h2]
  have h3 : 𝔼 x, 𝔼 w : G i, F (e.symm (w, (e x).2)) =
      𝔼 z : G i × (∀ j : {j // j ≠ i}, G j), 𝔼 w : G i, F (e.symm (w, z.2)) :=
    Fintype.expect_equiv e _ _ (fun x => rfl)
  rw [h1, h3, expect_prod_univ_gen, expect_prod_univ_gen, Finset.expect_comm]
  simp [Finset.expect_const]

end Fubini

section Mass

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The real-valued directional convolution `𝔼_y g(…, y + x_i, …) g(…, y, …)`. -/
def dirConvR (i : ι) (g : (∀ j, G j) → ℝ) : (∀ j, G j) → ℝ :=
  fun x => 𝔼 y : G i, g (Function.update x i (y + x i)) * g (Function.update x i y)

/-- The shear `x ↦ update x i (y + x i)`. -/
def shear (i : ι) (y : G i) : (∀ j, G j) ≃ (∀ j, G j) where
  toFun x := Function.update x i (y + x i)
  invFun x := Function.update x i (x i - y)
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

lemma expect_dirConvR (i : ι) (g : (∀ j, G j) → ℝ) :
    𝔼 x, dirConvR i g x = 𝔼 x, (𝔼 w : G i, g (Function.update x i w)) ^ 2 := by
  set m : (∀ j, G j) → ℝ := fun x => 𝔼 w : G i, g (Function.update x i w) with hm
  have hmupd : ∀ x (u : G i), m (Function.update x i u) = m x := by
    intro x u; simp [hm]
  have h1 : 𝔼 x, dirConvR i g x = 𝔼 x, g x * m x := by
    unfold dirConvR
    rw [Finset.expect_comm]
    have : ∀ y : G i, 𝔼 x, g (Function.update x i (y + x i)) * g (Function.update x i y) =
        𝔼 x, g x * g (Function.update x i y) := by
      intro y
      refine Fintype.expect_equiv (shear i y) _ _ (fun x => ?_)
      simp [shear]
    simp only [this]
    rw [Finset.expect_comm]
    simp only [hm, Finset.mul_expect]
  have h2 : 𝔼 x, g x * m x = 𝔼 x, m x * m x := by
    rw [expect_update_eq i (fun x => g x * m x)]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hmupd]
    rw [← Finset.expect_mul]
  rw [h1, h2]
  refine Finset.expect_congr rfl fun x _ => ?_
  ring

lemma sq_expect_le (f : (∀ j, G j) → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  have h := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ] at *
  have hc : (0 : ℝ) < Fintype.card (∀ j, G j) := by exact_mod_cast Fintype.card_pos
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  nlinarith [h]

lemma sq_expect_le_expect_dirConvR (i : ι) (g : (∀ j, G j) → ℝ) :
    (𝔼 x, g x) ^ 2 ≤ 𝔼 x, dirConvR i g x := by
  rw [expect_dirConvR]
  have h := sq_expect_le (G := G) (fun x => 𝔼 w : G i, g (Function.update x i w))
  have h2 : 𝔼 x, 𝔼 w : G i, g (Function.update x i w) = 𝔼 x, g x := (expect_update_eq i g).symm
  rw [h2] at h
  exact h

end Mass

section ConvSeqMass

variable {k : ℕ} {G : Fin k → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma convSeq_succ_eq (S : Set (∀ m, G m)) (i : ℕ) (h : i + 1 ≤ k) (x : ∀ m, G m) :
    convSeq S (i + 1) h x =
      ((dirConvR (⟨i, h⟩ : Fin k) (fun y => (convSeq S i (Nat.le_of_succ_le h) y).re) x : ℝ) : ℂ) := by
  have hc : ∀ y, ((convSeq S i (Nat.le_of_succ_le h) y).re : ℂ) = convSeq S i (Nat.le_of_succ_le h) y := by
    intro y
    have := convSeq_conj S i (Nat.le_of_succ_le h) y
    exact Complex.conj_eq_iff_re.1 this
  simp only [convSeq, dirConv, dirConvR, Complex.ofReal_expect, Complex.ofReal_mul, hc]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [convSeq_conj]

/-- **Mass of the iterated convolution** ([LukaRank] L655-L656): `𝔼 conv_i ⋯ conv_1 S ≥ (𝔼 S)^{2^i}`. -/
theorem expect_convSeq_ge (S : Set (∀ m, G m)) :
    ∀ (i : ℕ) (h : i ≤ k),
      (𝔼 x : ∀ m, G m, (if x ∈ S then (1 : ℝ) else 0)) ^ 2 ^ i ≤ 𝔼 x : ∀ m, G m, (convSeq S i h x).re
  | 0, h => by
    simp only [convSeq, pow_zero, pow_one]
    refine le_of_eq (Finset.expect_congr rfl fun x _ => ?_)
    split_ifs <;> simp
  | i + 1, h => by
    have ih := expect_convSeq_ge S i (Nat.le_of_succ_le h)
    have h0 : 0 ≤ (𝔼 x : ∀ m, G m, (if x ∈ S then (1 : ℝ) else 0)) :=
      Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num
    have h1 : (𝔼 x : ∀ m, G m, (if x ∈ S then (1 : ℝ) else 0)) ^ 2 ^ (i + 1) ≤
        (𝔼 x : ∀ m, G m, (convSeq S i (Nat.le_of_succ_le h) x).re) ^ 2 := by
      rw [pow_succ, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg h0 _) ih 2
    refine h1.trans ?_
    refine (sq_expect_le_expect_dirConvR (⟨i, h⟩ : Fin k)
      (fun y => (convSeq S i (Nat.le_of_succ_le h) y).re)).trans ?_
    refine le_of_eq (Finset.expect_congr rfl fun x _ => ?_)
    rw [convSeq_succ_eq S i h x]
    simp

lemma arrN_eq_arrM_mul : ∀ (i : ℕ) (_ : i ≤ k), arrN G i = arrM G i *
    ∏ m ∈ Finset.range i, (if h : m < k then Fintype.card (G ⟨m, h⟩) else 1)
  | 0, _ => by simp [arrN, arrM]
  | i + 1, h => by
    have ih := arrN_eq_arrM_mul i (Nat.le_of_succ_le h)
    rw [arrN_succ i h, arrM_succ i h, Finset.prod_range_succ, ih, dif_pos (Nat.lt_of_succ_le h)]
    ring

lemma arrN_full : arrN G k = arrM G k * Fintype.card (∀ m, G m) := by
  rw [arrN_eq_arrM_mul k le_rfl, Fintype.card_pi]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun m => if h : m < k then Fintype.card (G ⟨m, h⟩) else 1) k]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [m.2]

lemma arrN_pos (i : ℕ) : 0 < arrN G i := by
  unfold arrN
  refine Finset.prod_pos fun m _ => pow_pos ?_ _
  split_ifs
  · exact Fintype.card_pos
  · exact one_pos

lemma convSeq_eq_card_div (S : Set (∀ m, G m)) (i : ℕ) (h : i ≤ k) (x : ∀ m, G m) :
    convSeq S i h x = (((arrSet i h x).filter (fun q => ∀ s ∈ q, s ∈ S)).card : ℂ) / (arrN G i : ℂ) := by
  have := card_filter_arrSet S i h x
  have hN : (arrN G i : ℂ) ≠ 0 := by exact_mod_cast (arrN_pos i).ne'
  rw [this]
  field_simp

lemma convSeq_re_nonneg_le (S : Set (∀ m, G m)) (i : ℕ) (h : i ≤ k) (x : ∀ m, G m) :
    0 ≤ (convSeq S i h x).re ∧ (convSeq S i h x).re ≤ 1 := by
  rw [convSeq_eq_card_div]
  have hN : (0 : ℝ) < arrN G i := by exact_mod_cast arrN_pos i
  have hle : (((arrSet i h x).filter (fun q => ∀ s ∈ q, s ∈ S)).card : ℝ) ≤ arrN G i := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_arrSet i h x)
  have : ((((arrSet i h x).filter (fun q => ∀ s ∈ q, s ∈ S)).card : ℂ) / (arrN G i : ℂ)) =
      ((((arrSet i h x).filter (fun q => ∀ s ∈ q, s ∈ S)).card / (arrN G i : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_re]
  exact ⟨by positivity, (div_le_one hN).2 hle⟩

/-- **Arrangement containment** ([LukaRank] L678-L679): if `S` exceeds `{A = 0}` by at most
`η / 2^k` of the space and `conv_k ⋯ conv_1 S (x) ≥ 2η`, then `A(x) = 0`. (Uses `lemma-arrangements` (i), (ii), (iii).) -/
theorem arrangement_containment {H : Type*} [AddCommGroup H] (A : (∀ m, G m) → H)
    (hA : ∀ m : Fin k, ∀ (z : ∀ m, G m) (a b : G m),
      A (Function.update z m (a + b)) = A (Function.update z m a) + A (Function.update z m b))
    (S : Set (∀ m, G m)) (η : ℝ) (hη : 0 < η)
    (hE : (2 : ℝ) ^ k * ((Finset.univ.filter fun y : (∀ m, G m) => y ∈ S ∧ A y ≠ 0).card : ℝ) ≤
      η * Fintype.card (∀ m, G m))
    (x : ∀ m, G m) (hx : 2 * η ≤ (convSeq S k le_rfl x).re) : A x = 0 := by
  by_contra hAx
  set E : Finset (∀ m, G m) := Finset.univ.filter fun y => y ∈ S ∧ A y ≠ 0 with hEdef
  set F : Finset (List (∀ m, G m)) := (arrSet k le_rfl x).filter (fun q => ∀ s ∈ q, s ∈ S) with hF
  have hcover : F ⊆ (Finset.range (2 ^ k)).biUnion fun j => E.biUnion fun e =>
      (arrSet k le_rfl x).filter (fun q => q[j]? = some e) := by
    intro q hq
    rw [hF, Finset.mem_filter] at hq
    obtain ⟨hq1, hq2⟩ := hq
    by_cases hall : ∀ s ∈ q, A s = 0
    · exact absurd (arrSet_closure A k le_rfl x (fun m _ => hA m) q hq1 hall) hAx
    · push Not at hall
      obtain ⟨s, hs, hAs⟩ := hall
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hs
      have hlen := arrSet_length k le_rfl x q hq1
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨j, by omega, s, by simp [hEdef, hq2 s hs, hAs], hq1, by rw [List.getElem?_eq_getElem hj, hqj]⟩
  have hcard : (F.card : ℝ) ≤ (2 : ℝ) ^ k * (E.card : ℝ) * (arrM G k : ℝ) := by
    have h1 : F.card ≤ ∑ j ∈ Finset.range (2 ^ k), ∑ e ∈ E,
        ((arrSet k le_rfl x).filter (fun q => q[j]? = some e)).card := by
      refine (Finset.card_le_card hcover).trans ?_
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le)
    have h2 : ∀ j ∈ Finset.range (2 ^ k), ∀ e ∈ E,
        ((arrSet k le_rfl x).filter (fun q => q[j]? = some e)).card ≤ arrM G k := by
      intro j hj e _
      rw [card_arrSet_at k le_rfl x e j (Finset.mem_range.1 hj)]
      split_ifs <;> simp
    have h3 : F.card ≤ 2 ^ k * E.card * arrM G k := by
      refine h1.trans ?_
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ k), ∑ e ∈ E, arrM G k :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun e he => h2 j hj e he
        _ = 2 ^ k * E.card * arrM G k := by simp [Finset.sum_const, mul_comm, mul_left_comm]
    exact_mod_cast h3
  have hFc : (F.card : ℝ) = (arrN G k : ℝ) * (convSeq S k le_rfl x).re := by
    have := card_filter_arrSet S k le_rfl x
    have h' := congrArg Complex.re this
    simpa using h'
  have hN : (0 : ℝ) < arrN G k := by exact_mod_cast arrN_pos k
  have hNeq : (arrN G k : ℝ) = (arrM G k : ℝ) * Fintype.card (∀ m, G m) := by exact_mod_cast arrN_full
  have h4 : 2 * η * (arrN G k : ℝ) ≤ (F.card : ℝ) := by
    rw [hFc]; nlinarith
  have h5 : (2 : ℝ) ^ k * (E.card : ℝ) * (arrM G k : ℝ) ≤ η * (arrN G k : ℝ) := by
    rw [hNeq]
    have hM : (0 : ℝ) ≤ arrM G k := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hE hM]
  nlinarith

/-- **Mass of the iterated convolution**, in the form used by `Weak`: if the set `Z` has density at least `c`, then
`∑ conv_k ⋯ conv_1 Z ≥ c^{2^k} |G_{[k]}|`. -/
lemma sum_convSeq_ge (Z : Set (∀ m, G m)) {c : ℝ} (hc : 0 ≤ c)
    (hZ : c ≤ ((Finset.univ.filter fun y : (∀ m, G m) => y ∈ Z).card : ℝ) / Fintype.card (∀ m, G m)) :
    c ^ (2 ^ k) * Fintype.card (∀ m, G m) ≤ ∑ x, (convSeq Z k le_rfl x).re := by
  have hN : (0 : ℝ) < Fintype.card (∀ m, G m) := by exact_mod_cast Fintype.card_pos
  have hEZ : 𝔼 x : (∀ m, G m), (if x ∈ Z then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun y : (∀ m, G m) => y ∈ Z).card : ℝ) / Fintype.card (∀ m, G m) := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
    simp
  have h1 := (pow_le_pow_left₀ hc (hEZ ▸ hZ) (2 ^ k)).trans (expect_convSeq_ge Z k le_rfl)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, le_div_iff₀ hN] at h1
  exact h1

end ConvSeqMass

section Averaging

/-- **Good layer** (averaging step, [LukaRank] L657): if `conv ≤ 1` has total at least
`8η |Ω|` and is within `η` of `Fv` outside a set `B` of density at most `η`, then there is a point outside `B` with
`Fv ≥ 3η`. -/
lemma exists_good_point {Ω : Type*} [Fintype Ω] [Nonempty Ω] (conv Fv : Ω → ℝ) (B : Ω → Prop) (η : ℝ)
    (hη : 0 < η) (h1 : ∀ x, conv x ≤ 1) (h2 : ∀ x, ¬ B x → conv x ≤ Fv x + η)
    (hB : ((Finset.univ.filter B).card : ℝ) ≤ η * Fintype.card Ω)
    (hsum : 8 * η * Fintype.card Ω ≤ ∑ x, conv x) : ∃ x, ¬ B x ∧ 3 * η ≤ Fv x := by
  by_contra hcon
  push Not at hcon
  have h3 : ∀ x, conv x ≤ if B x then 1 else 4 * η := by
    intro x
    split_ifs with hx
    · exact h1 x
    · have := hcon x hx
      have := h2 x hx
      linarith
  have h4 : ∑ x, conv x ≤ ∑ x, (if B x then (1 : ℝ) else 4 * η) := Finset.sum_le_sum fun x _ => h3 x
  have h5 : ∑ x : Ω, (if B x then (1 : ℝ) else 4 * η) ≤ (Finset.univ.filter B).card + 4 * η * Fintype.card Ω := by
    have : ∑ x : Ω, (if B x then (1 : ℝ) else 4 * η) =
        (Finset.univ.filter B).card + (Finset.univ.filter fun x => ¬ B x).card * (4 * η) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ B]
      congr 1
      · rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_filter.1 hx).2)]; simp
      · rw [Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_filter.1 hx).2)]; simp [Finset.sum_const]
    rw [this]
    have h6 : ((Finset.univ.filter fun x => ¬ B x).card : ℝ) ≤ Fintype.card Ω := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    nlinarith
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  nlinarith

end Averaging

end RestrictedAPInverse.Rank
