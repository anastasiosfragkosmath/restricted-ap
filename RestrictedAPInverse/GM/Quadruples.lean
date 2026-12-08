module

public import RestrictedAPInverse.GM.PassClaim

/-!
# [GM] §12.3: `d`-additive quadruples respected by the maximising frequency map

* `GM.IsDAdditiveQuad`, `GM.respectedQuads` — the `d`-additive quadruples and the ones a map respects ([GM] L1160-L1161).
* `GM.quadruple_count_identity` — the quadruple count identity ([GM] L4170).
* `GM.multiaffineUkPassClaim` — `multiaffineUkPassClaim` of [GM] ([GM] L4150-L4170).
* `GM.quadruples_in_each_direction` — the quadruples in each direction ([GM] L4255).

Indexing. `k = m + 3`, so there are `k - 2 = m + 1` derivatives and a direction `d : Fin (m + 1)`; the `k ≥ 3` is the
source's (the proof reduces to `d = 1`; for the printed `d ∈ [k]` read `d ∈ [k-2]`).
The coordinates off `d` are written `a' : Fin m → G` and the `d`-coordinate `v`, so `a = Fin.insertNth d v a'`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section quads

variable {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}

/-- **`d`-additive quadruple** ([GM] L1160): `(x, y, z, w)` agree off the coordinate `d`, and
`x_d - y_d + z_d - w_d = 0` there. -/
def IsDAdditiveQuad (d : Fin m) (x y z w : Fin m → G) : Prop :=
  (∀ i, i ≠ d → y i = x i ∧ z i = x i ∧ w i = x i) ∧ x d - y d + z d - w d = 0

open Classical in
/-- The `d`-additive quadruples in `S⁴` that `φ` respects ([GM] L1160-L1161): `φ(x) - φ(y) + φ(z) - φ(w) = 0`. -/
def respectedQuads (d : Fin m) (S : Finset (Fin m → G)) (φ : (Fin m → G) → G) :
    Finset ((Fin m → G) × (Fin m → G) × (Fin m → G) × (Fin m → G)) :=
  Finset.univ.filter fun q => q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
    IsDAdditiveQuad d q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ φ q.1 - φ q.2.1 + φ q.2.2.1 - φ q.2.2.2 = 0

omit [AddCommGroup G] [Fintype G] in
lemma insertNth_eq_of_agree (d : Fin (m + 1)) (x z : Fin (m + 1) → G) (h : ∀ i, i ≠ d → z i = x i) :
    Fin.insertNth d (z d) (Fin.removeNth d x) = z := by
  funext i
  induction i using Fin.succAboveCases d with
  | x => simp
  | p j =>
    simp only [Fin.insertNth_apply_succAbove, Fin.removeNth]
    exact (h _ (Fin.succAbove_ne d j)).symm

omit [Fintype G] in
/-- The four points of a `d`-additive quadruple are the insertions of their `d`-coordinates into the common rest. -/
lemma quad_facts (d : Fin (m + 1)) {x y z w : Fin (m + 1) → G} (h : IsDAdditiveQuad d x y z w) :
    Fin.insertNth d (x d) (Fin.removeNth d x) = x ∧
    Fin.insertNth d (x d + z d - w d) (Fin.removeNth d x) = y ∧
    Fin.insertNth d (x d + z d - x d) (Fin.removeNth d x) = z ∧
    Fin.insertNth d (w d) (Fin.removeNth d x) = w := by
  obtain ⟨hag, hadd⟩ := h
  have e1 : x d + z d - x d = z d := by abel
  have e2 : x d + z d - w d = y d := by
    rw [← sub_eq_zero.1 hadd]; abel
  rw [e1, e2]
  exact ⟨by simp, insertNth_eq_of_agree d x y fun i hi => (hag i hi).1,
    insertNth_eq_of_agree d x z fun i hi => (hag i hi).2.1,
    insertNth_eq_of_agree d x w fun i hi => (hag i hi).2.2⟩

open Classical in
/-- Parametrisation of the respected quadruples by `(a', x, v, v')`: the quadruple is
`(ins v, ins (x - v'), ins (x - v), ins v')` with `ins = Fin.insertNth d · a'`. -/
lemma card_respectedQuads (d : Fin (m + 1)) (S : Finset (Fin (m + 1) → G)) (φ : (Fin (m + 1) → G) → G) :
    (respectedQuads d S φ).card =
      (Finset.univ.filter fun t : (Fin m → G) × G × G × G =>
        Fin.insertNth d t.2.2.1 t.1 ∈ S ∧ Fin.insertNth d (t.2.1 - t.2.2.1) t.1 ∈ S ∧
        Fin.insertNth d t.2.2.2 t.1 ∈ S ∧ Fin.insertNth d (t.2.1 - t.2.2.2) t.1 ∈ S ∧
        φ (Fin.insertNth d t.2.2.1 t.1) + φ (Fin.insertNth d (t.2.1 - t.2.2.1) t.1) =
          φ (Fin.insertNth d t.2.2.2 t.1) + φ (Fin.insertNth d (t.2.1 - t.2.2.2) t.1)).card := by
  refine Finset.card_nbij'
    (fun q => (Fin.removeNth d q.1, q.1 d + q.2.2.1 d, q.1 d, q.2.2.2 d))
    (fun t => (Fin.insertNth d t.2.2.1 t.1, Fin.insertNth d (t.2.1 - t.2.2.2) t.1,
      Fin.insertNth d (t.2.1 - t.2.2.1) t.1, Fin.insertNth d t.2.2.2 t.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z, w⟩ hq
    simp only [respectedQuads, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨hx, hy, hz, hw, hquad, hφ⟩ := hq
    obtain ⟨hx', hy', hz', hw'⟩ := quad_facts d hquad
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hx', hy', hz', hw']
    refine ⟨hx, hz, hw, hy, ?_⟩
    rw [← sub_eq_zero.1 hφ]; abel
  · rintro ⟨a', xx, v, v'⟩ ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    simp only [respectedQuads, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨h1, h4, h2, h3, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp
    · simp only [Fin.insertNth_apply_same]; abel
    · calc _ = (φ (Fin.insertNth d v a') + φ (Fin.insertNth d (xx - v) a')) -
            (φ (Fin.insertNth d v' a') + φ (Fin.insertNth d (xx - v') a')) := by abel
        _ = 0 := sub_eq_zero.2 h5
  · rintro ⟨x, y, z, w⟩ hq
    simp only [respectedQuads, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    obtain ⟨hx, hy, hz, hw, hquad, hφ⟩ := hq
    obtain ⟨hx', hy', hz', hw'⟩ := quad_facts d hquad
    simp only
    rw [hx', hy', hz', hw']
  · rintro ⟨a', xx, v, v'⟩ ht
    simp

end quads

section main

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

open Classical in
/-- **Quadruple count identity** ([GM] L4169-L4170): with `m + 1 = k - 2` derivatives, a
direction `d`, `S ⊆ G^{m+1}` and `φ : G^{m+1} → G`, the average over `a' ∈ G^m` (the coordinates off `d`) and `u ∈ G` of
`∑_r |𝔼_v S(v, a') ω^{-φ(v, a')·u} ω^{-r·v}|⁴` equals `|G|^{-k}` times the number of `d`-additive quadruples in `S⁴`
respected by `φ` (`k = m + 3`). -/
theorem quadruple_count_identity (m : ℕ) (d : Fin (m + 1)) (S : Finset (Fin (m + 1) → 𝔾))
    (φ : (Fin (m + 1) → 𝔾) → 𝔾) :
    𝔼 a' : Fin m → 𝔾, 𝔼 u : 𝔾, ∑ r : 𝔾, ‖fourierCoeff p (fun v =>
        ((if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0 : ℝ) : ℂ) *
          ep p (-(φ (Fin.insertNth d v a') ⬝ᵥ u))) r‖ ^ 4 =
      ((respectedQuads d S φ).card : ℝ) / (Fintype.card 𝔾 : ℝ) ^ (m + 3) := by
  have h1 : ∀ a' : Fin m → 𝔾, (𝔼 u : 𝔾, ∑ r : 𝔾, ‖fourierCoeff p (fun v =>
        ((if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0 : ℝ) : ℂ) *
          ep p (-(φ (Fin.insertNth d v a') ⬝ᵥ u))) r‖ ^ 4) =
      𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 v' : 𝔾, (if (Fin.insertNth d v a' ∈ S ∧ Fin.insertNth d (x - v) a' ∈ S ∧
        Fin.insertNth d v' a' ∈ S ∧ Fin.insertNth d (x - v') a' ∈ S ∧
        φ (Fin.insertNth d v a') + φ (Fin.insertNth d (x - v) a') =
          φ (Fin.insertNth d v' a') + φ (Fin.insertNth d (x - v') a')) then (1 : ℝ) else 0) := by
    intro a'
    rw [expect_sum_pow_four_eq p (fun v => if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0)
      (fun v => φ (Fin.insertNth d v a'))]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun v _ =>
      Finset.expect_congr rfl fun v' _ => ?_
    split_ifs <;> simp_all
  simp only [h1]
  rw [card_respectedQuads]
  have h2 : (𝔼 a' : Fin m → 𝔾, 𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 v' : 𝔾, (if (Fin.insertNth d v a' ∈ S ∧
        Fin.insertNth d (x - v) a' ∈ S ∧ Fin.insertNth d v' a' ∈ S ∧ Fin.insertNth d (x - v') a' ∈ S ∧
        φ (Fin.insertNth d v a') + φ (Fin.insertNth d (x - v) a') =
          φ (Fin.insertNth d v' a') + φ (Fin.insertNth d (x - v') a')) then (1 : ℝ) else 0)) =
      𝔼 t : (Fin m → 𝔾) × 𝔾 × 𝔾 × 𝔾, (if (Fin.insertNth d t.2.2.1 t.1 ∈ S ∧
        Fin.insertNth d (t.2.1 - t.2.2.1) t.1 ∈ S ∧ Fin.insertNth d t.2.2.2 t.1 ∈ S ∧
        Fin.insertNth d (t.2.1 - t.2.2.2) t.1 ∈ S ∧
        φ (Fin.insertNth d t.2.2.1 t.1) + φ (Fin.insertNth d (t.2.1 - t.2.2.1) t.1) =
          φ (Fin.insertNth d t.2.2.2 t.1) + φ (Fin.insertNth d (t.2.1 - t.2.2.2) t.1)) then (1 : ℝ) else 0) := by
    simp only [← Finset.univ_product_univ, Finset.expect_product]
  rw [h2, Finset.expect_eq_sum_div_card, Finset.sum_boole]
  refine congrArg₂ (· / ·) (by congr) ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  ring

open Classical in
lemma local_bound_insertNth (m : ℕ) (d : Fin (m + 1)) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (Fin (m + 1) → 𝔾)) (φ : (Fin (m + 1) → 𝔾) → 𝔾) (a' : Fin m → 𝔾) :
    (𝔼 v : 𝔾, (if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0) *
        ‖fourierCoeff p (mder v (mderIter m a' f)) (φ (Fin.insertNth d v a'))‖ ^ 2) ^ 4 ≤
      𝔼 u : 𝔾, ∑ r : 𝔾, ‖fourierCoeff p (fun v =>
        ((if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0 : ℝ) : ℂ) *
          ep p (-(φ (Fin.insertNth d v a') ⬝ᵥ u))) r‖ ^ 4 := by
  have h := local_bound p (mderIter m a' f) (norm_mderIter_le m a' hf)
    (fun v => if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0)
    (fun v => by split_ifs <;> norm_num) (fun v => φ (Fin.insertNth d v a'))
  exact h

open Classical in
/-- **`GM.multiaffineUkPassClaim`** ([GM] L4150-L4170), `k = m + 3` (so `k - 2 = m + 1` derivatives, `k ≥ 3`), the direction
`d ∈ [k-2]` (the printed `d ∈ [k]` is a misprint), `G = 𝔽_pⁿ`, `f : G → 𝔻`, `S ⊆ G^{k-2}` of density
`≥ δ'` and `φ : S → G` with `|(d_{a_1}⋯d_{a_{k-2}} f)^(φ(a))| ≥ δ''` on `S`: `φ` respects at least
`δ'⁴ δ''⁸ |G|^k` `d`-additive quadruples. (`δ', δ'' ≥ 0`: the source's densities.) -/
theorem multiaffineUkPassClaim (m : ℕ) (d : Fin (m + 1)) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (Fin (m + 1) → 𝔾)) (δ' δ'' : ℝ) (hδ' : 0 ≤ δ') (hδ'' : 0 ≤ δ'')
    (hS : δ' * (Fintype.card (Fin (m + 1) → 𝔾) : ℝ) ≤ S.card)
    (φ : (Fin (m + 1) → 𝔾) → 𝔾)
    (hφ : ∀ a ∈ S, δ'' ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖) :
    δ' ^ 4 * δ'' ^ 8 * (Fintype.card 𝔾 : ℝ) ^ (m + 3) ≤ (respectedQuads d S φ).card := by
  set s : (Fin (m + 1) → 𝔾) → ℝ := fun a => if a ∈ S then 1 else 0 with hs
  set L : ℝ := 𝔼 a : Fin (m + 1) → 𝔾, s a * ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖ ^ 2 with hL
  have hc : (0 : ℝ) < Fintype.card (Fin (m + 1) → 𝔾) := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card 𝔾 := by exact_mod_cast Fintype.card_pos
  -- (i) `δ' δ''² ≤ L`
  have hL1 : δ' * δ'' ^ 2 ≤ L := by
    have h1 : (𝔼 a : Fin (m + 1) → 𝔾, s a) = (S.card : ℝ) / Fintype.card (Fin (m + 1) → 𝔾) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      congr 1
      simp [hs]
    have h2 : δ' ≤ (S.card : ℝ) / Fintype.card (Fin (m + 1) → 𝔾) := (le_div_iff₀ hc).2 hS
    calc δ' * δ'' ^ 2 ≤ (𝔼 a : Fin (m + 1) → 𝔾, s a) * δ'' ^ 2 := by
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = 𝔼 a : Fin (m + 1) → 𝔾, s a * δ'' ^ 2 := by rw [Finset.expect_mul]
      _ ≤ L := Finset.expect_le_expect fun a _ => by
          by_cases ha : a ∈ S
          · simp only [hs, ha, ite_true, one_mul]
            exact pow_le_pow_left₀ hδ'' (hφ a ha) 2
          · simp [hs, ha]
  -- (ii) split along `d`
  have hL2 : L = 𝔼 a' : Fin m → 𝔾, 𝔼 v : 𝔾,
      (if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0) *
        ‖fourierCoeff p (mder v (mderIter m a' f)) (φ (Fin.insertNth d v a'))‖ ^ 2 := by
    rw [hL, expect_insertNth m d]
    refine Finset.expect_congr rfl fun a' _ => Finset.expect_congr rfl fun v _ => ?_
    rw [mderIter_insertNth]
  -- (iii) Jensen, `local_bound`, and the counting identity
  have hL3 : L ^ 4 ≤ ((respectedQuads d S φ).card : ℝ) / (Fintype.card 𝔾 : ℝ) ^ (m + 3) := by
    rw [← quadruple_count_identity p m d S φ, hL2]
    calc (𝔼 a' : Fin m → 𝔾, 𝔼 v : 𝔾, (if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0) *
          ‖fourierCoeff p (mder v (mderIter m a' f)) (φ (Fin.insertNth d v a'))‖ ^ 2) ^ 4
        ≤ 𝔼 a' : Fin m → 𝔾, (𝔼 v : 𝔾, (if Fin.insertNth d v a' ∈ S then (1 : ℝ) else 0) *
          ‖fourierCoeff p (mder v (mderIter m a' f)) (φ (Fin.insertNth d v a'))‖ ^ 2) ^ 4 :=
          pow_expect_le_expect_pow _ (fun a' => Finset.expect_nonneg fun v _ =>
            mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) 4
      _ ≤ _ := Finset.expect_le_expect fun a' _ => local_bound_insertNth p m d f hf S φ a'
  have hfin : (δ' * δ'' ^ 2) ^ 4 ≤ L ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg hδ' (sq_nonneg _)) hL1 4
  have : δ' ^ 4 * δ'' ^ 8 = (δ' * δ'' ^ 2) ^ 4 := by ring
  rw [this]
  have h4 := hfin.trans hL3
  rwa [le_div_iff₀ (by positivity)] at h4

open Classical in
/-- **Quadruples in each direction** ([GM] L4255), `k = m + 3`: if `A ⊆ G^{k-2}` has density
`δ' = δ^{2^k}/2` and `φ : A → G` has `|(d_a f)^(φ a)| ≥ δ'' = δ^{2^{k-1}}/2` on `A`, then in every direction
`d ∈ [k-2]`, `φ` respects at least `δ'⁴ δ''⁸ |G|^k` `d`-additive quadruples. -/
theorem quadruples_in_each_direction (m : ℕ) (f : 𝔾 → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (A : Finset (Fin (m + 1) → 𝔾))
    (hA : δ ^ (2 ^ (m + 3)) / 2 * (Fintype.card (Fin (m + 1) → 𝔾) : ℝ) ≤ A.card)
    (φ : (Fin (m + 1) → 𝔾) → 𝔾)
    (hφ : ∀ a ∈ A, δ ^ (2 ^ (m + 2)) / 2 ≤ ‖fourierCoeff p (mderIter (m + 1) a f) (φ a)‖)
    (d : Fin (m + 1)) :
    (δ ^ (2 ^ (m + 3)) / 2) ^ 4 * (δ ^ (2 ^ (m + 2)) / 2) ^ 8 * (Fintype.card 𝔾 : ℝ) ^ (m + 3) ≤
      (respectedQuads d A φ).card :=
  multiaffineUkPassClaim p m d f hf A _ _ (by positivity) (by positivity) hA φ hφ

end main

end GM
end RestrictedAPInverse
