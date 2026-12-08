module

public import RestrictedAPInverse.Multilinear.BoxNorm
public import RestrictedAPInverse.Multilinear.Variety

/-!
# Arrangements of points ([LukaRank] L655-L676)

The coordinates `[k]` are `Fin k` (0-based: the source's coordinate `i` is `⟨i-1, _⟩`), `X = G_{[k]} = ∀ m, G m`.
`arrSet i h l` is the (finite) set of `[i]`-arrangements of lengths `l`, as lists of `2^i` points, defined by the
source's recursion: the `∅`-arrangement is `[l]`; an `[i+1]`-arrangement is a concatenation `q₁ ++ q₂` of an
`[i]`-arrangement of lengths `(l_{<i}, l_i + y, l_{>i})` and an `[i]`-arrangement of lengths `(l_{<i}, y, l_{>i})`, `y ∈ G_i`.
`convSeq S i h = conv_i ⋯ conv_1 S` with the package-0 directional convolution `dirConv` (L258-L260:
`𝔼_y f(…, y + x_i, …) conj f(…, y, …)`, exactly the source's).

* `card_arrSet`: there are `|G_1|^{2^{i-1}} ⋯ |G_i|` arrangements of given lengths;
* `card_filter_arrSet` (part (i)): the number of those with all points in `S` is `conv_i ⋯ conv_1 S(x) · |G_1|^{2^{i-1}} ⋯ |G_i|`;
* `card_arrSet_at` (part (ii)): for every position `j < 2^i` (both halves of the concatenation: the source treats only `j ≤ 2^i`
  and leaves "`j > 2^i` similarly" unwritten in the source) there are `|G_1|^{2^{i-1}-1} ⋯ |G_i|^{2^0-1}` arrangements of lengths
  `l` with `x` at position `j` if `l_{>i} = x_{>i}`, and none otherwise;
* `arrSet_closure` (part (iii)): if all points of an `[i]`-arrangement of lengths `x` lie in `{A = 0}` and `A` is additive in
  the coordinates `< i`, then `A(x) = 0`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {k : ℕ} {G : Fin k → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- The `[i]`-arrangements of lengths `l` ([LukaRank] L659), as lists of `2^i` points of `G_{[k]}`. -/
def arrSet : (i : ℕ) → i ≤ k → (∀ m, G m) → Finset (List (∀ m, G m))
  | 0, _, l => {[l]}
  | i + 1, h, l => (Finset.univ : Finset (G ⟨i, h⟩)).biUnion fun y =>
      ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y))) ×ˢ
        (arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y))).image (fun q => q.1 ++ q.2)

/-- `conv_i ⋯ conv_1 S`, the iterated directional convolution of the indicator of `S` ([LukaRank] L258-L262). -/
def convSeq (S : Set (∀ m, G m)) : (i : ℕ) → i ≤ k → (∀ m, G m) → ℂ
  | 0, _ => fun x => if x ∈ S then 1 else 0
  | i + 1, h => dirConv ⟨i, h⟩ (convSeq S i (Nat.le_of_succ_le h))

/-- `|G_1|^{2^{i-1}} ⋯ |G_i|`. -/
def arrN (G : Fin k → Type*) [∀ i, Fintype (G i)] (i : ℕ) : ℕ :=
  ∏ m ∈ Finset.range i, (if h : m < k then Fintype.card (G ⟨m, h⟩) else 1) ^ 2 ^ (i - 1 - m)

/-- `|G_1|^{2^{i-1}-1} ⋯ |G_i|^{2^0-1}`. -/
def arrM (G : Fin k → Type*) [∀ i, Fintype (G i)] (i : ℕ) : ℕ :=
  ∏ m ∈ Finset.range i, (if h : m < k then Fintype.card (G ⟨m, h⟩) else 1) ^ (2 ^ (i - 1 - m) - 1)

lemma arrSet_zero (h : 0 ≤ k) (l : ∀ m, G m) : arrSet 0 h l = {[l]} := rfl

lemma arrSet_succ (i : ℕ) (h : i + 1 ≤ k) (l : ∀ m, G m) :
    arrSet (i + 1) h l = (Finset.univ : Finset (G ⟨i, h⟩)).biUnion fun y =>
      ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y))) ×ˢ
        (arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y))).image (fun q => q.1 ++ q.2) := rfl

lemma arrSet_length : ∀ (i : ℕ) (h : i ≤ k) (l : ∀ m, G m), ∀ q ∈ arrSet i h l, q.length = 2 ^ i
  | 0, h, l, q, hq => by simp [arrSet_zero] at hq; simp [hq]
  | i + 1, h, l, q, hq => by
    rw [arrSet_succ] at hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hq
    obtain ⟨y, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
    simp only [List.length_append, arrSet_length i _ _ a ha, arrSet_length i _ _ b hb, pow_succ]
    omega

lemma arrSet_coord : ∀ (i : ℕ) (h : i ≤ k) (l : ∀ m, G m), ∀ q ∈ arrSet i h l, ∀ s ∈ q,
    ∀ m : Fin k, i ≤ m.val → s m = l m
  | 0, h, l, q, hq, s, hs, m, hm => by
    simp [arrSet_zero] at hq; subst hq; simp at hs; rw [hs]
  | i + 1, h, l, q, hq, s, hs, m, hm => by
    rw [arrSet_succ] at hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hq
    obtain ⟨y, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
    have hmi : i ≤ m.val := by omega
    have hmm : m ≠ ⟨i, h⟩ := fun e => by subst e; simp at hm
    rcases List.mem_append.1 hs with hs | hs
    · rw [arrSet_coord i _ _ a ha s hs m hmi]
      simp [Function.update_of_ne hmm]
    · rw [arrSet_coord i _ _ b hb s hs m hmi]
      simp [Function.update_of_ne hmm]

lemma arrSet_disjoint (i : ℕ) (h : i + 1 ≤ k) (l : ∀ m, G m) {y y' : G ⟨i, h⟩} (hyy : y ≠ y') :
    Disjoint
      (((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y))) ×ˢ
        (arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y))).image (fun q => q.1 ++ q.2))
      (((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y'))) ×ˢ
        (arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y'))).image (fun q => q.1 ++ q.2)) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [Finset.mem_image, Finset.mem_product] at hq hq'
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
  obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, he⟩ := hq'
  have := List.append_inj he (by
    simp only [arrSet_length i _ _ _ ha, arrSet_length i _ _ _ ha'])
  simp only at this
  obtain ⟨-, hbb⟩ := this
  have hb'' : b ∈ arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y') := hbb ▸ hb'
  have hlen : b.length ≠ 0 := by
    rw [arrSet_length i _ _ _ hb]; positivity
  obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hlen)
  have h1 := arrSet_coord i _ _ _ hb s hs ⟨i, h⟩ le_rfl
  have h2 := arrSet_coord i _ _ _ hb'' s hs ⟨i, h⟩ le_rfl
  simp at h1 h2
  exact hyy (h1.symm.trans h2)

lemma card_filter_arrSet_succ (i : ℕ) (h : i + 1 ≤ k) (l : ∀ m, G m) (P : List (∀ m, G m) → Prop)
    [DecidablePred P] :
    ((arrSet (i + 1) h l).filter P).card = ∑ y : G ⟨i, h⟩,
      (((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y))) ×ˢ
        (arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y))).filter
          (fun q => P (q.1 ++ q.2))).card := by
  rw [arrSet_succ, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    intro q hq q' hq' he
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hq hq'
    have := List.append_inj he (by
      rw [arrSet_length i _ _ _ hq.1.1, arrSet_length i _ _ _ hq'.1.1])
    exact Prod.ext this.1 this.2
  · intro y _ y' _ hyy
    exact Finset.disjoint_filter_filter (arrSet_disjoint i h l hyy)

lemma arrN_succ (i : ℕ) (h : i + 1 ≤ k) :
    arrN G (i + 1) = Fintype.card (G ⟨i, h⟩) * arrN G i ^ 2 := by
  unfold arrN
  rw [Finset.prod_range_succ, sq, ← Finset.prod_mul_distrib]
  have : (if h' : i < k then Fintype.card (G ⟨i, h'⟩) else 1) ^ 2 ^ (i + 1 - 1 - i) =
      Fintype.card (G ⟨i, h⟩) := by
    simp [dif_pos (Nat.lt_of_succ_le h)]
  rw [this, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have hm' : m < i := Finset.mem_range.1 hm
  rw [← pow_add, show i + 1 - 1 - m = (i - 1 - m) + 1 by omega, pow_succ]
  congr 1; ring

lemma card_arrSet : ∀ (i : ℕ) (h : i ≤ k) (l : ∀ m, G m), (arrSet i h l).card = arrN G i
  | 0, h, l => by simp [arrSet_zero, arrN]
  | i + 1, h, l => by
    have := card_filter_arrSet_succ i h l (fun _ => True)
    simp only [Finset.filter_true] at this
    rw [this, arrN_succ i h]
    simp only [Finset.card_product, card_arrSet i _ _, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring

lemma convSeq_conj (S : Set (∀ m, G m)) :
    ∀ (i : ℕ) (h : i ≤ k) (x : ∀ m, G m), starRingEnd ℂ (convSeq S i h x) = convSeq S i h x
  | 0, h, x => by simp only [convSeq]; split_ifs <;> simp
  | i + 1, h, x => by
    have ih := convSeq_conj S i (Nat.le_of_succ_le h)
    simp only [convSeq, dirConv, Fintype.expect_eq_sum_div_card, map_sum, map_div₀, map_mul,
      Complex.conj_natCast, ih]

/-- **LukaRank.lemma-arrangements (i)** ([LukaRank] L663-L664, proof L669-L672): the number of `[i]`-arrangements of lengths
`x` with all points in `S` is `conv_i ⋯ conv_1 S(x) · |G_1|^{2^{i-1}} ⋯ |G_i|`. -/
theorem card_filter_arrSet (S : Set (∀ m, G m)) :
    ∀ (i : ℕ) (h : i ≤ k) (x : ∀ m, G m),
      (((arrSet i h x).filter (fun q => ∀ s ∈ q, s ∈ S)).card : ℂ) = (arrN G i : ℂ) * convSeq S i h x
  | 0, h, x => by
    simp only [arrSet_zero, convSeq, arrN, Finset.range_zero, Finset.prod_empty, Nat.cast_one, one_mul]
    by_cases hx : x ∈ S <;> simp [hx, Finset.filter_singleton]
  | i + 1, h, x => by
    rw [card_filter_arrSet_succ i h x (fun q => ∀ s ∈ q, s ∈ S)]
    have hprod : ∀ y : G ⟨i, h⟩,
        (((arrSet i (Nat.le_of_succ_le h) (Function.update x ⟨i, h⟩ (x ⟨i, h⟩ + y))) ×ˢ
          (arrSet i (Nat.le_of_succ_le h) (Function.update x ⟨i, h⟩ y))).filter
            (fun q => ∀ s ∈ q.1 ++ q.2, s ∈ S)) =
        ((arrSet i (Nat.le_of_succ_le h) (Function.update x ⟨i, h⟩ (x ⟨i, h⟩ + y))).filter
            (fun q => ∀ s ∈ q, s ∈ S)) ×ˢ
          ((arrSet i (Nat.le_of_succ_le h) (Function.update x ⟨i, h⟩ y)).filter (fun q => ∀ s ∈ q, s ∈ S)) := by
      intro y
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_append]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, fun s hs => h3 s (Or.inl hs)⟩, h2, fun s hs => h3 s (Or.inr hs)⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨h1, h2⟩, fun s hs => hs.elim (h3 s) (h4 s)⟩
    simp only [hprod, Finset.card_product, Nat.cast_sum, Nat.cast_mul]
    simp only [card_filter_arrSet S i (Nat.le_of_succ_le h)]
    rw [arrN_succ i h]
    simp only [convSeq, dirConv, Fintype.expect_eq_sum_div_card, convSeq_conj S i (Nat.le_of_succ_le h)]
    have hg : (Fintype.card (G ⟨i, h⟩) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast
    have key : ∀ s : ℂ, (Fintype.card (G ⟨i, h⟩) : ℂ) * (arrN G i : ℂ) ^ 2 *
        (s / (Fintype.card (G ⟨i, h⟩) : ℂ)) = (arrN G i : ℂ) ^ 2 * s := fun s => by
      field_simp
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [add_comm (x ⟨i, h⟩) y]
    ring

lemma arrM_succ (i : ℕ) (h : i + 1 ≤ k) : arrM G (i + 1) = arrM G i * arrN G i := by
  unfold arrM arrN
  rw [Finset.prod_range_succ, ← Finset.prod_mul_distrib]
  have : (if h' : i < k then Fintype.card (G ⟨i, h'⟩) else 1) ^ (2 ^ (i + 1 - 1 - i) - 1) = 1 := by
    simp
  rw [this, mul_one]
  refine Finset.prod_congr rfl fun m hm => ?_
  have hm' : m < i := Finset.mem_range.1 hm
  rw [← pow_add]
  congr 1
  have e : 2 ^ (i + 1 - 1 - m) = 2 * 2 ^ (i - 1 - m) := by
    rw [show i + 1 - 1 - m = (i - 1 - m) + 1 by omega, pow_succ]; ring
  have : 1 ≤ 2 ^ (i - 1 - m) := Nat.one_le_two_pow
  omega

/-- **LukaRank.lemma-arrangements (ii)** ([LukaRank] L665-L666, proof L674-L675): for `x, l ∈ G_{[k]}` and a position
`j < 2^i` there are exactly `|G_1|^{2^{i-1}-1} ⋯ |G_i|^{2^0-1}` `[i]`-arrangements of lengths `l` having `x` at position `j`
if `l_{>i} = x_{>i}`, and none otherwise. The case `j ≥ 2^{i-1}` (second half of the concatenation, "treated similarly"
in the source) is handled here as the second case of the induction step. -/
theorem card_arrSet_at : ∀ (i : ℕ) (h : i ≤ k) (l x : ∀ m, G m) (j : ℕ), j < 2 ^ i →
    ((arrSet i h l).filter (fun q => q[j]? = some x)).card =
      if (∀ m : Fin k, i ≤ m.val → l m = x m) then arrM G i else 0
  | 0, h, l, x, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [arrSet_zero, arrM, Finset.range_zero, Finset.prod_empty, Finset.filter_singleton,
      List.getElem?_cons_zero, Option.some.injEq]
    by_cases hlx : l = x
    · subst hlx; simp
    · have : ¬ ∀ m : Fin k, 0 ≤ m.val → l m = x m := fun H => hlx (funext fun m => H m (Nat.zero_le _))
      simp [hlx, this]
      exact Function.ne_iff.1 hlx
  | i + 1, h, l, x, j, hj => by
    have hc : ∀ y : G ⟨i, h⟩, (∀ m : Fin k, i ≤ m.val →
        (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)) m = x m) ↔
        (y = x ⟨i, h⟩ - l ⟨i, h⟩ ∧ ∀ m : Fin k, i + 1 ≤ m.val → l m = x m) := by
      intro y
      constructor
      · intro H
        refine ⟨?_, fun m hm => ?_⟩
        · have := H ⟨i, h⟩ le_rfl
          simp at this; rw [← this]; abel
        · have hne : m ≠ ⟨i, h⟩ := fun e => by subst e; simp at hm
          have := H m (by omega)
          rwa [Function.update_of_ne hne] at this
      · rintro ⟨rfl, H⟩ m hm
        by_cases hmc : m = ⟨i, h⟩
        · subst hmc; simp
        · rw [Function.update_of_ne hmc]; exact H m (by
            have : m.val ≠ i := fun e => hmc (Fin.ext e)
            omega)
    have hc' : ∀ y : G ⟨i, h⟩, (∀ m : Fin k, i ≤ m.val →
        (Function.update l ⟨i, h⟩ y) m = x m) ↔
        (y = x ⟨i, h⟩ ∧ ∀ m : Fin k, i + 1 ≤ m.val → l m = x m) := by
      intro y
      constructor
      · intro H
        refine ⟨?_, fun m hm => ?_⟩
        · have := H ⟨i, h⟩ le_rfl
          simpa using this
        · have hne : m ≠ ⟨i, h⟩ := fun e => by subst e; simp at hm
          have := H m (by omega)
          rwa [Function.update_of_ne hne] at this
      · rintro ⟨rfl, H⟩ m hm
        by_cases hmc : m = ⟨i, h⟩
        · subst hmc; simp
        · rw [Function.update_of_ne hmc]; exact H m (by
            have : m.val ≠ i := fun e => hmc (Fin.ext e)
            omega)
    rw [card_filter_arrSet_succ i h l (fun q => q[j]? = some x)]
    have hlen1 : ∀ y : G ⟨i, h⟩, ∀ q ∈ arrSet i (Nat.le_of_succ_le h)
        (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)), q.length = 2 ^ i :=
      fun y q hq => arrSet_length i _ _ q hq
    have hlen2 : ∀ y : G ⟨i, h⟩, ∀ q ∈ arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y),
        q.length = 2 ^ i := fun y q hq => arrSet_length i _ _ q hq
    by_cases hjn : j < 2 ^ i
    · have hy : ∀ y : G ⟨i, h⟩,
          ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)) ×ˢ
            arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y)).filter
              (fun q => (q.1 ++ q.2)[j]? = some x)).card =
          (if (y = x ⟨i, h⟩ - l ⟨i, h⟩ ∧ ∀ m : Fin k, i + 1 ≤ m.val → l m = x m) then
            arrM G i * arrN G i else 0) := by
        intro y
        have e : ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)) ×ˢ
            arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y)).filter
              (fun q => (q.1 ++ q.2)[j]? = some x)) =
            ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y))).filter
              (fun q => q[j]? = some x)) ×ˢ
            arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨⟨h1, ?_⟩, h2⟩
            rwa [List.getElem?_append_left (by rw [hlen1 y _ h1]; exact hjn)] at h3
          · rintro ⟨⟨h1, h3⟩, h2⟩
            refine ⟨⟨h1, h2⟩, ?_⟩
            rwa [List.getElem?_append_left (by rw [hlen1 y _ h1]; exact hjn)]
        rw [e, Finset.card_product, card_arrSet, card_arrSet_at i _ _ x j hjn]
        simp only [hc y]
        split_ifs <;> simp
      simp only [hy]
      rw [arrM_succ i h]
      by_cases hT : (∀ m : Fin k, i + 1 ≤ m.val → l m = x m)
      · rw [if_pos hT, Finset.sum_eq_single (x ⟨i, h⟩ - l ⟨i, h⟩)]
        · rw [if_pos ⟨rfl, hT⟩]
        · intro y _ hy; rw [if_neg (fun hh => hy hh.1)]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · rw [if_neg hT]; exact Finset.sum_eq_zero fun y _ => by rw [if_neg (fun hh => hT hh.2)]
    · have hjn' : 2 ^ i ≤ j := not_lt.1 hjn
      have hy : ∀ y : G ⟨i, h⟩,
          ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)) ×ˢ
            arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y)).filter
              (fun q => (q.1 ++ q.2)[j]? = some x)).card =
          (if (y = x ⟨i, h⟩ ∧ ∀ m : Fin k, i + 1 ≤ m.val → l m = x m) then
            arrN G i * arrM G i else 0) := by
        intro y
        have e : ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)) ×ˢ
            arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y)).filter
              (fun q => (q.1 ++ q.2)[j]? = some x)) =
            arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ (l ⟨i, h⟩ + y)) ×ˢ
            ((arrSet i (Nat.le_of_succ_le h) (Function.update l ⟨i, h⟩ y)).filter
              (fun q => q[j - 2 ^ i]? = some x)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, h2, ?_⟩
            rwa [List.getElem?_append_right (by rw [hlen1 y _ h1]; exact hjn'), hlen1 y _ h1] at h3
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h1, h2⟩, ?_⟩
            rwa [List.getElem?_append_right (by rw [hlen1 y _ h1]; exact hjn'), hlen1 y _ h1]
        rw [e, Finset.card_product, card_arrSet, card_arrSet_at i _ _ x (j - 2 ^ i) (by
          have : j < 2 ^ (i + 1) := hj
          rw [pow_succ] at this; omega)]
        simp only [hc' y]
        split_ifs <;> simp
      simp only [hy]
      rw [arrM_succ i h, mul_comm (arrM G i)]
      by_cases hT : (∀ m : Fin k, i + 1 ≤ m.val → l m = x m)
      · rw [if_pos hT, Finset.sum_eq_single (x ⟨i, h⟩)]
        · rw [if_pos ⟨rfl, hT⟩]
        · intro y _ hy; rw [if_neg (fun hh => hy hh.1)]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · rw [if_neg hT]; exact Finset.sum_eq_zero fun y _ => by rw [if_neg (fun hh => hT hh.2)]

/-- **LukaRank.lemma-arrangements (iii)** ([LukaRank] L676): if all `2^i` points of an `[i]`-arrangement of lengths `x` lie in
`{A = 0}`, and `A` is additive in the coordinates `< i`, then `A(x) = 0`. -/
theorem arrSet_closure {H : Type*} [AddCommGroup H] (A : (∀ m, G m) → H) :
    ∀ (i : ℕ) (h : i ≤ k) (x : ∀ m, G m),
      (∀ m : Fin k, m.val < i → ∀ (z : ∀ m, G m) (a b : G m),
        A (Function.update z m (a + b)) = A (Function.update z m a) + A (Function.update z m b)) →
      ∀ q ∈ arrSet i h x, (∀ s ∈ q, A s = 0) → A x = 0
  | 0, h, x, _, q, hq, hz => by
    simp [arrSet_zero] at hq; subst hq; exact hz x (by simp)
  | i + 1, h, x, hA, q, hq, hz => by
    rw [arrSet_succ] at hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hq
    obtain ⟨y, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
    have hA' : ∀ m : Fin k, m.val < i → ∀ (z : ∀ m, G m) (a b : G m),
        A (Function.update z m (a + b)) = A (Function.update z m a) + A (Function.update z m b) :=
      fun m hm => hA m (by omega)
    have h1 := arrSet_closure A i _ _ hA' a ha (fun s hs => hz s (List.mem_append.2 (Or.inl hs)))
    have h2 := arrSet_closure A i _ _ hA' b hb (fun s hs => hz s (List.mem_append.2 (Or.inr hs)))
    have h3 := hA ⟨i, h⟩ (by simp) x (x ⟨i, h⟩) y
    rw [Function.update_eq_self] at h3
    rw [h3, h2, add_zero] at h1
    exact h1

end RestrictedAPInverse.Rank
