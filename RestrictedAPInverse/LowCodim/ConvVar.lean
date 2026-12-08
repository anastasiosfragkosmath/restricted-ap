module

public import RestrictedAPInverse.LowCodim.Basic

/-!
# [LukaLowCodim] Lemma `convvar`: directional convolutions of a variety minus a small set
Lemma `convvar` (`arXiv:2512.14529v1/ml-vars.tex` L215-L225).

* `convDir i f` is the convolution in direction `i` (L214); `convSeq [i_k, …, i_1] f = conv_{i_k} ⋯ conv_{i_1} f`
  (`convSeq (i :: l) f = convDir i (convSeq l f)`: the head is applied last, so `conv_k conv_{k-1} ⋯ conv_1` is
  `convSeq [k, …, 1]`).
* `convvar`: the printed statement, for `k = l.length ≥ 1` and a variety `W = zeroOf Φ` of codimension `r` (`|Φ| ≤ r`):
  if `B ⊆ W` has at most `2^{-2k} p^{-kr}|G_{[k]}|` points of the slab `G_{[k]} = slab l.toFinset x`, then
  `conv_k ⋯ conv_1 1_{W∖B}(x) > 0` for all `x ∈ W`.
  The printed base case `k = 1` ("a standard fact") and the induction step are both the single step
  `convvar_step`, applied to the strict statement for `k = 0` (`ConvVarLt`), which is trivial. The last line of the
  printed proof has `≥ 0` where `> 0` is meant (a misprint); the positivity is proved.
* `exists_points_of_conv_pos`: positivity of `conv_k ⋯ conv_1 1_X (x)` gives at most `2^k` points of `X` such that any
  function that is additive-or-constant in each coordinate of `l` and vanishes on them vanishes at `x`. (This replaces
  the "parallelepiped" of the source: the points produced by independent convolution variables form a tree.)
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RestrictedAPInverse.LowCodim

section Conv

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- [LukaLowCodim] L214: convolution in direction `i`. -/
def convDir (i : ι) (f : (∀ i, G i) → ℝ) (x : ∀ i, G i) : ℝ :=
  (Fintype.card (G i) : ℝ)⁻¹ * ∑ y : G i, f (Function.update x i (y + x i)) * f (Function.update x i y)

/-- `convSeq [i_k, …, i_1] f = conv_{i_k} ⋯ conv_{i_1} f`. -/
def convSeq : List ι → ((∀ i, G i) → ℝ) → ((∀ i, G i) → ℝ)
  | [], f => f
  | i :: l, f => convDir i (convSeq l f)

lemma convDir_nonneg (i : ι) {f : (∀ i, G i) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ∀ i, G i) : 0 ≤ convDir i f x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (hf _))

lemma convSeq_nonneg : ∀ (l : List ι) {f : (∀ i, G i) → ℝ}, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ convSeq l f x
  | [], _, hf => hf
  | i :: l, _, hf => convDir_nonneg i (convSeq_nonneg l hf)

/-- Directional convolutions in directions `≠ i` commute with fixing the coordinate `i`. -/
lemma convSeq_update : ∀ (l : List ι) (i : ι), i ∉ l → ∀ (f : (∀ i, G i) → ℝ) (t : G i) (x : ∀ i, G i),
    convSeq l (fun w => f (Function.update w i t)) x = convSeq l f (Function.update x i t)
  | [], _, _, _, _, _ => rfl
  | j :: l, i, hi, f, t, x => by
    have hji : j ≠ i := fun h => hi (by simp [h])
    have hi' : i ∉ l := fun h => hi (List.mem_cons_of_mem _ h)
    have ih := convSeq_update l i hi' f t
    show convDir j (convSeq l fun w => f (Function.update w i t)) x = convDir j (convSeq l f) (Function.update x i t)
    have e : (convSeq l fun w => f (Function.update w i t)) = fun w => convSeq l f (Function.update w i t) :=
      funext fun w => ih w
    rw [e]
    unfold convDir
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ∀ c : G j, Function.update (Function.update x j c) i t = Function.update (Function.update x i t) j c :=
      fun c => Function.update_comm hji _ _ _
    have h2 : Function.update x i t j = x j := Function.update_of_ne hji _ _
    simp only [h1, h2]

/-- Positivity of an iterated convolution of `1_X` at `x` produces at most `2^k` points of `X` controlling every
function that is additive or constant in each of the `k` coordinates. -/
lemma exists_points_of_conv_pos : ∀ (l : List ι) (X : Set (∀ i, G i)) (x : ∀ i, G i),
    0 < convSeq l (X.indicator fun _ => (1 : ℝ)) x →
    ∃ E : Finset (∀ i, G i), E.card ≤ 2 ^ l.length ∧ (∀ a ∈ E, a ∈ X) ∧
      ∀ Φ : (∀ i, G i) → ZMod p, (∀ i ∈ l, AddOrConst i Φ) → (∀ a ∈ E, Φ a = 0) → Φ x = 0
  | [], X, x, hpos => by
    classical
    have hx : x ∈ X := by
      by_contra h
      simp [convSeq, Set.indicator_of_notMem h] at hpos
    refine ⟨{x}, by simp, by simpa using hx, ?_⟩
    intro Φ _ h
    exact h x (by simp)
  | i :: l, X, x, hpos => by
    classical
    have hg : ∀ w, 0 ≤ convSeq l (X.indicator fun _ => (1 : ℝ)) w :=
      convSeq_nonneg l fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
    set g := convSeq l (X.indicator fun _ => (1 : ℝ)) with hgdef
    have hpos' : 0 < (Fintype.card (G i) : ℝ)⁻¹ *
        ∑ y : G i, g (Function.update x i (y + x i)) * g (Function.update x i y) := hpos
    obtain ⟨y, hy⟩ : ∃ y : G i, 0 < g (Function.update x i (y + x i)) * g (Function.update x i y) := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ y : G i, g (Function.update x i (y + x i)) * g (Function.update x i y) ≤ 0 :=
        Finset.sum_nonpos fun y _ => hcon y
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (G i)))) h1
      linarith
    have hp1 : 0 < g (Function.update x i (y + x i)) :=
      lt_of_le_of_ne (hg _) fun h => by rw [← h] at hy; simp at hy
    have hp2 : 0 < g (Function.update x i y) :=
      lt_of_le_of_ne (hg _) fun h => by rw [← h] at hy; simp at hy
    obtain ⟨E1, hc1, hs1, hE1⟩ := exists_points_of_conv_pos l X _ hp1
    obtain ⟨E2, hc2, hs2, hE2⟩ := exists_points_of_conv_pos l X _ hp2
    refine ⟨E1 ∪ E2, ?_, ?_, ?_⟩
    · calc (E1 ∪ E2).card ≤ E1.card + E2.card := Finset.card_union_le _ _
        _ ≤ 2 ^ l.length + 2 ^ l.length := add_le_add hc1 hc2
        _ = 2 ^ (i :: l).length := by simp [pow_succ]; ring
    · intro a ha
      rcases Finset.mem_union.1 ha with h | h
      exacts [hs1 a h, hs2 a h]
    · intro Φ hΦ hv
      have hl : ∀ j ∈ l, AddOrConst j Φ := fun j hj => hΦ j (List.mem_cons_of_mem _ hj)
      have h1 : Φ (Function.update x i (y + x i)) = 0 :=
        hE1 Φ hl fun a ha => hv a (Finset.mem_union_left _ ha)
      have h2 : Φ (Function.update x i y) = 0 :=
        hE2 Φ hl fun a ha => hv a (Finset.mem_union_right _ ha)
      rcases hΦ i (List.mem_cons_self) with hadd | hconst
      · have := hadd x y (x i)
        rw [Function.update_eq_self] at this
        rw [h1, h2] at this
        simpa using this.symm
      · have := hconst x (y + x i)
        rw [h1] at this
        exact this.symm

end Conv

section ConvVar

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

lemma card_slab_eq (J : Finset ι) (a b : ∀ i, G i) : (Rank.slab J a).card = (Rank.slab J b).card := by
  unfold Rank.slab
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> simp [h]

lemma slab_empty (a : ∀ i, G i) : Rank.slab ∅ a = {a} := by
  ext y
  simp only [Rank.mem_slab, Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

/-- The threshold `2^{-2k} p^{-kr}` of Lemma `convvar` (L215-L216). -/
def thr (p k r : ℕ) : ℝ := ((p : ℝ) ^ (k * r))⁻¹ * (1 / 4) ^ k

lemma thr_succ (p k r : ℕ) : thr p (k + 1) r = thr p k r * ((p : ℝ) ^ r)⁻¹ * (1 / 4) := by
  unfold thr
  rw [add_mul, one_mul, pow_add, mul_inv, pow_succ]
  ring

lemma thr_pos {p : ℕ} (hp : 0 < p) (k r : ℕ) : 0 < thr p k r := by
  unfold thr
  have : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

lemma thr_zero (p r : ℕ) : thr p 0 r = 1 := by simp [thr]

open Classical in
/-- The strict form of `convvar` for the coordinate list `l`, used as the induction hypothesis. -/
def ConvVarLt (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (p : ℕ) (l : List ι) : Prop :=
  ∀ (r : ℕ) (Φ : Set ((∀ i, G i) → ZMod p)), IsFormSet p l.toFinset Φ → Φ.ncard ≤ r →
    ∀ B : Set (∀ i, G i), B ⊆ zeroOf Φ → ∀ x ∈ zeroOf Φ,
      (((Rank.slab l.toFinset x).filter (· ∈ B)).card : ℝ) < thr p l.length r * (Rank.slab l.toFinset x).card →
      0 < convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) x

lemma convVarLt_nil : ConvVarLt G p ([] : List ι) := by
  classical
  intro r Φ _ _ B _ x hx hlt
  have h1 : (Rank.slab (([] : List ι).toFinset) x) = {x} := by simpa using slab_empty x
  rw [h1] at hlt
  simp only [List.length_nil, thr_zero, Finset.card_singleton, Nat.cast_one, mul_one] at hlt
  have hxB : x ∉ B := by
    intro hB
    have : ({x} : Finset (∀ i, G i)).filter (· ∈ B) = {x} := by simp [hB]
    rw [this] at hlt
    simp at hlt
  have : x ∈ zeroOf Φ \ B := ⟨hx, hxB⟩
  simp [convSeq, Set.indicator_of_mem this]

open Classical in
/-- One step of the induction of Lemma `convvar` (L222-L225): from the strict statement for `[k-1, …, 1]` to the
statement for `[k, …, 1]` (with a non-strict hypothesis on `B`). This covers the printed base case `k = 1` (strict
statement for `k = 0` is `convVarLt_nil`) as well as the inductive step. -/
lemma convvar_step (i : ι) (l : List ι) (hi : i ∉ l) (ih : ConvVarLt G p l) (r : ℕ)
    (Φ : Set ((∀ i, G i) → ZMod p)) (hΦ : IsFormSet p (i :: l).toFinset Φ) (hΦr : Φ.ncard ≤ r)
    (B : Set (∀ i, G i)) (hBΦ : B ⊆ zeroOf Φ) (x : ∀ i, G i) (hx : x ∈ zeroOf Φ)
    (hBcard : (((Rank.slab (i :: l).toFinset x).filter (· ∈ B)).card : ℝ) ≤
      thr p (i :: l).length r * (Rank.slab (i :: l).toFinset x).card) :
    0 < convSeq (i :: l) ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) x := by
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp
  have hS : (i :: l).toFinset = insert i l.toFinset := by simp
  have hiS' : i ∉ l.toFinset := by simpa using hi
  have hlen : (i :: l).length = l.length + 1 := rfl
  rw [hS, hlen] at hBcard
  -- the fibre of `W` through `x` in direction `i`
  obtain ⟨H, hHmem, hHidx⟩ := exists_fibre_subgroup hΦ.1 (fun f hf => (hΦ.2 f hf).imp fun I h => h.2) hx i
  have hxi : x i ∈ H := by rw [hHmem, Function.update_eq_self]; exact hx
  have hHidx' : H.index ≤ p ^ r := hHidx.trans (Nat.pow_le_pow_right hpp hΦr)
  set m : ℕ := (Rank.slab l.toFinset x).card with hmdef
  have hm : 0 < m := Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcardS : (Rank.slab (insert i l.toFinset) x).card = m * Fintype.card (G i) := by
    have := Rank.card_slab_split (J := insert i l.toFinset) x (j := i) (Finset.mem_insert_self _ _)
    rwa [Finset.erase_insert hiS'] at this
  let Bt : G i → Set (∀ i, G i) := fun t => {w | Function.update w i t ∈ B}
  let cnt : G i → ℕ := fun t => ((Rank.slab l.toFinset x).filter (· ∈ Bt t)).card
  have hsum : ∑ t, cnt t = ((Rank.slab (insert i l.toFinset) x).filter (· ∈ B)).card := by
    rw [Finset.card_filter]
    have := Rank.sum_slab_split (M := ℕ) (J := insert i l.toFinset) x (j := i) (Finset.mem_insert_self _ _)
      (fun y => if y ∈ B then 1 else 0)
    rw [this, Finset.erase_insert hiS', Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [cnt, Finset.card_filter]
    rfl
  set thr' : ℝ := thr p l.length r with hthr'
  have hthr'pos : 0 < thr' := thr_pos hpp _ _
  let A : Finset (G i) := Finset.univ.filter fun t => thr' * m ≤ (cnt t : ℝ)
  have hApc : (A.card : ℝ) * (thr' * m) ≤ ((Rank.slab (insert i l.toFinset) x).filter (· ∈ B)).card := by
    rw [← hsum]
    have h1 : A.card • (thr' * m) ≤ ∑ t ∈ A, (cnt t : ℝ) :=
      Finset.card_nsmul_le_sum A (fun t => (cnt t : ℝ)) (thr' * m) (fun t ht => (Finset.mem_filter.1 ht).2)
    have h2 : ∑ t ∈ A, (cnt t : ℝ) ≤ ∑ t, (cnt t : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    rw [nsmul_eq_mul] at h1
    push_cast
    linarith
  have hAbound : (A.card : ℝ) ≤ ((p : ℝ) ^ r)⁻¹ * (1 / 4) * Fintype.card (G i) := by
    rw [thr_succ, hcardS] at hBcard
    have hB1 : (A.card : ℝ) * (thr' * m) ≤ thr' * ((p : ℝ) ^ r)⁻¹ * (1 / 4) * ((m : ℝ) * Fintype.card (G i)) := by
      refine hApc.trans (hBcard.trans (le_of_eq ?_))
      push_cast; ring
    have : (A.card : ℝ) * (thr' * m) ≤ (((p : ℝ) ^ r)⁻¹ * (1 / 4) * Fintype.card (G i)) * (thr' * m) := by
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  -- the subgroup `H` is large
  set Hs : Finset (G i) := Finset.univ.filter fun z => z ∈ H with hHs
  have hHcard : ((p : ℝ) ^ r)⁻¹ * Fintype.card (G i) ≤ (Hs.card : ℝ) := by
    have h1 := card_mul_index_real H
    rw [hHs, card_filter_mem]
    have hidx : (H.index : ℝ) ≤ (p : ℝ) ^ r := by exact_mod_cast hHidx'
    have hHc : (0 : ℝ) ≤ Nat.card H := Nat.cast_nonneg _
    rw [inv_mul_le_iff₀ (by positivity), ← h1]
    exact (mul_le_mul_of_nonneg_left hidx hHc).trans (le_of_eq (mul_comm _ _))
  have hGpos : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
  let Bad : Finset (G i) := A ∪ A.image fun a => a - x i
  have hBad : (Bad.card : ℝ) < (Hs.card : ℝ) := by
    have h1 : Bad.card ≤ A.card + A.card := by
      show (A ∪ A.image fun a => a - x i).card ≤ A.card + A.card
      have := Finset.card_union_le A (A.image fun a => a - x i)
      have h' : (A.image fun a => a - x i).card ≤ A.card := Finset.card_image_le
      omega
    have h2 : (Bad.card : ℝ) ≤ A.card + A.card := by exact_mod_cast h1
    have h3 : (0 : ℝ) < ((p : ℝ) ^ r)⁻¹ * Fintype.card (G i) := by positivity
    linarith
  obtain ⟨t, htHs, htBad⟩ := Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast hBad)
  have htH : t ∈ H := by simpa [hHs] using htHs
  have htA : t ∉ A := fun h => htBad (Finset.mem_union_left _ h)
  have htA' : t + x i ∉ A := fun h =>
    htBad (Finset.mem_union_right _ (Finset.mem_image.2 ⟨t + x i, h, by simp⟩))
  -- the slices
  have hslice : ∀ s : G i, s ∈ H → s ∉ A →
      0 < convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i s) := by
    intro s hsH hsA
    let Φs : Set ((∀ i, G i) → ZMod p) := (fun f => fun w => f (Function.update w i s)) '' Φ
    have hmem : ∀ w, w ∈ zeroOf Φs ↔ Function.update w i s ∈ zeroOf Φ := by
      intro w
      simp only [mem_zeroOf, Φs, Set.forall_mem_image]
    have hΦs : IsFormSet p l.toFinset Φs := by
      refine ⟨hΦ.1.image _, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨I, hI, hfI⟩ := hΦ.2 f hf
      refine ⟨I.erase i, ?_, Rank.isFormOn_slice hfI i s⟩
      intro j hj
      obtain ⟨hji, hjI⟩ := Finset.mem_erase.1 hj
      have := hI hjI
      rw [hS, Finset.mem_insert] at this
      exact this.resolve_left hji
    have hr : Φs.ncard ≤ r := (Set.ncard_image_le hΦ.1).trans hΦr
    have hBs : Bt s ⊆ zeroOf Φs := fun w hw => (hmem w).2 (hBΦ hw)
    have hxs : x ∈ zeroOf Φs := (hmem x).2 ((hHmem s).1 hsH)
    have hcnt : ((((Rank.slab l.toFinset x).filter (· ∈ Bt s)).card : ℕ) : ℝ) < thr p l.length r *
        (Rank.slab l.toFinset x).card := by
      have : ¬ (thr' * m ≤ (cnt s : ℝ)) := fun h => hsA (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact lt_of_not_ge this
    have := ih r Φs hΦs hr (Bt s) hBs x hxs hcnt
    have e : (zeroOf Φs \ Bt s).indicator (fun _ => (1 : ℝ)) =
        fun w => ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update w i s) := by
      funext w
      have h1 : w ∈ zeroOf Φs \ Bt s ↔ Function.update w i s ∈ zeroOf Φ \ B := by
        simp only [Set.mem_sdiff, hmem]
        rfl
      by_cases hw : w ∈ zeroOf Φs \ Bt s
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (h1.1 hw)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (fun h => hw (h1.2 h))]
    rw [e, convSeq_update l i hi] at this
    exact this
  have h1 := hslice t htH htA
  have h2 := hslice (t + x i) (H.add_mem htH hxi) htA'
  have hg : ∀ w, 0 ≤ convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) w :=
    convSeq_nonneg l fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
  show 0 < convDir i (convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ))) x
  unfold convDir
  refine mul_pos (inv_pos.2 hGpos) ?_
  calc (0 : ℝ) < convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i (t + x i)) *
        convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i t) := mul_pos h2 h1
    _ ≤ ∑ y : G i, convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i (y + x i)) *
        convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i y) :=
      Finset.single_le_sum (f := fun y : G i => convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ))
        (Function.update x i (y + x i)) * convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ))
        (Function.update x i y)) (fun y _ => mul_nonneg (hg _) (hg _)) (Finset.mem_univ t)

/-- The strict form of `convvar` for every nodup coordinate list. -/
theorem convvar_lt : ∀ l : List ι, l.Nodup → ConvVarLt G p l
  | [], _ => convVarLt_nil
  | i :: l, hl => by
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    have ih := convvar_lt l (List.nodup_cons.1 hl).2
    intro r Φ hΦ hr B hB x hx hlt
    exact convvar_step i l hi ih r Φ hΦ hr B hB x hx hlt.le

open Classical in
/-- **`LowCodim.convvar`** ([LukaLowCodim] Lemma `convvar`, L215-L225). Let `l` be a nonempty list of distinct
coordinates, `k = l.length`, `W = zeroOf Φ` a multilinear variety of codimension at most `r` (`|Φ| ≤ r`) in
`G_{[k]} = slab l.toFinset x`, and `B ⊆ W` with at most `2^{-2k} p^{-kr} |G_{[k]}|` points in this slab. Then
`conv_k ⋯ conv_1 1_{W∖B}(x) > 0` for every `x ∈ W` (here `convSeq l = conv_k ⋯ conv_1` for `l = [k, …, 1]`). -/
theorem convvar (l : List ι) (hl : l.Nodup) (hne : l ≠ []) (r : ℕ) (Φ : Set ((∀ i, G i) → ZMod p))
    (hΦ : IsFormSet p l.toFinset Φ) (hΦr : Φ.ncard ≤ r) (B : Set (∀ i, G i)) (hBΦ : B ⊆ zeroOf Φ)
    (x : ∀ i, G i) (hx : x ∈ zeroOf Φ)
    (hB : (((Rank.slab l.toFinset x).filter (· ∈ B)).card : ℝ) ≤
      ((2 : ℝ) ^ (2 * l.length))⁻¹ * ((p : ℝ) ^ (l.length * r))⁻¹ * (Rank.slab l.toFinset x).card) :
    0 < convSeq l ((zeroOf Φ \ B).indicator fun _ => (1 : ℝ)) x := by
  classical
  cases l with
  | nil => exact absurd rfl hne
  | cons i l =>
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    refine convvar_step i l hi (convvar_lt l (List.nodup_cons.1 hl).2) r Φ hΦ hΦr B hBΦ x hx ?_
    convert hB using 2
    unfold thr
    have h4 : ((2 : ℝ) ^ (2 * (i :: l).length)) = 4 ^ (i :: l).length := by rw [pow_mul]; norm_num
    rw [h4, one_div, inv_pow, mul_comm]

end ConvVar

end RestrictedAPInverse.LowCodim
