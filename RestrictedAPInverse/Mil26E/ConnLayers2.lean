module

public import RestrictedAPInverse.Mil26E.ConnLayers
public import RestrictedAPInverse.Rank.Basic

/-!
# [Mil26] §3: connected layers (part B: layers, balls, slices)

Source passages (arXiv:2609.33733v2/multihom2.tex L589-L637), tools for `connectedlayerslemma` (the lemma itself is in
`ConnLayers3`):

* `connLayer`: the set `{ρ = μ} ∩ {β = 0}` of the lemma;
* `ball_exists` (the last sentence of the printed proof, "any point of the set is at distance at most `k` from
  `p^{-k(r+s)}` points"): from a point of the layer, changing each active coordinate once, at least
  `p^{-|A|(r+s)}|G|` points are reached inside the layer (`line_solutions` is the one-coordinate step);
* `bad_slice_count` (`connectedlayerslemma`, slice induction hypothesis; the application of `quasirandomrest`, with
  the union over the `p^r` nonzero combinations of the components of `ρ`);
* `noRel_congr`, `dropCoord`, `exists_W_ball`, `card_filter_apply_mem`, `nearIn_map`, and numeric lemmas.

Walks are `Rank.NearIn`: `NearIn S n x y` is a path of at most `n` single-coordinate moves through points of
`S`, and `IsConnDiamLE S D` is "connected of diameter at most `D`".
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Layer

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

/-- The set `{ρ = μ} ∩ {β = 0}` of [Mil26] L589-L591. -/
def connLayer (ρ : Fin r → (∀ i, G i) → ZMod p) (β : MixedLinearMap p G s) (μ : Fin r → ZMod p) :
    Set (∀ i, G i) := {x | (∀ l, ρ l x = μ l) ∧ x ∈ β.zeroSet}

lemma mem_connLayer {ρ : Fin r → (∀ i, G i) → ZMod p} {β : MixedLinearMap p G s} {μ : Fin r → ZMod p}
    {x : ∀ i, G i} : x ∈ connLayer ρ β μ ↔ (∀ l, ρ l x = μ l) ∧ ∀ j, β.comp j x = 0 := Iff.rfl

/-- The layer depends only on the coordinates of `A`, if `ρ` consists of forms on `A` and `β` has support in `A`. -/
lemma mem_connLayer_congr {A : Finset ι} {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ A)
    {μ : Fin r → ZMod p} {x y : ∀ i, G i} (h : ∀ i ∈ A, x i = y i) (hx : x ∈ connLayer ρ β μ) :
    y ∈ connLayer ρ β μ :=
  ⟨fun l => ((hρ l).1 y x (fun i hi => (h i hi).symm)).trans (hx.1 l),
    fun j => ((β.isFormOn j).1 y x (fun i hi => (h i (hβ j hi)).symm)).trans (hx.2 j)⟩

/-- A fibre of an additive map is at least `|H|/|E|`. -/
lemma card_le_mul_card_fiber {H E : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup E] [Fintype E]
    [DecidableEq E]
    (T : H →+ E) (t₀ : H) :
    (Fintype.card H : ℝ) ≤
      (Fintype.card E : ℝ) * ((Finset.univ.filter fun t => T t = T t₀).card : ℝ) := by
  have hkerc : (Finset.univ.filter fun z => T z = T t₀).card = Nat.card T.ker := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun z _ => z - t₀) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [map_sub, hz]
    · intro a _ b _ h
      simpa using h
    · intro b hb
      refine ⟨b + t₀, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have : T b = 0 := by simpa using hb
      rw [map_add, this, zero_add]
  rw [hkerc]
  have h1 := AddSubgroup.card_mul_index T.ker
  rw [AddSubgroup.index_ker] at h1
  have h2 : Nat.card T.range ≤ Fintype.card E := by
    calc Nat.card T.range ≤ Nat.card E := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = Fintype.card E := Nat.card_eq_fintype_card
  have h3 : Nat.card H ≤ Fintype.card E * Nat.card T.ker := by
    rw [← h1]; exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ h2)
  rw [Nat.card_eq_fintype_card] at h3
  exact_mod_cast h3

/-- The additive map `t ↦ (ρ_l(y[a := t]))_l, (β_j-line(y))_j` used to move one coordinate inside a layer. -/
def soloHom {A : Finset ι} {a : ι} (ha : a ∈ A) {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) (β : MixedLinearMap p G s) (y : ∀ i, G i) :
    G a →+ (Fin r ⊕ Fin s → ZMod p) where
  toFun t := Sum.elim (fun l => ρ l (Function.update y a t)) (fun j => lineComp β a y j t)
  map_zero' := by
    funext k
    rcases k with l | j
    · exact (hρ l).map_update_zero ha y
    · exact lineComp_zero β a y j
  map_add' u v := by
    funext k
    rcases k with l | j
    · exact (hρ l).2 a ha y u v
    · exact lineComp_add β a y j u v

open Classical in
/-- Changing the coordinate `a ∈ A` of a point of a layer: at least `p^{-(r+s)}|G_a|` values stay in the layer. -/
lemma line_solutions {A : Finset ι} {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s}
    {μ : Fin r → ZMod p} {y : ∀ i, G i} (hy : y ∈ connLayer ρ β μ) {a : ι} (ha : a ∈ A) :
    ∃ Z : Finset (G a), ((p : ℝ) ^ (r + s))⁻¹ * (Fintype.card (G a) : ℝ) ≤ Z.card ∧
      ∀ t ∈ Z, Function.update y a t ∈ connLayer ρ β μ := by
  set T := soloHom ha hρ β y with hT
  refine ⟨Finset.univ.filter fun t => T t = T (y a), ?_, ?_⟩
  · have h := card_le_mul_card_fiber T (y a)
    have hE : (Fintype.card (Fin r ⊕ Fin s → ZMod p) : ℝ) = (p : ℝ) ^ (r + s) := by
      simp [ZMod.card, Fintype.card_sum, pow_add]
    rw [hE] at h
    have hp : (0 : ℝ) < (p : ℝ) ^ (r + s) := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [inv_mul_le_iff₀ hp]
    exact h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have ht' : ∀ k, T t k = T (y a) k := fun k => congrFun ht k
    refine ⟨fun l => ?_, fun j => ?_⟩
    · have := ht' (Sum.inl l)
      simp only [hT, soloHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inl,
        Function.update_eq_self] at this
      rw [this]; exact hy.1 l
    · by_cases hj : a ∈ β.supp j
      · have := ht' (Sum.inr j)
        simp only [hT, soloHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inr, lineComp, hj,
          ite_true, Function.update_eq_self] at this
        rw [this]; exact hy.2 j
      · have h1 : β.comp j (Function.update y a t) = β.comp j y :=
          (β.isFormOn j).1 _ _ fun i hi => Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _
        rw [h1]; exact hy.2 j

open Classical in
/-- Moving the coordinate `a ∉ A` never leaves the layer. -/
lemma update_mem_connLayer_of_notMem {A : Finset ι} {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ A)
    {μ : Fin r → ZMod p} {y : ∀ i, G i} (hy : y ∈ connLayer ρ β μ) {a : ι} (ha : a ∉ A) (t : G a) :
    Function.update y a t ∈ connLayer ρ β μ :=
  mem_connLayer_congr hρ hβ (fun i hi => (Function.update_of_ne (fun h => ha (by rw [← h]; exact hi)) _ _).symm) hy

open Classical in
/-- **Ball bound** (the fact "every point of the layer is at distance at most `k` from `p^{-k(r+s)}|G|` points" used in
the last line of the proof of `connectedlayerslemma`, [Mil26] L636): from a point `x` of the layer one reaches, by
changing each coordinate of `A` at most once and staying in the layer, at least `p^{-|A|(r+s)}|G|` points `y` (up to the
coordinates outside `A`, which are free: `A.piecewise y x` is the point reached). -/
lemma ball_exists {A : Finset ι} {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ A)
    {μ : Fin r → ZMod p} {x : ∀ i, G i} (hx : x ∈ connLayer ρ β μ) :
    ∃ Y : Finset (∀ i, G i),
      ((p : ℝ) ^ (A.card * (r + s)))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) ≤ Y.card ∧
        ∀ y ∈ Y, y ∈ connLayer ρ β μ ∧ NearIn (connLayer ρ β μ) A.card x (A.piecewise y x) := by
  set L := connLayer ρ β μ with hL
  set cc : ι → ℝ := fun i => if i ∈ A then ((p : ℝ) ^ (r + s))⁻¹ else 1 with hcc
  have hcc0 : ∀ i, 0 ≤ cc i := fun i => by
    simp only [hcc]; split_ifs <;> positivity
  have key : ∀ F : Finset ι, ∃ Y : Finset (∀ i, G i),
      ∏ i ∈ F, (cc i * (Fintype.card (G i) : ℝ)) ≤ Y.card ∧
        ∀ y ∈ Y, y ∈ L ∧ (∀ i ∉ F, y i = x i) ∧ NearIn L (F ∩ A).card x (A.piecewise y x) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨{x}, by simp, ?_⟩
      intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      refine ⟨hx, fun _ _ => rfl, ?_⟩
      simp only [Finset.empty_inter, Finset.card_empty, Finset.piecewise_same]
      exact ⟨rfl, hx⟩
    | insert a F haF ih =>
      obtain ⟨Y, hYc, hY⟩ := ih
      have hZ : ∀ y : ∀ i, G i, ∃ Z : Finset (G a), y ∈ L →
          (cc a * (Fintype.card (G a) : ℝ) ≤ Z.card ∧ ∀ t ∈ Z, Function.update y a t ∈ L) := by
        intro y
        by_cases hy : y ∈ L
        · by_cases ha : a ∈ A
          · obtain ⟨Z, h1, h2⟩ := line_solutions hρ hy ha
            exact ⟨Z, fun _ => ⟨by simpa [hcc, ha] using h1, h2⟩⟩
          · refine ⟨Finset.univ, fun _ => ⟨?_, fun t _ =>
              update_mem_connLayer_of_notMem hρ hβ hy ha t⟩⟩
            simp [hcc, ha]
        · exact ⟨∅, fun h => absurd h hy⟩
      choose Zf hZf using hZ
      have hinj : Set.InjOn (fun q : (Σ _ : (∀ i, G i), G a) => Function.update q.1 a q.2)
          (↑(Y.sigma Zf)) := by
        rintro ⟨y, t⟩ hq ⟨y', t'⟩ hq' h
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hq hq'
        have e : t = t' := by simpa using congrFun h a
        subst e
        have hya : y a = x a := (hY y hq.1).2.1 a haF
        have hya' : y' a = x a := (hY y' hq'.1).2.1 a haF
        have : y = y' := by
          funext i
          by_cases hi : i = a
          · subst hi; rw [hya, hya']
          · simpa [Function.update_of_ne hi] using congrFun h i
        subst this
        rfl
      refine ⟨(Y.sigma Zf).image (fun q => Function.update q.1 a q.2), ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hinj, Finset.card_sigma, Finset.prod_insert haF]
        have h1 : (Y.card : ℝ) * (cc a * (Fintype.card (G a) : ℝ)) ≤
            ((∑ y ∈ Y, (Zf y).card : ℕ) : ℝ) := by
          push_cast
          calc (Y.card : ℝ) * (cc a * (Fintype.card (G a) : ℝ))
              = ∑ _y ∈ Y, cc a * (Fintype.card (G a) : ℝ) := by simp
            _ ≤ ∑ y ∈ Y, ((Zf y).card : ℝ) :=
                Finset.sum_le_sum fun y hy => ((hZf y) ((hY y hy).1)).1
        have h2 : 0 ≤ cc a * (Fintype.card (G a) : ℝ) := by
          have := hcc0 a; positivity
        calc cc a * (Fintype.card (G a) : ℝ) * ∏ i ∈ F, (cc i * (Fintype.card (G i) : ℝ))
            = (∏ i ∈ F, (cc i * (Fintype.card (G i) : ℝ))) * (cc a * (Fintype.card (G a) : ℝ)) := by ring
          _ ≤ (Y.card : ℝ) * (cc a * (Fintype.card (G a) : ℝ)) := mul_le_mul_of_nonneg_right hYc h2
          _ ≤ _ := h1
      · intro y' hy'
        simp only [Finset.mem_image, Finset.mem_sigma] at hy'
        obtain ⟨⟨y, t⟩, ⟨hyY, htZ⟩, rfl⟩ := hy'
        obtain ⟨hyL, hyF, hyN⟩ := hY y hyY
        have hmem : Function.update y a t ∈ L := (hZf y hyL).2 t htZ
        refine ⟨hmem, ?_, ?_⟩
        · intro i hi
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self _ _)
          rw [Function.update_of_ne hia]
          exact hyF i (fun h => hi (Finset.mem_insert_of_mem h))
        · by_cases ha : a ∈ A
          · have hc : ((insert a F) ∩ A).card = (F ∩ A).card + 1 := by
              rw [Finset.insert_inter_of_mem ha, Finset.card_insert_of_notMem]
              exact fun h => haF (Finset.mem_inter.1 h).1
            have e : A.piecewise (Function.update y a t) x =
                Function.update (A.piecewise y x) a t := by
              funext i
              by_cases hi : i = a
              · subst hi; simp [ha]
              · by_cases hiA : i ∈ A <;> simp [Function.update_of_ne hi, hiA]
            rw [hc, e]
            refine ⟨_, hyN, hyN.right_mem, ?_, Or.inr ⟨a, fun j hj => ?_⟩⟩
            · rw [← e]
              exact mem_connLayer_congr hρ hβ (fun i hi => by simp [Finset.piecewise_eq_of_mem _ _ _ hi]) hmem
            · simp [Function.update_of_ne hj]
          · have hc : ((insert a F) ∩ A).card = (F ∩ A).card := by
              rw [Finset.insert_inter_of_notMem ha]
            have e : A.piecewise (Function.update y a t) x = A.piecewise y x := by
              funext i
              by_cases hi : i = a
              · subst hi; simp [ha]
              · by_cases hiA : i ∈ A <;> simp [Function.update_of_ne hi, hiA]
            rw [hc, e]
            exact hyN
  obtain ⟨Y, hYc, hY⟩ := key Finset.univ
  refine ⟨Y, ?_, fun y hy => ⟨(hY y hy).1, ?_⟩⟩
  · have hprod : ∏ i ∈ (Finset.univ : Finset ι), (cc i * (Fintype.card (G i) : ℝ)) =
        ((p : ℝ) ^ (A.card * (r + s)))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) := by
      rw [Finset.prod_mul_distrib, Fintype.card_pi]
      push_cast
      congr 1
      simp only [hcc]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, inv_pow, ← pow_mul, mul_comm]
    rw [← hprod]; exact hYc
  · have := (hY y hy).2.2
    rwa [Finset.univ_inter] at this

/-- `NoRel` depends only on the `A`-coordinates of the two points. -/
lemma noRel_congr {A : Finset ι} {d : ι} (hd : d ∈ A) {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p A (ρ l)) {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ A)
    {x x' y y' : ∀ i, G i} (hx : ∀ i ∈ A, x i = x' i) (hy : ∀ i ∈ A, y i = y' i)
    (h : NoRel ρ β d x y) : NoRel ρ β d x' y' := by
  have hup : ∀ (u u' : ∀ i, G i), (∀ i ∈ A, u i = u' i) → ∀ t : G d,
      ∀ i ∈ A, Function.update u d t i = Function.update u' d t i := by
    intro u u' hu t i hi
    by_cases hid : i = d
    · subst hid; simp
    · rw [Function.update_of_ne hid, Function.update_of_ne hid]; exact hu i hi
  have hρe : ∀ (u u' : ∀ i, G i), (∀ i ∈ A, u i = u' i) → ∀ l t,
      ρ l (Function.update u d t) = ρ l (Function.update u' d t) :=
    fun u u' hu l t => (hρ l).1 _ _ (hup u u' hu t)
  have hle : ∀ (u u' : ∀ i, G i), (∀ i ∈ A, u i = u' i) → ∀ j t,
      lineComp β d u j t = lineComp β d u' j t := by
    intro u u' hu j t
    unfold lineComp
    split_ifs
    · exact (β.isFormOn j).1 _ _ fun i hi => hup u u' hu t i (hβ j hi)
    · rfl
  intro a b c e hab hrel
  refine h a b c e hab fun t => ?_
  simp only [hρe x x' hx, hρe y y' hy, hle x x' hx, hle y y' hy]
  exact hrel t

/-- The mixed-linear map obtained from `β` by replacing the components that involve the coordinate `d` by `0`: the
variety `V' = V^{([k]∖{d})}` of the source (the components not depending on `d`). -/
def dropCoord (β : MixedLinearMap p G s) (d : ι) : MixedLinearMap p G s where
  supp j := if d ∈ β.supp j then ∅ else β.supp j
  comp j x := if d ∈ β.supp j then 0 else β.comp j x
  isFormOn j := by
    by_cases h : d ∈ β.supp j
    · simp only [h, ↓reduceIte]
      exact isFormOn_zero _
    · simp only [h, ↓reduceIte]
      exact β.isFormOn j

lemma dropCoord_supp_subset (β : MixedLinearMap p G s) (d : ι) {A : Finset ι} (hβ : ∀ j, β.supp j ⊆ A) (j : Fin s) :
    (dropCoord β d).supp j ⊆ A := by
  simp only [dropCoord]
  split_ifs
  · exact Finset.empty_subset _
  · exact hβ j

/-- The value of a mixed-linear map at `0` is `0` when its constant components vanish. -/
lemma comp_zero_eq_zero (β : MixedLinearMap p G s) (hβc : ∀ j, β.supp j = ∅ → ∀ x, β.comp j x = 0) (j : Fin s) :
    β.comp j 0 = 0 := by
  by_cases h : β.supp j = ∅
  · exact hβc j h 0
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 h
    have h0 := (β.isFormOn j).map_update_zero hi 0
    have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    rwa [e] at h0

open Classical in
/-- Counting points whose `d`-coordinate lies in `Z`. -/
lemma card_filter_apply_mem (d : ι) (Z : Finset (G d)) :
    ((Finset.univ.filter fun y : ∀ i, G i => y d ∈ Z).card : ℝ) * (Fintype.card (G d) : ℝ) =
      (Z.card : ℝ) * (Fintype.card (∀ i, G i) : ℝ) := by
  classical
  have h1 : (Finset.univ.filter fun y : ∀ i, G i => y d ∈ Z).card =
      (Finset.univ.filter fun q : G d × (∀ j : {j // j ≠ d}, G j) => q.1 ∈ Z).card := by
    refine Finset.card_equiv (Equiv.piSplitAt d G) ?_
    intro y
    simp [Equiv.piSplitAt_apply]
  have h2 : (Finset.univ.filter fun q : G d × (∀ j : {j // j ≠ d}, G j) => q.1 ∈ Z) =
      Z ×ˢ (Finset.univ : Finset (∀ j : {j // j ≠ d}, G j)) := by
    ext q; simp
  have h3 : Fintype.card (∀ i, G i) = Fintype.card (G d) * Fintype.card (∀ j : {j // j ≠ d}, G j) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (Equiv.piSplitAt d G)
  rw [h1, h2, Finset.card_product, h3]
  push_cast
  simp only [Finset.card_univ]
  ring

/-- Lifting walks along a map that moves a coordinate in step. -/
lemma nearIn_map {S T : Set (∀ i, G i)} (φ : (∀ i, G i) → (∀ i, G i)) (hφS : ∀ w ∈ S, φ w ∈ T)
    (hφ : ∀ (w w' : ∀ i, G i) (i : ι), (∀ j, j ≠ i → w j = w' j) → ∀ j, j ≠ i → φ w j = φ w' j) :
    ∀ {n : ℕ} {w w' : ∀ i, G i}, NearIn S n w w' → NearIn T n (φ w) (φ w') := by
  intro n
  induction n with
  | zero => intro w w' h; obtain ⟨rfl, hw⟩ := h; exact ⟨rfl, hφS _ hw⟩
  | succ n ih =>
    intro w w' ⟨z, hz, hs⟩
    refine ⟨φ z, ih hz, hφS _ hs.1, hφS _ hs.2.1, ?_⟩
    rcases hs.2.2 with h | ⟨i, hi⟩
    · exact Or.inl (congrArg φ h)
    · exact Or.inr ⟨i, hφ _ _ i hi⟩

/-- The numerical smallness used throughout: `η ≤ p^{-C(r+s+1)}` and `c ≤ C` give `η p^{c(r+s)} < 1`. -/
lemma eta_mul_lt {η : ℝ} {C : ℕ} (hC : 1 ≤ C) (hη : η ≤ ((p : ℝ) ^ (C * (r + s + 1)))⁻¹) {c : ℕ} (hc : c ≤ C) :
    η * (p : ℝ) ^ (c * (r + s)) < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (p : ℝ) ^ (c * (r + s)) < (p : ℝ) ^ (C * (r + s + 1)) := by
    apply pow_lt_pow_right₀ hp1
    have : c * (r + s) ≤ C * (r + s) := Nat.mul_le_mul_right _ hc
    nlinarith
  have hpos : (0 : ℝ) < (p : ℝ) ^ (C * (r + s + 1)) := by positivity
  calc η * (p : ℝ) ^ (c * (r + s)) ≤ ((p : ℝ) ^ (C * (r + s + 1)))⁻¹ * (p : ℝ) ^ (c * (r + s)) :=
        mul_le_mul_of_nonneg_right hη (by positivity)
    _ < 1 := by rw [inv_mul_lt_iff₀ hpos]; simpa using hlt

lemma eta_mul_lt' {η : ℝ} (hη0 : 0 ≤ η) {C : ℕ} (hC : 1 ≤ C) (hη : η ≤ ((p : ℝ) ^ (C * (r + s + 1)))⁻¹)
    {c : ℕ} (hc : c ≤ C) {e : ℕ} (he : e ≤ c * (r + s)) : η * (p : ℝ) ^ e < 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  calc η * (p : ℝ) ^ e ≤ η * (p : ℝ) ^ (c * (r + s)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 he) hη0
    _ < 1 := eta_mul_lt hC hη hc

/-- Many pairs versus few bad pairs: `p^a η N² < Y₁ Y₂`. -/
lemma bad_lt_prod {η : ℝ} {a b c : ℕ} {N Y₁ Y₂ : ℝ} (hN : 0 < N)
    (hY₁ : ((p : ℝ) ^ b)⁻¹ * N ≤ Y₁) (hY₂ : ((p : ℝ) ^ c)⁻¹ * N ≤ Y₂)
    (hη : η * (p : ℝ) ^ (a + b + c) < 1) : (p : ℝ) ^ a * η * N ^ 2 < Y₁ * Y₂ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p : ℝ) ^ b)⁻¹ * N * (((p : ℝ) ^ c)⁻¹ * N) ≤ Y₁ * Y₂ :=
    mul_le_mul hY₁ hY₂ (by positivity) (le_trans (by positivity) hY₁)
  refine lt_of_lt_of_le ?_ h1
  have hpb : (0 : ℝ) < (p : ℝ) ^ b := by positivity
  have hpc : (0 : ℝ) < (p : ℝ) ^ c := by positivity
  have e1 : ((p : ℝ) ^ b)⁻¹ * N * (((p : ℝ) ^ c)⁻¹ * N) = N ^ 2 * (((p : ℝ) ^ b)⁻¹ * ((p : ℝ) ^ c)⁻¹) := by ring
  have e2 : (p : ℝ) ^ a * η * N ^ 2 = N ^ 2 * ((p : ℝ) ^ a * η) := by ring
  rw [e1, e2]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [← mul_inv, ← one_div, lt_div_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^b * (p:ℝ)^c)]
  have : (p : ℝ) ^ (a + b + c) = (p : ℝ) ^ a * ((p : ℝ) ^ b * (p : ℝ) ^ c) := by
    rw [pow_add, pow_add]; ring
  rw [this] at hη
  calc (p : ℝ) ^ a * η * ((p : ℝ) ^ b * (p : ℝ) ^ c) = η * ((p : ℝ) ^ a * ((p : ℝ) ^ b * (p : ℝ) ^ c)) := by ring
    _ < 1 := hη

lemma exists_pair_not_mem {α : Type*} [DecidableEq α] (Y₁ Y₂ : Finset α) (B : Finset (α × α))
    (h : B.card < Y₁.card * Y₂.card) : ∃ z ∈ Y₁, ∃ w ∈ Y₂, (z, w) ∉ B := by
  by_contra hcon
  push Not at hcon
  have : Y₁ ×ˢ Y₂ ⊆ B := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    exact hcon q.1 h1 q.2 h2
  have := Finset.card_le_card this
  rw [Finset.card_product] at this
  omega

/-- Slicing a form on `A` at the coordinate `d` gives a form on `A.erase d`. -/
lemma isFormOn_slice_piecewise {A : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p A f) (d : ι)
    (u : ∀ i, G i) : IsFormOn p (A.erase d) (fun w => f (({d} : Finset ι).piecewise u w)) := by
  refine ⟨fun w w' h => hf.1 _ _ fun i hi => ?_, fun i hi w a b => ?_⟩
  · by_cases hid : i = d
    · subst hid; simp
    · have : i ∉ ({d} : Finset ι) := by simpa using hid
      simp only [Finset.piecewise_eq_of_notMem _ _ _ this]
      exact h i (Finset.mem_erase.2 ⟨hid, hi⟩)
  · have hid : i ∉ ({d} : Finset ι) := by simpa using (Finset.mem_erase.1 hi).1
    simp only [← Finset.update_piecewise_of_notMem ({d} : Finset ι) u w hid]
    exact hf.2 i (Finset.mem_erase.1 hi).2 _ a b

lemma piecewise_singleton_eq (d : ι) (u w : ∀ i, G i) :
    ({d} : Finset ι).piecewise u w = Function.update w d (u d) := by
  funext i
  by_cases h : i = d
  · subst h; simp
  · have : i ∉ ({d} : Finset ι) := by simpa using h
    simp [Finset.piecewise_eq_of_notMem _ _ _ this, Function.update_of_ne h]

open Classical in
/-- The slices `ρ_{z_k}` are `η^{1/4}`-quasirandom with respect to `V_{z_k}` for all but at most `p^{r+s}√η|G|` points
`u` ([Mil26] L623-L624, with the union over the `p^r` nonzero combinations of the components of `ρ`). -/
lemma bad_slice_count {A : Finset ι} {d cc : ι} (hcc : cc ∈ A) (hne : cc ≠ d)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p A (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η ρ β) :
    ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (({d} : Finset ι).piecewise u w))
          (β.slice {d} u)).card : ℝ) ≤
      (p : ℝ) ^ (r + s) * Real.sqrt η * (Fintype.card (∀ i, G i) : ℝ) := by
  set T : Finset (Fin r → ZMod p) := Finset.univ.filter (fun μ => μ ≠ 0) with hT
  have hIJ : (A ∩ ({d} : Finset ι)ᶜ).Nonempty := ⟨cc, by simp [hcc, hne]⟩
  have hsub : (Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (({d} : Finset ι).piecewise u w))
          (β.slice {d} u)) ⊆
      T.biUnion (fun μ => Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (({d} : Finset ι).piecewise u w)) (β.slice {d} u)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsQuasirandomMapWrt, not_forall] at hu
    obtain ⟨μ, hμ, hbad⟩ := hu
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨μ, by simpa [hT] using hμ, hbad⟩
  have hTc : (T.card : ℝ) ≤ (p : ℝ) ^ r := by
    have h1 : T.card ≤ Fintype.card (Fin r → ZMod p) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin r → ZMod p) = p ^ r := by simp [ZMod.card]
    have : T.card ≤ p ^ r := h1.trans h2.le
    exact_mod_cast this
  have hterm : ∀ μ ∈ T, ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (({d} : Finset ι).piecewise u w)) (β.slice {d} u)).card : ℝ) ≤
      Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i) := by
    intro μ hμ
    have hμ' : μ ≠ 0 := (Finset.mem_filter.1 hμ).2
    have hα : IsFormOn p A (fun x => ∑ l, μ l * ρ l x) :=
      Rank.isFormOn_sum _ _ (fun l _ => Rank.isFormOn_const_mul (hρ l) (μ l))
    exact quasirandomrest hα β (hqr μ hμ') {d} hIJ
  calc ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l w => ρ l (({d} : Finset ι).piecewise u w))
          (β.slice {d} u)).card : ℝ)
      ≤ ((T.biUnion (fun μ => Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (({d} : Finset ι).piecewise u w)) (β.slice {d} u))).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ∑ μ ∈ T, ((Finset.univ.filter fun u : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ))
          (fun w => (fun x => ∑ l, μ l * ρ l x) (({d} : Finset ι).piecewise u w)) (β.slice {d} u)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _μ ∈ T, Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i) := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ r * (Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i)) :=
        mul_le_mul_of_nonneg_right hTc (by positivity)
    _ = (p : ℝ) ^ (r + s) * Real.sqrt η * (Fintype.card (∀ i, G i) : ℝ) := by rw [pow_add]; ring

open Classical in
/-- The variety `V' = V^{([k]∖{d})}` contains at least `p^{-|A| s}|G|` points. -/
lemma exists_W_ball {A : Finset ι} {β : MixedLinearMap p G s} (hβ : ∀ j, β.supp j ⊆ A)
    (hβc : ∀ j, β.supp j = ∅ → ∀ x, β.comp j x = 0) (d : ι) :
    ∃ Y : Finset (∀ i, G i), ((p : ℝ) ^ (A.card * s))⁻¹ * (Fintype.card (∀ i, G i) : ℝ) ≤ Y.card ∧
      ∀ y ∈ Y, ∀ j, d ∉ β.supp j → β.comp j y = 0 := by
  let ρ₀ : Fin 0 → (∀ i, G i) → ZMod p := fun l => l.elim0
  have hρ₀ : ∀ l, IsFormOn p A (ρ₀ l) := fun l => l.elim0
  have h0 : (0 : ∀ i, G i) ∈ connLayer ρ₀ (dropCoord β d) (fun l => l.elim0) := by
    refine ⟨fun l => l.elim0, fun j => ?_⟩
    simp only [dropCoord]
    split_ifs
    · rfl
    · exact comp_zero_eq_zero β hβc j
  obtain ⟨Y, hY1, hY2⟩ := ball_exists hρ₀ (dropCoord_supp_subset β d hβ) h0
  refine ⟨Y, by simpa using hY1, fun y hy j hj => ?_⟩
  have := (hY2 y hy).1.2 j
  simpa [dropCoord, hj] using this

end Layer

end RestrictedAPInverse.Mil26E
