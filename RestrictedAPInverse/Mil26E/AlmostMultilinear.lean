module

public import RestrictedAPInverse.Mil26E.TrivialLinExt
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §3: maps that are almost multilinear in each direction (`almost-multilinear-maps`)

Source passage `almost-multilinear-maps` (arXiv:2609.33733v2/multihom2.tex L830-L838): `almost_multilinear_maps` (the
version with a prescribed set `R` of respected directional additive triples; the "moreover" clause of the source, that
`A'` depends only on the respected triples, is built in) and `almost_multilinear_maps_of_map` (the printed form, for a
map `φ`).

Route: for each direction `d` and each good base point `a` (all but `ε|G_{[k]∖{d}}|` of them) the slice
`V_a = {t ∈ G_d : (a, t) ∈ V}` is a subgroup of `G_d` of index at most `p^r` (`fibSliceHom`, `card_le_card_ker`), the
respected triples of the slice are `≥ (1 - ε p^{2r})|V_a|²` pairs of `V_a`, and `slice_core` (the application of the
`triviallinearextension` argument to `V_a`) gives a set `S_a ⊆ V_a` of size `≥ (1 - √(ε p^{2r}))|V_a|` on which `φ` is
additive. `A'` is the set of points of `V` that are in `S` for every direction (`failing_card` counts the failures).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section SliceCore

variable {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T]

open Classical in
/-- `almost-multilinear-maps` for one slice: `U ≤ T` a subgroup with `|T| ≤ M |U|`, `R` a relation on `T`
contained in `U`, with `≥ (1 - ε)|T|²` related pairs; there is `S ⊆ U`, `|S| ≥ (1 - √(ε M²))|U|`, depending only on `R`,
such that every `φ` respecting `R` is additive on `S`. -/
lemma slice_core (U : AddSubgroup T) (M ε : ℝ) (hε : 0 < ε) (hM : (Fintype.card T : ℝ) ≤ M * Nat.card U)
    (hεM : ε * M ^ 2 < 1 / 64) (R : T → T → Prop)
    (hRU : ∀ x y, R x y → x ∈ U ∧ y ∈ U ∧ x + y ∈ U)
    (hcount : (1 - ε) * (Fintype.card T : ℝ) ^ 2 ≤ (univ.filter fun q : T × T => R q.1 q.2).card) :
    ∃ S : Finset T, (∀ s ∈ S, s ∈ U ∧ ∃ y, R s y) ∧
      (1 - Real.sqrt (ε * M ^ 2)) * (Nat.card U : ℝ) ≤ S.card ∧
      ∀ (H : Type) [AddCommGroup H] (φ : T → H), (∀ x y, R x y → φ x + φ y = φ (x + y)) →
        ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S → φ s + φ t = φ (s + t) := by
  have hε' : 0 < ε * M ^ 2 := by
    rcases eq_or_ne M 0 with h | h
    · exfalso
      have hN : (0 : ℝ) < Fintype.card T := by
        have : 0 < Fintype.card T := Fintype.card_pos
        exact_mod_cast this
      rw [h] at hM; simp at hM
    · positivity
  set ε' := ε * M ^ 2 with hε'def
  let P' : Finset (U × U) := univ.filter fun q => R q.1.1 q.2.1
  have hcardU : (Nat.card U : ℝ) = (Fintype.card U : ℝ) := by rw [Nat.card_eq_fintype_card]
  have hTU : (Fintype.card U : ℝ) ≤ Fintype.card T := by
    exact_mod_cast (Fintype.card_subtype_le (fun x : T => x ∈ U))
  have hP'card : ((univ.filter fun q : T × T => R q.1 q.2).card : ℝ) = P'.card := by
    have : (univ.filter fun q : T × T => R q.1 q.2).card = P'.card := by
      refine Finset.card_bij (fun q hq => ?_) ?_ ?_ ?_
      · have := (Finset.mem_filter.1 hq).2
        exact (⟨q.1, (hRU _ _ this).1⟩, ⟨q.2, (hRU _ _ this).2.1⟩)
      · intro q hq
        simpa [P'] using (Finset.mem_filter.1 hq).2
      · intro a ha b hb h
        have := congrArg (fun z : U × U => ((z.1 : T), (z.2 : T))) h
        simpa using this
      · intro b hb
        have hb' : R b.1.1 b.2.1 := by simpa [P'] using hb
        exact ⟨(b.1.1, b.2.1), by simpa using hb', rfl⟩
    exact_mod_cast this
  have hcardT : (Fintype.card T : ℝ) ^ 2 ≤ M ^ 2 * (Fintype.card U : ℝ) ^ 2 := by
    rw [← hcardU] at hTU ⊢
    have h0 : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
    nlinarith
  have hP' : (1 - ε') * (Fintype.card U : ℝ) ^ 2 ≤ P'.card := by
    rw [← hP'card]
    have h1 : (Fintype.card U : ℝ) ^ 2 ≤ (Fintype.card T : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
      nlinarith
    nlinarith
  have hρ8 : Real.sqrt ε' < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  have hS := card_goodRows P' ε' hε' hP'
  set S' := goodRows P' (Real.sqrt ε') with hS'
  refine ⟨S'.image (fun x : U => (x : T)), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨x.2, ?_⟩
    have hsub := goodRows_subset P' (univ.filter fun x : U => ∃ y : U, (x, y) ∈ P') (Real.sqrt ε')
      (by linarith) (fun q hq => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q.2, hq⟩) hx
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hsub).2
    exact ⟨y.1, by simpa [P'] using hy⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcardU]
    exact hS
  · intro H _ φ hφ s hs t ht hst
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨z, hz, hzxy⟩ := Finset.mem_image.1 hst
    have hφ' : ∀ q ∈ P', (fun u : U => φ u) q.1 + (fun u : U => φ u) q.2 =
        (fun u : U => φ u) (q.1 + q.2) := by
      intro q hq
      have := hφ q.1.1 q.2.1 (by simpa [P'] using hq)
      simpa using this
    obtain ⟨α, hα, _⟩ := exists_unique_additive P' (Real.sqrt ε') (Real.sqrt_nonneg _) hρ8 hS
      (fun u : U => φ u) hφ'
    have hz' : z = x + y := Subtype.val_injective (by simpa using hzxy)
    have := hα x hx
    have := hα y hy
    have := hα z hz
    simp only at *
    have e : α z = α x + α y := by rw [hz']; exact map_add α x y
    rw [hα x hx, hα y hy, hα z hz] at e
    simpa [hz'] using e.symm

end SliceCore

section Fiber

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

open Classical

/-- The fibre of `V` over the base point `a` in direction `d`: the points of `V` that agree with `a` off `d`. -/
def fibV (V : Set (∀ i, G i)) (d : ι) (a : ∀ i, G i) : Finset (∀ i, G i) :=
  univ.filter fun x => x ∈ V ∧ Function.update x d 0 = a

lemma eq_update_of_fib (d : ι) (x : ∀ i, G i) : x = Function.update (Function.update x d 0) d (x d) := by
  rw [Function.update_idem, Function.update_eq_self]

lemma card_reps_mul_le (d : ι) :
    (univ.filter fun a : ∀ i, G i => a d = 0).card * Fintype.card (G d) ≤ Fintype.card (∀ i, G i) := by
  have hprod : ((univ.filter fun a : ∀ i, G i => a d = 0) ×ˢ (univ : Finset (G d))).card =
      (univ.filter fun a : ∀ i, G i => a d = 0).card * Fintype.card (G d) := by
    rw [Finset.card_product, Finset.card_univ]
  rw [← hprod, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun q => Function.update q.1 d q.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  rintro ⟨a, t⟩ ha ⟨a', t'⟩ ha' h
  simp only [Finset.coe_product, Set.mem_prod, mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
  simp only at h
  have e1 : t = t' := by
    have := congrFun h d; simpa using this
  have e2 : a = a' := by
    have h1 : a = Function.update a d 0 := by rw [← ha.1]; exact (Function.update_eq_self d a).symm
    have h2 : a' = Function.update a' d 0 := by rw [← ha'.1]; exact (Function.update_eq_self d a').symm
    rw [h1, h2]
    have := congrArg (fun z => Function.update z d 0) h
    simpa using this
  rw [e1, e2]

/-- Counting the points of `V` that fail in direction `d`: either their base point is bad (at most `ε|G|` such points)
or their `d`-coordinate lies outside the slice set `Sset a` (at most `ρ|V|` such points). -/
lemma failing_card (V : Set (∀ i, G i)) (d : ι) (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ)
    (Bad : Finset (∀ i, G i)) (hBadsub : ∀ a ∈ Bad, a d = 0)
    (hBad : (Bad.card : ℝ) ≤ ε * (univ.filter fun a : ∀ i, G i => a d = 0).card)
    (Sset : (∀ i, G i) → Finset (G d))
    (hS : ∀ a, a d = 0 → a ∉ Bad → (fibV V d a).Nonempty →
      (∀ t ∈ Sset a, Function.update a d t ∈ V) ∧ (1 - ρ) * ((fibV V d a).card : ℝ) ≤ (Sset a).card) :
    ((univ.filter fun x : ∀ i, G i => x ∈ V ∧
        ¬ (Function.update x d 0 ∉ Bad ∧ x d ∈ Sset (Function.update x d 0))).card : ℝ) ≤
      ε * Fintype.card (∀ i, G i) + ρ * (univ.filter fun x : ∀ i, G i => x ∈ V).card := by
  set reps : Finset (∀ i, G i) := univ.filter fun a => a d = 0 with hreps
  set F : Finset (∀ i, G i) := univ.filter fun x => x ∈ V ∧
    ¬ (Function.update x d 0 ∉ Bad ∧ x d ∈ Sset (Function.update x d 0)) with hF
  have hmapF : ∀ x ∈ F, Function.update x d 0 ∈ reps := fun x _ => by simp [hreps]
  have hsumF : F.card = ∑ a ∈ reps, (F.filter fun x => Function.update x d 0 = a).card :=
    Finset.card_eq_sum_card_fiberwise hmapF
  have hVc : (univ.filter fun x : ∀ i, G i => x ∈ V).card = ∑ a ∈ reps, (fibV V d a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Function.update x d 0) (t := reps)
      (fun x _ => by simp [hreps])]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold fibV
    congr 1
    ext x; simp
  have hper : ∀ a ∈ reps, ((F.filter fun x => Function.update x d 0 = a).card : ℝ) ≤
      (if a ∈ Bad then (Fintype.card (G d) : ℝ) else 0) + ρ * (fibV V d a).card := by
    intro a ha
    have had : a d = 0 := (Finset.mem_filter.1 ha).2
    have hfibnn : (0 : ℝ) ≤ ρ * (fibV V d a).card := by positivity
    by_cases haB : a ∈ Bad
    · simp only [haB, ↓reduceIte]
      have : (F.filter fun x => Function.update x d 0 = a).card ≤ Fintype.card (G d) := by
        refine Finset.card_le_card_of_injOn (fun x => x d) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro x hx x' hx' h
        simp only [mem_coe, Finset.mem_filter] at hx hx'
        simp only at h
        rw [eq_update_of_fib d x, eq_update_of_fib d x', hx.2, hx'.2, h]
      have : ((F.filter fun x => Function.update x d 0 = a).card : ℝ) ≤ Fintype.card (G d) := by
        exact_mod_cast this
      linarith
    · simp only [haB, ↓reduceIte]
      by_cases hne : (fibV V d a).Nonempty
      · obtain ⟨hS1, hS2⟩ := hS a had haB hne
        have hsub : (F.filter fun x => Function.update x d 0 = a) ⊆
            (fibV V d a).filter fun x => x d ∉ Sset a := by
          intro x hx
          simp only [Finset.mem_filter, hF, Finset.mem_univ, true_and] at hx
          simp only [fibV, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨⟨hxV, hxn⟩, hxa⟩ := hx
          refine ⟨⟨hxV, hxa⟩, ?_⟩
          rw [hxa] at hxn
          intro hmem
          exact hxn ⟨haB, hmem⟩
        have hle : (Sset a).card ≤ ((fibV V d a).filter fun x => x d ∈ Sset a).card := by
          refine Finset.card_le_card_of_injOn (fun t => Function.update a d t) ?_ ?_
          · intro t ht
            simp only [fibV, mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨hS1 t ht, ?_⟩, by simpa using ht⟩
            rw [Function.update_idem, ← had, Function.update_eq_self]
          · intro t _ t' _ h
            have := congrFun h d; simpa using this
        have hc := Finset.card_filter_add_card_filter_not (s := fibV V d a) (fun x => x d ∈ Sset a)
        have hc' : (((fibV V d a).filter fun x => x d ∈ Sset a).card : ℝ) +
            (((fibV V d a).filter fun x => x d ∉ Sset a).card : ℝ) = (fibV V d a).card := by
          exact_mod_cast hc
        have h1 : ((F.filter fun x => Function.update x d 0 = a).card : ℝ) ≤
            (((fibV V d a).filter fun x => x d ∉ Sset a).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        have h2 : ((Sset a).card : ℝ) ≤ (((fibV V d a).filter fun x => x d ∈ Sset a).card : ℝ) := by
          exact_mod_cast hle
        linarith
      · have : (F.filter fun x => Function.update x d 0 = a) = ∅ := by
          ext x
          simp only [Finset.mem_filter, hF, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hxV, _⟩, hxa⟩
          exact hne ⟨x, by simp [fibV, hxV, hxa]⟩
        rw [this]; simp; linarith
  have hsum : (F.card : ℝ) ≤ ∑ a ∈ reps, ((if a ∈ Bad then (Fintype.card (G d) : ℝ) else 0) +
      ρ * (fibV V d a).card) := by
    rw [hsumF]; push_cast
    exact Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hBsum : ∑ a ∈ reps, (if a ∈ Bad then (Fintype.card (G d) : ℝ) else 0) =
      (Bad.card : ℝ) * Fintype.card (G d) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : reps.filter (fun a => a ∈ Bad) = Bad := by
      ext a; simp only [hreps, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hBadsub a h, h⟩⟩
    rw [this]
  rw [hBsum] at hsum
  have hVc' : ((univ.filter fun x : ∀ i, G i => x ∈ V).card : ℝ) = ∑ a ∈ reps, ((fibV V d a).card : ℝ) := by
    exact_mod_cast hVc
  rw [← hVc'] at hsum
  have hr := card_reps_mul_le (G := G) d
  have hr' : ((reps.card : ℝ)) * Fintype.card (G d) ≤ Fintype.card (∀ i, G i) := by exact_mod_cast hr
  have hNd : (0 : ℝ) ≤ Fintype.card (G d) := Nat.cast_nonneg _
  have : (Bad.card : ℝ) * Fintype.card (G d) ≤ ε * Fintype.card (∀ i, G i) := by
    calc (Bad.card : ℝ) * Fintype.card (G d) ≤ (ε * reps.card) * Fintype.card (G d) :=
          mul_le_mul_of_nonneg_right hBad hNd
      _ = ε * ((reps.card : ℝ) * Fintype.card (G d)) := by ring
      _ ≤ ε * Fintype.card (∀ i, G i) := mul_le_mul_of_nonneg_left hr' hε
  linarith

end Fiber

section SliceGroup

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- The additive map whose kernel is the slice `V_a ⊆ G_d` of the variety `{β = 0}` at the base point `a`. -/
def fibSliceHom (β : MixedLinearMap p G r) (d : ι) (a : ∀ i, G i) : G d →+ (Fin r → ZMod p) where
  toFun t := fun j => if d ∈ β.supp j then β.comp j (Function.update a d t) else 0
  map_zero' := by
    funext j
    by_cases h : d ∈ β.supp j
    · simp [h, (β.isFormOn j).map_update_zero h a]
    · simp [h]
  map_add' s t := by
    funext j
    by_cases h : d ∈ β.supp j
    · simp [h, (β.isFormOn j).2 d h a s t]
    · simp [h]

lemma mem_ker_fibSliceHom (β : MixedLinearMap p G r) (d : ι) (a : ∀ i, G i) (ha : a ∈ β.subZeroSet {d}ᶜ)
    (t : G d) : t ∈ (fibSliceHom β d a).ker ↔ Function.update a d t ∈ β.zeroSet := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h j
    by_cases hj : d ∈ β.supp j
    · have := congrFun h j
      simpa [fibSliceHom, hj] using this
    · have hs : β.supp j ⊆ {d}ᶜ := fun i hi => by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        rintro rfl; exact hj hi
      have h1 : β.comp j (Function.update a d t) = β.comp j a :=
        (β.isFormOn j).1 _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) _ _
      rw [h1]; exact ha j hs
  · intro h
    funext j
    by_cases hj : d ∈ β.supp j
    · simpa [fibSliceHom, hj] using h j
    · simp [fibSliceHom, hj]

/-- A slice `V_a ⊆ G_d` of a codimension-`r` variety has index at most `p^r` in `G_d`. -/
lemma card_le_card_ker (β : MixedLinearMap p G r) (d : ι) (a : ∀ i, G i) :
    (Fintype.card (G d) : ℝ) ≤ (p : ℝ) ^ r * (Nat.card (fibSliceHom β d a).ker : ℝ) := by
  have h1 := AddSubgroup.card_mul_index (fibSliceHom β d a).ker
  rw [AddSubgroup.index_ker] at h1
  have h2 : Nat.card (fibSliceHom β d a).range ≤ p ^ r := by
    calc Nat.card (fibSliceHom β d a).range ≤ Nat.card (Fin r → ZMod p) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = p ^ r := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have h3 : Nat.card (G d) ≤ p ^ r * Nat.card (fibSliceHom β d a).ker := by
    rw [← h1]; exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ h2)
  rw [Nat.card_eq_fintype_card] at h3
  exact_mod_cast h3

open Classical in
lemma update_zero_mem_subZeroSet (β : MixedLinearMap p G r) (d : ι) {x : ∀ i, G i} (hx : x ∈ β.zeroSet) :
    Function.update x d 0 ∈ β.subZeroSet {d}ᶜ := by
  intro j hj
  have h1 : β.comp j (Function.update x d 0) = β.comp j x :=
    (β.isFormOn j).1 _ _ fun i hi => Function.update_of_ne (by
      rintro rfl; have := hj hi; simp at this) _ _
  rw [h1]; exact hx j

open Classical in
lemma card_ker_eq_card_fib (β : MixedLinearMap p G r) (d : ι) (a : ∀ i, G i) (had : a d = 0)
    (ha : a ∈ β.subZeroSet {d}ᶜ) :
    Nat.card (fibSliceHom β d a).ker = (fibV β.zeroSet d a).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun t _ => Function.update a d t) ?_ ?_ ?_
  · intro t ht
    have := (mem_ker_fibSliceHom β d a ha t).1 (by simpa using ht)
    simp only [fibV, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨this, by rw [Function.update_idem, ← had, Function.update_eq_self]⟩
  · intro t _ t' _ h
    have := congrFun h d; simpa using this
  · intro x hx
    simp only [fibV, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x d, ?_, ?_⟩
    · have hxa : Function.update a d (x d) = x := by
        rw [← hx.2, Function.update_idem, Function.update_eq_self]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_ker_fibSliceHom β d a ha _).2 (by rw [hxa]; exact hx.1)
    · rw [← hx.2, Function.update_idem, Function.update_eq_self]

open Classical in
/-- The slice set `S_a` of `almost-multilinear-maps` at one good base point. -/
lemma slice_choice (β : MixedLinearMap p G r) (d : ι) (a : ∀ i, G i) (ε : ℝ) (hε : 0 < ε)
    (hεM : ε * ((p : ℝ) ^ r) ^ 2 < 1 / 64) (A : Finset (∀ i, G i)) (hA : ∀ x ∈ A, x ∈ β.zeroSet)
    (R : (d : ι) → (∀ i, G i) → G d → G d → Prop)
    (hR : ∀ d a x y, R d a x y → Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧
      Function.update a d (x + y) ∈ A)
    (had : a d = 0) (ha : a ∈ β.subZeroSet {d}ᶜ)
    (hgood : (1 - ε) * (Fintype.card (G d) : ℝ) ^ 2 ≤
      (Finset.univ.filter fun q : G d × G d => R d a q.1 q.2).card) :
    ∃ S : Finset (G d), (∀ s ∈ S, Function.update a d s ∈ A) ∧
      (∀ s ∈ S, Function.update a d s ∈ β.zeroSet) ∧
      (1 - Real.sqrt (ε * ((p : ℝ) ^ r) ^ 2)) * ((fibV β.zeroSet d a).card : ℝ) ≤ S.card ∧
      ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
        (∀ x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
          φ (Function.update a d (x + y))) →
        ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S →
          φ (Function.update a d s) + φ (Function.update a d t) = φ (Function.update a d (s + t)) := by
  have hker : ∀ t, t ∈ (fibSliceHom β d a).ker ↔ Function.update a d t ∈ β.zeroSet :=
    mem_ker_fibSliceHom β d a ha
  obtain ⟨S, hS1, hS2, hS3⟩ := slice_core (fibSliceHom β d a).ker ((p : ℝ) ^ r) ε hε
    (card_le_card_ker β d a) hεM (fun x y => R d a x y)
    (fun x y h => by
      obtain ⟨h1, h2, h3⟩ := hR d a x y h
      exact ⟨(hker x).2 (hA _ h1), (hker y).2 (hA _ h2), (hker _).2 (hA _ h3)⟩) hgood
  refine ⟨S, fun s hs => (hR d a s _ (hS1 s hs).2.choose_spec).1, fun s hs => (hker s).1 (hS1 s hs).1, ?_, ?_⟩
  · rw [← card_ker_eq_card_fib β d a had ha]; exact hS2
  · intro H _ φ hφ s hs t ht hst
    exact hS3 H (fun u => φ (Function.update a d u)) hφ s hs t ht hst

end SliceGroup

section Main

/-- The real-number bookkeeping of `almost_multilinear_maps`: with `ε ≤ p^{-(2k+7)(r+1)}`, `ε p^{2r} < 1/64`,
`ε p^{kr} ≤ ε^{1/4}` and `√(ε p^{2r}) ≤ ε^{1/4}`. -/
lemma almost_ml_arith (k r : ℕ) (q ε : ℝ) (hq : 2 ≤ q) (hε : 0 < ε)
    (hεq : ε ≤ (q ^ ((2 * k + 7) * (r + 1)))⁻¹) :
    ε * (q ^ r) ^ 2 < 1 / 64 ∧ ε * q ^ (k * r) ≤ ε ^ (1 / 4 : ℝ) ∧
      Real.sqrt (ε * (q ^ r) ^ 2) ≤ ε ^ (1 / 4 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  set N := (2 * k + 7) * (r + 1) with hN
  set u := ε ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hε _
  have hu4 : u ^ 4 = ε := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hεN : ε * q ^ N ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hεq (pow_nonneg hq0.le N)
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have hu1 : u ≤ 1 := by
    have : u ^ 4 ≤ 1 := by
      rw [hu4]
      calc ε = ε * 1 := (mul_one ε).symm
        _ ≤ ε * q ^ N := mul_le_mul_of_nonneg_left (one_le_pow₀ hq1) hε.le
        _ ≤ 1 := hεN
    exact (pow_le_one_iff_of_nonneg hu0.le (by norm_num)).1 this
  have hpow : ∀ m : ℕ, m ≤ N → q ^ m ≤ q ^ N := fun m hm => pow_le_pow_right₀ hq1 hm
  have h1 : u * q ^ r ≤ 1 := by
    have : (u * q ^ r) ^ 4 ≤ 1 := by
      calc (u * q ^ r) ^ 4 = ε * q ^ (4 * r) := by rw [mul_pow, hu4, ← pow_mul]; ring_nf
        _ ≤ ε * q ^ N := mul_le_mul_of_nonneg_left (hpow _ (by rw [hN]; nlinarith)) hε.le
        _ ≤ 1 := hεN
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 this
  have h2 : u ^ 3 * q ^ (k * r) ≤ 1 := by
    have : (u ^ 3 * q ^ (k * r)) ^ 4 ≤ 1 := by
      calc (u ^ 3 * q ^ (k * r)) ^ 4 = ε ^ 3 * q ^ (4 * (k * r)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, show 3 * 4 = 4 * 3 from rfl, pow_mul, hu4]
            ring_nf
        _ ≤ ε ^ 3 * q ^ (3 * N) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by rw [hN]; nlinarith)) (by positivity)
        _ = (ε * q ^ N) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm N 3]
        _ ≤ 1 := pow_le_one₀ (by positivity) hεN
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 this
  refine ⟨?_, ?_, ?_⟩
  · have h7 : q ^ (2 * r) * q ^ 7 ≤ q ^ N := by
      rw [← pow_add]; exact hpow _ (by rw [hN]; nlinarith)
    have h128 : (128 : ℝ) ≤ q ^ 7 := by
      calc (128 : ℝ) = 2 ^ 7 := by norm_num
        _ ≤ q ^ 7 := pow_le_pow_left₀ (by norm_num) hq 7
    have : ε * q ^ (2 * r) * 128 ≤ 1 := by
      calc ε * q ^ (2 * r) * 128 ≤ ε * q ^ (2 * r) * q ^ 7 :=
            mul_le_mul_of_nonneg_left h128 (by positivity)
        _ = ε * (q ^ (2 * r) * q ^ 7) := by ring
        _ ≤ ε * q ^ N := mul_le_mul_of_nonneg_left h7 hε.le
        _ ≤ 1 := hεN
    have e : (q ^ r) ^ 2 = q ^ (2 * r) := by rw [← pow_mul, mul_comm]
    rw [e]; linarith
  · calc ε * q ^ (k * r) = u * (u ^ 3 * q ^ (k * r)) := by rw [← hu4]; ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left h2 hu0.le
      _ = u := mul_one u
  · rw [Real.sqrt_le_iff]
    refine ⟨hu0.le, ?_⟩
    calc ε * (q ^ r) ^ 2 = u ^ 2 * (u * q ^ r) ^ 2 := by rw [← hu4]; ring
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h1) (by positivity)
      _ = u ^ 2 := mul_one _

open Classical in
/-- **`almost-multilinear-maps`** ([Mil26] L830-L838), with the set of respected directional additive triples
given as a relation `R`: there are `C₁ ∈ ℕ` and `C, a > 0` (depending only on `k`, the number of coordinates) such that,
for every prime `p`, finite `F_p`-vector spaces `G_0, …, G_{k-1}`, homogeneous mixed-linear map `β` of codimension `r`
(variety `V = {β = 0}`), `0 < ε ≤ p^{-C₁(r+1)}` and `A ⊆ V`, the following holds. Let `R d a x y` ("the direction-`d`
triple `(a_{-d}, x), (a_{-d}, y), (a_{-d}, x + y)` is respected") imply that the three points lie in `A`, and suppose that
for each `d`, all but `ε|G_{[k]∖{d}}|` of the base points `a ∈ V^{([k]∖{d})}` (`a_d = 0`) have at least
`(1 - ε)|G_d|²` related pairs `(x, y)`. Then there is `A' ⊆ A`, `|A'| ≥ (1 - C ε^a)|V|`, such that every map `φ` that
respects all related triples is multilinear on `A'`. `A'` depends only on `R` ("the set `A'` depends only on the
respected triples", L833-L834), and not on `φ` or its codomain.

Readings (statement deviations): `k ≥ 1` (the directions `d ∈ [k]` exist; for `k = 0` the statement is false);
`O(ε^{Ω(1)})` is `C ε^a`; "respects all but `ε|G_d|²` additive triples in `A_a`" is read as "at most `ε|G_d|²` pairs
`(x, y) ∈ G_d²` fail to give a respected triple inside `A_a`" (a pair whose triple is not inside `A` counts as not
respected: with the literal reading, counting only triples inside `A_a`, the lemma is false for `A = ∅`);
`ε ≤ p^{-C₁(r+1)}` is `ε ≤ (p^{C₁(r+1)})⁻¹`; the carriers are `Type`. -/
theorem almost_multilinear_maps (k : ℕ) (hk : 0 < k) :
    ∃ C₁ : ℕ, ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε → ε ≤ ((p : ℝ) ^ (C₁ * (r + 1)))⁻¹ →
        ∀ A : Finset (∀ i, G i), (∀ x ∈ A, x ∈ β.zeroSet) →
        ∀ R : (d : Fin k) → (∀ i, G i) → G d → G d → Prop,
          (∀ d a x y, R d a x y → Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧
            Function.update a d (x + y) ∈ A) →
          (∀ d : Fin k, ((Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧
              ((Finset.univ.filter fun q : G d × G d => R d a q.1 q.2).card : ℝ) <
                (1 - ε) * (Fintype.card (G d) : ℝ) ^ 2).card : ℝ) ≤
            ε * (Finset.univ.filter fun a : ∀ i, G i => a d = 0).card) →
          ∃ A' : Finset (∀ i, G i), A' ⊆ A ∧
            (1 - C * ε ^ a) * ((Finset.univ.filter fun x : ∀ i, G i => x ∈ β.zeroSet).card : ℝ) ≤ A'.card ∧
            ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
              (∀ d a x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
                φ (Function.update a d (x + y))) →
              IsMultilinearOn (A' : Set (∀ i, G i)) φ := by
  refine ⟨2 * k + 7, 2 * k, 1 / 4, by positivity, by norm_num, ?_⟩
  intro p _ G _ _ _ r β hβ ε hε hεp A hA R hR hcount
  have hq2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨ha1, ha2, ha3⟩ := almost_ml_arith k r (p : ℝ) ε hq2 hε hεp
  set V : Set (∀ i, G i) := β.zeroSet with hV
  set ε' := ε * ((p : ℝ) ^ r) ^ 2 with hε'
  set ρ := Real.sqrt ε' with hρ
  let Bad : Fin k → Finset (∀ i, G i) := fun d =>
    Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧
      ((Finset.univ.filter fun q : G d × G d => R d a q.1 q.2).card : ℝ) <
        (1 - ε) * (Fintype.card (G d) : ℝ) ^ 2
  have key : ∀ (d : Fin k) (a : ∀ i, G i), ∃ S : Finset (G d),
      (a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧ a ∉ Bad d) →
      ((∀ s ∈ S, Function.update a d s ∈ A) ∧ (∀ s ∈ S, Function.update a d s ∈ β.zeroSet) ∧
      (1 - ρ) * ((fibV V d a).card : ℝ) ≤ S.card ∧
      ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
        (∀ x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
          φ (Function.update a d (x + y))) →
        ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S →
          φ (Function.update a d s) + φ (Function.update a d t) = φ (Function.update a d (s + t))) := by
    intro d a
    by_cases h : a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧ a ∉ Bad d
    · obtain ⟨h1, h2, h3⟩ := h
      have hgood : (1 - ε) * (Fintype.card (G d) : ℝ) ^ 2 ≤
          (Finset.univ.filter fun q : G d × G d => R d a q.1 q.2).card := by
        by_contra hlt
        exact h3 (by simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2, not_le.1 hlt⟩)
      obtain ⟨S, hS⟩ := slice_choice β d a ε hε ha1 A hA R hR h1 h2 hgood
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose Sset hSset using key
  let A' : Finset (∀ i, G i) := Finset.univ.filter fun x =>
    x ∈ V ∧ ∀ d, Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0)
  have hmemA' : ∀ x, x ∈ A' ↔ x ∈ V ∧ ∀ d, Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0) := by
    intro x; simp [A']
  have hbase : ∀ (x : ∀ i, G i) (d : Fin k), x ∈ V → Function.update x d 0 ∉ Bad d →
      ((Function.update x d 0) d = 0 ∧ Function.update x d 0 ∈ β.subZeroSet {d}ᶜ ∧
        Function.update x d 0 ∉ Bad d) := fun x d hx hb =>
    ⟨by simp, update_zero_mem_subZeroSet β d hx, hb⟩
  refine ⟨A', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxV, hxd⟩ := (hmemA' x).1 hx
    let d : Fin k := ⟨0, hk⟩
    obtain ⟨hb, hs⟩ := hxd d
    have := (hSset d _ (hbase x d hxV hb)).1 _ hs
    rwa [Function.update_idem, Function.update_eq_self] at this
  · set Vc : ℝ := ((Finset.univ.filter fun x : ∀ i, G i => x ∈ V).card : ℝ) with hVc
    set F : Fin k → Finset (∀ i, G i) := fun d => Finset.univ.filter fun x : ∀ i, G i => x ∈ V ∧
      ¬ (Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0)) with hFdef
    have hF : ∀ d, ((F d).card : ℝ) ≤ ε * Fintype.card (∀ i, G i) + ρ * Vc := by
      intro d
      refine failing_card V d ε ρ hε.le (Real.sqrt_nonneg _) (Bad d) ?_ (hcount d) (Sset d) ?_
      · intro a ha
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.1
      · intro a had haB hne
        obtain ⟨x, hx⟩ := hne
        simp only [fibV, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hsub : a ∈ β.subZeroSet {d}ᶜ := by rw [← hx.2]; exact update_zero_mem_subZeroSet β d hx.1
        obtain ⟨h1, h2, h3, h4⟩ := hSset d a ⟨had, hsub, haB⟩
        exact ⟨h2, h3⟩
    have hcover : (Finset.univ.filter fun x : ∀ i, G i => x ∈ V) ⊆
        A' ∪ Finset.univ.biUnion F := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases h : ∀ d, Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0)
      · exact Finset.mem_union_left _ ((hmemA' x).2 ⟨hx, h⟩)
      · obtain ⟨d, hd⟩ := not_forall.1 h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, ?_⟩)
        simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx, hd⟩
    have hcard1 : Vc ≤ (A'.card : ℝ) + ∑ d : Fin k, ((F d).card : ℝ) := by
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le A' (Finset.univ.biUnion F)
      have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := F)
      have : (Finset.univ.filter fun x : ∀ i, G i => x ∈ V).card ≤ A'.card + ∑ d : Fin k, (F d).card :=
        h1.trans (h2.trans (by omega))
      rw [hVc]; exact_mod_cast this
    have hsumF : ∑ d : Fin k, ((F d).card : ℝ) ≤ k * (ε * Fintype.card (∀ i, G i) + ρ * Vc) := by
      calc ∑ d : Fin k, ((F d).card : ℝ) ≤ ∑ _d : Fin k, (ε * Fintype.card (∀ i, G i) + ρ * Vc) :=
            Finset.sum_le_sum fun d _ => hF d
        _ = k * (ε * Fintype.card (∀ i, G i) + ρ * Vc) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlow := lowcodsize β hβ
    simp only [Fintype.card_fin] at hlow
    have hG : (Fintype.card (∀ i, G i) : ℝ) ≤ (p : ℝ) ^ (k * r) * Vc := by
      have hp0 : (0 : ℝ) < (p : ℝ) ^ (k * r) := by positivity
      have := mul_le_mul_of_nonneg_left hlow hp0.le
      rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul] at this
      exact this
    have hVc0 : 0 ≤ Vc := Nat.cast_nonneg _
    have hu0 : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε.le _
    have hkk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hεG : ε * Fintype.card (∀ i, G i) ≤ ε ^ (1 / 4 : ℝ) * Vc := by
      calc ε * Fintype.card (∀ i, G i) ≤ ε * ((p : ℝ) ^ (k * r) * Vc) :=
            mul_le_mul_of_nonneg_left hG hε.le
        _ = (ε * (p : ℝ) ^ (k * r)) * Vc := by ring
        _ ≤ ε ^ (1 / 4 : ℝ) * Vc := mul_le_mul_of_nonneg_right ha2 hVc0
    have hρu : ρ * Vc ≤ ε ^ (1 / 4 : ℝ) * Vc := mul_le_mul_of_nonneg_right ha3 hVc0
    have : Vc ≤ (A'.card : ℝ) + k * (2 * (ε ^ (1 / 4 : ℝ) * Vc)) := by
      have h5 : (k : ℝ) * (ε * Fintype.card (∀ i, G i) + ρ * Vc) ≤ k * (2 * (ε ^ (1 / 4 : ℝ) * Vc)) :=
        mul_le_mul_of_nonneg_left (by linarith) hkk
      linarith
    nlinarith
  · intro H _ φ hφ i x a b ha hb hab
    obtain ⟨hxa, hda⟩ := (hmemA' _).1 ha
    obtain ⟨hxb, hdb⟩ := (hmemA' _).1 hb
    obtain ⟨hxab, hdab⟩ := (hmemA' _).1 hab
    obtain ⟨hba, hsa⟩ := hda i
    obtain ⟨hbb, hsb⟩ := hdb i
    obtain ⟨hbab, hsab⟩ := hdab i
    simp only [Function.update_idem, Function.update_self] at hsa hsb hsab hba hbb hbab
    have hsub := update_zero_mem_subZeroSet β i hxa
    rw [Function.update_idem] at hsub
    have hbs : (Function.update x i 0) i = 0 ∧ Function.update x i 0 ∈ β.subZeroSet {i}ᶜ ∧
        Function.update x i 0 ∉ Bad i := ⟨by simp, hsub, hba⟩
    have := (hSset i _ hbs).2.2.2 H φ (fun x y h => hφ i _ x y h) a hsa b hsb hsab
    simpa [Function.update_idem] using this

open Classical in
/-- **`almost-multilinear-maps`**, the printed form ([Mil26] L830-L834, readings as in `almost_multilinear_maps`):
`φ : A → H` is a map (written on all of `G_{[k]}`; only its values on `A` are used) such that in each direction `d`, for
all but `ε|G_{[k]∖{d}}|` base points `a ∈ V^{([k]∖{d})}`, all but `ε|G_d|²` pairs `(x, y) ∈ G_d²` give a respected
triple inside `A` (all three points in `A` and `φ(x) + φ(y) = φ(x + y)` on the line). Then `φ` is multilinear on a set
`A' ⊆ A` of size `≥ (1 - C ε^a)|V|`. (`A'` depends only on the respected triples: `almost_multilinear_maps`.) -/
theorem almost_multilinear_maps_of_map (k : ℕ) (hk : 0 < k) :
    ∃ C₁ : ℕ, ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε → ε ≤ ((p : ℝ) ^ (C₁ * (r + 1)))⁻¹ →
        ∀ A : Finset (∀ i, G i), (∀ x ∈ A, x ∈ β.zeroSet) →
        ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
          (∀ d : Fin k, ((Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧
              ((Finset.univ.filter fun q : G d × G d =>
                  Function.update a d q.1 ∈ A ∧ Function.update a d q.2 ∈ A ∧
                    Function.update a d (q.1 + q.2) ∈ A ∧
                    φ (Function.update a d q.1) + φ (Function.update a d q.2) =
                      φ (Function.update a d (q.1 + q.2))).card : ℝ) <
                (1 - ε) * (Fintype.card (G d) : ℝ) ^ 2).card : ℝ) ≤
            ε * (Finset.univ.filter fun a : ∀ i, G i => a d = 0).card) →
          ∃ A' : Finset (∀ i, G i), A' ⊆ A ∧
            (1 - C * ε ^ a) * ((Finset.univ.filter fun x : ∀ i, G i => x ∈ β.zeroSet).card : ℝ) ≤ A'.card ∧
            IsMultilinearOn (A' : Set (∀ i, G i)) φ := by
  obtain ⟨C₁, C, a, hC, ha, h⟩ := almost_multilinear_maps k hk
  refine ⟨C₁, C, a, hC, ha, ?_⟩
  intro p _ G _ _ _ r β hβ ε hε hεp A hA H _ φ hcount
  obtain ⟨A', h1, h2, h3⟩ := h p G r β hβ ε hε hεp A hA
    (fun d a x y => Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧
      Function.update a d (x + y) ∈ A ∧
      φ (Function.update a d x) + φ (Function.update a d y) = φ (Function.update a d (x + y)))
    (fun d a x y hR => ⟨hR.1, hR.2.1, hR.2.2.1⟩) (fun d => by convert hcount d)
  exact ⟨A', h1, h2, h3 H φ (fun d a x y hR => hR.2.2.2)⟩

end Main

end RestrictedAPInverse.Mil26E
