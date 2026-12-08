module

public import RestrictedAPInverse.Mil26E.AlmostMultilinear

/-!
# [Mil26] §3: `trivialextensionsverydense`, counting and group preliminaries

Preliminaries of the corrected proof of `trivialextensionsverydense`:

* counting in the full product `∏ G_i`: `cnt`, the fibre `fibS`, the double counts `sum_fibS`, `sum_slice` (all sets are
  cylinders over the coordinates outside the active set `J`, so every density is a ratio in the full product);
* group lemmas: `half_subgroup`, the chain lemma `chain` (Lemma Ch; the paths are lists, with
  `m = |l₁| + |l₂| + 2` translates), and the decomposition `exists_decomp`;
* the mixed-linear framework: `HomOrZero` (each component has a nonempty coordinate set or is the zero function; it is the
  form of homogeneity that is stable under slicing), `DepOn`, `CylOn`, the slice `vt β i0 t` (`mem_vt`), the fibre
  subgroup `Kx` (kernel of `fibSliceHom`, index at most `p^r`) and intersections of slices over a list (`exists_inter`).

Namespace `RestrictedAPInverse.Mil26E.TED`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E.TED

open Classical

section Count

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- The number of points of a set of full points. -/
def cnt (S : Set (∀ i, G i)) : ℕ := (univ.filter fun x => x ∈ S).card

/-- The fibre of `S` through `x` in direction `i`. -/
def fibS (S : Set (∀ i, G i)) (i : ι) (x : ∀ i, G i) : Finset (G i) :=
  univ.filter fun t => Function.update x i t ∈ S

lemma cnt_mono {S T : Set (∀ i, G i)} (h : S ⊆ T) : cnt S ≤ cnt T :=
  Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h hx

lemma cnt_union_le (S T : Set (∀ i, G i)) : cnt (S ∪ T) ≤ cnt S + cnt T := by
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, Finset.mem_union] at hx ⊢
  exact hx

lemma cnt_le_card (S : Set (∀ i, G i)) : cnt S ≤ Fintype.card (∀ i, G i) := by
  unfold cnt
  exact (Finset.card_le_univ _)

lemma card_pairs (S : Set (∀ i, G i)) (i : ι) :
    (univ.filter fun q : (∀ i, G i) × G i => Function.update q.1 i q.2 ∈ S).card =
      cnt S * Fintype.card (G i) := by
  unfold cnt
  rw [← Finset.card_univ (α := G i), ← Finset.card_product]
  refine Finset.card_nbij' (fun q => (Function.update q.1 i q.2, q.1 i))
    (fun q => (Function.update q.1 i q.2, q.1 i)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    simp [hq]
  · intro q hq
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, and_true] at hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    simpa using hq
  · intro q hq
    ext <;> simp
  · intro q hq
    ext <;> simp

/-- Double count, fibre form: `∑_x |S_x| = |S| |G_i|`. -/
lemma sum_fibS (S : Set (∀ i, G i)) (i : ι) :
    ∑ x, (fibS S i x).card = cnt S * Fintype.card (G i) := by
  rw [← card_pairs S i, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fibS, Finset.card_filter]

/-- Double count, slice form: `∑_t |S^t| = |S| |G_i|`. -/
lemma sum_slice (S : Set (∀ i, G i)) (i : ι) :
    ∑ t : G i, cnt {x | Function.update x i t ∈ S} = cnt S * Fintype.card (G i) := by
  rw [← card_pairs S i, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cnt, Finset.card_filter]
  rfl

/-- Markov: the number of `a` with `f a ≥ c` times `c` is at most the sum. -/
lemma markov {α : Type*} [Fintype α] (f : α → ℕ) (c : ℝ) :
    ((univ.filter fun a => c ≤ (f a : ℝ)).card : ℝ) * c ≤ ∑ a, (f a : ℝ) := by
  calc ((univ.filter fun a => c ≤ (f a : ℝ)).card : ℝ) * c
      = ∑ a ∈ univ.filter fun a => c ≤ (f a : ℝ), c := by simp
    _ ≤ ∑ a ∈ univ.filter fun a => c ≤ (f a : ℝ), (f a : ℝ) :=
        Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2
    _ ≤ ∑ a, (f a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

end Count

section Group

variable {T : Type*} [AddCommGroup T] [Fintype T] {H : Type*} [AddCommGroup H]

/-- A subgroup of `K` that has more than half of the points of `K` is all of `K`. -/
lemma half_subgroup (K Z : AddSubgroup T) (hZK : Z ≤ K)
    (h : 2 * (univ.filter fun t => t ∈ K ∧ t ∉ Z).card < Nat.card K) : ∀ t ∈ K, t ∈ Z := by
  by_contra hne
  push Not at hne
  obtain ⟨t0, ht0K, ht0Z⟩ := hne
  have hdvd : Nat.card Z ∣ Nat.card K := AddSubgroup.card_dvd_of_le hZK
  obtain ⟨m, hm⟩ := hdvd
  have hKcard : (univ.filter fun t => t ∈ K).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hZcard : (univ.filter fun t => t ∈ Z).card = Nat.card Z := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit : (univ.filter fun t => t ∈ K).card =
      (univ.filter fun t => t ∈ Z).card + (univ.filter fun t => t ∈ K ∧ t ∉ Z).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ht; by_cases hz : t ∈ Z
        · exact Or.inl hz
        · exact Or.inr ⟨ht, hz⟩
      · rintro (hz | ⟨hk, _⟩)
        · exact hZK hz
        · exact hk
    · rw [Finset.disjoint_filter]
      intro t _ hz ⟨_, hz'⟩
      exact hz' hz
  have hZpos : 0 < Nat.card Z := Nat.card_pos
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    interval_cases m
    · simp at hm
    · -- m = 1: Z = K
      have : Nat.card Z = Nat.card K := by simpa using hm.symm
      have hle : Z = K := by
        refine SetLike.coe_injective ?_
        refine Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.2 hZK) ?_ (Set.toFinite _)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact le_of_eq (this.symm)
      exact ht0Z (hle ▸ ht0K)
  have : Nat.card K = Nat.card Z * m := hm
  have h2 : 2 * Nat.card Z ≤ Nat.card K := by rw [this]; nlinarith
  omega

/-- Walking along a path inside `Λ`: `f` telescopes along a list. -/
lemma walk (Λ : Finset T) (f : T → H) (hf : ∀ a ∈ Λ, ∀ b ∈ Λ, a + b ∈ Λ → f a + f b = f (a + b)) :
    ∀ (l : List T) (v : T), (∀ u ∈ l, u ∈ Λ) → (∀ j ≤ l.length, v + (l.take j).sum ∈ Λ) →
      f (v + l.sum) = f v + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons u l ih =>
    intro v hu hp
    have hv : v ∈ Λ := by simpa using hp 0 (Nat.zero_le _)
    have hu0 : u ∈ Λ := hu u (by simp)
    have hvu : v + u ∈ Λ := by simpa using hp 1 (by simp)
    have h1 := hf v hv u hu0 hvu
    have h2 := ih (v + u) (fun w hw => hu w (by simp [hw])) (fun j hj => by
      have := hp (j + 1) (by simpa using hj)
      simpa [add_assoc] using this)
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← add_assoc, h2, ← h1]
    abel

/-- Translating a subgroup count: the points `v ∈ K` with `v + σ ∉ Λ` (`σ ∈ K`) are as many as the points of `K`
outside `Λ`. -/
lemma card_translate_bad (K : AddSubgroup T) (Λ : Finset T) (σ : T) (hσ : σ ∈ K) :
    (univ.filter fun v => v ∈ K ∧ v + σ ∉ Λ).card = (univ.filter fun w => w ∈ K ∧ w ∉ Λ).card := by
  refine Finset.card_nbij' (fun v => v + σ) (fun w => w - σ) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    exact ⟨K.add_mem hv.1 hσ, hv.2⟩
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨K.sub_mem hw.1 hσ, by simpa using hw.2⟩
  · intro v _; simp
  · intro w _; simp

/-- **Chain lemma** (Lemma Ch): `f` is additive on triples inside `Λ`, `Λ` is dense in the subgroup `K`
(`(|l₁|+|l₂|+2)·|K ∖ Λ| < |K|`); two lists of points of `Λ ∩ K` with the same sum have the same `f`-sum. -/
lemma chain (K : AddSubgroup T) (Λ : Finset T) (f : T → H)
    (hf : ∀ a ∈ Λ, ∀ b ∈ Λ, a + b ∈ Λ → f a + f b = f (a + b)) (l₁ l₂ : List T)
    (h₁ : ∀ u ∈ l₁, u ∈ Λ ∧ u ∈ K) (h₂ : ∀ u ∈ l₂, u ∈ Λ ∧ u ∈ K) (hs : l₁.sum = l₂.sum)
    (hc : (l₁.length + l₂.length + 2) * (univ.filter fun w => w ∈ K ∧ w ∉ Λ).card < Nat.card K) :
    (l₁.map f).sum = (l₂.map f).sum := by
  set Ss : Finset T := ((range (l₁.length + 1)).image fun j => (l₁.take j).sum) ∪
    ((range (l₂.length + 1)).image fun j => (l₂.take j).sum) with hSdef
  have hScard : Ss.card ≤ l₁.length + l₂.length + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := range (l₁.length + 1)) (f := fun j => (l₁.take j).sum)
    have := Finset.card_image_le (s := range (l₂.length + 1)) (f := fun j => (l₂.take j).sum)
    simp only [Finset.card_range] at *
    omega
  have hsumK : ∀ l : List T, (∀ u ∈ l, u ∈ K) → l.sum ∈ K := by
    intro l hl
    induction l with
    | nil => simp [K.zero_mem]
    | cons u l ih =>
      rw [List.sum_cons]
      exact K.add_mem (hl u (by simp)) (ih fun w hw => hl w (by simp [hw]))
  have hSK : ∀ σ ∈ Ss, σ ∈ K := by
    intro σ hσ
    simp only [hSdef, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hσ
    rcases hσ with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact hsumK _ fun u hu => (h₁ u (List.mem_of_mem_take hu)).2
    · exact hsumK _ fun u hu => (h₂ u (List.mem_of_mem_take hu)).2
  -- the bad set of translates
  have hKcard : (univ.filter fun v => v ∈ K).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hex : ∃ v, v ∈ K ∧ ∀ σ ∈ Ss, v + σ ∈ Λ := by
    by_contra hno
    push Not at hno
    have hsub : (univ.filter fun v => v ∈ K) ⊆ Ss.biUnion fun σ => univ.filter fun v => v ∈ K ∧ v + σ ∉ Λ := by
      intro v hv
      have hvK : v ∈ K := by simpa using hv
      obtain ⟨σ, hσ, hσΛ⟩ := hno v hvK
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ, hσ, hvK, hσΛ⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Ss) (t := fun σ => univ.filter fun v => v ∈ K ∧ v + σ ∉ Λ)
    have h3 : ∑ σ ∈ Ss, (univ.filter fun v => v ∈ K ∧ v + σ ∉ Λ).card =
        Ss.card * (univ.filter fun w => w ∈ K ∧ w ∉ Λ).card := by
      rw [Finset.sum_congr rfl fun σ hσ => card_translate_bad K Λ σ (hSK σ hσ)]
      simp
    have h4 : Ss.card * (univ.filter fun w => w ∈ K ∧ w ∉ Λ).card ≤
        (l₁.length + l₂.length + 2) * (univ.filter fun w => w ∈ K ∧ w ∉ Λ).card :=
      Nat.mul_le_mul_right _ hScard
    omega
  obtain ⟨v, _, hv⟩ := hex
  have hp1 : ∀ j ≤ l₁.length, v + (l₁.take j).sum ∈ Λ := fun j hj =>
    hv _ (by simp only [hSdef, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inl ⟨j, by omega, rfl⟩)
  have hp2 : ∀ j ≤ l₂.length, v + (l₂.take j).sum ∈ Λ := fun j hj =>
    hv _ (by simp only [hSdef, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inr ⟨j, by omega, rfl⟩)
  have w1 := walk Λ f hf l₁ v (fun u hu => (h₁ u hu).1) hp1
  have w2 := walk Λ f hf l₂ v (fun u hu => (h₂ u hu).1) hp2
  rw [hs] at w1
  have := w1.symm.trans w2
  exact (add_left_cancel this)

/-- Decomposition: if `Γ` is a subgroup with `2 |Γ ∖ X| < |Γ|`, every `w ∈ Γ` is `y + z` with `y, z ∈ X ∩ Γ`. -/
lemma exists_decomp (Γ : AddSubgroup T) (X : Set T) (w : T) (hw : w ∈ Γ)
    (hc : 2 * (univ.filter fun t => t ∈ Γ ∧ t ∉ X).card < Nat.card Γ) :
    ∃ y z, y ∈ X ∧ z ∈ X ∧ y ∈ Γ ∧ z ∈ Γ ∧ y + z = w := by
  have hΓ : (univ.filter fun t => t ∈ Γ).card = Nat.card Γ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB2 : (univ.filter fun t => t ∈ Γ ∧ w - t ∉ X).card = (univ.filter fun t => t ∈ Γ ∧ t ∉ X).card := by
    refine Finset.card_nbij' (fun t => w - t) (fun t => w - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      exact ⟨Γ.sub_mem hw ht.1, ht.2⟩
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      exact ⟨Γ.sub_mem hw ht.1, by simpa using ht.2⟩
    · intro t _; simp
    · intro t _; simp
  by_contra hno
  push Not at hno
  have hsub : (univ.filter fun t => t ∈ Γ) ⊆ (univ.filter fun t => t ∈ Γ ∧ t ∉ X) ∪
      (univ.filter fun t => t ∈ Γ ∧ w - t ∉ X) := by
    intro t ht
    have htΓ : t ∈ Γ := by simpa using ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hh
    push Not at hh
    have htX : t ∈ X := hh.1 htΓ
    have hwt : w - t ∈ X := hh.2 htΓ
    exact hno t (w - t) htX hwt htΓ (Γ.sub_mem hw htΓ) (by abel)
  have := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (univ.filter fun t => t ∈ Γ ∧ t ∉ X) (univ.filter fun t => t ∈ Γ ∧ w - t ∉ X)
  omega

end Group

section Mixed

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]
  {r : ℕ}

/-- Every component has a nonempty coordinate set, or is the zero function (the form of homogeneity that is stable
under slicing at a point of the variety: a component whose set becomes empty is then the constant `0`). -/
def HomOrZero (β : MixedLinearMap p G r) : Prop := ∀ j, (β.supp j).Nonempty ∨ ∀ x, β.comp j x = 0

lemma HomOrZero.of_homogeneous {β : MixedLinearMap p G r} (h : β.IsHomogeneous) : HomOrZero β :=
  fun j => Or.inl (h j)

/-- `f` depends only on the coordinates in `J`. -/
def DepOn {α : Type*} (J : Finset ι) (f : (∀ i, G i) → α) : Prop :=
  ∀ x y : ∀ i, G i, (∀ i ∈ J, x i = y i) → f x = f y

/-- `S` is a cylinder over the coordinates outside `J`. -/
def CylOn (J : Finset ι) (S : Set (∀ i, G i)) : Prop :=
  ∀ x y : ∀ i, G i, (∀ i ∈ J, x i = y i) → (x ∈ S ↔ y ∈ S)

lemma cylOn_zeroSet {J : Finset ι} (β : MixedLinearMap p G r) (hβ : ∀ j, β.supp j ⊆ J) :
    CylOn J β.zeroSet := by
  intro x y h
  have : ∀ j, β.comp j x = β.comp j y := fun j => (β.isFormOn j).1 _ _ fun i hi => h i (hβ j hi)
  simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, this]

lemma HomOrZero.append {s : ℕ} {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} (hβ : HomOrZero β)
    (hγ : HomOrZero γ) : HomOrZero (β.append γ) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

lemma HomOrZero.empty : HomOrZero (MixedLinearMap.empty : MixedLinearMap p G 0) := fun j => Fin.elim0 j

/-- The slice `V_t = {y : (y with coordinate `i0` replaced by `t`) ∈ V}` as a mixed-linear map (cylinder in `i0`). -/
def vt (β : MixedLinearMap p G r) (i0 : ι) (t : G i0) : MixedLinearMap p G r :=
  β.slice {i0} (Function.update 0 i0 t)

lemma vt_supp (β : MixedLinearMap p G r) (i0 : ι) (t : G i0) (j : Fin r) :
    (vt β i0 t).supp j = β.supp j \ {i0} := rfl

lemma vt_comp (β : MixedLinearMap p G r) (i0 : ι) (t : G i0) (j : Fin r) (y : ∀ i, G i) :
    (vt β i0 t).comp j y = β.comp j (Function.update y i0 t) := by
  show β.comp j (({i0} : Finset ι).piecewise (Function.update 0 i0 t) y) = _
  rw [Finset.piecewise_singleton]
  simp

lemma mem_vt (β : MixedLinearMap p G r) (i0 : ι) (t : G i0) (y : ∀ i, G i) :
    y ∈ (vt β i0 t).zeroSet ↔ Function.update y i0 t ∈ β.zeroSet := by
  simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, vt_comp]

lemma vt_supp_subset (β : MixedLinearMap p G r) (i0 : ι) (t : G i0) {J : Finset ι}
    (hβ : ∀ j, β.supp j ⊆ J) (j : Fin r) : (vt β i0 t).supp j ⊆ J.erase i0 := by
  intro i hi
  rw [vt_supp] at hi
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
  exact Finset.mem_erase.2 ⟨hi.2, hβ j hi.1⟩

lemma homOrZero_vt {β : MixedLinearMap p G r} (hβ : HomOrZero β) (i0 : ι) (t : G i0)
    (hne : ∃ y0, Function.update y0 i0 t ∈ β.zeroSet) : HomOrZero (vt β i0 t) := by
  obtain ⟨y0, hy0⟩ := hne
  intro j
  by_cases hs : (β.supp j \ {i0}).Nonempty
  · exact Or.inl hs
  · right
    intro y
    rw [vt_comp]
    rcases hβ j with hne | hz
    · have hsub : β.supp j ⊆ {i0} := by
        intro i hi
        by_contra hni
        exact hs ⟨i, Finset.mem_sdiff.2 ⟨hi, hni⟩⟩
      have h1 : β.comp j (Function.update y i0 t) = β.comp j (Function.update y0 i0 t) :=
        (β.isFormOn j).1 _ _ fun i hi => by
          have : i = i0 := by simpa using hsub hi
          subst this; simp
      rw [h1]; exact hy0 j
    · exact hz _

/-- Slices of a map that is multilinear on `V` in the coordinates of `J` are multilinear in `J ∖ {i0}`. -/
lemma isMultilinearOnCoords_slice {J : Finset ι} {S : Set (∀ i, G i)} {f : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords (J : Set ι) S f) (i0 : ι) (t : G i0) :
    IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) {y | Function.update y i0 t ∈ S}
      (fun y => f (Function.update y i0 t)) := by
  intro i hi y a b ha hb hab
  have hi' := Finset.mem_erase.1 (Finset.mem_coe.1 hi)
  have e : ∀ c, Function.update (Function.update y i c) i0 t =
      Function.update (Function.update y i0 t) i c := fun c => Function.update_comm hi'.1 _ _ _
  simp only [Set.mem_ofPred_eq, e] at ha hb hab ⊢
  exact hf i (Finset.mem_coe.2 hi'.2) _ a b ha hb hab

lemma IsMultilinearOnCoords.mono' {J : Set ι} {S T : Set (∀ i, G i)} {f : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords J T f) (hST : S ⊆ T) : IsMultilinearOnCoords J S f :=
  fun i hi x a b ha hb hab => hf i hi x a b (hST ha) (hST hb) (hST hab)

lemma isMultilinearOnCoords_lsum {J : Set ι} {S : Set (∀ i, G i)} {κ : Type*} (E : κ → (∀ i, G i) → H)
    (l : List κ) (hE : ∀ u ∈ l, IsMultilinearOnCoords J S (E u)) :
    IsMultilinearOnCoords J S (fun y => (l.map fun u => E u y).sum) := by
  induction l with
  | nil => intro i hi x a b _ _ _; simp
  | cons u l ih =>
    intro i hi x a b ha hb hab
    have h1 := hE u (by simp) i hi x a b ha hb hab
    have h2 := ih (fun w hw => hE w (by simp [hw])) i hi x a b ha hb hab
    simp only [List.map_cons, List.sum_cons]
    simp only at h2
    rw [← h1, ← h2]
    abel

lemma isMultilinearOnCoords_sub {J : Set ι} {S : Set (∀ i, G i)} {f g : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords J S f) (hg : IsMultilinearOnCoords J S g) :
    IsMultilinearOnCoords J S (fun y => f y - g y) := by
  intro i hi x a b ha hb hab
  have h1 := hf i hi x a b ha hb hab
  have h2 := hg i hi x a b ha hb hab
  simp only
  rw [sub_add_sub_comm, h1, h2]

/-- The fibre subgroup in direction `i0` through `x`. -/
def Kx (β : MixedLinearMap p G r) (i0 : ι) (x : ∀ i, G i) : AddSubgroup (G i0) :=
  (fibSliceHom β i0 x).ker

lemma fibSliceHom_update (β : MixedLinearMap p G r) (i0 : ι) (x : ∀ i, G i) (s : G i0) :
    fibSliceHom β i0 (Function.update x i0 s) = fibSliceHom β i0 x := by
  ext t j
  simp [fibSliceHom]

lemma mem_subZeroSet_of_update {β : MixedLinearMap p G r} {i0 : ι} {x : ∀ i, G i} {s : G i0}
    (hx : Function.update x i0 s ∈ β.zeroSet) : x ∈ β.subZeroSet {i0}ᶜ := by
  intro j hj
  have h1 : β.comp j x = β.comp j (Function.update x i0 s) :=
    (β.isFormOn j).1 _ _ fun i hi => by
      have : i ≠ i0 := by
        intro h; subst h; have := hj hi; simp at this
      simp [Function.update_of_ne this]
  rw [h1]; exact hx j

lemma mem_Kx {β : MixedLinearMap p G r} {i0 : ι} {x : ∀ i, G i} (hne : ∃ s, Function.update x i0 s ∈ β.zeroSet)
    (t : G i0) : t ∈ Kx β i0 x ↔ Function.update x i0 t ∈ β.zeroSet := by
  obtain ⟨s, hs⟩ := hne
  have h0 := mem_subZeroSet_of_update hs
  exact mem_ker_fibSliceHom β i0 x h0 t

lemma card_Kx_ge {β : MixedLinearMap p G r} (i0 : ι) (x : ∀ i, G i) :
    (Fintype.card (G i0) : ℝ) ≤ (p : ℝ) ^ r * (Nat.card (Kx β i0 x) : ℝ) := card_le_card_ker β i0 x

lemma index_Kx_le {β : MixedLinearMap p G r} (i0 : ι) (x : ∀ i, G i) :
    (Kx β i0 x).index ≤ p ^ r := by
  have h1 := AddSubgroup.card_mul_index (Kx β i0 x)
  have h2 := card_Kx_ge (β := β) i0 x
  rw [← Nat.card_eq_fintype_card] at h2
  have h3 : Nat.card (G i0) ≤ p ^ r * Nat.card (Kx β i0 x) := by exact_mod_cast h2
  have hpos : 0 < Nat.card (Kx β i0 x) := Nat.card_pos
  rw [← h1] at h3
  nlinarith

lemma fibS_zeroSet {β : MixedLinearMap p G r} {i0 : ι} {x : ∀ i, G i}
    (hne : ∃ s, Function.update x i0 s ∈ β.zeroSet) :
    fibS β.zeroSet i0 x = univ.filter fun t => t ∈ Kx β i0 x := by
  ext t
  simp [fibS, mem_Kx hne]

lemma card_fibS_zeroSet {β : MixedLinearMap p G r} {i0 : ι} {x : ∀ i, G i}
    (hne : ∃ s, Function.update x i0 s ∈ β.zeroSet) :
    (fibS β.zeroSet i0 x).card = Nat.card (Kx β i0 x) := by
  rw [fibS_zeroSet hne, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Intersections of slices over a list: a mixed-linear map of codimension at most `|l| r`. -/
lemma exists_inter {J : Finset ι} (β : MixedLinearMap p G r) (hJ : ∀ j, β.supp j ⊆ J) (hβ : HomOrZero β) (i0 : ι)
    (l : List (G i0)) (hl : ∀ u ∈ l, ∃ y0, Function.update y0 i0 u ∈ β.zeroSet) :
    ∃ r' : ℕ, r' ≤ l.length * r ∧ ∃ γ : MixedLinearMap p G r', (∀ j, γ.supp j ⊆ J.erase i0) ∧ HomOrZero γ ∧
      γ.zeroSet = {y | ∀ u ∈ l, Function.update y i0 u ∈ β.zeroSet} := by
  induction l with
  | nil =>
    refine ⟨0, by simp, MixedLinearMap.empty, fun j => Fin.elim0 j, HomOrZero.empty, ?_⟩
    ext y; simp
  | cons u l ih =>
    obtain ⟨r', hr', γ, hγJ, hγ, hγz⟩ := ih (fun w hw => hl w (by simp [hw]))
    refine ⟨r + r', ?_, (vt β i0 u).append γ, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [MixedLinearMap.append] using vt_supp_subset β i0 u hJ j
      · simpa [MixedLinearMap.append] using hγJ j
    · exact (homOrZero_vt hβ i0 u (hl u (by simp))).append hγ
    · ext y
      rw [MixedLinearMap.zeroSet_append, hγz]
      simp only [Set.mem_inter_iff, mem_vt, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]

end Mixed

end RestrictedAPInverse.Mil26E.TED
