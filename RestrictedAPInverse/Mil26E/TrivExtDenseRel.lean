module

public import RestrictedAPInverse.Mil26E.TrivExtDenseU

/-!
# [Mil26] §3: Lemma Rel and the extension `Φ` of the corrected proof of `trivialextensionsverydense`

Steps `induction-extension-construction`, `well-definedness` and
`multilinearity-lower-directions` of `trivialextensionsverydense`.

The hypotheses of one induction step are bundled in the proposition `SH` (`J` the active set, `i0 ∈ J` the split direction,
`X` the good slices, `Ap t = A'_t`, `E t = φ^ext_t`). Under `SH`:

* `SH.rel` (Lemma Rel): `∑ E_{u_i}(x)` over two lists of good slices of the fibre through `x` with the same sum agree
  (Lemma U on the intersection of the slices and the chain lemma on the fibre);
* `SH.card_bad`, `SH.decomp`: at most `η|G_{i0}|` slices are not good, so every point of a subgroup of index at most
  `p^{3r}` is a sum of two good elements of the subgroup;
* `SH.exists_spec`, `SH.exists_phi`: the definition `Φ(x) = E_y(x) + E_z(x)` for a decomposition `x_{i0} = y + z`, its
  independence of the decomposition (Rel with `m = 4`), `Φ = φ` on `A'` (`m = 3`), linearity in direction `i0`
  (`m = 6`) and multilinearity in the directions of `J ∖ {i0}` (with the corrected sign).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E.TED

open Classical

section Rel

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]
  {r : ℕ}

lemma cnt_list_union_le {κ : Type*} (l : List κ) (S : κ → Set (∀ i, G i)) :
    cnt {y | ∃ u ∈ l, y ∈ S u} ≤ (l.map fun u => cnt (S u)).sum := by
  induction l with
  | nil =>
    have : {y : ∀ i, G i | ∃ u ∈ ([] : List κ), y ∈ S u} = ∅ := by ext y; simp
    rw [this]; simp [cnt]
  | cons u l ih =>
    have : {y : ∀ i, G i | ∃ v ∈ u :: l, y ∈ S v} = S u ∪ {y | ∃ v ∈ l, y ∈ S v} := by
      ext y; simp
    rw [this, List.map_cons, List.sum_cons]
    exact (cnt_union_le _ _).trans (Nat.add_le_add_left ih _)

lemma dep_lsum {κ : Type*} {J : Finset ι} (E : κ → (∀ i, G i) → H) (l : List κ)
    (h : ∀ u ∈ l, DepOn J (E u)) : DepOn J (fun y => (l.map fun u => E u y).sum) := by
  intro x y hxy
  have : l.map (fun u => E u x) = l.map (fun u => E u y) :=
    List.map_congr_left fun u hu => h u hu x y hxy
  simp only [this]

/-- Markov for fibre counts: the points whose fibre of `S` has at least `c` elements are few. -/
lemma markov_fibre (S : Set (∀ i, G i)) (i : ι) (c : ℝ) :
    (cnt {y | c ≤ ((fibS S i y).card : ℝ)} : ℝ) * c ≤ (cnt S : ℝ) * Fintype.card (G i) := by
  have hm := markov (fun x => (fibS S i x).card) c
  have hsum : ∑ x, ((fibS S i x).card : ℝ) = (cnt S : ℝ) * Fintype.card (G i) := by
    rw [← Nat.cast_sum, sum_fibS]; push_cast; ring
  rw [← hsum]
  have e : cnt {y | c ≤ ((fibS S i y).card : ℝ)} = (univ.filter fun a => c ≤ ((fibS S i a).card : ℝ)).card := by
    unfold cnt; convert rfl
  rw [e]; exact hm

/-- The hypotheses of one induction step of `trivialextensionsverydense`: `J` is the active set,
`i0 ∈ J` the direction that is split off, `β` the variety, `A ⊆ V` the dense set, `φ` multilinear on `A`, `X` the set
of good slices, `Ap t` the sets `A'_t` of the induction hypothesis, `E t` the slice extensions. -/
structure SH {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]
    {r : ℕ} (J : Finset ι) (i0 : ι) (β : MixedLinearMap p G r) (A : Set (∀ i, G i)) (φ : (∀ i, G i) → H)
    (X : Set (G i0)) (Ap : G i0 → Set (∀ i, G i)) (E : G i0 → (∀ i, G i) → H) (ε η θ : ℝ) : Prop where
  hi0 : i0 ∈ J
  hβJ : ∀ j, β.supp j ⊆ J
  hβ : HomOrZero β
  hAV : A ⊆ β.zeroSet
  hφ : IsMultilinearOnCoords (J : Set ι) A φ
  hη : 0 < η
  hε : ε = η * η
  hX : X = {t | (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧
    (cnt {y | Function.update y i0 t ∈ β.zeroSet ∧ Function.update y i0 t ∉ A} : ℝ) ≤
      η * Fintype.card (∀ i, G i)}
  hcardA : (cnt (β.zeroSet \ A) : ℝ) ≤ ε * Fintype.card (∀ i, G i)
  hApA : ∀ t ∈ X, ∀ y ∈ Ap t, Function.update y i0 t ∈ A
  hApcnt : ∀ t ∈ X, (cnt {y | Function.update y i0 t ∈ β.zeroSet ∧ y ∉ Ap t} : ℝ) ≤
    θ * Fintype.card (∀ i, G i)
  hEdep : ∀ t ∈ X, DepOn (J.erase i0) (E t)
  hEml : ∀ t ∈ X, IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι)
    {y | Function.update y i0 t ∈ β.zeroSet} (E t)
  hEext : ∀ t ∈ X, ∀ y ∈ Ap t, E t y = φ (Function.update y i0 t)
  hnumRel : 6 * θ + 8 * (p : ℝ) ^ r * ε ≤ deltaU p (J.card - 1) (6 * r)
  hnumDec : 2 * (p : ℝ) ^ (3 * r) * η < 1

/-- **Lemma Rel**: for `x` and points `u_i ∈ X` of the fibre of `V` through `x` in direction
`i0`, two lists with the same sum (`|l₁| + |l₂| ≤ 6`) give the same `∑ E_{u_i}(x)`. -/
theorem SH.rel {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)} {φ : (∀ i, G i) → H}
    {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H} {ε η θ : ℝ}
    (D : SH J i0 β A φ X Ap E ε η θ) (x : ∀ i, G i) (l₁ l₂ : List (G i0)) (hlen : l₁.length + l₂.length ≤ 6)
    (hu : ∀ u ∈ l₁ ++ l₂, u ∈ X ∧ Function.update x i0 u ∈ β.zeroSet) (hs : l₁.sum = l₂.sum) :
    (l₁.map fun u => E u x).sum = (l₂.map fun u => E u x).sum := by
  obtain ⟨hi0, hβJ, hβ, hAV, hφ, hη, hε, hX, hcardA, hApA, hApcnt, hEdep, hEml, hEext, hnumRel, hnumDec⟩ := D
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_cases hl0 : l₁ ++ l₂ = []
  · have h1 : l₁ = [] := (List.append_eq_nil_iff.1 hl0).1
    have h2 : l₂ = [] := (List.append_eq_nil_iff.1 hl0).2
    simp [h1, h2]
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil _ hl0
  set l := l₁ ++ l₂ with hl
  set V := β.zeroSet with hV
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hlenl : (l.length : ℝ) ≤ 6 := by
    have : l.length ≤ 6 := by simpa [hl] using hlen
    exact_mod_cast this
  -- the intersection of the slices
  obtain ⟨r', hr', γ, hγJ, hγ, hγz⟩ := exists_inter β hβJ hβ i0 l
    (fun u hu' => ⟨x, (hu u hu').2⟩)
  have hr6 : r' ≤ 6 * r := by
    have : l.length * r ≤ 6 * r := Nat.mul_le_mul_right _ (by simpa [hl] using hlen)
    omega
  let W : Set (∀ i, G i) := {y | ∀ u ∈ l, Function.update y i0 u ∈ V}
  have hWx : x ∈ W := fun u hu' => (hu u hu').2
  -- the combined map
  let D1 : (∀ i, G i) → H := fun y => (l₁.map fun u => E u y).sum - (l₂.map fun u => E u y).sum
  have hmemlist : ∀ u ∈ l₁, u ∈ l := fun u hu' => List.mem_append_left _ hu'
  have hmemlist2 : ∀ u ∈ l₂, u ∈ l := fun u hu' => List.mem_append_right _ hu'
  have hD1dep : DepOn (J.erase i0) D1 := by
    intro y y' h
    have h1 := dep_lsum E l₁ (fun u hu' => hEdep u (hu u (hmemlist u hu')).1) y y' h
    have h2 := dep_lsum E l₂ (fun u hu' => hEdep u (hu u (hmemlist2 u hu')).1) y y' h
    simp only [D1] at *
    rw [h1, h2]
  have hD1ml : IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) γ.zeroSet D1 := by
    have hlsum : ∀ l' : List (G i0), (∀ u ∈ l', u ∈ l) →
        IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) γ.zeroSet (fun y => (l'.map fun u => E u y).sum) := by
      intro l' hl'
      refine isMultilinearOnCoords_lsum E l' fun u hu' => ?_
      refine IsMultilinearOnCoords.mono' (hEml u (hu u (hl' u hu')).1) ?_
      intro y hy
      rw [hγz] at hy
      exact hy u (hl' u hu')
    exact isMultilinearOnCoords_sub (hlsum l₁ hmemlist) (hlsum l₂ hmemlist2)
  -- the bad sets
  let Bada : Set (∀ i, G i) := {y | ∃ u ∈ l, y ∈ {y | Function.update y i0 u ∈ V ∧ y ∉ Ap u}}
  let Badb : Set (∀ i, G i) := {y | Nat.card (Kx β i0 y) ≤ 8 * (fibS (V \ A) i0 y).card}
  have hBada : (cnt Bada : ℝ) ≤ 6 * θ * N := by
    have h1 := cnt_list_union_le l (fun u => {y | Function.update y i0 u ∈ V ∧ y ∉ Ap u})
    have h2 : ((l.map fun u => (cnt {y | Function.update y i0 u ∈ V ∧ y ∉ Ap u} : ℝ)).sum) ≤
        l.length * (θ * N) := by
      have := List.sum_le_length_nsmul (l.map fun u => (cnt {y | Function.update y i0 u ∈ V ∧ y ∉ Ap u} : ℝ))
        (θ * N) (by
          intro a ha
          obtain ⟨u, hu', rfl⟩ := List.mem_map.1 ha
          exact hApcnt u (hu u hu').1)
      simpa using this
    have h3 : (cnt Bada : ℝ) ≤ (l.map fun u => (cnt {y | Function.update y i0 u ∈ V ∧ y ∉ Ap u} : ℝ)).sum := by
      have h1' : cnt Bada ≤ (l.map fun u => cnt {y | Function.update y i0 u ∈ V ∧ y ∉ Ap u}).sum := h1
      have := (Nat.cast_le (α := ℝ)).2 h1'
      rw [Nat.cast_list_sum, List.map_map] at this
      exact this
    have hθ : 0 ≤ θ := by
      have := hApcnt u0 (hu u0 hu0).1
      have h0 : (0 : ℝ) ≤ cnt {y | Function.update y i0 u0 ∈ V ∧ y ∉ Ap u0} := Nat.cast_nonneg _
      nlinarith
    calc (cnt Bada : ℝ) ≤ _ := h3
      _ ≤ l.length * (θ * N) := h2
      _ ≤ 6 * (θ * N) := by gcongr
      _ = 6 * θ * N := by ring
  have hBadb : (cnt Badb : ℝ) ≤ 8 * (p : ℝ) ^ r * ε * N := by
    have hGpos : (0 : ℝ) < Fintype.card (G i0) := by exact_mod_cast Fintype.card_pos
    have hpr : (0 : ℝ) < (p : ℝ) ^ r := by positivity
    set c : ℝ := Fintype.card (G i0) / (8 * (p : ℝ) ^ r) with hc
    have hcpos : 0 < c := by positivity
    have hsub : Badb ⊆ {y | c ≤ ((fibS (V \ A) i0 y).card : ℝ)} := by
      intro y hy
      simp only [Badb, Set.mem_ofPred_eq] at hy ⊢
      have h1 := card_Kx_ge (β := β) i0 y
      have h2 : (Nat.card (Kx β i0 y) : ℝ) ≤ 8 * (fibS (V \ A) i0 y).card := by exact_mod_cast hy
      rw [hc, div_le_iff₀ (by positivity)]
      nlinarith
    have hm := markov_fibre (V \ A) i0 c
    have h3 : (cnt Badb : ℝ) * c ≤ ε * N * Fintype.card (G i0) := by
      calc (cnt Badb : ℝ) * c ≤ (cnt {y | c ≤ ((fibS (V \ A) i0 y).card : ℝ)} : ℝ) * c := by
            gcongr; exact cnt_mono hsub
        _ ≤ (cnt (V \ A) : ℝ) * Fintype.card (G i0) := hm
        _ ≤ ε * N * Fintype.card (G i0) := by gcongr
    rw [hc] at h3
    have h4 : (cnt Badb : ℝ) * Fintype.card (G i0) ≤ (8 * (p : ℝ) ^ r * ε * N) * Fintype.card (G i0) := by
      have : (cnt Badb : ℝ) * (Fintype.card (G i0) / (8 * (p : ℝ) ^ r)) =
          (cnt Badb : ℝ) * Fintype.card (G i0) / (8 * (p : ℝ) ^ r) := by ring
      rw [this, div_le_iff₀ (by positivity)] at h3
      linarith
    exact le_of_mul_le_mul_right h4 hGpos
  have hcnt : (cnt {y | y ∈ γ.zeroSet ∧ D1 y ≠ 0} : ℝ) ≤ deltaU p (J.erase i0).card r' * N := by
    have hsub : {y | y ∈ γ.zeroSet ∧ D1 y ≠ 0} ⊆ Bada ∪ Badb := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      have hyW : ∀ u ∈ l, Function.update y i0 u ∈ V := by
        have := hy.1; rw [hγz] at this; exact this
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      apply hy.2
      have hyA : ∀ u ∈ l, y ∈ Ap u := by
        intro u hu'; by_contra hh; exact hnot.1 ⟨u, hu', hyW u hu', hh⟩
      have hne : ∃ s, Function.update y i0 s ∈ V := ⟨u0, hyW u0 hu0⟩
      have hbb : 8 * (fibS (V \ A) i0 y).card < Nat.card (Kx β i0 y) := by
        by_contra hh; exact hnot.2 (not_lt.1 hh)
      let Λ : Finset (G i0) := fibS A i0 y
      let f : G i0 → H := fun t => φ (Function.update y i0 t)
      have hf : ∀ a ∈ Λ, ∀ b ∈ Λ, a + b ∈ Λ → f a + f b = f (a + b) := by
        intro a ha b hb hab
        simp only [Λ, fibS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hab
        exact hφ i0 (Finset.mem_coe.2 hi0) y a b ha hb hab
      have hmem : ∀ u ∈ l, u ∈ Λ ∧ u ∈ Kx β i0 y := fun u hu' =>
        ⟨by simpa [Λ, fibS] using hApA u (hu u hu').1 y (hyA u hu'), (mem_Kx hne u).2 (hyW u hu')⟩
      have hfilt : (univ.filter fun w => w ∈ Kx β i0 y ∧ w ∉ Λ) = fibS (V \ A) i0 y := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Λ, fibS, mem_Kx hne, Set.mem_sdiff]
        exact Iff.rfl
      have hch := chain (Kx β i0 y) Λ f hf l₁ l₂ (fun u hu' => hmem u (hmemlist u hu'))
        (fun u hu' => hmem u (hmemlist2 u hu')) hs (by
          rw [hfilt]
          have : l₁.length + l₂.length + 2 ≤ 8 := by omega
          calc _ ≤ 8 * (fibS (V \ A) i0 y).card := Nat.mul_le_mul_right _ this
            _ < _ := hbb)
      have e1 : ∀ l' : List (G i0), (∀ u ∈ l', u ∈ l) → (l'.map fun u => E u y) = l'.map f := fun l' hl' =>
        List.map_congr_left fun u hu' => hEext u (hu u (hl' u hu')).1 y (hyA u (hl' u hu'))
      simp only [D1]
      rw [e1 l₁ hmemlist, e1 l₂ hmemlist2, hch, sub_self]
    calc (cnt {y | y ∈ γ.zeroSet ∧ D1 y ≠ 0} : ℝ) ≤ (cnt (Bada ∪ Badb) : ℝ) := by exact_mod_cast cnt_mono hsub
      _ ≤ cnt Bada + cnt Badb := by exact_mod_cast cnt_union_le _ _
      _ ≤ 6 * θ * N + 8 * (p : ℝ) ^ r * ε * N := add_le_add hBada hBadb
      _ = (6 * θ + 8 * (p : ℝ) ^ r * ε) * N := by ring
      _ ≤ deltaU p (J.card - 1) (6 * r) * N := by gcongr
      _ ≤ deltaU p (J.erase i0).card r' * N := by
          rw [Finset.card_erase_of_mem hi0]
          exact mul_le_mul_of_nonneg_right (deltaU_anti hp _ hr6) hNpos.le
  have key := uniq_sparse r' (J.erase i0).card (J.erase i0) rfl γ hγJ hγ D1 hD1dep hD1ml hcnt x (by rw [hγz]; exact hWx)
  exact sub_eq_zero.1 key

/-- The number of non-good slices: `|{t : V_t ≠ ∅, t ∉ X}| ≤ η |G_{i0}|` (Markov). -/
theorem card_bad_core {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)} {X : Set (G i0)} {ε η : ℝ}
    (hη : 0 < η) (hε : ε = η * η)
    (hX : X = {t | (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧
      (cnt {y | Function.update y i0 t ∈ β.zeroSet ∧ Function.update y i0 t ∉ A} : ℝ) ≤
        η * Fintype.card (∀ i, G i)})
    (hcardA : (cnt (β.zeroSet \ A) : ℝ) ≤ ε * Fintype.card (∀ i, G i)) :
    ((univ.filter fun t : G i0 => (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X).card : ℝ) ≤
      η * Fintype.card (G i0) := by
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hGpos : (0 : ℝ) < Fintype.card (G i0) := by exact_mod_cast Fintype.card_pos
  have hm := markov (fun t : G i0 => cnt {y | Function.update y i0 t ∈ β.zeroSet \ A}) (η * N)
  have hsub : (univ.filter fun t : G i0 => (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X) ⊆
      univ.filter fun t : G i0 => η * N ≤ ((cnt {y | Function.update y i0 t ∈ β.zeroSet \ A} : ℕ) : ℝ) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_contra hh
    push Not at hh
    apply ht.2
    rw [hX]
    exact ⟨ht.1, le_of_lt hh⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((univ.filter fun t : G i0 => (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X).card : ℝ) * (η * N) ≤
      ε * N * Fintype.card (G i0) := by
    calc _ ≤ ((univ.filter fun t : G i0 => η * N ≤ ((cnt {y | Function.update y i0 t ∈ β.zeroSet \ A} : ℕ) : ℝ)).card : ℝ) * (η * N) := by
          gcongr
      _ ≤ ∑ t : G i0, ((cnt {y | Function.update y i0 t ∈ β.zeroSet \ A} : ℕ) : ℝ) := hm
      _ = (cnt (β.zeroSet \ A) : ℝ) * Fintype.card (G i0) := by
          rw [← Nat.cast_sum, sum_slice]; push_cast; ring
      _ ≤ ε * N * Fintype.card (G i0) := by gcongr
  have h3 : ((univ.filter fun t : G i0 => (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X).card : ℝ) * (η * N) ≤
      (η * Fintype.card (G i0)) * (η * N) := by
    calc _ ≤ ε * N * Fintype.card (G i0) := h2
      _ = (η * Fintype.card (G i0)) * (η * N) := by rw [hε]; ring
  exact le_of_mul_le_mul_right h3 (by positivity)

theorem SH.card_bad {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)} {φ : (∀ i, G i) → H}
    {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H} {ε η θ : ℝ}
    (D : SH J i0 β A φ X Ap E ε η θ) :
    ((univ.filter fun t : G i0 => (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X).card : ℝ) ≤
      η * Fintype.card (G i0) :=
  card_bad_core D.hη D.hε D.hX D.hcardA

/-- Decomposition into two good slices inside a subgroup `Γ` of index at most `p^s` (`s ≤ 3 r`) all of whose elements
have a nonempty slice. -/
theorem SH.decomp {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)} {φ : (∀ i, G i) → H}
    {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H} {ε η θ : ℝ}
    (D : SH J i0 β A φ X Ap E ε η θ) (Γ : AddSubgroup (G i0)) (s : ℕ) (hs : s ≤ 3 * r)
    (hΓne : ∀ t ∈ Γ, ∃ y, Function.update y i0 t ∈ β.zeroSet)
    (hΓidx : (Fintype.card (G i0) : ℝ) ≤ (p : ℝ) ^ s * Nat.card Γ) (w : G i0) (hw : w ∈ Γ) :
    ∃ y z, y ∈ X ∧ z ∈ X ∧ y ∈ Γ ∧ z ∈ Γ ∧ y + z = w := by
  have hbad := D.card_bad
  have hηpos := D.hη
  have hdec := D.hnumDec
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hps : (p : ℝ) ^ s ≤ (p : ℝ) ^ (3 * r) := pow_le_pow_right₀ hp hs
  refine exists_decomp Γ X w hw ?_
  have hΓpos : (0 : ℝ) < Nat.card Γ := by exact_mod_cast Nat.card_pos
  have hsub : (univ.filter fun t : G i0 => t ∈ Γ ∧ t ∉ X) ⊆
      univ.filter fun t : G i0 => (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨hΓne t ht.1, ht.2⟩
  have h1 : ((univ.filter fun t : G i0 => t ∈ Γ ∧ t ∉ X).card : ℝ) ≤ η * Fintype.card (G i0) :=
    le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hbad
  have h2 : (2 * (univ.filter fun t : G i0 => t ∈ Γ ∧ t ∉ X).card : ℝ) < Nat.card Γ := by
    have : η * Fintype.card (G i0) ≤ η * ((p : ℝ) ^ s * Nat.card Γ) := by gcongr
    have h4 : 2 * η * ((p : ℝ) ^ s * Nat.card Γ) ≤ 2 * η * ((p : ℝ) ^ (3 * r) * Nat.card Γ) := by gcongr
    nlinarith
  exact_mod_cast h2

/-- `∃` choice of the extension `Φ` with its specification (well-definedness through Lemma Rel with `m = 4`). -/
theorem SH.exists_spec {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)}
    {φ : (∀ i, G i) → H} {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H}
    {ε η θ : ℝ} (D : SH J i0 β A φ X Ap E ε η θ) :
    ∃ Φ : (∀ i, G i) → H, (∀ x, x ∉ β.zeroSet → Φ x = 0) ∧
      ∀ x ∈ β.zeroSet, ∀ y z, y ∈ X → z ∈ X → Function.update x i0 y ∈ β.zeroSet →
        Function.update x i0 z ∈ β.zeroSet → y + z = x i0 → Φ x = E y x + E z x := by
  have hex : ∀ x ∈ β.zeroSet, ∃ q : G i0 × G i0, q.1 ∈ X ∧ q.2 ∈ X ∧ Function.update x i0 q.1 ∈ β.zeroSet ∧
      Function.update x i0 q.2 ∈ β.zeroSet ∧ q.1 + q.2 = x i0 := by
    intro x hx
    have hne : ∃ s, Function.update x i0 s ∈ β.zeroSet := ⟨x i0, by simpa using hx⟩
    have hs : (3 : ℕ) * 0 ≤ 3 * r := by omega
    obtain ⟨y, z, hy, hz, hyK, hzK, hyz⟩ := D.decomp (Kx β i0 x) r (by omega)
      (fun t ht => ⟨x, (mem_Kx hne t).1 ht⟩) (card_Kx_ge i0 x) (x i0) ((mem_Kx hne _).2 (by simpa using hx))
    exact ⟨(y, z), hy, hz, (mem_Kx hne _).1 hyK, (mem_Kx hne _).1 hzK, hyz⟩
  refine ⟨fun x => if h : x ∈ β.zeroSet then
    E (Classical.choose (hex x h)).1 x + E (Classical.choose (hex x h)).2 x else 0, ?_, ?_⟩
  · intro x hx; simp [hx]
  · intro x hx y z hy hz hyV hzV hyz
    simp only [hx, dite_true]
    obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.choose_spec (hex x hx)
    set q := Classical.choose (hex x hx)
    have := D.rel x [q.1, q.2] [y, z] (by simp) (by
      intro u hu'
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl | rfl | rfl
      · exact ⟨h1, h3⟩
      · exact ⟨h2, h4⟩
      · exact ⟨hy, hyV⟩
      · exact ⟨hz, hzV⟩) (by simp [h5, hyz])
    simpa using this

/-- Decomposition of a point of the fibre. -/
theorem SH.dec_at {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)}
    {φ : (∀ i, G i) → H} {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H}
    {ε η θ : ℝ} (D : SH J i0 β A φ X Ap E ε η θ) (x : ∀ i, G i) (t : G i0)
    (ht : Function.update x i0 t ∈ β.zeroSet) :
    ∃ y z, y ∈ X ∧ z ∈ X ∧ Function.update x i0 y ∈ β.zeroSet ∧ Function.update x i0 z ∈ β.zeroSet ∧ y + z = t := by
  have hne : ∃ s, Function.update x i0 s ∈ β.zeroSet := ⟨t, ht⟩
  obtain ⟨y, z, hy, hz, hyK, hzK, hyz⟩ := D.decomp (Kx β i0 x) r (by omega)
    (fun t' ht' => ⟨x, (mem_Kx hne t').1 ht'⟩) (card_Kx_ge i0 x) t ((mem_Kx hne _).2 ht)
  exact ⟨y, z, hy, hz, (mem_Kx hne _).1 hyK, (mem_Kx hne _).1 hzK, hyz⟩

lemma triple_idx {β : MixedLinearMap p G r} (i0 : ι) (x₁ x₂ x₃ : ∀ i, G i) :
    (Fintype.card (G i0) : ℝ) ≤ (p : ℝ) ^ (3 * r) * Nat.card (Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃ : AddSubgroup (G i0)) := by
  have h1 := AddSubgroup.card_mul_index (Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃)
  have h2 : (Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃).index ≤ (Kx β i0 x₁ ⊓ Kx β i0 x₂).index * (Kx β i0 x₃).index :=
    AddSubgroup.index_inf_le
  have h3 : (Kx β i0 x₁ ⊓ Kx β i0 x₂).index ≤ (Kx β i0 x₁).index * (Kx β i0 x₂).index :=
    AddSubgroup.index_inf_le
  have e1 := index_Kx_le (β := β) i0 x₁
  have e2 := index_Kx_le (β := β) i0 x₂
  have e3 := index_Kx_le (β := β) i0 x₃
  have hidx : (Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃).index ≤ p ^ (3 * r) := by
    calc _ ≤ (Kx β i0 x₁ ⊓ Kx β i0 x₂).index * (Kx β i0 x₃).index := h2
      _ ≤ ((Kx β i0 x₁).index * (Kx β i0 x₂).index) * (Kx β i0 x₃).index := Nat.mul_le_mul_right _ h3
      _ ≤ (p ^ r * p ^ r) * p ^ r := Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
      _ = p ^ (3 * r) := by ring
  rw [Nat.card_eq_fintype_card (α := G i0)] at h1
  have : Fintype.card (G i0) ≤ Nat.card (Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃ : AddSubgroup (G i0)) * p ^ (3 * r) := by
    rw [← h1]; exact Nat.mul_le_mul_left _ hidx
  have h4 : (Fintype.card (G i0) : ℝ) ≤ (Nat.card (Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃ : AddSubgroup (G i0)) : ℝ) * (p : ℝ) ^ (3 * r) := by
    exact_mod_cast this
  rw [mul_comm]; exact h4

/-- **The extension `Φ`**: `Φ` depends on `J` only, is multilinear on `V` in the coordinates
of `J` (direction `i0` by Lemma Rel with `m = 6`, the others by the common decomposition), and agrees with `φ` on
`A' = {x : x_{i0} ∈ X, x ∈ A'_{x_{i0}}}`. -/
theorem SH.exists_phi {J : Finset ι} {i0 : ι} {β : MixedLinearMap p G r} {A : Set (∀ i, G i)}
    {φ : (∀ i, G i) → H} {X : Set (G i0)} {Ap : G i0 → Set (∀ i, G i)} {E : G i0 → (∀ i, G i) → H}
    {ε η θ : ℝ} (D : SH J i0 β A φ X Ap E ε η θ) :
    ∃ Φ : (∀ i, G i) → H, DepOn J Φ ∧ IsMultilinearOnCoords (J : Set ι) β.zeroSet Φ ∧
      ∀ x, x i0 ∈ X → x ∈ Ap (x i0) → Φ x = φ x := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := D.exists_spec
  have hi0 := D.hi0
  have hβJ := D.hβJ
  have hEdep := D.hEdep
  have hEml := D.hEml
  have hEext := D.hEext
  have hApA := D.hApA
  have hAV := D.hAV
  have hdep_erase : ∀ (x y : ∀ i, G i) (t : G i0), t ∈ X → (∀ i ∈ J.erase i0, x i = y i) → E t x = E t y :=
    fun x y t ht h => hEdep t ht x y h
  refine ⟨Φ, ?_, ?_, ?_⟩
  · -- dependence
    intro x x' hxx
    by_cases hx : x ∈ β.zeroSet
    · have hx' : x' ∈ β.zeroSet := (cylOn_zeroSet β hβJ x x' hxx).1 hx
      obtain ⟨y, z, hy, hz, hyV, hzV, hyz⟩ := D.dec_at x (x i0) (by simpa using hx)
      have agree : ∀ t : G i0, ∀ i ∈ J, Function.update x i0 t i = Function.update x' i0 t i := by
        intro t i hi
        by_cases hii : i = i0
        · subst hii; simp
        · simp [Function.update_of_ne hii, hxx i hi]
      have hyV' : Function.update x' i0 y ∈ β.zeroSet := (cylOn_zeroSet β hβJ _ _ (agree y)).1 hyV
      have hzV' : Function.update x' i0 z ∈ β.zeroSet := (cylOn_zeroSet β hβJ _ _ (agree z)).1 hzV
      have e0 : x i0 = x' i0 := hxx i0 hi0
      rw [hΦ x hx y z hy hz hyV hzV hyz, hΦ x' hx' y z hy hz hyV' hzV' (hyz.trans e0),
        hdep_erase x x' y hy (fun i hi => hxx i (Finset.mem_of_mem_erase hi)),
        hdep_erase x x' z hz (fun i hi => hxx i (Finset.mem_of_mem_erase hi))]
    · have hx' : x' ∉ β.zeroSet := fun h => hx ((cylOn_zeroSet β hβJ x x' hxx).2 h)
      rw [hΦ0 x hx, hΦ0 x' hx']
  · -- multilinearity
    intro i hiJ x a b hxa hxb hxab
    have hiJ' : i ∈ J := hiJ
    by_cases hi : i = i0
    · subst hi
      -- direction i0
      obtain ⟨y1, z1, hy1, hz1, hy1V, hz1V, h1⟩ := D.dec_at x a (by simpa using hxa)
      obtain ⟨y2, z2, hy2, hz2, hy2V, hz2V, h2⟩ := D.dec_at x b (by simpa using hxb)
      obtain ⟨y3, z3, hy3, hz3, hy3V, hz3V, h3⟩ := D.dec_at x (a + b) (by simpa using hxab)
      have hΦa : Φ (Function.update x i a) = E y1 x + E z1 x := by
        have := hΦ (Function.update x i a) hxa y1 z1 hy1 hz1 (by simpa using hy1V) (by simpa using hz1V) (by simpa using h1)
        rw [this, hdep_erase (Function.update x i a) x y1 hy1 (fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]),
          hdep_erase (Function.update x i a) x z1 hz1 (fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
      have hΦb : Φ (Function.update x i b) = E y2 x + E z2 x := by
        have := hΦ (Function.update x i b) hxb y2 z2 hy2 hz2 (by simpa using hy2V) (by simpa using hz2V) (by simpa using h2)
        rw [this, hdep_erase (Function.update x i b) x y2 hy2 (fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]),
          hdep_erase (Function.update x i b) x z2 hz2 (fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
      have hΦab : Φ (Function.update x i (a + b)) = E y3 x + E z3 x := by
        have := hΦ (Function.update x i (a + b)) hxab y3 z3 hy3 hz3 (by simpa using hy3V) (by simpa using hz3V) (by simpa using h3)
        rw [this, hdep_erase (Function.update x i (a + b)) x y3 hy3 (fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]),
          hdep_erase (Function.update x i (a + b)) x z3 hz3 (fun j hj => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
      have hrel := D.rel x [y1, z1, y2, z2] [y3, z3] (by simp) (by
        intro u hu'
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hy1, hy1V⟩
        · exact ⟨hz1, hz1V⟩
        · exact ⟨hy2, hy2V⟩
        · exact ⟨hz2, hz2V⟩
        · exact ⟨hy3, hy3V⟩
        · exact ⟨hz3, hz3V⟩) (by
          simp only [List.sum_cons, List.sum_nil, add_zero]
          rw [h3, ← h1, ← h2]; abel)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hrel
      rw [hΦa, hΦb, hΦab]
      calc E y1 x + E z1 x + (E y2 x + E z2 x) = E y1 x + (E z1 x + (E y2 x + E z2 x)) := by abel
        _ = _ := hrel
    · -- the other directions
      have hiJ'' : i ∈ J.erase i0 := Finset.mem_erase.2 ⟨hi, hiJ'⟩
      set x₁ := Function.update x i a with hx₁
      set x₂ := Function.update x i b with hx₂
      set x₃ := Function.update x i (a + b) with hx₃
      have hi0x : ∀ c, Function.update x i c i0 = x i0 := fun c => Function.update_of_ne (Ne.symm hi) _ _
      let Γ : AddSubgroup (G i0) := Kx β i0 x₁ ⊓ Kx β i0 x₂ ⊓ Kx β i0 x₃
      have hn₁ : ∃ s, Function.update x₁ i0 s ∈ β.zeroSet := ⟨x i0, by
        have : Function.update x₁ i0 (x i0) = x₁ := by
          rw [← hi0x a]; simp [hx₁]
        rw [this]; exact hxa⟩
      have hn₂ : ∃ s, Function.update x₂ i0 s ∈ β.zeroSet := ⟨x i0, by
        have : Function.update x₂ i0 (x i0) = x₂ := by
          rw [← hi0x b]; simp [hx₂]
        rw [this]; exact hxb⟩
      have hn₃ : ∃ s, Function.update x₃ i0 s ∈ β.zeroSet := ⟨x i0, by
        have : Function.update x₃ i0 (x i0) = x₃ := by
          rw [← hi0x (a + b)]; simp [hx₃]
        rw [this]; exact hxab⟩
      have hmemΓ : ∀ t, t ∈ Γ ↔ (Function.update x₁ i0 t ∈ β.zeroSet ∧ Function.update x₂ i0 t ∈ β.zeroSet ∧
          Function.update x₃ i0 t ∈ β.zeroSet) := by
        intro t
        simp only [Γ, AddSubgroup.mem_inf, mem_Kx hn₁, mem_Kx hn₂, mem_Kx hn₃, and_assoc]
      have htΓ : x i0 ∈ Γ := by
        rw [hmemΓ]
        refine ⟨?_, ?_, ?_⟩
        · have : Function.update x₁ i0 (x i0) = x₁ := by rw [← hi0x a]; simp [hx₁]
          rw [this]; exact hxa
        · have : Function.update x₂ i0 (x i0) = x₂ := by rw [← hi0x b]; simp [hx₂]
          rw [this]; exact hxb
        · have : Function.update x₃ i0 (x i0) = x₃ := by rw [← hi0x (a + b)]; simp [hx₃]
          rw [this]; exact hxab
      obtain ⟨w, w', hw, hw', hwΓ, hw'Γ, hww⟩ := D.decomp Γ (3 * r) le_rfl
        (fun t ht => ⟨x₁, ((hmemΓ t).1 ht).1⟩) (triple_idx i0 x₁ x₂ x₃) (x i0) htΓ
      obtain ⟨hw1, hw2, hw3⟩ := (hmemΓ w).1 hwΓ
      obtain ⟨hw'1, hw'2, hw'3⟩ := (hmemΓ w').1 hw'Γ
      have hΦ1 : Φ x₁ = E w x₁ + E w' x₁ :=
        hΦ x₁ hxa w w' hw hw' hw1 hw'1 (by rw [hww, hx₁]; exact (hi0x a).symm)
      have hΦ2 : Φ x₂ = E w x₂ + E w' x₂ :=
        hΦ x₂ hxb w w' hw hw' hw2 hw'2 (by rw [hww, hx₂]; exact (hi0x b).symm)
      have hΦ3 : Φ x₃ = E w x₃ + E w' x₃ :=
        hΦ x₃ hxab w w' hw hw' hw3 hw'3 (by rw [hww, hx₃]; exact (hi0x (a + b)).symm)
      have hml : ∀ t : G i0, t ∈ X → Function.update x₁ i0 t ∈ β.zeroSet → Function.update x₂ i0 t ∈ β.zeroSet →
          Function.update x₃ i0 t ∈ β.zeroSet → E t x₁ + E t x₂ = E t x₃ := by
        intro t ht h1 h2 h3
        exact hEml t ht i (Finset.mem_coe.2 hiJ'') x a b h1 h2 h3
      rw [hΦ1, hΦ2, hΦ3]
      have := hml w hw hw1 hw2 hw3
      have := hml w' hw' hw'1 hw'2 hw'3
      calc E w x₁ + E w' x₁ + (E w x₂ + E w' x₂) = (E w x₁ + E w x₂) + (E w' x₁ + E w' x₂) := by abel
        _ = _ := by rw [hml w hw hw1 hw2 hw3, hml w' hw' hw'1 hw'2 hw'3]
  · -- agreement with φ
    intro x hxX hxAp
    have hxA : x ∈ A := by simpa using hApA _ hxX x hxAp
    have hxV : x ∈ β.zeroSet := hAV hxA
    obtain ⟨y, z, hy, hz, hyV, hzV, hyz⟩ := D.dec_at x (x i0) (by simpa using hxV)
    have hrel := D.rel x [y, z] [x i0] (by simp) (by
      intro u hu'
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl | rfl
      · exact ⟨hy, hyV⟩
      · exact ⟨hz, hzV⟩
      · exact ⟨hxX, by simpa using hxV⟩) (by simp [hyz])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hrel
    rw [hΦ x hxV y z hy hz hyV hzV hyz, hrel, hEext _ hxX x hxAp]
    simp

end Rel

end RestrictedAPInverse.Mil26E.TED
