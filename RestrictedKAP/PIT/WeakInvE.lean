module

public import RestrictedKAP.PIT.ChenYeFq
public import RestrictedAPInverse.LowCodim.WeakInverse

/-!
# Milicevic's dense-multilinear-variety theorem over an arbitrary finite field

Port of `RestrictedAPInverse.LowCodim` (`Basic`, `ConvVar`, `Averaging`, `StepClaims`, `DenseColumns`,
`ExternalApprox`, `Step`, `WeakInverse`) from `ZMod p` to an arbitrary finite field `E`, `p` becoming `|E|`.
Purely numerical or group-theoretic lemmas of the original (`thr`, `cDense`, `parameter_choice`, `fibre`,
`density_inf`, `Kstep`, `Kseq`, ...) are reused.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w

namespace RestrictedKAP.PIT.ChenYe.Fq

open RestrictedAPInverse RestrictedAPInverse.LowCodim Finset
open scoped BigOperators Classical
open RestrictedKAP.PIT.ChenYe.Small

section Basic

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

lemma zeroOfE_union (Φ Ψ : Set ((∀ i, G i) → E)) : zeroOfE E (Φ ∪ Ψ) = zeroOfE E Φ ∩ zeroOfE E Ψ := by
  ext x
  simp only [mem_zeroOfE, Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
  · rintro ⟨h1, h2⟩ f (hf | hf)
    exacts [h1 f hf, h2 f hf]

/-- Slicing: fixing the coordinate `j` of a form on `I` gives a form on `I.erase j`. -/
lemma isFormOnE_slice {I : Finset ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E I f) (j : ι) (t : G j) :
    IsFormOnE E (I.erase j) (fun x => f (Function.update x j t)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x a b => ?_, fun i hi x c a => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact h i (Finset.mem_erase.2 ⟨hij, hi⟩)
  · have hij : i ≠ j := (Finset.mem_erase.1 hi).1
    have hiI : i ∈ I := (Finset.mem_erase.1 hi).2
    show f (Function.update (Function.update x i (a + b)) j t) =
      f (Function.update (Function.update x i a) j t) + f (Function.update (Function.update x i b) j t)
    rw [Function.update_comm hij, Function.update_comm hij, Function.update_comm hij]
    exact hf.2.1 i hiI _ a b
  · have hij : i ≠ j := (Finset.mem_erase.1 hi).1
    have hiI : i ∈ I := (Finset.mem_erase.1 hi).2
    show f (Function.update (Function.update x i (c • a)) j t) =
      c * f (Function.update (Function.update x i a) j t)
    rw [Function.update_comm hij, Function.update_comm hij]
    exact hf.2.2 i hiI _ c a

/-- A form on `I` is, in a coordinate `j`, either additive (`j ∈ I`) or independent of it (`j ∉ I`). -/
def AddOrConstE (j : ι) (Φ : (∀ i, G i) → E) : Prop :=
  (∀ (y : ∀ i, G i) (a b : G j),
      Φ (Function.update y j (a + b)) = Φ (Function.update y j a) + Φ (Function.update y j b)) ∨
    ∀ (y : ∀ i, G i) (a : G j), Φ (Function.update y j a) = Φ y

lemma IsFormOnE.addOrConstE {I : Finset ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E I f) (j : ι) :
    AddOrConstE j f := by
  by_cases hj : j ∈ I
  · exact Or.inl fun y a b => hf.2.1 j hj y a b
  · exact Or.inr fun y a => isFormOnE_update_of_notMem hf hj y a

end Basic

section Fibres

variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

/-- The fibre of the variety of a finite set of forms, at a point at which each form is additive in the
`i`-th coordinate, is a subgroup of index at most `|E|^{|Φ|}`. -/
lemma exists_fibre_subgroup_of_additiveE {Φ : Set ((∀ i, G i) → E)} (hfin : Φ.Finite) (i : ι)
    (x : ∀ i, G i) (hadd : ∀ f ∈ Φ, ∀ a b : G i,
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)) :
    ∃ H : AddSubgroup (G i), (∀ z, z ∈ H ↔ Function.update x i z ∈ zeroOfE E Φ) ∧
      H.index ≤ Fintype.card E ^ Φ.ncard := by
  haveI : Fintype Φ := hfin.fintype
  let h : G i →+ (Φ → E) := AddMonoidHom.mk' (fun z f => f.1 (Function.update x i z)) (by
    intro a b
    funext f
    exact hadd f.1 f.2 a b)
  refine ⟨h.ker, fun z => ?_, ?_⟩
  · simp only [AddMonoidHom.mem_ker, mem_zeroOfE]
    constructor
    · intro hz f hf; exact congrFun hz ⟨f, hf⟩
    · intro hz; funext f; exact hz f.1 f.2
  · rw [AddSubgroup.index_ker]
    calc Nat.card h.range ≤ Nat.card (Φ → E) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = Fintype.card E ^ Φ.ncard := by
          rw [Nat.card_fun, Nat.card_eq_fintype_card]; rfl

lemma exists_fibre_subgroupE {Φ : Set ((∀ i, G i) → E)} (hfin : Φ.Finite)
    (hΦ : ∀ f ∈ Φ, ∃ I, IsFormOnE E I f) {x : ∀ i, G i} (hx : x ∈ zeroOfE E Φ) (i : ι) :
    ∃ H : AddSubgroup (G i), (∀ z, z ∈ H ↔ Function.update x i z ∈ zeroOfE E Φ) ∧
      H.index ≤ Fintype.card E ^ Φ.ncard := by
  refine exists_fibre_subgroup_of_additiveE hfin i x ?_
  intro f hf a b
  obtain ⟨I, hI⟩ := hΦ f hf
  by_cases hi : i ∈ I
  · exact hI.2.1 i hi x a b
  · have e := fun c : G i => isFormOnE_update_of_notMem hI hi x c
    have h0 : f x = 0 := hx f hf
    rw [e, e, e, h0, add_zero]

end Fibres

section ConvVar

variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]


/-- Positivity of an iterated convolution of `1_X` at `x` produces at most `2^k` points of `X` controlling every
function that is additive or constant in each of the `k` coordinates. -/
lemma exists_points_of_conv_pos : ∀ (l : List ι) (X : Set (∀ i, G i)) (x : ∀ i, G i),
    0 < convSeq l (X.indicator fun _ => (1 : ℝ)) x →
    ∃ P : Finset (∀ i, G i), P.card ≤ 2 ^ l.length ∧ (∀ a ∈ P, a ∈ X) ∧
      ∀ Φ : (∀ i, G i) → E, (∀ i ∈ l, AddOrConstE i Φ) → (∀ a ∈ P, Φ a = 0) → Φ x = 0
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
    obtain ⟨E1, hc1, hs1, hP1⟩ := exists_points_of_conv_pos l X _ hp1
    obtain ⟨E2, hc2, hs2, hP2⟩ := exists_points_of_conv_pos l X _ hp2
    refine ⟨E1 ∪ E2, ?_, ?_, ?_⟩
    · calc (E1 ∪ E2).card ≤ E1.card + E2.card := Finset.card_union_le _ _
        _ ≤ 2 ^ l.length + 2 ^ l.length := add_le_add hc1 hc2
        _ = 2 ^ (i :: l).length := by simp [pow_succ]; ring
    · intro a ha
      rcases Finset.mem_union.1 ha with h | h
      exacts [hs1 a h, hs2 a h]
    · intro Φ hΦ hv
      have hl : ∀ j ∈ l, AddOrConstE j Φ := fun j hj => hΦ j (List.mem_cons_of_mem _ hj)
      have h1 : Φ (Function.update x i (y + x i)) = 0 :=
        hP1 Φ hl fun a ha => hv a (Finset.mem_union_left _ ha)
      have h2 : Φ (Function.update x i y) = 0 :=
        hP2 Φ hl fun a ha => hv a (Finset.mem_union_right _ ha)
      rcases hΦ i (List.mem_cons_self) with hadd | hconst
      · have := hadd x y (x i)
        rw [Function.update_eq_self] at this
        rw [h1, h2] at this
        simpa using this.symm
      · have := hconst x (y + x i)
        rw [h1] at this
        exact this.symm

end ConvVar

section ConvVar2
variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The strict form of `convvar` for the coordinate list `l`, used as the induction hypothesis. -/
def ConvVarLtE (E : Type*) [Field E] [Fintype E] (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (l : List ι) : Prop :=
  ∀ (r : ℕ) (Φ : Set ((∀ i, G i) → E)), IsFormSetE E l.toFinset Φ → Φ.ncard ≤ r →
    ∀ B : Set (∀ i, G i), B ⊆ zeroOfE E Φ → ∀ x ∈ zeroOfE E Φ,
      (((Rank.slab l.toFinset x).filter (· ∈ B)).card : ℝ) < thr (Fintype.card E) l.length r * (Rank.slab l.toFinset x).card →
      0 < convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) x

lemma convVarLt_nil : ConvVarLtE E G ([] : List ι) := by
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
  have : x ∈ zeroOfE E Φ \ B := ⟨hx, hxB⟩
  simp [convSeq, Set.indicator_of_mem this]

open Classical in
/-- One step of the induction of Lemma `convvar` (L222-L225): from the strict statement for `[k-1, …, 1]` to the
statement for `[k, …, 1]` (with a non-strict hypothesis on `B`). This covers the printed base case `k = 1` (strict
statement for `k = 0` is `convVarLt_nil`) as well as the inductive step. -/
lemma convvar_step (i : ι) (l : List ι) (hi : i ∉ l) (ih : ConvVarLtE E G l) (r : ℕ)
    (Φ : Set ((∀ i, G i) → E)) (hΦ : IsFormSetE E (i :: l).toFinset Φ) (hΦr : Φ.ncard ≤ r)
    (B : Set (∀ i, G i)) (hBΦ : B ⊆ zeroOfE E Φ) (x : ∀ i, G i) (hx : x ∈ zeroOfE E Φ)
    (hBcard : (((Rank.slab (i :: l).toFinset x).filter (· ∈ B)).card : ℝ) ≤
      thr (Fintype.card E) (i :: l).length r * (Rank.slab (i :: l).toFinset x).card) :
    0 < convSeq (i :: l) ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) x := by
  have hpp : 0 < Fintype.card E := Fintype.card_pos
  have hp0 : (0 : ℝ) < Fintype.card E := by exact_mod_cast hpp
  have hS : (i :: l).toFinset = insert i l.toFinset := by simp
  have hiS' : i ∉ l.toFinset := by simpa using hi
  have hlen : (i :: l).length = l.length + 1 := rfl
  rw [hS, hlen] at hBcard
  -- the fibre of `W` through `x` in direction `i`
  obtain ⟨H, hHmem, hHidx⟩ := exists_fibre_subgroupE hΦ.1 (fun f hf => (hΦ.2 f hf).imp fun I h => h.2) hx i
  have hxi : x i ∈ H := by rw [hHmem, Function.update_eq_self]; exact hx
  have hHidx' : H.index ≤ Fintype.card E ^ r := hHidx.trans (Nat.pow_le_pow_right hpp hΦr)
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
  set thr' : ℝ := thr (Fintype.card E) l.length r with hthr'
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
  have hAbound : (A.card : ℝ) ≤ ((Fintype.card E : ℝ) ^ r)⁻¹ * (1 / 4) * Fintype.card (G i) := by
    rw [thr_succ, hcardS] at hBcard
    have hB1 : (A.card : ℝ) * (thr' * m) ≤ thr' * ((Fintype.card E : ℝ) ^ r)⁻¹ * (1 / 4) * ((m : ℝ) * Fintype.card (G i)) := by
      refine hApc.trans (hBcard.trans (le_of_eq ?_))
      push_cast; ring
    have : (A.card : ℝ) * (thr' * m) ≤ (((Fintype.card E : ℝ) ^ r)⁻¹ * (1 / 4) * Fintype.card (G i)) * (thr' * m) := by
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  -- the subgroup `H` is large
  set Hs : Finset (G i) := Finset.univ.filter fun z => z ∈ H with hHs
  have hHcard : ((Fintype.card E : ℝ) ^ r)⁻¹ * Fintype.card (G i) ≤ (Hs.card : ℝ) := by
    have h1 := card_mul_index_real H
    rw [hHs, card_filter_mem]
    have hidx : (H.index : ℝ) ≤ (Fintype.card E : ℝ) ^ r := by exact_mod_cast hHidx'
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
    have h3 : (0 : ℝ) < ((Fintype.card E : ℝ) ^ r)⁻¹ * Fintype.card (G i) := by positivity
    linarith
  obtain ⟨t, htHs, htBad⟩ := Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast hBad)
  have htH : t ∈ H := by simpa [hHs] using htHs
  have htA : t ∉ A := fun h => htBad (Finset.mem_union_left _ h)
  have htA' : t + x i ∉ A := fun h =>
    htBad (Finset.mem_union_right _ (Finset.mem_image.2 ⟨t + x i, h, by simp⟩))
  -- the slices
  have hslice : ∀ s : G i, s ∈ H → s ∉ A →
      0 < convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i s) := by
    intro s hsH hsA
    let Φs : Set ((∀ i, G i) → E) := (fun f => fun w => f (Function.update w i s)) '' Φ
    have hmem : ∀ w, w ∈ zeroOfE E Φs ↔ Function.update w i s ∈ zeroOfE E Φ := by
      intro w
      simp only [mem_zeroOfE, Φs, Set.forall_mem_image]
    have hΦs : IsFormSetE E l.toFinset Φs := by
      refine ⟨hΦ.1.image _, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨I, hI, hfI⟩ := hΦ.2 f hf
      refine ⟨I.erase i, ?_, isFormOnE_slice hfI i s⟩
      intro j hj
      obtain ⟨hji, hjI⟩ := Finset.mem_erase.1 hj
      have := hI hjI
      rw [hS, Finset.mem_insert] at this
      exact this.resolve_left hji
    have hr : Φs.ncard ≤ r := (Set.ncard_image_le hΦ.1).trans hΦr
    have hBs : Bt s ⊆ zeroOfE E Φs := fun w hw => (hmem w).2 (hBΦ hw)
    have hxs : x ∈ zeroOfE E Φs := (hmem x).2 ((hHmem s).1 hsH)
    have hcnt : ((((Rank.slab l.toFinset x).filter (· ∈ Bt s)).card : ℕ) : ℝ) < thr (Fintype.card E) l.length r *
        (Rank.slab l.toFinset x).card := by
      have : ¬ (thr' * m ≤ (cnt s : ℝ)) := fun h => hsA (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact lt_of_not_ge this
    have := ih r Φs hΦs hr (Bt s) hBs x hxs hcnt
    have e : (zeroOfE E Φs \ Bt s).indicator (fun _ => (1 : ℝ)) =
        fun w => ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update w i s) := by
      funext w
      have h1 : w ∈ zeroOfE E Φs \ Bt s ↔ Function.update w i s ∈ zeroOfE E Φ \ B := by
        simp only [Set.mem_sdiff, hmem]
        rfl
      by_cases hw : w ∈ zeroOfE E Φs \ Bt s
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (h1.1 hw)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (fun h => hw (h1.2 h))]
    rw [e, convSeq_update l i hi] at this
    exact this
  have h1 := hslice t htH htA
  have h2 := hslice (t + x i) (H.add_mem htH hxi) htA'
  have hg : ∀ w, 0 ≤ convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) w :=
    convSeq_nonneg l fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
  show 0 < convDir i (convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ))) x
  unfold convDir
  refine mul_pos (inv_pos.2 hGpos) ?_
  calc (0 : ℝ) < convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i (t + x i)) *
        convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i t) := mul_pos h2 h1
    _ ≤ ∑ y : G i, convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i (y + x i)) *
        convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) (Function.update x i y) :=
      Finset.single_le_sum (f := fun y : G i => convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ))
        (Function.update x i (y + x i)) * convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ))
        (Function.update x i y)) (fun y _ => mul_nonneg (hg _) (hg _)) (Finset.mem_univ t)

/-- The strict form of `convvar` for every nodup coordinate list. -/
theorem convvar_lt : ∀ l : List ι, l.Nodup → ConvVarLtE E G l
  | [], _ => convVarLt_nil
  | i :: l, hl => by
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    have ih := convvar_lt l (List.nodup_cons.1 hl).2
    intro r Φ hΦ hr B hB x hx hlt
    exact convvar_step i l hi ih r Φ hΦ hr B hB x hx hlt.le

open Classical in
/-- **`LowCodim.convvar`** ([LukaLowCodim] Lemma `convvar`, L215-L225). Let `l` be a nonempty list of distinct
coordinates, `k = l.length`, `W = zeroOfE E Φ` a multilinear variety of codimension at most `r` (`|Φ| ≤ r`) in
`G_{[k]} = slab l.toFinset x`, and `B ⊆ W` with at most `2^{-2k} p^{-kr} |G_{[k]}|` points in this slab. Then
`conv_k ⋯ conv_1 1_{W∖B}(x) > 0` for every `x ∈ W` (here `convSeq l = conv_k ⋯ conv_1` for `l = [k, …, 1]`). -/
theorem convvar (l : List ι) (hl : l.Nodup) (hne : l ≠ []) (r : ℕ) (Φ : Set ((∀ i, G i) → E))
    (hΦ : IsFormSetE E l.toFinset Φ) (hΦr : Φ.ncard ≤ r) (B : Set (∀ i, G i)) (hBΦ : B ⊆ zeroOfE E Φ)
    (x : ∀ i, G i) (hx : x ∈ zeroOfE E Φ)
    (hB : (((Rank.slab l.toFinset x).filter (· ∈ B)).card : ℝ) ≤
      ((2 : ℝ) ^ (2 * l.length))⁻¹ * ((Fintype.card E : ℝ) ^ (l.length * r))⁻¹ * (Rank.slab l.toFinset x).card) :
    0 < convSeq l ((zeroOfE E Φ \ B).indicator fun _ => (1 : ℝ)) x := by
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

end ConvVar2

section Fibres2
variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **Fibres of `Ṽ`** ([LukaLowCodim] L248). Let `V = zeroOfE E Ψ`, `T` a finite set of forms
and `x` a point at which every form of `T` that does not depend on `x_i` vanishes (i.e. `x ∈ U^{(i)}`). If `|V_x| ≥
d|G_i|` then the fibre of `Ṽ = V ∩ zeroOfE E T = zeroOfE E (Ψ ∪ T)` satisfies `|Ṽ_x| ≥ d p^{-|T|}|G_i|`. -/
theorem claim_tilde_V_fibres (i : ι) {Ψ T : Set ((∀ i, G i) → E)} (hΨ : Ψ.Finite) (hT : T.Finite)
    (hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f) (hTf : ∀ f ∈ T, ∃ I, IsFormOnE E I f) {x : ∀ i, G i}
    (hx : ∀ f ∈ T, (∀ (y : ∀ i, G i) (a : G i), f (Function.update y i a) = f y) → f x = 0) {d : ℝ} (hd : 0 < d)
    (hfib : d * Fintype.card (G i) ≤ ((fibre i (zeroOfE E Ψ) x).card : ℝ)) :
    d * ((Fintype.card E : ℝ) ^ T.ncard)⁻¹ * Fintype.card (G i) ≤ ((fibre i (zeroOfE E (Ψ ∪ T)) x).card : ℝ) := by
  have hpp : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hg : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (fibre i (zeroOfE E Ψ) x).card := by
    have : (0 : ℝ) < ((fibre i (zeroOfE E Ψ) x).card : ℝ) := lt_of_lt_of_le (by positivity) hfib
    exact_mod_cast this
  obtain ⟨z0, hz0⟩ := Finset.card_pos.1 hpos
  rw [mem_fibre] at hz0
  obtain ⟨H₁, hH₁, -⟩ := exists_fibre_subgroupE hΨ hΨf hz0 i
  have hH₁' : ∀ z, z ∈ H₁ ↔ z ∈ fibre i (zeroOfE E Ψ) x := fun z => by
    rw [hH₁, mem_fibre, Function.update_idem]
  obtain ⟨H₂, hH₂, hidx⟩ := exists_fibre_subgroup_of_additiveE hT i x (by
    intro f hf a b
    obtain ⟨I, hI⟩ := hTf f hf
    by_cases hi : i ∈ I
    · exact hI.2.1 i hi x a b
    · have e := fun c : G i => isFormOnE_update_of_notMem hI hi x c
      have h0 : f x = 0 := hx f hf (fun y a => isFormOnE_update_of_notMem hI hi y a)
      rw [e, e, e, h0, add_zero])
  have hc₁ : d * Fintype.card (G i) ≤ (Nat.card H₁ : ℝ) := by
    rw [← card_finset_eq_of_mem_iff hH₁']; exact hfib
  have hc₂ : ((Fintype.card E : ℝ) ^ T.ncard)⁻¹ * Fintype.card (G i) ≤ (Nat.card H₂ : ℝ) := by
    have h1 := card_mul_index_real H₂
    have hidx' : (H₂.index : ℝ) ≤ (Fintype.card E : ℝ) ^ T.ncard := by exact_mod_cast hidx
    have hHc : (0 : ℝ) ≤ Nat.card H₂ := Nat.cast_nonneg _
    rw [inv_mul_le_iff₀ (by positivity), ← h1]
    exact (mul_le_mul_of_nonneg_left hidx' hHc).trans (le_of_eq (mul_comm _ _))
  have hint := density_inf H₁ H₂ hd (by positivity) hc₁ hc₂
  have hsub : (Finset.univ.filter fun z => z ∈ (H₁ ⊓ H₂ : AddSubgroup (G i))) ⊆ fibre i (zeroOfE E (Ψ ∪ T)) x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have h1 : z ∈ H₁ := hz.2.1
    have h2 : z ∈ H₂ := hz.2.2
    rw [mem_fibre, zeroOfE_union]
    exact ⟨mem_fibre.1 ((hH₁' z).1 h1), (hH₂ z).1 h2⟩
  have hle : Nat.card (H₁ ⊓ H₂ : AddSubgroup (G i)) ≤ (fibre i (zeroOfE E (Ψ ∪ T)) x).card := by
    rw [← card_filter_mem]
    exact Finset.card_le_card hsub
  exact hint.trans (by exact_mod_cast hle)

/-- A proper subvariety has a fibre at most half as large (the fibres are subgroups). -/
lemma fibre_two_le (i : ι) {Ψ Φ' : Set ((∀ i, G i) → E)} (hΨ : Ψ.Finite) (hΦ' : Φ'.Finite)
    (hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f) (hΦ'f : ∀ f ∈ Φ', ∃ I, IsFormOnE E I f)
    (hsub : zeroOfE E Ψ ⊆ zeroOfE E Φ') {y : ∀ i, G i} (hyA : y ∈ zeroOfE E Φ') (hyV : y ∉ zeroOfE E Ψ)
    (hne : (fibre i (zeroOfE E Ψ) y).Nonempty) :
    2 * (fibre i (zeroOfE E Ψ) y).card ≤ (fibre i (zeroOfE E Φ') y).card := by
  obtain ⟨z0, hz0⟩ := hne
  rw [mem_fibre] at hz0
  obtain ⟨HV, hHV, -⟩ := exists_fibre_subgroupE hΨ hΨf hz0 i
  obtain ⟨HA, hHA, -⟩ := exists_fibre_subgroupE hΦ' hΦ'f hyA i
  have hHV' : ∀ z, z ∈ HV ↔ z ∈ fibre i (zeroOfE E Ψ) y := fun z => by
    rw [hHV, mem_fibre, Function.update_idem]
  have hHA' : ∀ z, z ∈ HA ↔ z ∈ fibre i (zeroOfE E Φ') y := fun z => by rw [hHA, mem_fibre]
  have hz0' : z0 ∈ fibre i (zeroOfE E Ψ) y := mem_fibre.2 hz0
  have hle : HV ≤ HA := fun z hz => (hHA' z).2 (mem_fibre.2 (hsub (mem_fibre.1 ((hHV' z).1 hz))))
  have hdvd := AddSubgroup.card_dvd_of_le hle
  have c1 := card_finset_eq_of_mem_iff hHV'
  have c2 := card_finset_eq_of_mem_iff hHA'
  have hyi : y i ∈ fibre i (zeroOfE E Φ') y := by rw [mem_fibre, Function.update_eq_self]; exact hyA
  have hyi' : y i ∉ fibre i (zeroOfE E Ψ) y := by rw [mem_fibre, Function.update_eq_self]; exact hyV
  have hsub' : fibre i (zeroOfE E Ψ) y ⊆ fibre i (zeroOfE E Φ') y := fun z hz =>
    mem_fibre.2 (hsub (mem_fibre.1 hz))
  have hss : fibre i (zeroOfE E Ψ) y ⊂ fibre i (zeroOfE E Φ') y :=
    (Finset.ssubset_iff_of_subset hsub').2 ⟨y i, hyi, hyi'⟩
  have hlt : (fibre i (zeroOfE E Ψ) y).card < (fibre i (zeroOfE E Φ') y).card := Finset.card_lt_card hss
  have hpos : 0 < (fibre i (zeroOfE E Ψ) y).card := Finset.card_pos.2 ⟨z0, hz0'⟩
  rw [c1, c2] at hlt
  rw [c1] at hpos
  rw [c1, c2]
  obtain ⟨m, hm⟩ := hdvd
  by_contra h
  push Not at h
  have hm2 : m < 2 := by
    by_contra hm2
    push Not at hm2
    have : Nat.card HV * 2 ≤ Nat.card HV * m := Nat.mul_le_mul_left _ hm2
    omega
  interval_cases m <;> omega


end Fibres2

section AEqualsV2
variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **`A = V`** ([LukaLowCodim] L250-L252). Let `Ṽ = zeroOfE E Ψ ⊆ Ã = zeroOfE E Φ'` be
varieties defined by forms on subsets of `S`. Suppose that for every direction `i ∈ S` and every `w ∈ Ã ∩ G_S` the fibre
`Ṽ_w` has at least `d|G_i|` points, and that `|(Ã ∖ Ṽ) ∩ G_S| < d^{|S|}|G_S|`. Then `Ã ∩ G_S ⊆ Ṽ`.
(In the source `S = [k+1]`, `d = c''` and `ε < c''^{k+1}`.) -/
theorem claim_A_equals_V {S : Finset ι} {Ψ Φ' : Set ((∀ i, G i) → E)} (hΨ : IsFormSetE E S Ψ)
    (hΦ' : IsFormSetE E S Φ') (hsub : zeroOfE E Ψ ⊆ zeroOfE E Φ') (x₀ : ∀ i, G i) {d : ℝ} (hd : 0 < d)
    (hfib : ∀ i ∈ S, ∀ w ∈ Rank.slab S x₀, w ∈ zeroOfE E Φ' →
      d * Fintype.card (G i) ≤ ((fibre i (zeroOfE E Ψ) w).card : ℝ))
    (herr : (((Rank.slab S x₀).filter fun w => w ∈ zeroOfE E Φ' ∧ w ∉ zeroOfE E Ψ).card : ℝ) <
      d ^ S.card * (Rank.slab S x₀).card) :
    ∀ x ∈ Rank.slab S x₀, x ∈ zeroOfE E Φ' → x ∈ zeroOfE E Ψ := by
  intro x hx hxA
  by_contra hxV
  have hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  have hΦ'f : ∀ f ∈ Φ', ∃ I, IsFormOnE E I f := fun f hf => (hΦ'.2 f hf).imp fun I h => h.2
  have hxS : Rank.slab S x = Rank.slab S x₀ := slab_eq_of_mem' hx
  set P : (∀ i, G i) → Prop := fun w => w ∈ zeroOfE E Φ' ∧ w ∉ zeroOfE E Ψ with hP
  have key : ∀ T : Finset ι, T ⊆ S →
      d ^ T.card * (Rank.slab T x).card ≤ (((Rank.slab T x).filter P).card : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : (Rank.slab ∅ x).filter P = {x} := by
        rw [slab_empty']
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hxA, hxV⟩
      rw [this, slab_empty']
      simp
    | insert i T hiT ih =>
      intro hTS
      have hiS : i ∈ S := hTS (Finset.mem_insert_self _ _)
      have ih' := ih ((Finset.subset_insert _ _).trans hTS)
      have hg : (0 : ℝ) < Fintype.card (G i) := by exact_mod_cast Fintype.card_pos
      -- every line through a point of `Ã ∖ Ṽ` contains at least `d |G_i|` further such points
      have hline : ∀ y ∈ Rank.slab T x, P y → d * Fintype.card (G i) ≤
          ((∑ z : G i, if P (Function.update y i z) then 1 else 0 : ℕ) : ℝ) := by
        intro y hy hPy
        have hyΩ : y ∈ Rank.slab S x₀ := by
          rw [← hxS]; exact slab_mono ((Finset.subset_insert _ _).trans hTS) x hy
        have h1 := hfib i hiS y hyΩ hPy.1
        have hne : (fibre i (zeroOfE E Ψ) y).Nonempty := by
          have : (0 : ℝ) < ((fibre i (zeroOfE E Ψ) y).card : ℝ) := lt_of_lt_of_le (by positivity) h1
          exact Finset.card_pos.1 (by exact_mod_cast this)
        have h2 := fibre_two_le i hΨ.1 hΦ'.1 hΨf hΦ'f hsub hPy.1 hPy.2 hne
        have h3 : (∑ z : G i, if P (Function.update y i z) then 1 else 0 : ℕ) =
            (fibre i (zeroOfE E Φ') y \ fibre i (zeroOfE E Ψ) y).card := by
          rw [← Finset.card_filter]
          congr 1
          ext z
          simp [mem_fibre, hP]
        have h4 : (fibre i (zeroOfE E Ψ) y).card ≤ (fibre i (zeroOfE E Φ') y \ fibre i (zeroOfE E Ψ) y).card := by
          rw [Finset.card_sdiff_of_subset (fun z hz => mem_fibre.2 (hsub (mem_fibre.1 hz)))]
          omega
        rw [h3]
        exact h1.trans (by exact_mod_cast h4)
      have hsum : ((((Rank.slab (insert i T) x).filter P).card : ℕ) : ℝ) =
          ∑ y ∈ Rank.slab T x, ((∑ z : G i, if P (Function.update y i z) then 1 else 0 : ℕ) : ℝ) := by
        rw [Finset.card_filter]
        have := Rank.sum_slab_split (M := ℕ) (J := insert i T) x (j := i) (Finset.mem_insert_self _ _)
          (fun y => if P y then 1 else 0)
        rw [this, Finset.erase_insert hiT]
        push_cast
        rfl
      have hlow : (((Rank.slab T x).filter P).card : ℝ) * (d * Fintype.card (G i)) ≤
          ((((Rank.slab (insert i T) x).filter P).card : ℕ) : ℝ) := by
        rw [hsum, Finset.natCast_card_filter, Finset.sum_mul]
        refine Finset.sum_le_sum fun y hy => ?_
        by_cases hPy : P y
        · rw [if_pos hPy, one_mul]
          exact hline y hy hPy
        · rw [if_neg hPy, zero_mul]
          exact Nat.cast_nonneg _
      have hcard : (Rank.slab (insert i T) x).card = (Rank.slab T x).card * Fintype.card (G i) := by
        have := Rank.card_slab_split (J := insert i T) x (j := i) (Finset.mem_insert_self _ _)
        rwa [Finset.erase_insert hiT] at this
      rw [Finset.card_insert_of_notMem hiT, hcard, pow_succ]
      push_cast
      calc d ^ T.card * d * ((((Rank.slab T x).card : ℝ)) * Fintype.card (G i)) =
          (d ^ T.card * (Rank.slab T x).card) * (d * Fintype.card (G i)) := by ring
        _ ≤ (((Rank.slab T x).filter P).card : ℝ) * (d * Fintype.card (G i)) :=
            mul_le_mul_of_nonneg_right ih' (by positivity)
        _ ≤ _ := hlow
  have := key S le_rfl
  rw [hxS] at this
  linarith

end AEqualsV2

section Fibre2
variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **Fibre density** ([LukaLowCodim] L242). Let `V = zeroOfE E Ψ` be defined by forms
on `insert i₀ S'`, `l` a list of the coordinates of `S'` and `X` a set of points all of whose fibres have more than
`c'|G_{i₀}|` points. If `conv_k ⋯ conv_1 1_X (x) > 0` then `|V_x| ≥ c'^{2^k} |G_{i₀}|`. -/
theorem claim_fibre_density (i₀ : ι) (l : List ι) (_hi₀ : i₀ ∉ l) {Ψ : Set ((∀ i, G i) → E)}
    (hΨ : IsFormSetE E (insert i₀ l.toFinset) Ψ) {c' : ℝ} (hc' : 0 < c') (hc'1 : c' ≤ 1)
    (X : Set (∀ i, G i)) (hX : ∀ a ∈ X, c' * Fintype.card (G i₀) < ((fibre i₀ (zeroOfE E Ψ) a).card : ℝ))
    (x : ∀ i, G i) (hpos : 0 < convSeq l (X.indicator fun _ => (1 : ℝ)) x) :
    c' ^ (2 ^ l.length) * Fintype.card (G i₀) ≤ ((fibre i₀ (zeroOfE E Ψ) x).card : ℝ) := by
  obtain ⟨P, hEc, hEX, hE⟩ := exists_points_of_conv_pos (E := E) l X x hpos
  have hΨ' : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  -- each fibre is a subgroup
  have hsub : ∀ a ∈ P, ∃ H : AddSubgroup (G i₀), ∀ z, z ∈ H ↔ z ∈ fibre i₀ (zeroOfE E Ψ) a := by
    intro a ha
    have hpos' : 0 < (fibre i₀ (zeroOfE E Ψ) a).card := by
      have := hX a (hEX a ha)
      have h0 : (0 : ℝ) < c' * Fintype.card (G i₀) := by
        have : (0 : ℝ) < Fintype.card (G i₀) := by exact_mod_cast Fintype.card_pos
        positivity
      exact_mod_cast h0.trans this
    obtain ⟨z0, hz0⟩ := Finset.card_pos.1 hpos'
    rw [mem_fibre] at hz0
    obtain ⟨H, hH, -⟩ := exists_fibre_subgroupE hΨ.1 hΨ' hz0 i₀
    refine ⟨H, fun z => ?_⟩
    rw [hH, mem_fibre, Function.update_idem]
  choose! Hf hHf using hsub
  have hdens : ∀ a ∈ P, c' * Fintype.card (G i₀) ≤ (Nat.card (Hf a) : ℝ) := by
    intro a ha
    have h1 : (fibre i₀ (zeroOfE E Ψ) a).card = Nat.card (Hf a) := card_finset_eq_of_mem_iff (hHf a ha)
    rw [← h1]
    exact (hX a (hEX a ha)).le
  have hinter := density_biInf P Hf hc' hdens
  have hsub2 : (Finset.univ.filter fun z => z ∈ (⨅ a ∈ P, Hf a : AddSubgroup (G i₀))) ⊆
      fibre i₀ (zeroOfE E Ψ) x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hz' : ∀ a ∈ P, z ∈ Hf a := by
      intro a ha
      have := hz.2
      simp only [AddSubgroup.mem_iInf] at this
      exact this a ha
    rw [mem_fibre]
    intro f hf
    obtain ⟨I, hI, hfI⟩ := hΨ.2 f hf
    have hform := isFormOnE_slice hfI i₀ z
    refine hE (fun y => f (Function.update y i₀ z)) (fun j _ => IsFormOnE.addOrConstE hform j) (fun a ha => ?_)
    have := (hHf a ha z).1 (hz' a ha)
    rw [mem_fibre] at this
    exact this f hf
  have hcardle : Nat.card (⨅ a ∈ P, Hf a : AddSubgroup (G i₀)) ≤ (fibre i₀ (zeroOfE E Ψ) x).card := by
    rw [← card_filter_mem]
    exact Finset.card_le_card hsub2
  calc c' ^ (2 ^ l.length) * Fintype.card (G i₀) ≤ c' ^ P.card * Fintype.card (G i₀) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc'.le hc'1 hEc) (Nat.cast_nonneg _)
    _ ≤ Nat.card (⨅ a ∈ P, Hf a : AddSubgroup (G i₀)) := hinter
    _ ≤ _ := by exact_mod_cast hcardle


end Fibre2

section Slice

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

/-- The slice of a set of functions at `w_i = t`: `f ↦ (w ↦ f(w[i := t]))`. Its zero set is the slice
`{w : w[i := t] ∈ zeroOfE E Ψ}` of the variety, a variety in the other coordinates (L234, "a slice of a multilinear variety
is a multilinear variety"). -/
def sliceSetE (i : ι) (t : G i) (Ψ : Set ((∀ i, G i) → E)) : Set ((∀ i, G i) → E) :=
  (fun f => fun w => f (Function.update w i t)) '' Ψ

lemma mem_zeroOfE_sliceSetE {i : ι} {t : G i} {Ψ : Set ((∀ i, G i) → E)} {w : ∀ i, G i} :
    w ∈ zeroOfE E (sliceSetE i t Ψ) ↔ Function.update w i t ∈ zeroOfE E Ψ := by
  simp only [mem_zeroOfE, sliceSetE, Set.forall_mem_image]

lemma IsFormSetE.sliceSetE {S' : Finset ι} {i : ι} (_hi : i ∉ S') {Ψ : Set ((∀ i, G i) → E)}
    (h : IsFormSetE E (insert i S') Ψ) (t : G i) : IsFormSetE E S' (sliceSetE i t Ψ) := by
  refine ⟨h.1.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨I, hI, hfI⟩ := h.2 f hf
  refine ⟨I.erase i, ?_, isFormOnE_slice hfI i t⟩
  intro j hj
  obtain ⟨hji, hjI⟩ := Finset.mem_erase.1 hj
  have := hI hjI
  rw [Finset.mem_insert] at this
  exact this.resolve_left hji

lemma ncard_sliceSetE_le {i : ι} (t : G i) {Ψ : Set ((∀ i, G i) → E)} (h : Ψ.Finite) :
    (sliceSetE i t Ψ).ncard ≤ Ψ.ncard := Set.ncard_image_le h

end Slice


section DenseColumns2
variable {ι : Type v} [DecidableEq ι] [Fintype ι]

open Classical in
/-- **`LowCodim.denseColumnsLemma`** ([LukaLowCodim] L231-L242), for `k = |S'| ≥ 1` coordinates `S'` and the extra
coordinate `i₀`; see the module docstring for the deviation `+2` and the form of the fibre bound. -/
theorem denseColumns {K k : ℕ} (hIH : WeakInvE.{u, v, w} ι K k) {E : Type w} [Field E] [Fintype E] {G : ι → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]
    (S' : Finset ι) (hS' : S'.card = k) (hk : 1 ≤ k) (i₀ : ι) (hi₀ : i₀ ∉ S') (x₀ : ∀ i, G i)
    (Ψ : Set ((∀ i, G i) → E)) (hΨ : IsFormSetE E (insert i₀ S') Ψ) {c : ℝ} (hc : 0 < c)
    (hV : c * (Rank.slab (insert i₀ S') x₀).card ≤
      ((Rank.slab (insert i₀ S') x₀).filter (· ∈ zeroOfE E Ψ)).card) :
    ∃ Φ : Set ((∀ i, G i) → E), IsSysE E S' Φ ∧ (Φ.ncard : ℝ) ≤ K * (Real.logb (Fintype.card E) c⁻¹ + 2) ∧
      ∀ w ∈ Rank.slab (insert i₀ S') x₀, w ∈ zeroOfE E Φ →
        cDense (Fintype.card E) k K c ^ (2 ^ k) * Fintype.card (G i₀) ≤ ((fibre i₀ (zeroOfE E Ψ) w).card : ℝ) := by
  have hp2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
  have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast hp2
  have hppos : 0 < Fintype.card E := Fintype.card_pos
  have hOmpos : (0 : ℝ) < (Rank.slab (insert i₀ S') x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have : ((Rank.slab (insert i₀ S') x₀).filter (· ∈ zeroOfE E Ψ)).card ≤ (Rank.slab (insert i₀ S') x₀).card :=
      Finset.card_filter_le _ _
    have h2 : ((Rank.slab (insert i₀ S') x₀).filter (· ∈ zeroOfE E Ψ)).card ≤
        ((Rank.slab (insert i₀ S') x₀).card : ℝ) := by exact_mod_cast this
    nlinarith
  set c' := cDense (Fintype.card E) k K c with hc'def
  have hc'pos : 0 < c' := cDense_pos hppos k K hc
  have hc'1 : c' ≤ 1 := cDense_le_one hppos k K hc hc1
  obtain ⟨t, ht1, ht2⟩ := slice_averaging i₀ S' hi₀ x₀ (zeroOfE E Ψ) hc hc'pos hV
  -- the arity-`k` theorem for the slice `U = V_{x_{k+1}}`
  have hUset : IsFormSetE E S' (sliceSetE i₀ t Ψ) := hΨ.sliceSetE hi₀ t
  have hdens : (c / 2) * (Rank.slab S' x₀).card ≤
      ((Rank.slab S' x₀).filter (· ∈ zeroOfE E (sliceSetE i₀ t Ψ))).card := by
    simp only [mem_zeroOfE_sliceSetE]
    exact ht1
  obtain ⟨Φ, hΦ, hΦr, hΦsub⟩ := hIH E G S' hS' x₀ (sliceSetE i₀ t Ψ) hUset (c / 2) (by positivity) hdens
  have hlogb : Real.logb (Fintype.card E) (c / 2)⁻¹ ≤ Real.logb (Fintype.card E) c⁻¹ + 1 := by
    have : (c / 2)⁻¹ = 2 * c⁻¹ := by field_simp
    rw [this, Real.logb_mul (by norm_num) (inv_ne_zero hc.ne')]
    have h2 : Real.logb (Fintype.card E) 2 ≤ 1 := by
      calc Real.logb (Fintype.card E) 2 ≤ Real.logb (Fintype.card E) (Fintype.card E) := Real.logb_le_logb_of_le hp1 (by norm_num) (by exact_mod_cast hp2)
        _ = 1 := Real.logb_self_eq_one hp1
    linarith
  have hΦr' : (Φ.ncard : ℝ) ≤ K * (Real.logb (Fintype.card E) c⁻¹ + 2) := by
    refine hΦr.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  refine ⟨Φ, hΦ, hΦr', ?_⟩
  -- the fibre bound at the points of `Ω'`
  set l : List ι := S'.toList with hl
  have hlnd : l.Nodup := Finset.nodup_toList S'
  have hlf : l.toFinset = S' := Finset.toList_toFinset S'
  have hlen : l.length = k := by rw [hl, Finset.length_toList, hS']
  have hne : l ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hi₀l : i₀ ∉ l := fun h => hi₀ (by rw [← hlf]; exact List.mem_toFinset.2 h)
  have key : ∀ x ∈ Rank.slab S' x₀, x ∈ zeroOfE E Φ →
      c' ^ (2 ^ k) * Fintype.card (G i₀) ≤ ((fibre i₀ (zeroOfE E Ψ) x).card : ℝ) := by
    intro x hxs hxΦ
    set B' : Set (∀ i, G i) := {w | w ∈ zeroOfE E Φ ∧ ¬ (w ∈ Rank.slab S' x₀ ∧
        c' * Fintype.card (G i₀) < ((fibre i₀ (zeroOfE E Ψ) w).card : ℝ))} with hB'
    have hB'sub : B' ⊆ zeroOfE E Φ := fun w hw => hw.1
    have hslab : Rank.slab l.toFinset x = Rank.slab S' x₀ := by rw [hlf]; exact slab_eq_of_mem hxs
    have hcard : (((Rank.slab l.toFinset x).filter (· ∈ B')).card : ℝ) ≤
        ((2 : ℝ) ^ (2 * l.length))⁻¹ * ((Fintype.card E : ℝ) ^ (l.length * Φ.ncard))⁻¹ *
          (Rank.slab l.toFinset x).card := by
      rw [hslab, hlen]
      have hsubf : (Rank.slab S' x₀).filter (· ∈ B') ⊆
          (Rank.slab S' x₀).filter fun w => Function.update w i₀ t ∈ zeroOfE E Ψ ∧
            ((fibre i₀ (zeroOfE E Ψ) w).card : ℝ) ≤ c' * Fintype.card (G i₀) := by
        intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, ?_, ?_⟩
        · exact mem_zeroOfE_sliceSetE.1 (hΦsub hw.2.1)
        · by_contra hlt
          push Not at hlt
          exact hw.2.2 ⟨hw.1, hlt⟩
      have h1 : (((Rank.slab S' x₀).filter (· ∈ B')).card : ℝ) ≤ 2 * c⁻¹ * c' * (Rank.slab S' x₀).card :=
        (Nat.cast_le.2 (Finset.card_le_card hsubf)).trans ht2
      have h2 := parameter_choice hp2 k K Φ.ncard hc hΦr'
      calc _ ≤ 2 * c⁻¹ * c' * (Rank.slab S' x₀).card := h1
        _ ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ((Fintype.card E : ℝ) ^ (k * Φ.ncard))⁻¹ * (Rank.slab S' x₀).card :=
            mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have hpos := convvar l hlnd hne Φ.ncard Φ (by rw [hlf]; exact (IsSysE.isFormSetE hΦ)) le_rfl B' hB'sub x hxΦ
      (by convert hcard)
    have hΨ' : IsFormSetE E (insert i₀ l.toFinset) Ψ := by rw [hlf]; exact hΨ
    have hfin := claim_fibre_density i₀ l hi₀l hΨ' hc'pos hc'1 (zeroOfE E Φ \ B') (fun a ha => by
      have h1 : ¬ (a ∈ zeroOfE E Φ ∧ ¬ (a ∈ Rank.slab S' x₀ ∧
          c' * Fintype.card (G i₀) < ((fibre i₀ (zeroOfE E Ψ) a).card : ℝ))) := ha.2
      by_contra hcon
      exact h1 ⟨ha.1, fun h => hcon h.2⟩) x hpos
    rw [hlen] at hfin
    exact hfin
  intro w hw hwΦ
  set x := Function.update w i₀ (x₀ i₀) with hx
  have hxs : x ∈ Rank.slab S' x₀ := by
    rw [Rank.mem_slab] at hw ⊢
    intro j hj
    by_cases hji : j = i₀
    · subst hji; simp [hx]
    · rw [hx, Function.update_of_ne hji]
      exact hw j (by simp [hji, hj])
  have hxΦ : x ∈ zeroOfE E Φ := by
    intro f hf
    obtain ⟨I, hI, -, hfI⟩ := hΦ.2 f hf
    have : i₀ ∉ I := fun h => hi₀ (hI h)
    rw [hx, isFormOnE_update_of_notMem hfI this]
    exact hwΦ f hf
  have := key x hxs hxΦ
  rwa [hx, fibre_update] at this


end DenseColumns2

section Core

variable {E : Type*} [Field E] [Fintype E] {H : Type*} [AddCommGroup H] [Module E H] [Finite H]

instance : Finite (Module.Dual E H) := by
  have : Module.Finite E H := Module.Finite.of_finite
  have : Module.Finite E (Module.Dual E H) := Module.Finite.linearMap E E H E
  exact Module.finite_of_finite E

/-- For `v ≠ 0` exactly `|H^*|/p` functionals vanish at `v`. -/
lemma card_dual_vanishingE {v : H} (hv : v ≠ 0) :
    Nat.card (Module.Dual E H) = Fintype.card E * Nat.card {ℓ : Module.Dual E H // ℓ v = 0} := by
  haveI : Fintype (Module.Dual E H) := Fintype.ofFinite _
  let e : Module.Dual E H →+ E := AddMonoidHom.mk' (fun ℓ => ℓ v) (fun a b => by simp)
  have hsurj : ∀ t : E, t ∈ Set.range e := by
    intro t
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual E H, ℓ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff E v).1 hcon)
    refine ⟨(t / ℓ v) • ℓ, ?_⟩
    simp [e, hℓ]
  have h1 : Fintype.card (Module.Dual E H) = ∑ t : E, #{ℓ | e ℓ = t} := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := e) (t := Finset.univ) (fun _ _ => mem_univ _)]
  have h2 : ∀ t : E, #{ℓ | e ℓ = t} = #{ℓ | e ℓ = 0} := fun t =>
    AddMonoidHom.card_fiber_eq_of_mem_range e (hsurj t) (hsurj 0)
  have h3 : Fintype.card E = Fintype.card E := rfl
  rw [Nat.card_eq_fintype_card, h1]
  simp only [h2, Finset.sum_const, Finset.card_univ, h3, smul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [e]

/-- **Core of `BohrApprox`.** -/
theorem exists_functionalsE {X : Type*} [Fintype X] (A : X → H) (s : ℕ) :
    ∃ L : Fin s → Module.Dual E H,
      ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) ≤ ((Fintype.card E : ℝ) ^ s)⁻¹ * Fintype.card X := by
  haveI : Fintype (Module.Dual E H) := Fintype.ofFinite _
  set D : ℝ := (Fintype.card (Module.Dual E H) : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  -- number of `L` vanishing on a nonzero vector
  have hfib : ∀ v : H, v ≠ 0 →
      ((univ.filter fun L : Fin s → Module.Dual E H => ∀ i, L i v = 0).card : ℝ) * (Fintype.card E : ℝ) ^ s = D ^ s := by
    intro v hv
    have h1 := card_dual_vanishingE (E := E) hv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 : (univ.filter fun L : Fin s → Module.Dual E H => ∀ i, L i v = 0) =
        Fintype.piFinset (fun _ : Fin s => univ.filter fun ℓ : Module.Dual E H => ℓ v = 0) := by
      ext L; simp [Fintype.mem_piFinset]
    rw [h2, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (D : ℝ) = (Fintype.card E : ℝ) * (#(univ.filter fun ℓ : Module.Dual E H => ℓ v = 0) : ℝ) := by
      rw [hD]; exact_mod_cast h1
    rw [h3, mul_pow]
    push_cast
    ring
  -- double counting
  set Nne : ℝ := ((univ.filter fun x : X => A x ≠ 0).card : ℝ) with hNne
  have hsum : ∑ L : Fin s → Module.Dual E H,
      ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) = Nne * (D ^ s / (Fintype.card E : ℝ) ^ s) := by
    have : ∀ L : Fin s → Module.Dual E H, ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) =
        ∑ x : X, if A x ≠ 0 ∧ ∀ i, L i (A x) = 0 then (1 : ℝ) else 0 := by
      intro L
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : A x ≠ 0 <;> by_cases h2 : ∀ i, L i (A x) = 0 <;> simp [h1, h2]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ x : X, (∑ L : Fin s → Module.Dual E H, if A x ≠ 0 ∧ ∀ i, L i (A x) = 0 then (1 : ℝ) else 0) =
        if A x ≠ 0 then D ^ s / (Fintype.card E : ℝ) ^ s else 0 := by
      intro x
      by_cases hx : A x ≠ 0
      · rw [Finset.sum_boole]
        have e : (univ.filter fun L : Fin s → Module.Dual E H => A x ≠ 0 ∧ ∀ i, L i (A x) = 0) =
            univ.filter fun L : Fin s → Module.Dual E H => ∀ i, L i (A x) = 0 := by
          ext L; simp [hx]
        rw [e, if_pos hx, eq_div_iff (by positivity)]
        exact hfib _ hx
      · simp [hx]
    simp only [this]
    rw [hNne, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : A x ≠ 0 <;> simp [hx]
  -- pigeonhole
  have hcardL : (Fintype.card (Fin s → Module.Dual E H) : ℝ) = D ^ s := by
    simp [hD]
  have hle : ∑ L : Fin s → Module.Dual E H,
      ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) ≤
        ∑ _L : Fin s → Module.Dual E H, ((Fintype.card E : ℝ) ^ s)⁻¹ * Fintype.card X := by
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL]
    have hNle : Nne ≤ Fintype.card X := by
      rw [hNne]; exact_mod_cast (Finset.card_le_univ _)
    have hpp : 0 < (Fintype.card E : ℝ) ^ s := by positivity
    have hDs : 0 < D ^ s := by positivity
    rw [show Nne * (D ^ s / (Fintype.card E : ℝ) ^ s) = D ^ s * (Nne * ((Fintype.card E : ℝ) ^ s)⁻¹) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ hDs.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNle (inv_nonneg.2 hpp.le)
  obtain ⟨L, -, hL⟩ := Finset.exists_le_of_sum_le univ_nonempty hle
  exact ⟨L, hL⟩


end Core

section Mixed2
variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **`externalApprox`, mixed-linear form** (the amendment; see the module docstring). -/
theorem externalApproxMixedE {S : Finset ι} {Ψ : Set ((∀ i, G i) → E)} (hΨ : IsFormSetE E S Ψ)
    (hne : (zeroOfE E Ψ).Nonempty) (x₀ : ∀ i, G i) (s : ℕ) :
    ∃ Φ : Set ((∀ i, G i) → E), IsSysE E S Φ ∧ Φ.ncard ≤ 2 ^ S.card * s ∧ zeroOfE E Ψ ⊆ zeroOfE E Φ ∧
      (((Rank.slab S x₀).filter fun x => x ∈ zeroOfE E Φ ∧ x ∉ zeroOfE E Ψ).card : ℝ) ≤
        (2 : ℝ) ^ S.card * ((Fintype.card E : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card := by
  obtain ⟨v, hv⟩ := hne
  -- the block of forms on `I`
  let ΨI : Finset ι → Set ((∀ i, G i) → E) := fun I => {f | f ∈ Ψ ∧ IsFormOnE E I f}
  have hΨIfin : ∀ I, (ΨI I).Finite := fun I => hΨ.1.subset fun f hf => hf.1
  let A : (I : Finset ι) → ↥(Rank.slab S x₀) → (ΨI I → E) := fun I x f => f.1 x.1
  have hfin : ∀ I, Finite (ΨI I) := fun I => (hΨIfin I).to_subtype
  have hex : ∀ I : Finset ι, ∃ L : Fin s → Module.Dual (E) (ΨI I → E),
      (((Finset.univ : Finset ↥(Rank.slab S x₀)).filter fun x => (∀ i, L i (A I x) = 0) ∧ A I x ≠ 0).card : ℝ) ≤
        ((Fintype.card E : ℝ) ^ s)⁻¹ * Fintype.card ↥(Rank.slab S x₀) := by
    intro I
    haveI := hfin I
    obtain ⟨L, hL⟩ := exists_functionalsE (E := E) (A I) s
    refine ⟨L, ?_⟩
    convert hL using 3
    ext x
    simp only [Finset.mem_filter]
  choose L hL using hex
  -- the forms `ℓ ∘ (forms on I)`
  let form : (I : Finset ι) → Fin s → ((∀ i, G i) → E) := fun I m x => L I m (fun f => f.1 x)
  have hform : ∀ I m, IsFormOnE E I (form I m) := by
    intro I m
    refine ⟨fun x y h => ?_, fun i hi x a b => ?_, fun i hi x c a => ?_⟩
    · have : (fun f : ΨI I => f.1 x) = fun f => f.1 y := funext fun f => f.2.2.1 x y h
      simp only [form, this]
    · have : (fun f : ΨI I => f.1 (Function.update x i (a + b))) =
          (fun f => f.1 (Function.update x i a)) + (fun f => f.1 (Function.update x i b)) :=
        funext fun f => f.2.2.2.1 i hi x a b
      simp only [form, this, map_add]
    · have : (fun f : ΨI I => f.1 (Function.update x i (c • a))) =
          c • (fun f => f.1 (Function.update x i a)) :=
        funext fun f => f.2.2.2.2 i hi x c a
      simp only [form, this, map_smul, smul_eq_mul]
  let idx : Type _ := {I : Finset ι // I ∈ S.powerset.filter fun I => I.Nonempty} × Fin s
  let Φ : Set ((∀ i, G i) → E) := Set.range fun q : idx => form q.1.1 q.2
  have hΦfin : Φ.Finite := Set.finite_range _
  have hΦ : IsSysE E S Φ := by
    refine ⟨hΦfin, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hq := Finset.mem_filter.1 q.1.2
    exact ⟨q.1.1, Finset.mem_powerset.1 hq.1, hq.2, hform _ _⟩
  have hΦcard : Φ.ncard ≤ 2 ^ S.card * s := by
    calc Φ.ncard ≤ Nat.card idx := by
          have := Set.ncard_image_le (s := (Set.univ : Set idx)) (f := fun q : idx => form q.1.1 q.2) Set.finite_univ
          rw [Set.image_univ, Set.ncard_univ] at this
          exact this
      _ = (S.powerset.filter fun I => I.Nonempty).card * s := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      _ ≤ 2 ^ S.card * s := by
          refine Nat.mul_le_mul_right _ ?_
          calc (S.powerset.filter fun I => I.Nonempty).card ≤ S.powerset.card := Finset.card_filter_le _ _
            _ = 2 ^ S.card := Finset.card_powerset S
  refine ⟨Φ, hΦ, hΦcard, ?_, ?_⟩
  · intro x hx
    rintro _ ⟨q, rfl⟩
    show L q.1.1 q.2 (fun f => f.1 x) = 0
    have : (fun f : ΨI q.1.1 => f.1 x) = 0 := funext fun f => hx f.1 f.2.1
    rw [this, map_zero]
  · -- the error
    set err : Finset (∀ i, G i) := (Rank.slab S x₀).filter fun x => x ∈ zeroOfE E Φ ∧ x ∉ zeroOfE E Ψ with herr
    set Is : Finset (Finset ι) := S.powerset.filter fun I => I.Nonempty with hIs
    let errI : Finset ι → Finset (∀ i, G i) := fun I =>
      ((Finset.univ : Finset ↥(Rank.slab S x₀)).filter fun x => (∀ i, L I i (A I x) = 0) ∧ A I x ≠ 0).image Subtype.val
    have hsub : err ⊆ Is.biUnion errI := by
      intro x hx
      rw [herr, Finset.mem_filter] at hx
      obtain ⟨hxs, hxΦ, hxΨ⟩ := hx
      simp only [mem_zeroOfE, not_forall] at hxΨ
      obtain ⟨f, hf, hfx⟩ := hxΨ
      obtain ⟨I, hIS, hfI⟩ := hΨ.2 f hf
      have hIne : I.Nonempty := by
        by_contra hI
        rw [Finset.not_nonempty_iff_eq_empty] at hI
        subst hI
        have : f x = f v := hfI.1 x v (fun i hi => absurd hi (Finset.notMem_empty i))
        exact hfx (this.trans (hv f hf))
      have hIs' : I ∈ Is := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIS, hIne⟩
      refine Finset.mem_biUnion.2 ⟨I, hIs', ?_⟩
      refine Finset.mem_image.2 ⟨⟨x, hxs⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun m => ?_, ?_⟩
      · have := hxΦ (form I m) ⟨⟨⟨I, hIs'⟩, m⟩, rfl⟩
        exact this
      · intro h0
        have := congrFun h0 ⟨f, hf, hfI⟩
        exact hfx this
    calc (err.card : ℝ) ≤ (Is.biUnion errI).card := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ I ∈ Is, ((errI I).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ I ∈ Is, ((Fintype.card E : ℝ) ^ s)⁻¹ * Fintype.card ↥(Rank.slab S x₀) := by
          refine Finset.sum_le_sum fun I _ => ?_
          calc ((errI I).card : ℝ) ≤ (((Finset.univ : Finset ↥(Rank.slab S x₀)).filter fun x => (∀ i, L I i (A I x) = 0) ∧
              A I x ≠ 0).card : ℝ) := by exact_mod_cast Finset.card_image_le
            _ ≤ _ := hL I
      _ = Is.card * (((Fintype.card E : ℝ) ^ s)⁻¹ * Fintype.card ↥(Rank.slab S x₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ S.card * ((Fintype.card E : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card := by
          have h1 : (Is.card : ℝ) ≤ (2 : ℝ) ^ S.card := by
            have : Is.card ≤ 2 ^ S.card :=
              (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_powerset S))
            exact_mod_cast this
          have h2 : (Fintype.card ↥(Rank.slab S x₀) : ℝ) = (Rank.slab S x₀).card := by
            simp
          rw [h2]
          have h3 : (0 : ℝ) ≤ ((Fintype.card E : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card := by positivity
          calc (Is.card : ℝ) * (((Fintype.card E : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card)
              ≤ (2 : ℝ) ^ S.card * (((Fintype.card E : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card) :=
                mul_le_mul_of_nonneg_right h1 h3
            _ = _ := by ring


end Mixed2

section Aux2
variable {E : Type*} [Field E] [Fintype E] {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

/-- A nonempty variety of forms on subsets contains `0` (the constant forms vanish). -/
lemma zero_mem_zeroOfE_of_nonempty {Ψ : Set ((∀ i, G i) → E)} (hΨ : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f)
    {v : ∀ i, G i} (hv : v ∈ zeroOfE E Ψ) : (0 : ∀ i, G i) ∈ zeroOfE E Ψ := by
  intro f hf
  obtain ⟨I, hI⟩ := hΨ f hf
  by_cases hne : I.Nonempty
  · obtain ⟨i, hi⟩ := hne
    have h0 := isFormOnE_map_update_zero hI hi (0 : ∀ i, G i)
    have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    rwa [e] at h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [hI.1 0 v (fun i hi => absurd hi (Finset.notMem_empty i))]
    exact hv f hf

/-- Varieties defined by forms on subsets of `S` do not depend on the coordinates outside `S`. -/
lemma piecewise_mem_zeroOfE_iff {S : Finset ι} {Φ : Set ((∀ i, G i) → E)}
    (hΦ : ∀ f ∈ Φ, ∃ I ⊆ S, IsFormOnE E I f) (y x₀ : ∀ i, G i) :
    S.piecewise y x₀ ∈ zeroOfE E Φ ↔ y ∈ zeroOfE E Φ := by
  have : ∀ f ∈ Φ, f (S.piecewise y x₀) = f y := by
    intro f hf
    obtain ⟨I, hI, hfI⟩ := hΦ f hf
    refine hfI.1 _ _ fun j hj => ?_
    exact Finset.piecewise_eq_of_mem _ _ _ (hI hj)
  constructor
  · intro h f hf; rw [← this f hf]; exact h f hf
  · intro h f hf; rw [this f hf]; exact h f hf



end Aux2

section Step2
variable {ι : Type v} [DecidableEq ι] [Fintype ι]

open Classical in
/-- **Inductive step** ([LukaLowCodim] L248-L254): arity `k ≥ 1` with constant `K` implies arity
`k+1` with constant `Kstep k K`. -/
theorem weakinverse_stepE {K k : ℕ} (hk : 1 ≤ k) (hIH : WeakInvE.{u, v, w} ι K k) :
    WeakInvE.{u, v, w} ι (Kstep k K) (k + 1) := by
  intro E hE1 hE2 G hG1 hG2 hG3 S hS x₀ Ψ hΨ c hc hV
  have hp2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
  have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < Fintype.card E := by linarith
  have hppos : 0 < Fintype.card E := Fintype.card_pos
  have hΨf : ∀ f ∈ Ψ, ∃ I, IsFormOnE E I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  have hOmpos : (0 : ℝ) < (Rank.slab S x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have h2 : (((Rank.slab S x₀).filter (· ∈ zeroOfE E Ψ)).card : ℝ) ≤ ((Rank.slab S x₀).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb (Fintype.card E) c⁻¹ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.logb_nonneg hp1 (one_le_inv_iff₀.2 ⟨hc, hc1⟩)
  have hcpos : 0 < cDense (Fintype.card E) k K c := cDense_pos hppos k K hc
  have hc1' : cDense (Fintype.card E) k K c ≤ 1 := cDense_le_one hppos k K hc hc1
  obtain ⟨cd, hcd⟩ : ∃ cd : ℝ, cd = cDense (Fintype.card E) k K c ^ (2 ^ k) := ⟨_, rfl⟩
  have hcdpos : 0 < cd := by rw [hcd]; exact pow_pos hcpos _
  have hcd1 : cd ≤ 1 := by rw [hcd]; exact pow_le_one₀ hcpos.le hc1'
  -- `V` is nonempty, hence contains `0`
  have hfpos : 0 < ((Rank.slab S x₀).filter (· ∈ zeroOfE E Ψ)).card := by
    have : (0 : ℝ) < (((Rank.slab S x₀).filter (· ∈ zeroOfE E Ψ)).card : ℝ) := lt_of_lt_of_le (by positivity) hV
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hfpos
  have hv0 : (0 : ∀ i, G i) ∈ zeroOfE E Ψ := zero_mem_zeroOfE_of_nonempty hΨf (Finset.mem_filter.1 hv).2
  -- (1) the varieties `W^{(i)}` of dense columns
  have hdc : ∀ i ∈ S, ∃ Φ : Set ((∀ i, G i) → E), IsSysE E (S.erase i) Φ ∧
      (Φ.ncard : ℝ) ≤ K * (L + 2) ∧ ∀ w ∈ Rank.slab S x₀, w ∈ zeroOfE E Φ →
        cd * Fintype.card (G i) ≤ ((fibre i (zeroOfE E Ψ) w).card : ℝ) := by
    intro i hi
    have hcard : (S.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hS]; rfl
    have hins : insert i (S.erase i) = S := Finset.insert_erase hi
    have hΨ2 : IsFormSetE E (insert i (S.erase i)) Ψ := by rwa [hins]
    have hV2 : c * (Rank.slab (insert i (S.erase i)) x₀).card ≤
        ((Rank.slab (insert i (S.erase i)) x₀).filter (· ∈ zeroOfE E Ψ)).card := by rwa [hins]
    obtain ⟨Φ, h1, h2, h3⟩ := denseColumns hIH (S.erase i) hcard hk i (Finset.notMem_erase i S) x₀ Ψ hΨ2 hc hV2
    rw [hins] at h3
    exact ⟨Φ, h1, by rw [hL]; exact h2, by rw [hcd]; exact h3⟩
  choose! Φ hΦsys hΦr hΦfib using hdc
  -- (2) the system `T` of all their forms
  let T : Set ((∀ i, G i) → E) := ⋃ i ∈ S, Φ i
  have hTsys : IsSysE E S T := by
    refine ⟨Set.Finite.biUnion S.finite_toSet fun i hi => (hΦsys i hi).1, ?_⟩
    intro f hf
    simp only [T, Set.mem_iUnion] at hf
    obtain ⟨i, hi, hfi⟩ := hf
    obtain ⟨I, hI, hne, hfI⟩ := (hΦsys i hi).2 f hfi
    exact ⟨I, hI.trans (Finset.erase_subset i S), hne, hfI⟩
  have hTcard : (T.ncard : ℝ) ≤ (k + 1) * (K * (L + 2)) := by
    have h1 : T.ncard ≤ ∑ i ∈ S, (Φ i).ncard := ncard_biUnion_le S Φ fun i hi => (hΦsys i hi).1
    have h2 : (∑ i ∈ S, ((Φ i).ncard : ℝ)) ≤ S.card • ((K : ℝ) * (L + 2)) :=
      Finset.sum_le_card_nsmul _ _ _ fun i hi => hΦr i hi
    have h3 : (T.ncard : ℝ) ≤ ∑ i ∈ S, ((Φ i).ncard : ℝ) := by exact_mod_cast h1
    rw [nsmul_eq_mul, hS] at h2
    push_cast at h2
    exact h3.trans h2
  have hTzero : ∀ w, w ∈ zeroOfE E T → ∀ i ∈ S, w ∈ zeroOfE E (Φ i) := by
    intro w hw i hi f hf
    exact hw f (Set.mem_biUnion hi hf)
  -- (3) the fibres of `Ṽ = V ∩ zeroOfE E T`
  obtain ⟨tn, htn⟩ : ∃ tn : ℕ, tn = T.ncard := ⟨_, rfl⟩
  have hTcard' : (tn : ℝ) ≤ (k + 1) * (K * (L + 2)) := by rw [htn]; exact hTcard
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = cd * ((Fintype.card E : ℝ) ^ tn)⁻¹ := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by
    have : ((Fintype.card E : ℝ) ^ tn)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
    rw [hd]
    calc cd * ((Fintype.card E : ℝ) ^ tn)⁻¹ ≤ 1 * 1 := mul_le_mul hcd1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hTfin : T.Finite := hTsys.1
  have hTf : ∀ f ∈ T, ∃ I, IsFormOnE E I f := fun f hf => (hTsys.2 f hf).imp fun I h => h.2.2
  have hfibT : ∀ i ∈ S, ∀ w ∈ Rank.slab S x₀, w ∈ zeroOfE E T →
      d * Fintype.card (G i) ≤ ((fibre i (zeroOfE E (Ψ ∪ T)) w).card : ℝ) := by
    intro i hi w hw hwT
    have h1 := hΦfib i hi w hw (hTzero w hwT i hi)
    have := claim_tilde_V_fibres i hΨ.1 hTfin hΨf hTf (x := w) (fun f hf _ => hwT f hf) hcdpos h1
    rw [hd, htn]
    exact this
  -- (4) external approximation
  have hΨTset : IsFormSetE E S (Ψ ∪ T) := by
    refine ⟨hΨ.1.union hTfin, ?_⟩
    intro f hf
    rcases hf with hf | hf
    · exact hΨ.2 f hf
    · obtain ⟨I, hI, -, hfI⟩ := hTsys.2 f hf
      exact ⟨I, hI, hfI⟩
  have hne : (zeroOfE E (Ψ ∪ T)).Nonempty :=
    ⟨0, by rw [zeroOfE_union]; exact ⟨hv0, hTsys.zero_mem⟩⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 : ℝ) ^ (k + 2) * (d ^ (k + 1))⁻¹ := ⟨_, rfl⟩
  have hdk : 0 < d ^ (k + 1) := pow_pos hdpos _
  have hX1 : 1 ≤ X := by
    rw [hX]
    have h1 : 1 ≤ (d ^ (k + 1))⁻¹ := one_le_inv_iff₀.2 ⟨hdk, pow_le_one₀ hdpos.le hd1⟩
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 2) := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 zero_le_one (by positivity)
  have hX0 : 0 < X := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈Real.logb (Fintype.card E) X⌉₊ := ⟨_, rfl⟩
  have hlogX : 0 ≤ Real.logb (Fintype.card E) X := Real.logb_nonneg hp1 hX1
  have hps : X ≤ (Fintype.card E : ℝ) ^ s := by
    have h1 : Real.logb (Fintype.card E) X ≤ (s : ℝ) := by rw [hs]; exact Nat.le_ceil _
    calc X = (Fintype.card E : ℝ) ^ (Real.logb (Fintype.card E) X) := (Real.rpow_logb hp0 hp1.ne' hX0).symm
      _ ≤ (Fintype.card E : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le h1
      _ = (Fintype.card E : ℝ) ^ s := Real.rpow_natCast _ _
  obtain ⟨ΦA, hΦA, hΦAcard, hΦAsub, hΦAerr⟩ := externalApproxMixedE hΨTset hne x₀ s
  rw [hS] at hΦAcard hΦAerr
  -- (5) `Ã = Ṽ` on `G_S`
  have hΦ'set : IsFormSetE E S (ΦA ∪ T) := IsSysE.isFormSetE (hΦA.union hTsys)
  have hsub : zeroOfE E (Ψ ∪ T) ⊆ zeroOfE E (ΦA ∪ T) := by
    intro x hx
    rw [zeroOfE_union] at hx ⊢
    exact ⟨hΦAsub (by rw [zeroOfE_union]; exact hx), hx.2⟩
  have herr : (((Rank.slab S x₀).filter fun w => w ∈ zeroOfE E (ΦA ∪ T) ∧ w ∉ zeroOfE E (Ψ ∪ T)).card : ℝ) <
      d ^ S.card * (Rank.slab S x₀).card := by
    have h1 : ((Rank.slab S x₀).filter fun w => w ∈ zeroOfE E (ΦA ∪ T) ∧ w ∉ zeroOfE E (Ψ ∪ T)) ⊆
        (Rank.slab S x₀).filter fun x => x ∈ zeroOfE E ΦA ∧ x ∉ zeroOfE E (Ψ ∪ T) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      rw [zeroOfE_union] at hw
      exact ⟨hw.1, hw.2.1.1, hw.2.2⟩
    have h2 : (((Rank.slab S x₀).filter fun w => w ∈ zeroOfE E (ΦA ∪ T) ∧ w ∉ zeroOfE E (Ψ ∪ T)).card : ℝ) ≤
        (2 : ℝ) ^ (k + 1) * ((Fintype.card E : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card :=
      (Nat.cast_le.2 (Finset.card_le_card h1)).trans hΦAerr
    have h3 : (2 : ℝ) ^ (k + 1) * ((Fintype.card E : ℝ) ^ s)⁻¹ < d ^ (k + 1) := by
      have h4 : ((Fintype.card E : ℝ) ^ s)⁻¹ ≤ X⁻¹ := inv_anti₀ hX0 hps
      have h5 : X⁻¹ = (2 : ℝ)⁻¹ ^ (k + 2) * d ^ (k + 1) := by
        rw [hX, mul_inv, inv_inv, inv_pow]
      calc (2 : ℝ) ^ (k + 1) * ((Fintype.card E : ℝ) ^ s)⁻¹ ≤ (2 : ℝ) ^ (k + 1) * X⁻¹ :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 2) * d ^ (k + 1)) := by rw [h5]
        _ = d ^ (k + 1) / 2 := by
            rw [inv_pow]; field_simp; ring
        _ < d ^ (k + 1) := by linarith
    rw [hS]
    calc _ ≤ _ := h2
      _ < d ^ (k + 1) * (Rank.slab S x₀).card := mul_lt_mul_of_pos_right h3 hOmpos
  have hAV := claim_A_equals_V (Ψ := Ψ ∪ T) (Φ' := ΦA ∪ T) hΨTset hΦ'set hsub x₀ hdpos
    (fun i hi w hw hwA => hfibT i hi w hw (by rw [zeroOfE_union] at hwA; exact hwA.2)) herr
  -- (6) conclusion
  have hFsys : IsSysE E S (ΦA ∪ T) := hΦA.union hTsys
  refine ⟨ΦA ∪ T, hFsys, ?_, ?_⟩
  · -- (7) the codimension count
    rw [← hL]
    have hcardU : ((ΦA ∪ T).ncard : ℝ) ≤ (ΦA.ncard : ℝ) + tn := by
      have := Set.ncard_union_le ΦA T
      rw [← htn] at this
      exact_mod_cast this
    -- `log_p d⁻¹`
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * k + 1) + 2 * k * K + (k * K + 1) * L := ⟨_, rfl⟩
    have hlog2 : Real.logb (Fintype.card E) 2 ≤ 1 := by
      calc Real.logb (Fintype.card E) 2 ≤ Real.logb (Fintype.card E) (Fintype.card E) := Real.logb_le_logb_of_le hp1 (by norm_num) (by exact_mod_cast hp2)
        _ = 1 := Real.logb_self_eq_one hp1
    have hcinv : Real.logb (Fintype.card E) (cDense (Fintype.card E) k K c)⁻¹ ≤ Q := by
      have e : (cDense (Fintype.card E) k K c)⁻¹ = (2 : ℝ) ^ (2 * k + 1) * (Fintype.card E : ℝ) ^ (2 * k * K) * (c⁻¹) ^ (k * K + 1) := by
        unfold cDense
        simp only [mul_inv, inv_inv, inv_pow]
      rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hp1]
      have : (2 * k + 1 : ℝ) * Real.logb (Fintype.card E) 2 ≤ 2 * k + 1 := by
        have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * k + 1)
        simpa using this
      push_cast
      rw [hQ, hL]
      nlinarith [this]
    have hdinv : Real.logb (Fintype.card E) d⁻¹ ≤ 2 ^ k * Q + tn := by
      have e : d⁻¹ = ((cDense (Fintype.card E) k K c)⁻¹) ^ (2 ^ k) * (Fintype.card E : ℝ) ^ tn := by
        rw [hd, hcd, mul_inv, inv_inv, inv_pow]
      rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one hp1]
      have := mul_le_mul_of_nonneg_left hcinv (by positivity : (0 : ℝ) ≤ 2 ^ k)
      push_cast
      linarith
    have hlogX' : Real.logb (Fintype.card E) X ≤ (k + 2) + (k + 1) * (2 ^ k * Q + tn) := by
      have e : X = (2 : ℝ) ^ (k + 2) * (d⁻¹) ^ (k + 1) := by rw [hX, inv_pow]
      rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
      have h1 : ((k + 2 : ℕ) : ℝ) * Real.logb (Fintype.card E) 2 ≤ (k + 2 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
        simpa using this
      have h2 : ((k + 1 : ℕ) : ℝ) * Real.logb (Fintype.card E) d⁻¹ ≤ (k + 1 : ℕ) * (2 ^ k * Q + tn) :=
        mul_le_mul_of_nonneg_left hdinv (by positivity)
      push_cast at h1 h2 ⊢
      linarith
    have hsr : (s : ℝ) ≤ (k + 3) + (k + 1) * (2 ^ k * Q + tn) := by
      have := Nat.ceil_lt_add_one hlogX
      rw [← hs] at this
      linarith
    have hΦAr : (ΦA.ncard : ℝ) ≤ 2 ^ (k + 1) * s := by exact_mod_cast hΦAcard
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hτ : (tn : ℝ) ≤ (k + 1) * (K * (L + 2)) := hTcard'
    have h2k : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
    calc ((ΦA ∪ T).ncard : ℝ) ≤ 2 ^ (k + 1) * ((k + 3) + (k + 1) * (2 ^ k * Q + ((k + 1) * (K * (L + 2))))) +
          (k + 1) * (K * (L + 2)) := by
          refine hcardU.trans ?_
          have h1 : (s : ℝ) ≤ (k + 3) + (k + 1) * (2 ^ k * Q + ((k + 1) * (K * (L + 2)))) := by
            refine hsr.trans ?_
            have : (tn : ℝ) ≤ (k + 1) * (K * (L + 2)) := hτ
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
          have h2 := mul_le_mul_of_nonneg_left h1 h2k
          linarith
      _ = ((Astep k K : ℕ) : ℝ) + ((Bstep k K : ℕ) : ℝ) * L := by
          rw [hQ]; unfold Astep Bstep; push_cast; ring
      _ ≤ (Kstep k K : ℝ) * (L + 1) := by
          have := affine_le ((Astep k K : ℕ) : ℝ) ((Bstep k K : ℕ) : ℝ) L (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL0
          unfold Kstep
          push_cast at this ⊢
          exact this
  · -- `zeroOfE E (ΦA ∪ T) ⊆ zeroOfE E Ψ`
    intro y hy
    have hFform : ∀ f ∈ ΦA ∪ T, ∃ I ⊆ S, IsFormOnE E I f := fun f hf =>
      (hFsys.2 f hf).imp fun I h => ⟨h.1, h.2.2⟩
    have hy' : S.piecewise y x₀ ∈ zeroOfE E (ΦA ∪ T) := (piecewise_mem_zeroOfE_iff hFform y x₀).2 hy
    have h1 := hAV _ (piecewise_mem_slab S y x₀) hy'
    rw [zeroOfE_union] at h1
    exact (piecewise_mem_zeroOfE_iff hΨ.2 y x₀).1 h1.1


end Step2

section Induction2

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

/-- Arity `0`: a variety depending on no coordinate and nonempty is the whole space. -/
theorem weakinverse_zeroE : WeakInvE.{u, v, w} ι 1 0 := by
  intro E _ _ G _ _ _ S hS x₀ Ψ hΨ c hc hV
  have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
  subst hS0
  have hOmpos : (0 : ℝ) < (Rank.slab (∅ : Finset ι) x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hc1 : c ≤ 1 := by
    by_contra h
    push Not at h
    have h2 : (((Rank.slab (∅ : Finset ι) x₀).filter (· ∈ zeroOfE E Ψ)).card : ℝ) ≤
        ((Rank.slab (∅ : Finset ι) x₀).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    nlinarith
  have hfpos : 0 < ((Rank.slab (∅ : Finset ι) x₀).filter (· ∈ zeroOfE E Ψ)).card := by
    have : (0 : ℝ) < (((Rank.slab (∅ : Finset ι) x₀).filter (· ∈ zeroOfE E Ψ)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hV
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hfpos
  rw [Finset.mem_filter] at hv
  refine ⟨∅, ⟨Set.finite_empty, fun f hf => absurd hf (Set.notMem_empty f)⟩, ?_, ?_⟩
  · have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
    have : 0 ≤ Real.logb (Fintype.card E) c⁻¹ := Real.logb_nonneg hp1 (one_le_inv_iff₀.2 ⟨hc, hc1⟩)
    simp only [Set.ncard_empty, Nat.cast_zero, Nat.cast_one, one_mul]
    linarith
  · intro x _ f hf
    obtain ⟨I, hI, hfI⟩ := hΨ.2 f hf
    have hI0 : I = ∅ := Finset.subset_empty.1 hI
    subst hI0
    rw [hfI.1 x v (fun i hi => absurd hi (Finset.notMem_empty i))]
    exact hv.2 f hf

/-- **Induction on the arity**: `WeakInvE ι (Kseq n) n` for every `n`. -/
theorem weakInvE_Kseq (n : ℕ) : WeakInvE.{u, v, w} ι (Kseq n) n := by
  match n with
  | 0 => exact weakinverse_zeroE
  | 1 => exact weakinverse_base_caseE
  | (n + 2) => exact weakinverse_stepE (Nat.succ_le_succ (Nat.zero_le n)) (weakInvE_Kseq (n + 1))

/-- **Milicevic's dense-multilinear-variety theorem over an arbitrary finite field** (`E`-version of
`LowCodim.weakinverse`): for each `n` there is a positive integer `K` such that `WeakInvE ι K n` holds
for every index type `ι` with `n` elements, in the form needed by the induction. -/
theorem weakinverseE (n : ℕ) : ∃ K : ℕ, 0 < K ∧ WeakInvE.{u, v, w} ι K n :=
  ⟨Kseq n, Kseq_pos n, weakInvE_Kseq n⟩

end Induction2


end RestrictedKAP.PIT.ChenYe.Fq
