module

public import RestrictedAPInverse.AlmostPeriodic.Distributions
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Field

/-!
# Hoeffding's comparison of the hypergeometric and the binomial law
`CrootSisask.prop-hypergeometric-vs-binomial` (arXiv:1003.2978v2/prob-almost-periods.tex L725-L730, "a corollary of
a result of Hoeffding [Theorem 4]", a not proved in the source): for `X` hypergeometric with parameters `N`, `M`, `k`
and `Y` binomial with `n = k`, `p = M/N`, `E f(X) ≤ E f(Y)` for every convex continuous `f`, and in particular
`E |X - kM/N|^(2m) ≤ E |Y - np|^(2m)` for `m ≥ 1/2`.

The proof is a coupling of finite sums.  Let `α` be a population with `N` points, `Z ⊆ α` the `M` marked ones.  A
`k`-subset `W` and a with-replacement sample `φ : Fin k → α` with `im φ ⊆ W` get the weight
`hw φ W = 1 / C(N - |im φ|, k - |im φ|)`.  Then `∑_W hw φ W = 1` for every `φ`, `∑_φ hw φ W` does not depend on `W`
(symmetry under permutations of `α`), and for each `W` the weighted mean of `|φ ∩ Z|`-count is `|W ∩ Z|`
(`mean_hw`); weighted Jensen gives `∑_φ f(count φ) ≥ (N^k / C(N,k)) ∑_W f(|W ∩ Z|)`.  The two sides are the binomial
and the hypergeometric expectations (`sum_fun_eq`, `sum_powersetCard_apply_card_inter`).

Also here: `sum_powersetCard_apply_card_inter`, the law of `|C ∩ Z|` for a uniform `k`-subset `C` of `A`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.AlmostPeriodic

open Finset

section counting
variable {α : Type*} [DecidableEq α]

lemma card_filter_inter_eq (A Z : Finset α) (hZ : Z ⊆ A) (k j : ℕ) (hj : j ≤ k) :
    ((A.powersetCard k).filter (fun W => (W ∩ Z).card = j)).card =
      Z.card.choose j * (A.card - Z.card).choose (k - j) := by
  rw [← card_sdiff_of_subset hZ, ← card_powersetCard j Z, ← card_powersetCard (k - j) (A \ Z),
    ← card_product]
  symm
  refine card_nbij' (fun p => p.1 ∪ p.2) (fun W => (W ∩ Z, W \ Z)) ?_ ?_ ?_ ?_
  · rintro ⟨U, V⟩ hUV
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hUV
    obtain ⟨⟨hU, hUc⟩, hV, hVc⟩ := hUV
    have hdis : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      have := hV (hxV)
      simp at this
      exact this.2 (hU hxU)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact union_subset (hU.trans hZ) (hV.trans sdiff_subset)
    · rw [card_union_of_disjoint hdis]; omega
    · have : (U ∪ V) ∩ Z = U := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxz⟩
          · exact hx
          · have := hV hx; simp at this; exact absurd hxz this.2
        · intro hx; exact ⟨Or.inl hx, hU hx⟩
      rw [this]; exact hUc
  · intro W hW
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hW
    obtain ⟨⟨hWA, hWk⟩, hWj⟩ := hW
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨inter_subset_right, hWj⟩, ?_, ?_⟩
    · intro x hx
      simp only [mem_sdiff] at hx ⊢
      exact ⟨hWA hx.1, hx.2⟩
    · have := card_inter_add_card_sdiff W Z
      omega
  · rintro ⟨U, V⟩ hUV
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hUV
    obtain ⟨⟨hU, hUc⟩, hV, hVc⟩ := hUV
    have h1 : (U ∪ V) ∩ Z = U := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxz⟩
        · exact hx
        · have := hV hx; simp at this; exact absurd hxz this.2
      · intro hx; exact ⟨Or.inl hx, hU hx⟩
    have h2 : (U ∪ V) \ Z = V := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxz⟩
        · exact absurd (hU hx) hxz
        · exact hx
      · intro hx; have := hV hx; simp at this; exact ⟨Or.inr hx, this.2⟩
    simp [h1, h2]
  · intro W hW
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hW
    simp only
    rw [← Finset.union_comm, Finset.sdiff_union_inter]

/-- The law of `|C ∩ Z|` for a uniform `k`-subset `C` of `A ⊇ Z` is hypergeometric: the sum of `f(|W ∩ Z|)` over the
`k`-subsets `W` of `A` is `C(|A|,k)` times the hypergeometric expectation `E f(X)` with parameters `N = |A|`,
`M = |Z|`, `k` (source: the hypergeometric description at L344-L346 and L329-L332 of
`arXiv:1003.2978v2/prob-almost-periods.tex`; the counting identity behind it). -/
theorem sum_powersetCard_apply_card_inter (A Z : Finset α) (hZ : Z ⊆ A) (k : ℕ) (hk : k ≤ A.card)
    (f : ℝ → ℝ) :
    ∑ W ∈ A.powersetCard k, f ((W ∩ Z).card : ℝ) =
      (A.card.choose k : ℝ) * hyperExpect A.card Z.card k f := by
  rw [← sum_fiberwise_of_maps_to (s := A.powersetCard k) (t := range (k + 1))
    (g := fun W => (W ∩ Z).card)]
  · unfold hyperExpect
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have hne : (A.card.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    unfold hyperPMF
    simp only [hjk, ↓reduceIte]
    have : ∑ W ∈ (A.powersetCard k).filter (fun W => (W ∩ Z).card = j), f ((W ∩ Z).card : ℝ)
        = ((A.powersetCard k).filter (fun W => (W ∩ Z).card = j)).card • f j := by
      rw [sum_congr rfl (g := fun _ => f j)]
      · simp
      · intro W hW
        simp only [mem_filter] at hW
        rw [hW.2]
    rw [this, card_filter_inter_eq A Z hZ k j hjk]
    field_simp
    simp
  · intro W hW
    simp only [mem_powersetCard] at hW
    simp only [mem_range, Nat.lt_succ_iff]
    exact (card_le_card inter_subset_left).trans hW.2.le

end counting

section coupling
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of `k`-sets containing a fixed `d`-set `D`. -/
lemma card_filter_superset (D : Finset α) (k : ℕ) (hd : D.card ≤ k) :
    (((univ : Finset α).powersetCard k).filter (fun W => D ⊆ W)).card =
      (Fintype.card α - D.card).choose (k - D.card) := by
  have : Fintype.card α - D.card = ((univ : Finset α) \ D).card := by
    rw [card_sdiff_of_subset (subset_univ D)]; rfl
  rw [this, ← card_powersetCard (k - D.card) ((univ : Finset α) \ D)]
  refine card_nbij' (fun W => W \ D) (fun V => V ∪ D) ?_ ?_ ?_ ?_
  · intro W hW
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hW
    obtain ⟨⟨_, hWk⟩, hDW⟩ := hW
    simp only [mem_coe, mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2
    · rw [card_sdiff_of_subset hDW]; omega
  · intro V hV
    simp only [mem_coe, mem_powersetCard] at hV
    obtain ⟨hV1, hV2⟩ := hV
    have hdis : Disjoint V D := by
      rw [Finset.disjoint_left]
      intro x hxV hxD
      have := hV1 hxV
      simp at this
      exact this hxD
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdis]; omega
  · intro W hW
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hW
    simp only
    exact sdiff_union_of_subset hW.2
  · intro V hV
    simp only [mem_coe, mem_powersetCard] at hV
    simp only
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hxD⟩
      · exact hx
      · exact absurd hx hxD
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      have := hV.1 hx
      simpa using this

/-- (Local proof device.) The coupling weight of Hoeffding's argument: the pair `(φ, W)` of a with-replacement
sample `φ` and a `k`-set `W ⊇ im φ` has weight `1 / C(N - |im φ|, k - |im φ|)`. -/
noncomputable def hw {k : ℕ} (φ : Fin k → α) (W : Finset α) : ℝ :=
  if univ.image φ ⊆ W then
    1 / (((Fintype.card α - (univ.image φ).card).choose (k - (univ.image φ).card) : ℕ) : ℝ)
  else 0

lemma hw_nonneg {k : ℕ} (φ : Fin k → α) (W : Finset α) : 0 ≤ hw φ W := by
  unfold hw; split_ifs <;> positivity

lemma hw_ne_zero_imp {k : ℕ} {φ : Fin k → α} {W : Finset α} (h : hw φ W ≠ 0) :
    univ.image φ ⊆ W := by
  by_contra hc; simp [hw, hc] at h

lemma sum_hw_eq_one {k : ℕ} (hk : k ≤ Fintype.card α) (φ : Fin k → α) :
    ∑ W ∈ (univ : Finset α).powersetCard k, hw φ W = 1 := by
  have hd : (univ.image φ).card ≤ k := by
    calc _ ≤ (univ : Finset (Fin k)).card := card_image_le
      _ = k := by simp
  unfold hw
  rw [← sum_filter, sum_const, card_filter_superset _ k hd, nsmul_eq_mul]
  have : ((Fintype.card α - (univ.image φ).card).choose (k - (univ.image φ).card) : ℝ) ≠ 0 := by
    have : k - (univ.image φ).card ≤ Fintype.card α - (univ.image φ).card := by omega
    exact_mod_cast (Nat.choose_pos this).ne'
  field_simp

lemma hw_perm {k : ℕ} (σ : Equiv.Perm α) (φ : Fin k → α) (W : Finset α) :
    hw (σ ∘ φ) (W.image σ) = hw φ W := by
  have h1 : univ.image (σ ∘ φ) = (univ.image φ).image σ := by
    rw [Finset.image_image]
  have h2 : ((univ.image φ).image σ).card = (univ.image φ).card :=
    card_image_of_injective _ σ.injective
  unfold hw
  simp only [h1, h2, Finset.image_subset_image_iff σ.injective]

/-- Total weight on `W`. -/
noncomputable def Zw (k : ℕ) (W : Finset α) : ℝ := ∑ φ : Fin k → α, hw φ W

lemma Zw_nonneg (k : ℕ) (W : Finset α) : 0 ≤ Zw k W := sum_nonneg fun φ _ => hw_nonneg φ W

lemma Zw_perm (k : ℕ) (σ : Equiv.Perm α) (W : Finset α) : Zw k (W.image σ) = Zw k W := by
  unfold Zw
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin k => σ) (fun φ => hw φ W)
    (fun φ => hw φ (W.image σ)) (fun x => ?_)).symm
  exact (hw_perm σ x W).symm

lemma exists_perm_image (W W' : Finset α) (h : W.card = W'.card) :
    ∃ σ : Equiv.Perm α, W.image σ = W' := by
  have e : {x // x ∈ W} ≃ {x // x ∈ W'} := Fintype.equivOfCardEq (by simp [h])
  refine ⟨Equiv.extendSubtype e, ?_⟩
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ (e.symm ⟨y, hy⟩).2]
    simp

lemma image_swap_self (W : Finset α) (a b : α) (ha : a ∈ W) (hb : b ∈ W) :
    W.image (Equiv.swap a b) = W := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  · intro hx
    refine ⟨Equiv.swap a b x, ?_, by simp⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption

/-- Weight on `W` of the functions with `φ i = a`. -/
noncomputable def Tw (k : ℕ) (W : Finset α) (i : Fin k) (a : α) : ℝ :=
  ∑ φ : Fin k → α, hw φ W * (if φ i = a then 1 else 0)

lemma Tw_swap (k : ℕ) (W : Finset α) (a b : α) (ha : a ∈ W) (hb : b ∈ W) (i : Fin k) :
    Tw k W i b = Tw k W i a := by
  unfold Tw
  have hσ := image_swap_self W a b ha hb
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin k => Equiv.swap a b)
    (fun φ => hw φ W * (if φ i = a then 1 else 0))
    (fun φ => hw φ W * (if φ i = b then 1 else 0)) (fun x => ?_)).symm
  show hw x W * (if x i = a then (1 : ℝ) else 0) =
    hw (Equiv.swap a b ∘ x) W * (if Equiv.swap a b (x i) = b then 1 else 0)
  have h1 : hw (Equiv.swap a b ∘ x) W = hw x W := by
    conv_lhs => rw [← hσ]
    exact hw_perm _ x W
  rw [h1]
  have h2 : (Equiv.swap a b (x i) = b) ↔ x i = a := by
    constructor
    · intro h
      have := congrArg (Equiv.swap a b) h
      simpa using this
    · intro h; rw [h]; simp
  simp only [h2]

lemma Tw_off (k : ℕ) (W : Finset α) (a : α) (ha : a ∉ W) (i : Fin k) : Tw k W i a = 0 := by
  unfold Tw
  refine sum_eq_zero fun φ _ => ?_
  by_cases h : φ i = a
  · by_cases h0 : hw φ W = 0
    · simp [h0]
    · exfalso
      have := hw_ne_zero_imp h0 (mem_image_of_mem φ (mem_univ i))
      exact ha (h ▸ this)
  · simp [h]

lemma sum_Tw (k : ℕ) (W : Finset α) (i : Fin k) : ∑ a ∈ W, Tw k W i a = Zw k W := by
  unfold Tw Zw
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  by_cases h0 : hw φ W = 0
  · simp [h0]
  · have := hw_ne_zero_imp h0 (mem_image_of_mem φ (mem_univ i))
    simp [this]

lemma mean_hw (k : ℕ) (W : Finset α) (hW : W.card = k) (Z : Finset α) :
    ∑ φ : Fin k → α, hw φ W * (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) =
      Zw k W * ((W ∩ Z).card : ℝ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have : W = ∅ := card_eq_zero.mp hW
    subst this
    simp
  have hT : ∀ (i : Fin k) (a : α), a ∈ W → Tw k W i a = Zw k W / k := by
    intro i a ha
    have h1 : ∑ b ∈ W, Tw k W i b = (k : ℝ) * Tw k W i a := by
      rw [sum_congr rfl (fun b hb => Tw_swap k W a b ha hb i)]
      simp [hW]
    rw [sum_Tw] at h1
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    field_simp
    linarith
  have hi : ∀ i : Fin k, ∑ φ : Fin k → α, hw φ W * (if φ i ∈ Z then (1 : ℝ) else 0) =
      ∑ a ∈ Z, Tw k W i a := by
    intro i
    unfold Tw
    rw [sum_comm]
    refine sum_congr rfl fun φ _ => ?_
    rw [← mul_sum]
    congr 1
    simp
  have hZi : ∀ i : Fin k, ∑ a ∈ Z, Tw k W i a = ((W ∩ Z).card : ℝ) * (Zw k W / k) := by
    intro i
    have h1 : ∑ a ∈ Z, Tw k W i a = ∑ a ∈ Z, if a ∈ W then Tw k W i a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ W
      · simp [ha]
      · simp [ha, Tw_off k W a ha i]
    rw [h1, ← sum_filter, filter_mem_eq_inter, inter_comm]
    rw [sum_congr (rfl : W ∩ Z = W ∩ Z) (fun a ha => hT i a (mem_inter.mp ha).1)]
    simp
  calc ∑ φ : Fin k → α, hw φ W * (∑ i, if φ i ∈ Z then (1 : ℝ) else 0)
      = ∑ φ : Fin k → α, ∑ i, hw φ W * (if φ i ∈ Z then (1 : ℝ) else 0) := by
        simp only [mul_sum]
    _ = ∑ i : Fin k, ∑ φ : Fin k → α, hw φ W * (if φ i ∈ Z then (1 : ℝ) else 0) := sum_comm
    _ = ∑ i : Fin k, ((W ∩ Z).card : ℝ) * (Zw k W / k) := by
        refine sum_congr rfl fun i _ => ?_
        rw [hi, hZi]
    _ = Zw k W * ((W ∩ Z).card : ℝ) := by
        have : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma jensen_W (k : ℕ) (W : Finset α) (hW : W.card = k) (Z : Finset α) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f) :
    Zw k W * f ((W ∩ Z).card : ℝ) ≤
      ∑ φ : Fin k → α, hw φ W * f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) := by
  by_cases hz : Zw k W = 0
  · have h0 : ∀ φ : Fin k → α, hw φ W = 0 := fun φ =>
      (sum_eq_zero_iff_of_nonneg (fun φ _ => hw_nonneg φ W)).1 hz φ (mem_univ φ)
    simp [hz, h0]
  have hpos : 0 < Zw k W := lt_of_le_of_ne (Zw_nonneg k W) (Ne.symm hz)
  have hsum : ∑ φ : Fin k → α, hw φ W / Zw k W = 1 := by
    rw [← sum_div]; exact div_self hz
  have hJ := hf.map_sum_le (t := (univ : Finset (Fin k → α))) (w := fun φ => hw φ W / Zw k W)
    (p := fun φ => ∑ i, if φ i ∈ Z then (1 : ℝ) else 0)
    (fun φ _ => div_nonneg (hw_nonneg φ W) hpos.le) hsum (fun _ _ => Set.mem_univ _)
  have hmean : ∑ φ : Fin k → α, (hw φ W / Zw k W) • (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) =
      ((W ∩ Z).card : ℝ) := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div]
    rw [mean_hw k W hW Z]
    field_simp
  rw [hmean] at hJ
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hJ
  rw [le_div_iff₀ hpos] at hJ
  linarith

theorem key_ineq (k : ℕ) (hk : k ≤ Fintype.card α) (Z : Finset α) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f) :
    ∃ z : ℝ, z * ((Fintype.card α).choose k : ℝ) = (Fintype.card α : ℝ) ^ k ∧
      z * ∑ W ∈ (univ : Finset α).powersetCard k, f ((W ∩ Z).card : ℝ) ≤
        ∑ φ : Fin k → α, f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) := by
  obtain ⟨W₀, hW₀⟩ : ((univ : Finset α).powersetCard k).Nonempty :=
    powersetCard_nonempty.2 (by simpa using hk)
  refine ⟨Zw k W₀, ?_, ?_⟩
  · have hconst : ∀ W ∈ (univ : Finset α).powersetCard k, Zw k W = Zw k W₀ := by
      intro W hW
      rw [mem_powersetCard] at hW hW₀
      obtain ⟨σ, hσ⟩ := exists_perm_image W₀ W (by rw [hW.2, hW₀.2])
      rw [← hσ, Zw_perm]
    have h1 : ∑ W ∈ (univ : Finset α).powersetCard k, Zw k W =
        (Fintype.card α : ℝ) ^ k := by
      unfold Zw
      rw [sum_comm]
      rw [sum_congr rfl (fun φ _ => sum_hw_eq_one hk φ)]
      simp
    rw [sum_congr rfl hconst] at h1
    simpa [card_powersetCard, mul_comm] using h1
  · have hconst : ∀ W ∈ (univ : Finset α).powersetCard k, Zw k W = Zw k W₀ := by
      intro W hW
      rw [mem_powersetCard] at hW hW₀
      obtain ⟨σ, hσ⟩ := exists_perm_image W₀ W (by rw [hW.2, hW₀.2])
      rw [← hσ, Zw_perm]
    calc Zw k W₀ * ∑ W ∈ (univ : Finset α).powersetCard k, f ((W ∩ Z).card : ℝ)
        = ∑ W ∈ (univ : Finset α).powersetCard k, Zw k W * f ((W ∩ Z).card : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun W hW => by rw [hconst W hW]
      _ ≤ ∑ W ∈ (univ : Finset α).powersetCard k, ∑ φ : Fin k → α,
            hw φ W * f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) :=
          sum_le_sum fun W hW => jensen_W k W (mem_powersetCard.1 hW).2 Z f hf
      _ = ∑ φ : Fin k → α, ∑ W ∈ (univ : Finset α).powersetCard k,
            hw φ W * f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) := sum_comm
      _ = ∑ φ : Fin k → α, f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun φ _ => ?_
          rw [← sum_mul, sum_hw_eq_one hk φ, one_mul]

lemma card_fibre_hits (Z : Finset α) (k : ℕ) (B : Finset (Fin k)) (_hB : B ⊆ (univ : Finset (Fin k))) :
    ((univ : Finset (Fin k → α)).filter
      (fun φ => (univ : Finset (Fin k)).filter (fun i => φ i ∈ Z) = B)).card =
      Z.card ^ B.card * (Fintype.card α - Z.card) ^ (k - B.card) := by
  have hfib : (univ : Finset (Fin k → α)).filter
      (fun φ => (univ : Finset (Fin k)).filter (fun i => φ i ∈ Z) = B) =
      Fintype.piFinset (fun i => if i ∈ B then Z else Zᶜ) := by
    ext φ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ B
      · simp only [hi, ite_true]
        have := (Finset.ext_iff.1 h i).2 hi
        simpa using this
      · simp only [hi, ite_false, mem_compl]
        intro hz; apply hi; rw [← h]; simp [hz]
    · intro h
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have := h i
      by_cases hi : i ∈ B <;> simp [hi] at this ⊢ <;> assumption
  rw [hfib, Fintype.card_piFinset]
  have : ∀ i : Fin k, (if i ∈ B then Z else Zᶜ).card =
      if i ∈ B then Z.card else Fintype.card α - Z.card := by
    intro i; split_ifs <;> simp [card_compl]
  simp only [this]
  rw [prod_ite, prod_const, prod_const]
  congr 2
  · simp
  · have : (univ : Finset (Fin k)).filter (fun i => i ∉ B) = Bᶜ := by ext; simp
    rw [this, card_compl]; simp

lemma sum_fun_eq (Z : Finset α) (k : ℕ) (f : ℝ → ℝ) :
    ∑ φ : Fin k → α, f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((Z.card : ℝ) ^ j *
        ((Fintype.card α - Z.card : ℕ) : ℝ) ^ (k - j) * f j) := by
  have hS : ∀ φ : Fin k → α, (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) =
      (((univ : Finset (Fin k)).filter (fun i => φ i ∈ Z)).card : ℝ) := by
    intro φ; simp [sum_boole]
  simp only [hS]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → α)))
    (t := (univ : Finset (Fin k)).powerset)
    (g := fun φ => (univ : Finset (Fin k)).filter (fun i => φ i ∈ Z))
    (fun φ _ => mem_powerset.2 (filter_subset _ _))]
  have := sum_powerset_apply_card (x := (univ : Finset (Fin k)))
    (fun j => (Z.card : ℝ) ^ j * ((Fintype.card α - Z.card : ℕ) : ℝ) ^ (k - j) * f j)
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← this]
  refine sum_congr rfl fun B hB => ?_
  have hB' := mem_powerset.1 hB
  rw [sum_congr rfl (g := fun _ => f (B.card : ℝ))]
  · rw [sum_const, card_fibre_hits Z k B hB']
    simp only [nsmul_eq_mul]
    push_cast
    ring
  · intro φ hφ
    simp only [mem_filter] at hφ
    rw [hφ.2]

/-- Core comparison on a finite population with a marked set `Z`. -/
theorem hyperExpect_le_binomExpect_core (Z : Finset α) (k : ℕ) (hk : k ≤ Fintype.card α)
    (hN : 0 < Fintype.card α) (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) :
    hyperExpect (Fintype.card α) Z.card k f ≤
      binomExpect k ((Z.card : ℝ) / Fintype.card α) f := by
  obtain ⟨z, hz1, hz2⟩ := key_ineq k hk Z f hf
  have hM : Z.card ≤ Fintype.card α := by simpa using card_le_card (subset_univ Z)
  have hNr : (0 : ℝ) < Fintype.card α := by exact_mod_cast hN
  have hC : (0 : ℝ) < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hA := sum_powersetCard_apply_card_inter (univ : Finset α) Z (subset_univ Z) k
    (by simpa using hk) f
  rw [card_univ] at hA
  have hb : (Fintype.card α : ℝ) ^ k * binomExpect k ((Z.card : ℝ) / Fintype.card α) f =
      ∑ φ : Fin k → α, f (∑ i, if φ i ∈ Z then (1 : ℝ) else 0) := by
    rw [sum_fun_eq]
    unfold binomExpect binomPMF
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have e1 : (Fintype.card α : ℝ) ^ k = (Fintype.card α : ℝ) ^ j * (Fintype.card α : ℝ) ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    have e2 : 1 - (Z.card : ℝ) / Fintype.card α =
        ((Fintype.card α - Z.card : ℕ) : ℝ) / Fintype.card α := by
      rw [Nat.cast_sub hM]; field_simp
    rw [e1, e2, div_pow, div_pow]
    field_simp
  rw [← hb, hA] at hz2
  have hz3 : z * (↑((Fintype.card α).choose k) * hyperExpect (Fintype.card α) Z.card k f) =
      (Fintype.card α : ℝ) ^ k * hyperExpect (Fintype.card α) Z.card k f := by
    rw [← hz1]; ring
  rw [hz3] at hz2
  exact le_of_mul_le_mul_left hz2 (pow_pos hNr k)

end coupling

lemma convexOn_abs_sub_rpow (c p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x - c| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : |a • x + b • y - c| ≤ a * |x - c| + b * |y - c| := by
    have : a • x + b • y - c = a * (x - c) + b * (y - c) := by
      simp only [smul_eq_mul]; have : c = (a + b) * c := by rw [hab, one_mul]
      nlinarith
    rw [this]
    calc _ ≤ |a * (x - c)| + |b * (y - c)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 := (convexOn_rpow hp).2 (Set.mem_Ici.2 (abs_nonneg (x - c)))
    (Set.mem_Ici.2 (abs_nonneg (y - c))) ha hb hab
  calc |a • x + b • y - c| ^ p ≤ (a * |x - c| + b * |y - c|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ ≤ _ := by simpa using h2



/-- **CrootSisask.prop-hypergeometric-vs-binomial**
(arXiv:1003.2978v2/prob-almost-periods.tex L725-L730, Hoeffding's comparison; proof written out here):
let `X` be hypergeometric with parameters `N`, `M`, `k` (`M ≤ N`, `k ≤ N`) and `Y` binomial with `n = k`, `p = M/N`.
Then `E f(X) ≤ E f(Y)` for every convex continuous `f : ℝ → ℝ`; in particular, for `m ≥ 1/2`,
`E |X - kM/N|^(2m) ≤ E |Y - np|^(2m)`.  (Continuity is part of the source hypotheses; it is automatic for a convex
function on `ℝ` and not used.) -/
theorem hypergeometric_vs_binomial {N M k : ℕ} (hM : M ≤ N) (hk : k ≤ N) :
    (∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Continuous f →
      hyperExpect N M k f ≤ binomExpect k ((M : ℝ) / N) f) ∧
    (∀ m : ℝ, 1 / 2 ≤ m →
      hyperExpect N M k (fun x => |x - k * M / N| ^ (2 * m)) ≤
        binomExpect k ((M : ℝ) / N) (fun x => |x - k * ((M : ℝ) / N)| ^ (2 * m))) := by
  have h1 : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
      hyperExpect N M k f ≤ binomExpect k ((M : ℝ) / N) f := by
    intro f hf
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hM0 : M = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hM0; subst hk0
      simp [hyperExpect, binomExpect, hyperPMF, binomPMF]
    · have := hyperExpect_le_binomExpect_core (α := Fin N)
        ((univ : Finset (Fin M)).map (Fin.castLEEmb hM)) k (by simpa using hk) (by simpa using hN) f hf
      simpa using this
  refine ⟨fun f hf _ => h1 f hf, fun m hm => ?_⟩
  have h2 := h1 (fun x => |x - k * ((M : ℝ) / N)| ^ (2 * m))
    (convexOn_abs_sub_rpow _ _ (by linarith))
  have e : (k : ℝ) * M / N = k * ((M : ℝ) / N) := mul_div_assoc _ _ _
  simp only [e]
  exact h2

end RestrictedAPInverse.AlmostPeriodic
