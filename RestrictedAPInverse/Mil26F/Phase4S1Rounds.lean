module

public import RestrictedAPInverse.Mil26F.Phase4S1Claim
public import RestrictedAPInverse.Mil26F.Phase4Step1Round
public import RestrictedAPInverse.Mil26F.Phase4Step1Avg
public import RestrictedAPInverse.Mil26F.Phase4Step3Func

/-!
# [Mil26] Phase 4, `ph4step1`: the rounds of the abstract BSG theorem, in the form used by the extension claim

Parts of the proof of `Mil26.ph4step1`: the application of `absg`, the chain equality claim and the respected quadruples in `X'`
(arXiv:2609.33733v2/multihom2.tex L1769-L1792).

* `ph4x_round`: `ph4step1_round` restated with the chain property `Ph4Chain` (alternating sums `altSum`, `altMap` instead of
  the signs of `absgZ`; a finite count instead of `Set.ncard`).
* `ph4x_energy`: a set of density `δ` has at least `δ⁴ |G_0|³` additive quadruples.
* `ph4x_respected`: "After averaging over `y` and an application of the Cauchy-Schwarz inequality" (L1785-L1787): from
  `η |G_0|³` additive quadruples `w` in `X'` with `∑ (-1)^i φ_{w_i} = ψ` on `U ∩ ⋂ Ṽ_{w_i}` to `η² |G_0|³` additive quadruples
  `v` in `X'` with `∑ (-1)^i φ_{v_i} = 0` on `(U ∩ Ṽ_y) ∩ ⋂ Ṽ_{v_i}`.
* `ph4x_const_zero`: the alternating sum over a constant tuple of even length vanishes (the case of a small `G_0`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Sgn

lemma ph4x_sgn_sum {M : Type} [AddCommGroup M] {m : ℕ} (v : Fin m → M) :
    ∑ i : Fin m, (-1 : ℤ) ^ (i.val + 1) • v i = -∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • v i := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ, mul_neg_one, neg_smul]

lemma ph4x_alt4 {M : Type} [AddCommGroup M] (w : Fin 4 → M) : altSum w = w 0 - w 1 + w 2 - w 3 := by
  simp only [altSum, Fin.sum_univ_four]
  simp
  abel

lemma ph4x_altMap4 {G₀ : Type} [AddCommGroup G₀] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H] (φ : G₀ → (∀ i, G i) → H) (w : Fin 4 → G₀)
    (u : ∀ i, G i) : altMap φ w u = φ (w 0) u - φ (w 1) u + φ (w 2) u - φ (w 3) u := by
  simp only [altMap, Fin.sum_univ_four]
  simp
  abel

lemma ph4x_const_zero {G₀ : Type} [AddCommGroup G₀] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H] (φ : G₀ → (∀ i, G i) → H) (x₀ : G₀) (d : ℕ)
    (x : Fin (2 * d) → G₀) (hx : ∀ i, x i = x₀) (z : ∀ i, G i) : altMap φ x z = 0 := by
  simp only [altMap, hx]
  rw [← Finset.sum_smul, ph4s3_alt_sum_zero d, zero_smul]

end Sgn

open Classical in
/-- **`ph4step1_round` with the chain property** ([Mil26] L1758-L1780): the first round of the abstract BSG theorem gives
`W' ⊆ W`, `X' ⊆ X` of density `(c/2)^D` and `Ph4Chain` for every tuple length `1 ≤ L ≤ kabs` with density `(c/2)^{E L}`.
`D, E` depend on `kabs` only; `K, B` on `p, k, kabs`. -/
theorem ph4x_round (k kabs : ℕ) :
    ∃ (D : ℝ) (E : ℕ → ℝ), 0 < D ∧ (∀ ℓ, 0 < E ℓ) ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H]
        (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀]
        {r : ℕ} (W : MixedLinearMap p G r) (α : LinSys p G₀ G r), W.IsHomogeneous →
        ∀ (Φ : G₀ → MMMap p G H (r + r)), (∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) →
        ∀ (X : Finset G₀) (c : ℝ), 0 < c → c ≤ 1 →
          c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun y : Fin 4 → G₀ =>
            (∀ i, y i ∈ X) ∧ IsAdditiveTuple y ∧ IsVarietyRespected Φ y).card : ℝ) →
          8 / c ≤ (Fintype.card G₀ : ℝ) →
          ∃ (s : ℕ) (W' : MixedLinearMap p G s), W'.IsHomogeneous ∧ W'.zeroSet ⊆ W.zeroSet ∧
            (s : ℝ) ≤ K * ((r : ℝ) + 1 + Real.log (2 / c)) ^ B ∧
            ∃ X' : Finset G₀, X' ⊆ X ∧ (c / 2) ^ D * (Fintype.card G₀ : ℝ) ≤ X'.card ∧
              ∀ L : ℕ, 1 ≤ L → L ≤ kabs →
                Ph4Chain α (fun a => (Φ a).toFun) X' X W'.zeroSet L ((c / 2) ^ E L) := by
  obtain ⟨C, D, E, hC, hD, hE, h⟩ := ph4step1_round kabs
  refine ⟨D, E, hD, hE, fun p _ => ?_⟩
  obtain ⟨K, B, hK, hB, h'⟩ := h p (Fin k)
  refine ⟨K, B, hK, hB, ?_⟩
  intro G _ _ _ H _ _ G₀ _ _ _ r W α hW Φ hdom X c hc hc1 hlarge h8
  obtain ⟨s, W', hW', hsub, hs, X', hX'X, hX'card, hX'⟩ := h' G H G₀ W α hW Φ hdom X c hc hc1 hlarge h8
  refine ⟨s, W', hW', hsub, hs, X', hX'X, hX'card, ?_⟩
  intro L hL1 hLk a ha hadd
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  obtain ⟨hcount, hprop⟩ := hX' ℓ hLk a ha
  refine hcount.trans ?_
  rw [← Set.ncard_coe_finset]
  refine Nat.cast_le.2 (Set.ncard_le_ncard (fun b hb => ?_) (Set.toFinite _))
  obtain ⟨hbX, hsum, heq⟩ := hprop b hb
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hbX, ?_, fun z hz hza hzb => ?_⟩
  · rw [ph4x_sgn_sum, ph4x_sgn_sum] at hsum
    exact (neg_inj.1 hsum).symm.trans hadd
  · have h1 := heq z hz hza hzb
    unfold sgnMap at h1
    rw [ph4x_sgn_sum, ph4x_sgn_sum] at h1
    exact neg_inj.1 h1

section Count

variable {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

/-- The map `(a, x, z) ↦ (x + a, x, z, z + a)` onto additive quadruples. -/
def ph4x_quad (t : G₀ × G₀ × G₀) : Fin 4 → G₀ := ![t.2.1 + t.1, t.2.1, t.2.2, t.2.2 + t.1]

lemma ph4x_quad_injective : Function.Injective (ph4x_quad : G₀ × G₀ × G₀ → Fin 4 → G₀) := by
  intro t t' h
  have h1 : t.2.1 + t.1 = t'.2.1 + t'.1 := congrFun h 0
  have h2 : t.2.1 = t'.2.1 := congrFun h 1
  have h3 : t.2.2 = t'.2.2 := congrFun h 2
  have h4 : t.1 = t'.1 := by
    rw [h2] at h1
    exact add_left_cancel h1
  exact Prod.ext h4 (Prod.ext h2 h3)

lemma ph4x_quad_altSum (t : G₀ × G₀ × G₀) : altSum (ph4x_quad t) = 0 := by
  rw [ph4x_alt4]
  show t.2.1 + t.1 - t.2.1 + t.2.2 - (t.2.2 + t.1) = 0
  abel

open Classical in
/-- A set of density `δ` has at least `δ⁴ |G_0|³` additive quadruples. -/
lemma ph4x_energy (X' : Finset G₀) (δ : ℝ) (hδ : 0 ≤ δ) (hX : δ * (Fintype.card G₀ : ℝ) ≤ X'.card) :
    δ ^ 4 * (Fintype.card G₀ : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun w : Fin 4 → G₀ => (∀ j, w j ∈ X') ∧ altSum w = 0).card : ℝ) := by
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set T₀ : Finset (G₀ × G₀ × G₀) := Finset.univ.filter fun t => t.2.1 ∈ X' ∧ t.2.1 + t.1 ∈ X' with hT₀
  have hT : δ ^ 2 * N ^ 3 ≤ T₀.card := by
    have h1 : (X' ×ˢ X' ×ˢ (Finset.univ : Finset G₀)).card ≤ T₀.card := by
      refine Finset.card_le_card_of_injOn (fun q => (q.1 - q.2.1, q.2.1, q.2.2)) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at hq
        rw [Finset.mem_coe, hT₀, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hq.2.1, ?_⟩
        simpa using hq.1
      · intro q _ q' _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [h2] at h1
        exact Prod.ext (sub_left_injective h1) (Prod.ext h2 h3)
    have h2 : ((X' ×ˢ X' ×ˢ (Finset.univ : Finset G₀)).card : ℝ) = (X'.card : ℝ) ^ 2 * N := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ]
      push_cast
      ring
    have h3 : (δ * N) ^ 2 ≤ (X'.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
    calc δ ^ 2 * N ^ 3 = (δ * N) ^ 2 * N := by ring
      _ ≤ (X'.card : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_right h3 hN0.le
      _ = _ := h2.symm
      _ ≤ _ := by exact_mod_cast h1
  obtain ⟨y, hy⟩ := ph4s1_avg_core T₀ (δ ^ 2) (by positivity) hT
  have e4 : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
  rw [e4]
  refine hy.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn ph4x_quad ?_ (ph4x_quad_injective.injOn)))
  intro t ht
  rw [Finset.mem_coe, Finset.mem_filter] at ht
  obtain ⟨-, ht1, ht2⟩ := ht
  rw [hT₀, Finset.mem_filter] at ht1 ht2
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ph4x_quad_altSum t⟩
  intro j
  fin_cases j
  · exact ht1.2.2
  · exact ht1.2.1
  · exact ht2.2.1
  · exact ht2.2.2

end Count

section Resp

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {H : Type} [AddCommGroup H] {r : ℕ}

open Classical in
/-- **Averaging over `y` and Cauchy-Schwarz** ([Mil26] L1785-L1787), for additive quadruples in the alternating convention.
If `𝒵` consists of at least `η |G_0|³` additive quadruples `w` in `X'` with `ψ = ∑ (-1)^i φ_{w_i}` on `U ∩ ⋂ Ṽ_{w_i}`, then for
some `y` at least `η² |G_0|³` additive quadruples `v` in `X'` have `∑ (-1)^i φ_{v_i} = 0` on `(U ∩ Ṽ_y) ∩ ⋂ Ṽ_{v_i}`. -/
lemma ph4x_respected (β : LinSys p G₀ G r) (U : Set (∀ i, G i)) (ψ : (∀ i, G i) → H) (φ : G₀ → (∀ i, G i) → H)
    (X' : Finset G₀) (𝒵 : Finset (Fin 4 → G₀)) (η : ℝ) (hη : 0 ≤ η)
    (h𝒵 : ∀ w ∈ 𝒵, (∀ j, w j ∈ X') ∧ altSum w = 0 ∧
      ∀ u ∈ U, (∀ j, u ∈ β.zeroSet (w j)) → ψ u = altMap φ w u)
    (hcard : η * (Fintype.card G₀ : ℝ) ^ 3 ≤ 𝒵.card) :
    ∃ y : G₀, η ^ 2 * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun v : Fin 4 → G₀ =>
      (∀ i, v i ∈ X') ∧ altSum v = 0 ∧
        ∀ u ∈ U, u ∈ β.zeroSet y → (∀ j, u ∈ β.zeroSet (v j)) → altMap φ v u = 0).card : ℝ) := by
  let g : (Fin 4 → G₀) → G₀ × G₀ × G₀ := fun w => (w 0 - w 1, w 1, w 2)
  have hw3 : ∀ w ∈ 𝒵, w 3 = w 2 + (w 0 - w 1) := by
    intro w hw
    have h := (h𝒵 w hw).2.1
    rw [ph4x_alt4] at h
    have : w 3 = w 0 - w 1 + w 2 := (sub_eq_zero.1 h).symm
    rw [this]; abel
  have hginj : Set.InjOn g (𝒵 : Set (Fin 4 → G₀)) := by
    intro w hw w' hw' h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    have e0 : w 0 = w' 0 := by rw [h1] at h0; exact sub_left_injective h0
    funext i
    fin_cases i
    · exact e0
    · exact h1
    · exact h2
    · show w 3 = w' 3
      rw [hw3 w hw, hw3 w' hw', e0, h1, h2]
  have hT : η * (Fintype.card G₀ : ℝ) ^ 3 ≤ (𝒵.image g).card := by
    rw [Finset.card_image_of_injOn hginj]
    exact hcard
  obtain ⟨y, hy⟩ := ph4s1_avg_core (𝒵.image g) η hη hT
  refine ⟨y, hy.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn ph4x_quad ?_ (ph4x_quad_injective.injOn)))⟩
  intro t ht
  obtain ⟨a, x, z⟩ := t
  rw [Finset.mem_coe, Finset.mem_filter] at ht
  obtain ⟨-, ht1, ht2⟩ := ht
  obtain ⟨w, hw, hgw⟩ := Finset.mem_image.1 ht1
  obtain ⟨w', hw', hgw'⟩ := Finset.mem_image.1 ht2
  simp only [g, Prod.mk.injEq] at hgw hgw'
  obtain ⟨ha, hx, hy2⟩ := hgw
  obtain ⟨ha', hz, hy2'⟩ := hgw'
  have e0 : w 0 = x + a := by rw [← ha, ← hx]; abel
  have e3 : w 3 = y + a := by rw [hw3 w hw, hy2, ha]
  have e0' : w' 0 = z + a := by rw [← ha', ← hz]; abel
  have e3' : w' 3 = y + a := by rw [hw3 w' hw', hy2', ha']
  obtain ⟨hwX, -, hwψ⟩ := h𝒵 w hw
  obtain ⟨hwX', -, hwψ'⟩ := h𝒵 w' hw'
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ph4x_quad_altSum _, ?_⟩
  · intro j
    fin_cases j
    · show x + a ∈ X'
      rw [← e0]; exact hwX 0
    · show x ∈ X'
      rw [← hx]; exact hwX 1
    · show z ∈ X'
      rw [← hz]; exact hwX' 1
    · show z + a ∈ X'
      rw [← e0']; exact hwX' 0
  · intro u hu huy huv
    have hv0 : u ∈ β.zeroSet (x + a) := huv 0
    have hv1 : u ∈ β.zeroSet x := huv 1
    have hv2 : u ∈ β.zeroSet z := huv 2
    have hv3 : u ∈ β.zeroSet (z + a) := huv 3
    have hva : u ∈ β.zeroSet a := by
      have := linSys_mem_sub β hv0 hv1
      simpa using this
    have hvya : u ∈ β.zeroSet (y + a) := linSys_mem_add β huy hva
    have h1 := hwψ u hu (by
      intro j
      fin_cases j
      · show u ∈ β.zeroSet (w 0)
        rw [e0]; exact hv0
      · show u ∈ β.zeroSet (w 1)
        rw [hx]; exact hv1
      · show u ∈ β.zeroSet (w 2)
        rw [hy2]; exact huy
      · show u ∈ β.zeroSet (w 3)
        rw [e3]; exact hvya)
    have h2 := hwψ' u hu (by
      intro j
      fin_cases j
      · show u ∈ β.zeroSet (w' 0)
        rw [e0']; exact hv3
      · show u ∈ β.zeroSet (w' 1)
        rw [hz]; exact hv2
      · show u ∈ β.zeroSet (w' 2)
        rw [hy2']; exact huy
      · show u ∈ β.zeroSet (w' 3)
        rw [e3']; exact hvya)
    rw [ph4x_altMap4, e0, hx, hy2, e3] at h1
    rw [ph4x_altMap4, e0', hz, hy2', e3'] at h2
    rw [ph4x_altMap4]
    show φ (x + a) u - φ x u + φ z u - φ (z + a) u = 0
    have h3 := h1.symm.trans h2
    have h4 : φ (x + a) u - φ x u = φ (z + a) u - φ z u := by
      have := sub_eq_zero.2 h3
      rw [← sub_eq_zero]
      rw [← this]; abel
    rw [h4]; abel

end Resp

end RestrictedAPInverse.Mil26F
