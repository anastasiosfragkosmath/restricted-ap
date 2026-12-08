module

public import RestrictedAPInverse.LowCodim.ConvVar

/-!
# [LukaLowCodim] Lemma `denseColumnsLemma`: the three steps of the proof

Steps (`arXiv:2512.14529v1/ml-vars.tex` L233-L242):

* slice averaging (L234-L240): `slice_averaging`;
* parameter choice (L242): `parameter_choice`, for `c' = cDense p k K c =
  2^{-2k-1} p^{-2kK} c^{kK+1}`;
* the claim on fibre density (L242): `claim_fibre_density`.

Conventions. `x₀` is a base point, `Ω = slab (insert i₀ S') x₀` stands for `G_{[k+1]}` (`S = S' ∪ {i₀}`, `i₀` the
coordinate `k+1` and `S'` the coordinates `[k]`) and `Ω' = slab S' x₀` for `G_{[k]}`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RestrictedAPInverse.LowCodim

section Averaging

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- Double counting: `|V ∩ Ω| = ∑_{w ∈ Ω'} |V_w|` (the slab `Ω` is the union of the lines in direction `i₀` through
the points of `Ω'`). -/
lemma card_inter_eq_sum_fibre (i₀ : ι) (S' : Finset ι) (hi₀ : i₀ ∉ S') (x₀ : ∀ i, G i) (V : Set (∀ i, G i)) :
    ((Rank.slab (insert i₀ S') x₀).filter (· ∈ V)).card = ∑ w ∈ Rank.slab S' x₀, (fibre i₀ V w).card := by
  rw [Finset.card_filter]
  have := Rank.sum_slab_split (M := ℕ) (J := insert i₀ S') x₀ (j := i₀) (Finset.mem_insert_self _ _)
    (fun y => if y ∈ V then 1 else 0)
  rw [this, Finset.erase_insert hi₀]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [fibre, Finset.card_filter]

open Classical in
/-- **Slice averaging** ([LukaLowCodim] L234-L240). Let `V` have at least `c|Ω|` points
in `Ω`, `c, c' > 0`. For `t ∈ G_{i₀}` let `U_t = {w : w[i₀ := t] ∈ V}` be the slice `V_{x_{k+1}}` at `x_{k+1} = t` and
`B_t` the set of `w ∈ Ω' ∩ U_t` with `|V_w| ≤ c'|G_{i₀}|`. Then some `t` has `|U_t ∩ Ω'| ≥ (c/2)|Ω'|` and
`|B_t| ≤ 2c⁻¹c'|Ω'|`. -/
theorem slice_averaging (i₀ : ι) (S' : Finset ι) (hi₀ : i₀ ∉ S') (x₀ : ∀ i, G i) (V : Set (∀ i, G i))
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hV : c * (Rank.slab (insert i₀ S') x₀).card ≤ ((Rank.slab (insert i₀ S') x₀).filter (· ∈ V)).card) :
    ∃ t : G i₀,
      c / 2 * (Rank.slab S' x₀).card ≤
        (((Rank.slab S' x₀).filter fun w => Function.update w i₀ t ∈ V).card : ℝ) ∧
      (((Rank.slab S' x₀).filter fun w => Function.update w i₀ t ∈ V ∧
          ((fibre i₀ V w).card : ℝ) ≤ c' * Fintype.card (G i₀)).card : ℝ) ≤ 2 * c⁻¹ * c' * (Rank.slab S' x₀).card := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ((Fintype.card (G i₀) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; exact_mod_cast Fintype.card_pos
  simp only [← hg]
  obtain ⟨Om', hOm'⟩ : ∃ Om' : ℝ, Om' = (((Rank.slab S' x₀).card : ℕ) : ℝ) := ⟨_, rfl⟩
  simp only [← hOm']
  have hcardS : (Rank.slab (insert i₀ S') x₀).card = (Rank.slab S' x₀).card * Fintype.card (G i₀) := by
    have := Rank.card_slab_split (J := insert i₀ S') x₀ (j := i₀) (Finset.mem_insert_self _ _)
    rwa [Finset.erase_insert hi₀] at this
  -- pair counting
  obtain ⟨N, hN⟩ : ∃ N : (∀ i, G i) → ℕ, ∀ w, (fibre i₀ V w).card = N w :=
    ⟨fun w => (fibre i₀ V w).card, fun _ => rfl⟩
  have hNsum : ∀ w, N w = ∑ t, if Function.update w i₀ t ∈ V then 1 else 0 := fun w => by
    rw [← hN, fibre, Finset.card_filter]
  simp only [hN]
  let u : G i₀ → ℕ := fun t => ((Rank.slab S' x₀).filter fun w => Function.update w i₀ t ∈ V).card
  let b : G i₀ → ℕ := fun t => ((Rank.slab S' x₀).filter fun w => Function.update w i₀ t ∈ V ∧
      (N w : ℝ) ≤ c' * g).card
  have hu : ∑ t, u t = ∑ w ∈ Rank.slab S' x₀, N w := by
    simp only [u, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => (hNsum w).symm
  have hb : ∑ t, b t = ∑ w ∈ Rank.slab S' x₀, if (N w : ℝ) ≤ c' * g then N w else 0 := by
    simp only [b, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : (N w : ℝ) ≤ c' * g
    · simp only [hw, and_true, ↓reduceIte]
      rw [← hNsum w]
    · simp [hw]
  have hT : c * g * Om' ≤ ∑ t, (u t : ℝ) := by
    have h1 : (∑ t, u t : ℕ) = ((Rank.slab (insert i₀ S') x₀).filter (· ∈ V)).card := by
      rw [hu, card_inter_eq_sum_fibre i₀ S' hi₀ x₀ V]
      exact Finset.sum_congr rfl fun w _ => (hN w).symm
    have h2 : c * ((Rank.slab S' x₀).card * Fintype.card (G i₀) : ℕ) ≤ ((∑ t, u t : ℕ) : ℝ) := by
      rw [h1, ← hcardS]; exact hV
    push_cast at h2
    rw [hOm', hg]
    calc c * (Fintype.card (G i₀) : ℝ) * ((Rank.slab S' x₀).card : ℝ) =
        c * (((Rank.slab S' x₀).card : ℝ) * Fintype.card (G i₀)) := by ring
      _ ≤ _ := h2
  have hBsum : ∑ t, (b t : ℝ) ≤ c' * g * Om' := by
    have h1 : (∑ t, b t : ℕ) ≤ ∑ w ∈ Rank.slab S' x₀, (⌊c' * g⌋₊ : ℕ) := by
      rw [hb]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hw
      · exact Nat.le_floor hw
      · exact Nat.zero_le _
    have h2 : ((∑ t, b t : ℕ) : ℝ) ≤ Om' * (⌊c' * g⌋₊ : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      simpa [hOm'] using this
    have h3 : (⌊c' * g⌋₊ : ℝ) ≤ c' * g := Nat.floor_le (by positivity)
    push_cast at h2
    nlinarith [Nat.cast_nonneg (α := ℝ) (Rank.slab S' x₀).card]
  -- averaging
  have hsum : (g : ℝ) * (c / 2 * Om') ≤ ∑ t, ((u t : ℝ) - c / (2 * c') * (b t : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have : c / (2 * c') * ∑ t, (b t : ℝ) ≤ c / (2 * c') * (c' * g * Om') :=
      mul_le_mul_of_nonneg_left hBsum (by positivity)
    have e : c / (2 * c') * (c' * g * Om') = c / 2 * g * Om' := by field_simp
    nlinarith
  have hcard : (Finset.univ : Finset (G i₀)).card = Fintype.card (G i₀) := Finset.card_univ
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (Finset.univ_nonempty)
    (f := fun _ : G i₀ => c / 2 * Om') (g := fun t => (u t : ℝ) - c / (2 * c') * (b t : ℝ))
    (by simpa [hcard, hg, mul_comm] using hsum)
  have hb0 : (0 : ℝ) ≤ b t := Nat.cast_nonneg _
  have hut : (u t : ℝ) ≤ Om' := by
    have : u t ≤ (Rank.slab S' x₀).card := Finset.card_filter_le _ _
    rw [hOm']; exact_mod_cast this
  refine ⟨t, ?_, ?_⟩
  · have : 0 ≤ c / (2 * c') * (b t : ℝ) := by positivity
    linarith
  · have h1 : c / (2 * c') * (b t : ℝ) ≤ Om' - c / 2 * Om' := by linarith
    have h2 : c / (2 * c') * (b t : ℝ) ≤ Om' := by nlinarith [hc]
    have : (b t : ℝ) ≤ 2 * c' / c * Om' := by
      have h3 : (b t : ℝ) = (2 * c' / c) * (c / (2 * c') * (b t : ℝ)) := by field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (b t : ℝ) ≤ 2 * c' / c * Om' := this
      _ = 2 * c⁻¹ * c' * Om' := by ring

end Averaging

section Parameter

/-- The parameter `c' = 2^{-2k-1} p^{-2kK} c^{kK+1}` of the proof of `denseColumnsLemma` (L242). -/
def cDense (p k K : ℕ) (c : ℝ) : ℝ := ((2 : ℝ) ^ (2 * k + 1))⁻¹ * ((p : ℝ) ^ (2 * k * K))⁻¹ * c ^ (k * K + 1)

lemma cDense_pos {p : ℕ} (hp : 0 < p) (k K : ℕ) {c : ℝ} (hc : 0 < c) : 0 < cDense p k K c := by
  unfold cDense
  have : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

lemma cDense_le_one {p : ℕ} (hp : 0 < p) (k K : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : cDense p k K c ≤ 1 := by
  unfold cDense
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : ((2 : ℝ) ^ (2 * k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h2 : ((p : ℝ) ^ (2 * k * K))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
  have h3 : c ^ (k * K + 1) ≤ 1 := pow_le_one₀ hc.le hc1
  have h1' : 0 ≤ ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by positivity
  have h2' : 0 ≤ ((p : ℝ) ^ (2 * k * K))⁻¹ := by positivity
  calc ((2 : ℝ) ^ (2 * k + 1))⁻¹ * ((p : ℝ) ^ (2 * k * K))⁻¹ * c ^ (k * K + 1)
      ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- **Parameter choice** ([LukaLowCodim] L242). If `r ≤ K(log_p c⁻¹ + 2)`, `0 < c ≤ 1`,
then `2 c⁻¹ c' ≤ 2^{-2k} p^{-kr}` for `c' = cDense p k K c` (which is what `convvar` needs for
`|B| ≤ 2c⁻¹c'|G_{[k]}|`). The printed intermediate inequality `c' ≤ 2^{-k} c p^{-kr}` is weaker; the
inequality proved is `c' ≤ 2^{-2k-1} c p^{-kr}`. -/
theorem parameter_choice {p : ℕ} (hp : 2 ≤ p) (k K r : ℕ) {c : ℝ} (hc : 0 < c)
    (hr : (r : ℝ) ≤ K * (Real.logb p c⁻¹ + 2)) :
    2 * c⁻¹ * cDense p k K c ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ((p : ℝ) ^ (k * r))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpL : (p : ℝ) ^ (Real.logb p c⁻¹) = c⁻¹ := Real.rpow_logb hp0 hp1.ne' (inv_pos.2 hc)
  set L := Real.logb p c⁻¹ with hL
  -- `p^{kr} ≤ p^{kK(L+2)} = c^{-kK} p^{2kK}`
  have h1 : (p : ℝ) ^ (k * r) ≤ ((p : ℝ) ^ (2 * k * K)) * (c ^ (k * K))⁻¹ := by
    have e1 : ((p : ℝ) ^ (k * r : ℕ)) = (p : ℝ) ^ ((k * r : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have e2 : ((k * r : ℕ) : ℝ) ≤ (k * K : ℝ) * (L + 2) := by
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have e3 : (p : ℝ) ^ ((k * r : ℕ) : ℝ) ≤ (p : ℝ) ^ ((k * K : ℝ) * (L + 2)) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le e2
    have e4 : (p : ℝ) ^ ((k * K : ℝ) * (L + 2)) = ((p : ℝ) ^ (2 * k * K)) * (c ^ (k * K))⁻¹ := by
      have : (k * K : ℝ) * (L + 2) = L * ((k * K : ℕ) : ℝ) + ((2 * k * K : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_add hp0, Real.rpow_mul hp0.le, hpL, Real.rpow_natCast, Real.rpow_natCast, inv_pow]
      ring
    rw [e1]
    exact e3.trans (le_of_eq e4)
  unfold cDense
  have hpk : (0 : ℝ) < (p : ℝ) ^ (k * r) := by positivity
  have hck : (0 : ℝ) < c ^ (k * K) := by positivity
  have hpK : (0 : ℝ) < (p : ℝ) ^ (2 * k * K) := by positivity
  -- target: `2 c⁻¹ 2^{-(2k+1)} p^{-2kK} c^{kK+1} = 2^{-2k} p^{-2kK} c^{kK}`
  have e5 : 2 * c⁻¹ * (((2 : ℝ) ^ (2 * k + 1))⁻¹ * ((p : ℝ) ^ (2 * k * K))⁻¹ * c ^ (k * K + 1)) =
      ((2 : ℝ) ^ (2 * k))⁻¹ * (((p : ℝ) ^ (2 * k * K))⁻¹ * c ^ (k * K)) := by
    field_simp
    ring
  rw [e5]
  gcongr
  have key : c ^ (k * K) * (p : ℝ) ^ (k * r) ≤ (p : ℝ) ^ (2 * k * K) := by
    have := mul_le_mul_of_nonneg_left h1 hck.le
    calc c ^ (k * K) * (p : ℝ) ^ (k * r) ≤ c ^ (k * K) * ((p : ℝ) ^ (2 * k * K) * (c ^ (k * K))⁻¹) := this
      _ = (p : ℝ) ^ (2 * k * K) := by field_simp
  rw [inv_mul_eq_div, div_le_iff₀ hpK, inv_mul_eq_div, le_div_iff₀ hpk]
  exact key

end Parameter

section Fibre

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **Fibre density** ([LukaLowCodim] L242). Let `V = zeroOf Ψ` be defined by forms
on `insert i₀ S'`, `l` a list of the coordinates of `S'` and `X` a set of points all of whose fibres have more than
`c'|G_{i₀}|` points. If `conv_k ⋯ conv_1 1_X (x) > 0` then `|V_x| ≥ c'^{2^k} |G_{i₀}|`. -/
theorem claim_fibre_density (i₀ : ι) (l : List ι) (_hi₀ : i₀ ∉ l) {Ψ : Set ((∀ i, G i) → ZMod p)}
    (hΨ : IsFormSet p (insert i₀ l.toFinset) Ψ) {c' : ℝ} (hc' : 0 < c') (hc'1 : c' ≤ 1)
    (X : Set (∀ i, G i)) (hX : ∀ a ∈ X, c' * Fintype.card (G i₀) < ((fibre i₀ (zeroOf Ψ) a).card : ℝ))
    (x : ∀ i, G i) (hpos : 0 < convSeq l (X.indicator fun _ => (1 : ℝ)) x) :
    c' ^ (2 ^ l.length) * Fintype.card (G i₀) ≤ ((fibre i₀ (zeroOf Ψ) x).card : ℝ) := by
  obtain ⟨E, hEc, hEX, hE⟩ := exists_points_of_conv_pos (p := p) l X x hpos
  have hΨ' : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  -- each fibre is a subgroup
  have hsub : ∀ a ∈ E, ∃ H : AddSubgroup (G i₀), ∀ z, z ∈ H ↔ z ∈ fibre i₀ (zeroOf Ψ) a := by
    intro a ha
    have hpos' : 0 < (fibre i₀ (zeroOf Ψ) a).card := by
      have := hX a (hEX a ha)
      have h0 : (0 : ℝ) < c' * Fintype.card (G i₀) := by
        have : (0 : ℝ) < Fintype.card (G i₀) := by exact_mod_cast Fintype.card_pos
        positivity
      exact_mod_cast h0.trans this
    obtain ⟨z0, hz0⟩ := Finset.card_pos.1 hpos'
    rw [mem_fibre] at hz0
    obtain ⟨H, hH, -⟩ := exists_fibre_subgroup hΨ.1 hΨ' hz0 i₀
    refine ⟨H, fun z => ?_⟩
    rw [hH, mem_fibre, Function.update_idem]
  choose! Hf hHf using hsub
  have hdens : ∀ a ∈ E, c' * Fintype.card (G i₀) ≤ (Nat.card (Hf a) : ℝ) := by
    intro a ha
    have h1 : (fibre i₀ (zeroOf Ψ) a).card = Nat.card (Hf a) := card_finset_eq_of_mem_iff (hHf a ha)
    rw [← h1]
    exact (hX a (hEX a ha)).le
  have hinter := density_biInf E Hf hc' hdens
  have hsub2 : (Finset.univ.filter fun z => z ∈ (⨅ a ∈ E, Hf a : AddSubgroup (G i₀))) ⊆
      fibre i₀ (zeroOf Ψ) x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hz' : ∀ a ∈ E, z ∈ Hf a := by
      intro a ha
      have := hz.2
      simp only [AddSubgroup.mem_iInf] at this
      exact this a ha
    rw [mem_fibre]
    intro f hf
    obtain ⟨I, hI, hfI⟩ := hΨ.2 f hf
    have hform := Rank.isFormOn_slice hfI i₀ z
    refine hE (fun y => f (Function.update y i₀ z)) (fun j _ => IsFormOn.addOrConst hform j) (fun a ha => ?_)
    have := (hHf a ha z).1 (hz' a ha)
    rw [mem_fibre] at this
    exact this f hf
  have hcardle : Nat.card (⨅ a ∈ E, Hf a : AddSubgroup (G i₀)) ≤ (fibre i₀ (zeroOf Ψ) x).card := by
    rw [← card_filter_mem]
    exact Finset.card_le_card hsub2
  calc c' ^ (2 ^ l.length) * Fintype.card (G i₀) ≤ c' ^ E.card * Fintype.card (G i₀) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc'.le hc'1 hEc) (Nat.cast_nonneg _)
    _ ≤ Nat.card (⨅ a ∈ E, Hf a : AddSubgroup (G i₀)) := hinter
    _ ≤ _ := by exact_mod_cast hcardle

end Fibre

end RestrictedAPInverse.LowCodim
