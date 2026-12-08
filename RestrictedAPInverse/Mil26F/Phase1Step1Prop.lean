module

public import RestrictedAPInverse.Mil26F.Phase1Step1Hyp

/-!
# [Mil26] Phase 1, Step 1.1: the first abstract BSG step

Steps of `phase1step1prop` (arXiv:2609.33733v2/multihom2.tex L1234-L1260):

* the disjoint family (L1251-L1253): `disjoint_family_exists` (the packing argument, `m ≤ (2/c)^{O(1)}`);
* the close chain (L1254-L1259): `close_chain`;
* the proposition `phase1step1prop` (L1234-L1238): `phase1step1prop`.

(The hypotheses of the BSG theorem and the unpacking of tuples are in `Phase1Step1Hyp`.)

Deviations and choices:

* The existential constants `D₁, D₂, D₃` depend only on the bound `d₀` for `d`, not on `p, k` (they come from
  `Mil26.absg` with `k = 2 d₀`, and from the explicit exponent `3 · 36 · (2ℓ + 1)` of the zero-density chain).
* `0 < c` is a hypothesis (density parameter; implicit in the source). `c ≤ 1` follows from the count hypothesis.
* Small `|G_0|`: the source needs `c' = 1/|G_0| ≤ (c/2)^{\blc}` and `|G_0| ≥ 8c^{-1}` (the source does not prove
  this in the verification of the hypotheses of the BSG theorem). If `|G_0| < max (8/c) ((2/c)^C)` the statement is trivial with `X' = {x₀}`, `m = 1`, `ψ₁ = 0`,
  because then `(c/2)^{D₁} |G_0| ≤ 1` for `D₁ ≥ max 3 C`; this is proved, not assumed.
* The tuple `x_{[2d]}` is indexed from `0` (`Fin (2d)`), so `∑ (-1)^i φ_{x_i}` is the negative of the printed sum; the maps
  `ψ_j` are existential and absorb the global sign (the zero sets agree).
* The family `ψ_1, …, ψ_m` is indexed by `Fin m` through an equivalence of the maximal disjoint family with `Fin m`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Count

variable {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

/-- The alternating-sum homomorphism `(x_i) ↦ ∑ (-1)^i x_i`. -/
def altSumHom (n : ℕ) : (Fin n → G₀) →+ G₀ where
  toFun x := altSum x
  map_zero' := by simp [altSum]
  map_add' a b := by simp [altSum, smul_add, Finset.sum_add_distrib]

/-- For `n ≥ 1` the alternating-sum homomorphism is surjective. -/
lemma altSumHom_surjective {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (altSumHom (G₀ := G₀) n) := by
  intro g
  refine ⟨Pi.single ⟨0, hn⟩ g, ?_⟩
  simp only [altSumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, altSum]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (by intro b _ hb; simp [hb]) (by simp)]
  simp

open Classical in
/-- There are `|G_0|^{n-1}` additive `n`-tuples (stated multiplied by `|G_0|`). -/
lemma card_additiveTuples {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun x : Fin n → G₀ => IsAdditiveTuple x).card * Fintype.card G₀ =
      Fintype.card G₀ ^ n := by
  have := card_fiber_mul_card (altSumHom (G₀ := G₀) n) (altSumHom_surjective hn) 0
  simp only [Fintype.card_fun, Fintype.card_fin] at this
  convert this using 3
  congr 1

end Count

section Pack

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- **The disjoint family in `phase1step1prop`** ([Mil26] L1251-L1253), the packing argument: if the sets `U x`
(`x ∈ T`) lie in a finite set `Ω` and have at least `s > 0` elements, there is a maximal pairwise disjoint subfamily
`S ⊆ T` (every `U x` meets some `U x'`, `x' ∈ S`), and `|S| s ≤ |Ω|`, i.e. `|S| ≤ |Ω|/s`. -/
lemma disjoint_family_exists (T : Finset α) (U : α → Finset β) (Ω : Finset β) (hU : ∀ x ∈ T, U x ⊆ Ω) (s : ℝ)
    (hs : 0 < s) (hsize : ∀ x ∈ T, s ≤ ((U x).card : ℝ)) :
    ∃ S ⊆ T, (S.card : ℝ) * s ≤ Ω.card ∧ (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (U x) (U x')) ∧
      ∀ x ∈ T, ∃ x' ∈ S, ¬ Disjoint (U x) (U x') := by
  classical
  have hne : ∀ x ∈ T, (U x).Nonempty := by
    intro x hx
    have : (0 : ℝ) < (U x).card := lt_of_lt_of_le hs (hsize x hx)
    exact Finset.card_pos.1 (by exact_mod_cast this)
  let P : Finset (Finset α) :=
    T.powerset.filter fun S => ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (U x) (U x')
  have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨S, hSP, hmax⟩ := Finset.exists_max_image P Finset.card hPne
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hSP
  obtain ⟨hST, hSdisj⟩ := hSP
  refine ⟨S, hST, ?_, hSdisj, ?_⟩
  · have hsub : S.biUnion U ⊆ Ω := by
      intro b hb
      obtain ⟨x, hx, hbx⟩ := Finset.mem_biUnion.1 hb
      exact hU x (hST hx) hbx
    have hcard : (S.biUnion U).card = ∑ x ∈ S, (U x).card :=
      Finset.card_biUnion fun x hx x' hx' hxx' => hSdisj x hx x' hx' hxx'
    have h1 : (S.card : ℝ) * s ≤ ∑ x ∈ S, ((U x).card : ℝ) := by
      calc (S.card : ℝ) * s = ∑ _x ∈ S, s := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => hsize x (hST hx)
    have h2 : ((S.biUnion U).card : ℝ) ≤ Ω.card := by exact_mod_cast Finset.card_le_card hsub
    have h3 : ((S.biUnion U).card : ℝ) = ∑ x ∈ S, ((U x).card : ℝ) := by exact_mod_cast hcard
    linarith
  · intro x hx
    by_contra hcon
    push Not at hcon
    have hxS : x ∉ S := by
      intro hxS
      have := hcon x hxS
      rw [Finset.disjoint_self_iff_empty] at this
      exact (hne x hx).ne_empty this
    have hins : insert x S ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hx hST, ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · rcases Finset.mem_insert.1 hv with rfl | hv'
        · exact absurd rfl huv
        · exact (hcon v hv')
      · rcases Finset.mem_insert.1 hv with rfl | hv'
        · exact (hcon u hu').symm
        · exact hSdisj u hu' v hv' huv
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hxS] at this
    omega

end Pack

section AbsgZ

variable {G₀ : Type} [AddCommGroup G₀]

/-- All entries of a tuple in `𝒵_{ℓ+1}` lie in `A`. -/
lemma absgZ_mem {A : Set G₀} {Q : Set (G₀ × G₀ × G₀ × G₀)} {ℓ : ℕ} {a : Fin (ℓ + 1) → G₀}
    {y : Fin (3 * (ℓ + 1)) → G₀} (hy : y ∈ absgZ A Q ℓ a) : ∀ j, y j ∈ A := by
  cases ℓ with
  | zero => exact hy.1
  | succ ℓ => exact hy.1

/-- For `ℓ ≥ 1` the tuples of `𝒵_{ℓ+1}^{(a)}` for an additive `a` are additive. -/
lemma absgZ_additive {A : Set G₀} {Q : Set (G₀ × G₀ × G₀ × G₀)} {ℓ : ℕ} {a : Fin (ℓ + 2) → G₀}
    (ha : IsAdditiveTuple a) {y : Fin (3 * (ℓ + 2)) → G₀} (hy : y ∈ absgZ A Q (ℓ + 1) a) :
    IsAdditiveTuple y := by
  have hsum := hy.2.1
  have h1 : ∑ i : Fin (ℓ + 2), (-1 : ℤ) ^ (i.val + 1) • a i = 0 := by
    have : ∑ i : Fin (ℓ + 2), (-1 : ℤ) ^ (i.val + 1) • a i = - altSum a := by
      simp only [altSum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; simp
    rw [this, ha, neg_zero]
  rw [h1] at hsum
  have h2 : ∑ i : Fin (3 * (ℓ + 2)), (-1 : ℤ) ^ (i.val + 1) • y i = - altSum y := by
    simp only [altSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; simp
  rw [h2] at hsum
  have := hsum.symm
  rwa [neg_eq_zero] at this

end AbsgZ

section Chain

variable (p : ℕ) [Fact p.Prime] {G₀ : Type} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

include p in
/-- **The close chain in `phase1step1prop`** ([Mil26] L1254-L1259): the triangle argument. If `x` and `x'` are both
joined to a common `v` and `x'` to `u'` with zero-density `δ`, then `x` is joined to `u'` with zero-density `δ³`
(`Mil26.poscorvars` three times: `(x - v) - (x' - v) + (x' - u')`). -/
theorem close_chain {n m : ℕ} (φ : G₀ → (∀ i, G i) → H) {δ : ℝ} (hδ : 0 ≤ δ) (x x' : Fin n → G₀)
    (v u' : Fin m → G₀) (h1 : ZD (fun z => sgnMap φ x z - sgnMap φ v z) δ)
    (h2 : ZD (fun z => sgnMap φ x' z - sgnMap φ v z) δ) (h3 : ZD (fun z => sgnMap φ x' z - sgnMap φ u' z) δ) :
    ZD (fun z => sgnMap φ x z - sgnMap φ u' z) (δ * δ * δ) := by
  have h12 := ZD.sub p hδ h1 h2
  have := ZD.add p hδ h12 h3
  exact this.congr fun z => by abel

end Chain

section Final

variable {G₀ : Type} [AddCommGroup G₀] {ι : Type} {G : ι → Type} {H : Type} [AddCommGroup H]

/-- An alternating sum of an even number of copies of one term vanishes. -/
lemma alt_const_even (d : ℕ) (v : H) :
    ∑ i : Fin (2 * d), ((-1 : ℤ) ^ (i : ℕ)) • v = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • v) (2 * d)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ]

end Final

section Final2

variable {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

/-- At most `|G_0|³` additive quadruples exist, so `c ≤ 1` follows from the largeness hypothesis. -/
lemma respQuads_card_le (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) (c : ℝ) :
    (respQuads φ X c).card ≤ Fintype.card G₀ ^ 3 := by
  classical
  have hsub : respQuads φ X c ⊆ Finset.univ.filter fun x : Fin 4 → G₀ => IsAdditiveTuple x := by
    intro y hy
    simp only [respQuads, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2.1
  have h := card_additiveTuples (G₀ := G₀) (n := 4) (by norm_num)
  have hn : 0 < Fintype.card G₀ := Fintype.card_pos
  have h' : (Finset.univ.filter fun x : Fin 4 → G₀ => IsAdditiveTuple x).card * Fintype.card G₀ =
      Fintype.card G₀ ^ 3 * Fintype.card G₀ := by rw [h]; ring
  have := Nat.eq_of_mul_eq_mul_right hn h'
  rw [← this]
  exact Finset.card_le_card hsub

end Final2

section Main

open Classical in
/-- **`Mil26.phase1step1prop`** ([Mil26] L1234-L1260), the first abstract BSG step. For a bound `d₀` on `d` there are
constants `D₁, D₂, D₃ ≥ 0` (depending only on `d₀`; the source allows dependence on `p, k` as well) such that: if
`X ⊆ G_0`, `(φ_x)_{x ∈ X}` are global multilinear maps and at least `c |G_0|³` additive quadruples in `X` are
`c`-respected (`0 < c`), then there are `X' ⊆ X` with `|X'| ≥ (c/2)^{D₁} |G_0|` and multilinear maps `ψ_1, …, ψ_m`,
`m ≤ (2/c)^{D₂}`, such that for each additive `2d`-tuple `x_{[2d]}` in `X'` some `j` has
`|Z(∑ (-1)^i φ_{x_i} - ψ_j)| ≥ (c/2)^{D₃} |G_{[k]}|` (the tuple is indexed from `0`, so the sign is `(-1)^i` with
`i ∈ Fin (2d)`; the maps `ψ_j` absorb the global sign). -/
theorem phase1step1prop (d₀ : ℕ) :
    ∃ D₁ D₂ D₃ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ ∧
      ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] (G : ι → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀] (d : ℕ), d ≤ d₀ →
        ∀ (c : ℝ), 0 < c → ∀ (X : Finset G₀) (φ : G₀ → (∀ i, G i) → H),
        (∀ x ∈ X, IsMultilinearOn Set.univ (φ x)) →
        c * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((respQuads φ X c).card : ℝ) →
        ∃ X' : Finset G₀, X' ⊆ X ∧ (c / 2) ^ D₁ * (Fintype.card G₀ : ℝ) ≤ X'.card ∧
          ∃ m : ℕ, (m : ℝ) ≤ (2 / c) ^ D₂ ∧ ∃ ψ : Fin m → (∀ i, G i) → H,
            (∀ j, IsMultilinearOn Set.univ (ψ j)) ∧
            ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X') → IsAdditiveTuple x →
              ∃ j, (c / 2) ^ D₃ * (Fintype.card (∀ i, G i) : ℝ) ≤
                ((Finset.univ.filter fun z => altMap φ x z = ψ j z).card : ℝ) := by
  obtain ⟨C, D, E, hC, hD, hE, hunp⟩ := unpack_tuples (2 * d₀)
  refine ⟨max (max D C) 3, ∑ ℓ ∈ Finset.range (2 * d₀), E (ℓ + 1), 432 * (d₀ : ℝ), by positivity,
    Finset.sum_nonneg fun ℓ _ => (hE _).le, by positivity, ?_⟩
  intro p _ ι _ _ G _ _ H _ _ _ G₀ _ _ _ d hd c hc X φ hφ hlarge
  have hn : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hc1 : c ≤ 1 := by
    have h1 : c * (Fintype.card G₀ : ℝ) ^ 3 ≤ (Fintype.card G₀ : ℝ) ^ 3 :=
      le_trans hlarge (by exact_mod_cast respQuads_card_le φ X c)
    have h2 : (0 : ℝ) < (Fintype.card G₀ : ℝ) ^ 3 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  have hc2 : c / 2 ≤ 1 / 2 := by linarith
  have hc2pos : 0 < c / 2 := by positivity
  have h2c1 : (1 : ℝ) ≤ 2 / c := by rw [le_div_iff₀ hc]; linarith
  have hcard1 : (c / 2) * (2 / c) = 1 := by field_simp
  have hC3 : (3 : ℝ) ≤ max (max D C) 3 := le_max_right _ _
  have hDle : D ≤ max (max D C) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCle : C ≤ max (max D C) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD2 : (0 : ℝ) ≤ ∑ ℓ ∈ Finset.range (2 * d₀), E (ℓ + 1) := Finset.sum_nonneg fun ℓ _ => (hE _).le
  have hD3 : (0 : ℝ) ≤ 432 * (d₀ : ℝ) := by positivity
  have hone : (1 : ℝ) ≤ (2 / c) ^ (∑ ℓ ∈ Finset.range (2 * d₀), E (ℓ + 1)) := Real.one_le_rpow h2c1 hD2
  have hsmall3 : (c / 2) ^ (432 * (d₀ : ℝ)) ≤ 1 := Real.rpow_le_one hc2pos.le (by linarith) hD3
  by_cases hbig : max (8 / c) ((2 / c) ^ C) ≤ (Fintype.card G₀ : ℝ)
  · obtain ⟨X', hX'X, hX'card, hX'⟩ := hunp p G H G₀ c hc X φ hφ hlarge hbig
    have hsize : (c / 2) ^ (max (max D C) 3) * (Fintype.card G₀ : ℝ) ≤ X'.card :=
      le_trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hc2pos (by linarith) hDle) hn.le) hX'card
    rcases d with _ | e
    · refine ⟨X', hX'X, hsize, 1, by simpa using hone, fun _ _ => 0, fun _ => mlon_zero, ?_⟩
      intro x _ _
      refine ⟨0, ?_⟩
      have hz : ∀ z, altMap φ x z = (fun _ _ => (0 : H)) (0 : Fin 1) z := by
        intro z
        simp [altMap]
      have hfilt : (Finset.univ.filter fun z => altMap φ x z = (fun _ _ => (0 : H)) (0 : Fin 1) z) =
          Finset.univ := Finset.filter_true_of_mem fun z _ => hz z
      rw [hfilt, Finset.card_univ]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hsmall3
    · set ℓ' := 2 * e with hℓ'
      have hℓ2 : ℓ' + 1 + 1 ≤ 2 * d₀ := by omega
      let Tp : Finset (Fin (ℓ' + 2) → G₀) :=
        Finset.univ.filter fun x => (∀ i, x i ∈ X') ∧ IsAdditiveTuple x
      let Uf : (Fin (ℓ' + 2) → G₀) → Finset (Fin (3 * (ℓ' + 2)) → G₀) := fun x =>
        (Set.toFinite (absgZ (X : Set G₀) (QSet φ X c 36) (ℓ' + 1) x)).toFinset
      let Ω : Finset (Fin (3 * (ℓ' + 2)) → G₀) := Finset.univ.filter fun y => IsAdditiveTuple y
      have hΩ : (Ω.card : ℝ) = (Fintype.card G₀ : ℝ) ^ (3 * (ℓ' + 1 + 1) - 1) := by
        have h := card_additiveTuples (G₀ := G₀) (n := 3 * (ℓ' + 2)) (by omega)
        have h2 : Fintype.card G₀ ^ (3 * (ℓ' + 2)) =
            Fintype.card G₀ ^ (3 * (ℓ' + 1 + 1) - 1) * Fintype.card G₀ := by
          rw [← pow_succ]; congr 1
        rw [h2] at h
        have := Nat.eq_of_mul_eq_mul_right Fintype.card_pos h
        exact_mod_cast this
      have hUmem : ∀ x y, y ∈ Uf x ↔ y ∈ absgZ (X : Set G₀) (QSet φ X c 36) (ℓ' + 1) x := fun x y =>
        Set.Finite.mem_toFinset _
      have hUcard : ∀ x, ((Uf x).card : ℝ) =
          ((absgZ (X : Set G₀) (QSet φ X c 36) (ℓ' + 1) x).ncard : ℝ) := by
        intro x
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      set sz : ℝ := (c / 2) ^ (E (ℓ' + 1 + 1)) * (Fintype.card G₀ : ℝ) ^ (3 * (ℓ' + 1 + 1) - 1) with hsz
      have hspos : 0 < sz := by positivity
      have hsizeU : ∀ x ∈ Tp, sz ≤ ((Uf x).card : ℝ) := by
        intro x hx
        simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [hUcard]
        exact (hX' (ℓ' + 1) hℓ2 x hx.1).1
      have hUΩ : ∀ x ∈ Tp, Uf x ⊆ Ω := by
        intro x hx y hy
        simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [hUmem] at hy
        simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and]
        exact absgZ_additive hx.2 hy
      obtain ⟨S, hST, hScard, hSdisj, hmaxi⟩ := disjoint_family_exists Tp Uf Ω hUΩ sz hspos hsizeU
      have hm : (S.card : ℝ) ≤ (2 / c) ^ (∑ ℓ ∈ Finset.range (2 * d₀), E (ℓ + 1)) := by
        rw [hΩ] at hScard
        have hnp : (0 : ℝ) < (Fintype.card G₀ : ℝ) ^ (3 * (ℓ' + 1 + 1) - 1) := by positivity
        have h1 : (S.card : ℝ) * (c / 2) ^ (E (ℓ' + 1 + 1)) ≤ 1 := by
          have : ((S.card : ℝ) * (c / 2) ^ (E (ℓ' + 1 + 1))) * (Fintype.card G₀ : ℝ) ^ (3 * (ℓ' + 1 + 1) - 1) ≤
              1 * (Fintype.card G₀ : ℝ) ^ (3 * (ℓ' + 1 + 1) - 1) := by
            rw [one_mul]; rw [hsz] at hScard; linarith
          exact le_of_mul_le_mul_right this hnp
        have h2 : (2 / c) ^ (E (ℓ' + 1 + 1)) = ((c / 2) ^ (E (ℓ' + 1 + 1)))⁻¹ := by
          rw [← Real.inv_rpow hc2pos.le, inv_div]
        have h3 : (S.card : ℝ) ≤ (2 / c) ^ (E (ℓ' + 1 + 1)) := by
          rw [h2]
          have hp : (0 : ℝ) < (c / 2) ^ (E (ℓ' + 1 + 1)) := Real.rpow_pos_of_pos hc2pos _
          calc (S.card : ℝ) =
                ((S.card : ℝ) * (c / 2) ^ (E (ℓ' + 1 + 1))) * ((c / 2) ^ (E (ℓ' + 1 + 1)))⁻¹ := by
                field_simp
            _ ≤ 1 * ((c / 2) ^ (E (ℓ' + 1 + 1)))⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hp.le)
            _ = _ := one_mul _
        refine le_trans h3 (Real.rpow_le_rpow_of_exponent_le h2c1 ?_)
        exact Finset.single_le_sum (f := fun ℓ => E (ℓ + 1)) (fun ℓ _ => (hE _).le)
          (Finset.mem_range.2 (by omega))
      have hne : ∀ x' ∈ S, (Uf x').Nonempty := by
        intro x' hx'
        have : (0 : ℝ) < (Uf x').card := lt_of_lt_of_le hspos (hsizeU x' (hST hx'))
        exact Finset.card_pos.1 (by exact_mod_cast this)
      let pick : (Fin (ℓ' + 2) → G₀) → (Fin (3 * (ℓ' + 2)) → G₀) := fun x' =>
        if h : (Uf x').Nonempty then h.choose else 0
      have hpick : ∀ x' ∈ S, pick x' ∈ Uf x' := by
        intro x' hx'
        simp only [pick, dif_pos (hne x' hx')]
        exact (hne x' hx').choose_spec
      have hmlpick : ∀ x' ∈ S, IsMultilinearOn Set.univ (fun z => altMap φ (pick x') z) := by
        intro x' hx'
        have hmem := absgZ_mem ((hUmem x' _).1 (hpick x' hx'))
        exact mlon_sum Finset.univ fun i _ => mlon_zsmul (hφ _ (by simpa using hmem i)) _
      refine ⟨X', hX'X, hsize, S.card, ?_, fun j z => altMap φ (pick (S.equivFin.symm j).1) z, ?_, ?_⟩
      · exact hm
      · intro j
        exact hmlpick _ (S.equivFin.symm j).2
      · intro x hxX' hxadd
        have hxT : (x : Fin (ℓ' + 2) → G₀) ∈ Tp := by
          simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxX', hxadd⟩
        obtain ⟨x', hx'S, hnd⟩ := hmaxi _ hxT
        obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 hnd
        refine ⟨S.equivFin ⟨x', hx'S⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        have hx'T := hST hx'S
        simp only [Tp, Finset.mem_filter, Finset.mem_univ, true_and] at hx'T
        have hδ : (0 : ℝ) ≤ (c ^ 36) ^ (2 * (ℓ' + 1) + 1) := by positivity
        have g1 := (hX' (ℓ' + 1) hℓ2 x hxX').2 v ((hUmem _ _).1 hv1)
        have g2 := (hX' (ℓ' + 1) hℓ2 x' hx'T.1).2 v ((hUmem _ _).1 hv2)
        have g3 := (hX' (ℓ' + 1) hℓ2 x' hx'T.1).2 _ ((hUmem _ _).1 (hpick x' hx'S))
        have hch := close_chain p φ hδ x x' v (pick x') g1 g2 g3
        have hdens : (c / 2) ^ (432 * (d₀ : ℝ)) ≤
            (c ^ 36) ^ (2 * (ℓ' + 1) + 1) * (c ^ 36) ^ (2 * (ℓ' + 1) + 1) *
              (c ^ 36) ^ (2 * (ℓ' + 1) + 1) := by
          have e1 : (c ^ 36) ^ (2 * (ℓ' + 1) + 1) * (c ^ 36) ^ (2 * (ℓ' + 1) + 1) *
              (c ^ 36) ^ (2 * (ℓ' + 1) + 1) = c ^ (108 * (2 * (ℓ' + 1) + 1)) := by ring
          rw [e1]
          have hN : ((108 * (2 * (ℓ' + 1) + 1) : ℕ) : ℝ) ≤ 432 * (d₀ : ℝ) := by
            have : 108 * (2 * (ℓ' + 1) + 1) ≤ 432 * d₀ := by omega
            exact_mod_cast this
          calc (c / 2) ^ (432 * (d₀ : ℝ)) ≤ (c / 2) ^ (((108 * (2 * (ℓ' + 1) + 1) : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge hc2pos (by linarith) hN
            _ = (c / 2) ^ (108 * (2 * (ℓ' + 1) + 1)) := Real.rpow_natCast _ _
            _ ≤ c ^ (108 * (2 * (ℓ' + 1) + 1)) := pow_le_pow_left₀ hc2pos.le (by linarith) _
        have hfilt : (Finset.univ.filter fun z => sgnMap φ x z - sgnMap φ (pick x') z = 0) =
            Finset.univ.filter fun z => altMap φ x z = altMap φ (pick x') z := by
          refine Finset.filter_congr fun z _ => ?_
          rw [sgnMap_eq_neg_altMap, sgnMap_eq_neg_altMap]
          constructor
          · intro h; have : altMap φ x z - altMap φ (pick x') z = 0 := by
              rw [← neg_eq_zero, ← h]; abel
            exact sub_eq_zero.1 this
          · intro h; rw [h]; abel
        have := hch.2
        simp only [hfilt] at this
        exact le_trans (mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg _)) this
  · -- small `|G_0|`: `X' = {x₀}`, `m = 1`, `ψ₁ = 0`
    push Not at hbig
    have hpos : 0 < (respQuads φ X c).card := by
      have : (0 : ℝ) < c * (Fintype.card G₀ : ℝ) ^ 3 := by positivity
      exact_mod_cast lt_of_lt_of_le this hlarge
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
    have hyX : y 0 ∈ X := by
      simp only [respQuads, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy.1 0
    have h83 : 8 / c ≤ (2 / c) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (2 : ℝ) ≤ 2 / c := by rw [le_div_iff₀ hc]; linarith
      have h8 : 8 / c = 4 * (2 / c) := by field_simp; ring
      rw [h8]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 / c) (by linarith : (0 : ℝ) ≤ 2 / c - 2))
        (by linarith : (0 : ℝ) ≤ 2 / c + 2)]
    have hT : max (8 / c) ((2 / c) ^ C) ≤ (2 / c) ^ (max (max D C) 3) :=
      max_le (le_trans h83 (Real.rpow_le_rpow_of_exponent_le h2c1 hC3))
        (Real.rpow_le_rpow_of_exponent_le h2c1 hCle)
    refine ⟨{y 0}, by simpa using hyX, ?_, 1, by simpa using hone, fun _ _ => 0, fun _ => mlon_zero, ?_⟩
    · have h1 : (Fintype.card G₀ : ℝ) ≤ (2 / c) ^ (max (max D C) 3) := le_trans (le_of_lt hbig) hT
      have h2 : (c / 2) ^ (max (max D C) 3) * (2 / c) ^ (max (max D C) 3) = 1 := by
        rw [← Real.mul_rpow hc2pos.le (by positivity), hcard1, Real.one_rpow]
      simp only [Finset.card_singleton, Nat.cast_one]
      calc (c / 2) ^ (max (max D C) 3) * (Fintype.card G₀ : ℝ)
          ≤ (c / 2) ^ (max (max D C) 3) * (2 / c) ^ (max (max D C) 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := h2
    · intro x hx _
      refine ⟨0, ?_⟩
      have hxy : ∀ i, x i = y 0 := fun i => by simpa using hx i
      have hz : ∀ z, altMap φ x z = (fun _ _ => (0 : H)) 0 z := by
        intro z
        simp only [altMap, hxy]
        exact alt_const_even d (φ (y 0) z)
      have hfilt : (Finset.univ.filter fun z => altMap φ x z = (fun _ _ => (0 : H)) (0 : Fin 1) z) =
          Finset.univ := Finset.filter_true_of_mem fun z _ => hz z
      rw [hfilt, Finset.card_univ]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hsmall3

end Main

end RestrictedAPInverse.Mil26F
