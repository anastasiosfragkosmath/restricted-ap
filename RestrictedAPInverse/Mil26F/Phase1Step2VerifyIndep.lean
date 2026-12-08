module

public import RestrictedAPInverse.Mil26F.Phase1Step2Choose

/-!
# [Mil26] Phase 1, Step 1.2: independent random pairs

Supporting material for the iteration and the verification of respectedness in `Mil26.phase1step2prop` ([Mil26] L1295-L1314).

**Why this file exists.** In the random model of `Phase1Step2RandomPair` (a deviation from the source: `P` is a
product of spans of `r` independent uniform vectors, so `dim ≤ r`) a pair `(P, π)` may kill `ψ_j` only because `P` is
degenerate (`P ⊆ 𝖹`, e.g. some span is `0`), and then the verification step (L1308-L1314: a point `y ∈ W ∩ P ∖ 𝖹`
exists) breaks down. The printed proof silently uses `dim W_i = r` exactly. Here the sample space is unchanged, but the
selected pairs are required to consist of `r` linearly independent vectors in every coordinate (`IndepVecs`), which
happens with probability `≥ 15/16` as soon as `|G_i| ≥ 16 k r p^r` (`card_notIndep`); this is a union bound over the
events `e_{i,t} ∈ span(e_{i,u} : u < t)`. The kill probability is then at least `1/2` for the pairs that are
independent (`claim_random_pair_indep`), and the greedy halving (`iteration_indep`) gives `ℓ ≤ ⌊log₂ |J|⌋ + 1` pairs.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Indep

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] {r : ℕ}

/-- The vectors `e_0, …, e_{r-1}` are linearly independent, in the recursive form `e_t ∉ span(e_u : u < t)`
(coefficient form, for counting). -/
def IndepVecs (e : Fin r → V) : Prop :=
  ∀ (t : Fin r) (l : Fin r → ZMod p), e t ≠ ∑ u ∈ Finset.univ.filter (· < t), l u • e u

open Classical in
/-- Independent vectors span a space of at least `p^r` elements. -/
lemma pow_le_card_span [Fintype V] (e : Fin r → V) (he : IndepVecs (p := p) e) :
    p ^ r ≤ (Finset.univ.filter fun g : V => g ∈ Submodule.span (ZMod p) (Set.range e)).card := by
  have hinj : Function.Injective (fun l : Fin r → ZMod p => ∑ u, l u • e u) := by
    intro l l' h
    by_contra hne
    set d : Fin r → ZMod p := l - l' with hdef
    have hd : ∑ u, d u • e u = 0 := by
      have : ∑ u, d u • e u = ∑ u, l u • e u - ∑ u, l' u • e u := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [hdef, sub_smul]
      rw [this]
      simp only at h
      rw [h, sub_self]
    have hd0 : d ≠ 0 := sub_ne_zero.2 hne
    have hne' : (Finset.univ.filter fun u => d u ≠ 0).Nonempty := by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hd0
      exact ⟨u, by simpa using hu⟩
    obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _ (fun u : Fin r => u) hne'
    have htne : d t ≠ 0 := by simpa using ht
    have hbig : ∀ u, t < u → d u = 0 := by
      intro u hu
      by_contra hcon
      have := htmax u (by simpa using hcon)
      exact absurd this (not_le.2 hu)
    have hsplit : ∑ u, d u • e u =
        (∑ u ∈ Finset.univ.filter (· < t), d u • e u) + d t • e t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < t)]
      congr 1
      rw [Finset.sum_eq_single t]
      · intro u hu hut
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
        have : t < u := lt_of_le_of_ne hu (Ne.symm hut)
        rw [hbig u this, zero_smul]
      · intro h
        simp at h
    rw [hsplit] at hd
    have hl : e t = ∑ u ∈ Finset.univ.filter (· < t), (-(d t)⁻¹ * d u) • e u := by
      have h2 : d t • e t = -∑ u ∈ Finset.univ.filter (· < t), d u • e u := eq_neg_of_add_eq_zero_right hd
      have h3 : e t = (d t)⁻¹ • (d t • e t) := by rw [smul_smul, inv_mul_cancel₀ htne, one_smul]
      rw [h3, h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_smul, neg_mul, neg_smul]
    exact he t (fun u => -(d t)⁻¹ * d u) hl
  have himg : (Finset.univ.image fun l : Fin r → ZMod p => ∑ u, l u • e u) ⊆
      Finset.univ.filter fun g : V => g ∈ Submodule.span (ZMod p) (Set.range e) := by
    intro g hg
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  calc p ^ r = Fintype.card (Fin r → ZMod p) := by simp [ZMod.card]
    _ = (Finset.univ.image fun l : Fin r → ZMod p => ∑ u, l u • e u).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card himg

end Indep

section Count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- The additive map `e ↦ e_{i,t} - ∑_{u<t} l_u e_{i,u}`. -/
def depHom (i : ι) (t : Fin r) (l : Fin r → ZMod p) : (∀ i, Fin r → G i) →+ G i where
  toFun e := e i t - ∑ u ∈ Finset.univ.filter (· < t), l u • e i u
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel

lemma depHom_surjective (i : ι) (t : Fin r) (l : Fin r → ZMod p) :
    Function.Surjective (depHom (p := p) (G := G) i t l) := by
  intro g
  refine ⟨Pi.single i (Pi.single t g), ?_⟩
  show (Pi.single i (Pi.single t g) : ∀ i, Fin r → G i) i t -
    ∑ u ∈ Finset.univ.filter (· < t), l u • (Pi.single i (Pi.single t g) : ∀ i, Fin r → G i) i u = g
  rw [Finset.sum_eq_zero]
  · simp
  · intro u hu
    have hut : u ≠ t := ne_of_lt (by simpa using hu)
    simp [hut]

open Classical in
/-- `ℙ(e_{i,t} = ∑_{u<t} l_u e_{i,u}) = 1/|G_i|`, as a count. -/
lemma card_dep_event (i : ι) (t : Fin r) (l : Fin r → ZMod p) :
    (Finset.univ.filter fun e : ∀ i, Fin r → G i =>
      e i t = ∑ u ∈ Finset.univ.filter (· < t), l u • e i u).card * Fintype.card (G i) =
      Fintype.card (∀ i, Fin r → G i) := by
  have := card_fiber_mul_card (depHom (p := p) (G := G) i t l) (depHom_surjective i t l) 0
  convert this using 3
  ext e
  simp [depHom, sub_eq_zero]

open Classical in
/-- If `|G_i| ≥ 16 k r p^r` for all `i`, at most a `1/16` fraction of the `e` has some coordinate with dependent
vectors (counted as `16 · bad ≤ |Ω|`). -/
theorem card_notIndep (hM : ∀ i, 16 * (Fintype.card ι * (r * p ^ r)) ≤ Fintype.card (G i)) :
    16 * (Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ i, ¬ IndepVecs (p := p) (e i)).card ≤
      Fintype.card (∀ i, Fin r → G i) := by
  set N := Fintype.card ι * (r * p ^ r) with hN
  set Bad := Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ i, ¬ IndepVecs (p := p) (e i) with hBad
  let B : ι × Fin r × (Fin r → ZMod p) → Finset (∀ i, Fin r → G i) := fun a =>
    Finset.univ.filter fun e => e a.1 a.2.1 = ∑ u ∈ Finset.univ.filter (· < a.2.1), a.2.2 u • e a.1 u
  have hsub : Bad ⊆ (Finset.univ : Finset (ι × Fin r × (Fin r → ZMod p))).biUnion B := by
    intro e he
    simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    simp only [IndepVecs, not_forall, not_not] at hi
    obtain ⟨t, l, htl⟩ := hi
    exact Finset.mem_biUnion.2 ⟨(i, t, l), Finset.mem_univ _, by simp [B, htl]⟩
  have hbad : Bad.card ≤ ∑ a : ι × Fin r × (Fin r → ZMod p), (B a).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardidx : Fintype.card (ι × Fin r × (Fin r → ZMod p)) = N := by
    simp [hN, ZMod.card]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · have : Fintype.card (ι × Fin r × (Fin r → ZMod p)) = 0 := by rw [hcardidx, h0]
    have : IsEmpty (ι × Fin r × (Fin r → ZMod p)) := Fintype.card_eq_zero_iff.1 this
    have h00 : Bad.card = 0 := by
      have := hbad
      simpa using this
    rw [h00]; simp
  · have hB : ∀ a, 16 * N * (B a).card ≤ Fintype.card (∀ i, Fin r → G i) := by
      intro a
      have h1 := card_dep_event (p := p) (G := G) a.1 a.2.1 a.2.2
      calc 16 * N * (B a).card = (B a).card * (16 * N) := by ring
        _ ≤ (B a).card * Fintype.card (G a.1) := Nat.mul_le_mul_left _ (hM a.1)
        _ = _ := h1
    have hsum : 16 * N * Bad.card ≤ N * Fintype.card (∀ i, Fin r → G i) := by
      calc 16 * N * Bad.card ≤ 16 * N * ∑ a : ι × Fin r × (Fin r → ZMod p), (B a).card :=
            Nat.mul_le_mul_left _ hbad
        _ = ∑ a : ι × Fin r × (Fin r → ZMod p), 16 * N * (B a).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _a : ι × Fin r × (Fin r → ZMod p), Fintype.card (∀ i, Fin r → G i) := Finset.sum_le_sum fun a _ => hB a
        _ = N * Fintype.card (∀ i, Fin r → G i) := by simp [hcardidx]
    have : N * (16 * Bad.card) ≤ N * Fintype.card (∀ i, Fin r → G i) := by
      calc N * (16 * Bad.card) = 16 * N * Bad.card := by ring
        _ ≤ _ := hsum
    exact Nat.le_of_mul_le_mul_left this hpos

end Count

section Claim

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {r s : ℕ}

open Classical in
/-- **Independent version of the random pair claim of `Mil26.phase1step2prop`** ([Mil26] L1281-L1293): under the hypotheses of
`claim_random_pair` and `|G_i| ≥ 16 k r p^r` for all `i`, at least half of all pairs `(e, π)` kill `ψ` *and* have all
`e_i` consisting of `r` linearly independent vectors (so `P = ∏ span(e_i)` has `|span(e_i)| ≥ p^r`). -/
theorem claim_random_pair_indep (r s : ℕ) (η : ℝ) (hη : η ≤ 1 / 4 * ((p : ℝ) ^ (Fintype.card ι * r))⁻¹)
    (hs : Fintype.card ι * r + 2 ≤ s) (ψ : (∀ i, G i) → H)
    (hZ : ((Finset.univ.filter fun x => ψ x = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i))
    (hM : ∀ i, 16 * (Fintype.card ι * (r * p ^ r)) ≤ Fintype.card (G i)) :
    Fintype.card (RPair p G H r s) ≤
      2 * (Finset.univ.filter fun ω : RPair p G H r s =>
        PairKills ψ ω ∧ ∀ i, IndepVecs (p := p) (ω.1 i)).card := by
  set k := Fintype.card ι with hk
  set T : Finset (∀ i, G i) := Finset.univ.filter fun x => ψ x = 0 ∧ ∀ i, x i ≠ 0 with hT
  have hTcard : T.card ≤ (Finset.univ.filter fun x => ψ x = 0).card :=
    Finset.card_le_card fun x hx => by
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
  have hGpos : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
  have hΩpos : 0 < Fintype.card (∀ i, Fin r → G i) := Fintype.card_pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  have hGposR : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast hGpos
  have hηnn : 0 ≤ η := by
    have : (0 : ℝ) ≤ η * Fintype.card (∀ i, G i) := le_trans (Nat.cast_nonneg _) hZ
    by_contra hneg
    push Not at hneg
    nlinarith
  have hPpos : (0 : ℝ) < (p : ℝ) ^ (k * r) := by positivity
  have hηP : η * (p : ℝ) ^ (k * r) ≤ 1 / 4 := by
    calc η * (p : ℝ) ^ (k * r) ≤ 1 / 4 * ((p : ℝ) ^ (k * r))⁻¹ * (p : ℝ) ^ (k * r) :=
          mul_le_mul_of_nonneg_right hη hPpos.le
      _ = 1 / 4 := by field_simp
  -- step 1: most `e` have `Z(ψ) ∩ P(e) ⊆ 𝖹`
  have h1 : 4 * (Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x).card ≤
      Fintype.card (∀ i, Fin r → G i) := by
    have hm := card_exists_inProd_mul (p := p) (r := r) T
      (fun x hx i => by
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2 i)
    have hNat : (p ^ r - 1) ^ k ≤ p ^ (k * r) := by
      calc (p ^ r - 1) ^ k ≤ (p ^ r) ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = p ^ (k * r) := by rw [← pow_mul, mul_comm]
    have hNatR : (((p ^ r - 1) ^ k : ℕ) : ℝ) ≤ (p : ℝ) ^ (k * r) := by exact_mod_cast hNat
    have hmR : ((Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x).card : ℝ) *
        Fintype.card (∀ i, G i) ≤
          (T.card : ℝ) * ((((p ^ r - 1) ^ k : ℕ) : ℝ) * Fintype.card (∀ i, Fin r → G i)) := by
      exact_mod_cast hm
    have hTR : (T.card : ℝ) ≤ η * Fintype.card (∀ i, G i) :=
      le_trans (by exact_mod_cast hTcard) hZ
    have hΩR : (0 : ℝ) < (Fintype.card (∀ i, Fin r → G i) : ℝ) := Nat.cast_pos.2 hΩpos
    have h2 : (T.card : ℝ) * ((((p ^ r - 1) ^ k : ℕ) : ℝ) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) ≤
        (η * Fintype.card (∀ i, G i)) * ((p : ℝ) ^ (k * r) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) :=
      mul_le_mul hTR (mul_le_mul_of_nonneg_right hNatR hΩR.le) (by positivity) (by positivity)
    have h3 : (η * Fintype.card (∀ i, G i)) * ((p : ℝ) ^ (k * r) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) ≤
        (1 / 4) * Fintype.card (∀ i, G i) * (Fintype.card (∀ i, Fin r → G i) : ℝ) := by
      have : (η * (p : ℝ) ^ (k * r)) * (Fintype.card (∀ i, G i) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) ≤
          1 / 4 * (Fintype.card (∀ i, G i) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) :=
        mul_le_mul_of_nonneg_right hηP (by positivity)
      linarith
    have h4 : (4 * ((Finset.univ.filter fun e : ∀ i, Fin r → G i =>
          ∃ x ∈ T, InProd (p := p) e x).card : ℝ)) * Fintype.card (∀ i, G i) ≤
        (Fintype.card (∀ i, Fin r → G i) : ℝ) * Fintype.card (∀ i, G i) := by linarith
    have h5 := le_of_mul_le_mul_right h4 hGposR
    exact_mod_cast h5
  -- step 1': most `e` consist of independent vectors
  have h1' := card_notIndep (p := p) (G := G) (r := r) hM
  -- step 2: fixed good `e`
  have h2 : ∀ e : ∀ i, Fin r → G i, (¬ ∃ x ∈ T, InProd (p := p) e x) →
      3 * Fintype.card (H →+ (Fin s → ZMod p)) ≤
        4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
          PairKills ψ ((e, π) : RPair p G H r s)).card := by
    intro e he
    refine kill_count_fixed hs ψ e fun x hx hx0 => ?_
    by_contra hcon
    push Not at hcon
    exact he ⟨x, by simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx0, hcon⟩, hx⟩
  -- step 3: sum over `e`
  have hcp := card_pair_filter (fun ω : (∀ i, Fin r → G i) × (H →+ (Fin s → ZMod p)) =>
    PairKills ψ ω ∧ ∀ i, IndepVecs (p := p) (ω.1 i))
  have hrw : (Finset.univ.filter fun ω : RPair p G H r s =>
        PairKills ψ ω ∧ ∀ i, IndepVecs (p := p) (ω.1 i)).card =
      ∑ e : ∀ i, Fin r → G i, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
        PairKills ψ ((e, π) : RPair p G H r s) ∧ ∀ i, IndepVecs (p := p) (((e, π) : RPair p G H r s).1 i)).card := by
    convert hcp
  rw [hrw]
  set Pc := Fintype.card (H →+ (Fin s → ZMod p)) with hPc
  set Good := Finset.univ.filter fun e : ∀ i, Fin r → G i =>
    (¬ ∃ x ∈ T, InProd (p := p) e x) ∧ ∀ i, IndepVecs (p := p) (e i) with hGood
  set A := Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x with hA
  set Bd := Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ i, ¬ IndepVecs (p := p) (e i) with hBd
  have hGsum : (Finset.univ.filter fun e : ∀ i, Fin r → G i =>
      ¬ ((¬ ∃ x ∈ T, InProd (p := p) e x) ∧ ∀ i, IndepVecs (p := p) (e i))).card + Good.card =
      Fintype.card (∀ i, Fin r → G i) := by
    rw [← Finset.card_univ, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hncl : (Finset.univ.filter fun e : ∀ i, Fin r → G i =>
      ¬ ((¬ ∃ x ∈ T, InProd (p := p) e x) ∧ ∀ i, IndepVecs (p := p) (e i))).card ≤ A.card + Bd.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le A Bd)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not, not_forall, Finset.mem_union,
      hA, hBd] at he ⊢
    exact he
  have hG16 : 11 * Fintype.card (∀ i, Fin r → G i) ≤ 16 * Good.card := by omega
  have hlow : Good.card * (3 * Pc) ≤
      4 * ∑ e : ∀ i, Fin r → G i, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
        PairKills ψ ((e, π) : RPair p G H r s) ∧ ∀ i, IndepVecs (p := p) (((e, π) : RPair p G H r s).1 i)).card := by
    calc Good.card * (3 * Pc) = ∑ _e ∈ Good, 3 * Pc := by simp
      _ ≤ ∑ e ∈ Good, 4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
            PairKills ψ ((e, π) : RPair p G H r s) ∧
              ∀ i, IndepVecs (p := p) (((e, π) : RPair p G H r s).1 i)).card := by
          refine Finset.sum_le_sum fun e he => ?_
          have he' := (Finset.mem_filter.1 he).2
          refine le_trans (h2 e he'.1) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
          intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          exact ⟨hπ, he'.2⟩
      _ ≤ ∑ e : ∀ i, Fin r → G i, 4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
            PairKills ψ ((e, π) : RPair p G H r s) ∧
              ∀ i, IndepVecs (p := p) (((e, π) : RPair p G H r s).1 i)).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by rw [Finset.mul_sum]
  rw [Fintype.card_prod]
  set S := ∑ e : ∀ i, Fin r → G i, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
        PairKills ψ ((e, π) : RPair p G H r s) ∧ ∀ i, IndepVecs (p := p) (((e, π) : RPair p G H r s).1 i)).card
  nlinarith [Nat.zero_le S, Nat.zero_le Pc, Nat.zero_le Good.card]

open Classical in
/-- **Independent version of `Mil26.phase1step2prop#iteration`** ([Mil26] L1295-L1296): if `|Z(ψ_j)| ≤ η |G_{[k]}|`
for all `j ∈ J` and `|G_i| ≥ 16 k r p^r`, there are pairs `(e_a, π_a)_{a < ℓ}`, `ℓ ≤ ⌊log₂ |J|⌋ + 1`, each `j ∈ J` being
killed by one of them whose `e_a` consists of independent vectors in each coordinate. -/
theorem iteration_indep (r s : ℕ) (η : ℝ) (hη : η ≤ 1 / 4 * ((p : ℝ) ^ (Fintype.card ι * r))⁻¹)
    (hs : Fintype.card ι * r + 2 ≤ s) {J : Type} (ψ : J → (∀ i, G i) → H) (Js : Finset J)
    (hJ : ∀ j ∈ Js, ((Finset.univ.filter fun x => ψ j x = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i))
    (hM : ∀ i, 16 * (Fintype.card ι * (r * p ^ r)) ≤ Fintype.card (G i)) :
    ∃ ℓ : ℕ, ℓ ≤ Nat.log 2 Js.card + 1 ∧ ∃ ω : Fin ℓ → RPair p G H r s,
      ∀ j ∈ Js, ∃ a : Fin ℓ, PairKills (ψ j) (ω a) ∧ ∀ i, IndepVecs (p := p) ((ω a).1 i) := by
  have : Nonempty (RPair p G H r s) := ⟨((fun _ _ => 0, 0) : RPair p G H r s)⟩
  obtain ⟨L, hL, hcov⟩ := halving_cover (Ω := RPair p G H r s)
    (fun ω j => PairKills (ψ j) ω ∧ ∀ i, IndepVecs (p := p) (ω.1 i)) Js
    (fun j hj => claim_random_pair_indep r s η hη hs (ψ j) (hJ j hj) hM)
  refine ⟨L.length, hL, fun a => L.get a, fun j hj => ?_⟩
  obtain ⟨ω, hω, hk⟩ := hcov j hj
  obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hω
  exact ⟨a, hk⟩

end Claim

end RestrictedAPInverse.Mil26F
