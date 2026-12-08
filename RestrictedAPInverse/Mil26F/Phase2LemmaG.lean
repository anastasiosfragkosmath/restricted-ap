module

public import RestrictedAPInverse.Mil26F.Phase2Family
public import RestrictedAPInverse.Mil26F.Phase2Restrict

/-!
# [Mil26] Phase 2 (`changecategorystep`), Lemma G for every `k`

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419).

The probability space is the uniform one on the grid `w = (e, f) ∈ ∏_i G_i^s × H^s` (`E_i = span(e_{i,·})`,
`E_{k+1} = span(f)`).  `GridVan T e f z` says `z ∈ Ṽ(T, E)`: `T(z_S, e') = 0` for all non-empty `S ⊆ [k]` and all
`e' ∈ ∏_{i ∉ S} E_i × E_{k+1}` (written with the coefficient tuples `c`, `d`).

* `pullRe_ge_of_vanish`: the deterministic core (profile identity, `Phase2Profile`, plus Lemma 1', `Phase2Restrict`);
* `card_bad_level`, `card_bad_final`, `card_not_goodW`: the union bounds over the finite families `𝔛_S` (`Phase2Family`);
* `goodW_imp`: induction `Q(S)` on `|S|` (deterministic part), the rank theorem entering through the
  hypothesis `RankInput` (to be discharged by `Mil26E.arankprank_specialize`);
* `lemmaG_count`: **Theorem B**, in parametric form: with `ρ`, `L`, `s` satisfying the explicit inequalities,
  `#{bad grids} ≤ δ · #grids`.

Deviations from the source argument: (i) the exponent of Lemma 1' is `k b` (not `(k-l) b`), so
`a_S := (k+1) m_S + L` (not `(k-l+1) b_l + L`); (ii) `m_S = ∑_{A ⊊ S} ρ(|A|)` with `ρ(0)` a bound for the length of the
decomposition of `T` (the decomposition `D(T)` is the minimal one, not "the root"); (iii) `s ≥ a_S + k + 1` (instead of
`a_S + log_p(k+1)`); (iv) `L` is a natural number with `2^{k+2} ≤ δ p^L`; (v) Lemma 1 is the inequality, with `m = k+1`.
All only change constants.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section LemmaG

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]
  [Module (ZMod p) H] [Fintype H]

/-- `z` lies in `Ṽ(T, E)` for the grid `E = (e, f)`: `T(z_S, e') = 0` for all non-empty `S ⊆ [k]` and all
`e' ∈ ∏_{i ∈ [k+1]∖S} E_i` (the points of `E_i` are the coefficient combinations `∑_j c_{ij} e_{ij}`). -/
def GridVan (T : Frm p G H) (e : ∀ i, Fin s → G i) (f : Fin s → H) (z : ∀ i, G i) : Prop :=
  ∀ S : Finset ι, S.Nonempty → ∀ (c : ι → Fin s → ZMod p) (d : Fin s → ZMod p),
    T (S.piecewise z (ptHom (p := p) c e)) (hHom d f) = 0

/-- `m_S = ∑_{A ⊊ S} ρ(|A|)`: the number of scalars (and of broken terms) at `S`. -/
def mS (ρ : ℕ → ℕ) (S : Finset ι) : ℕ := ∑ A ∈ S.ssubsets, ρ A.card

variable (D : Finset ι → Frm p G H → Decomp (p := p) G H) (T : Frm p G H)

lemma sum_tau {M : Type} [AddCommMonoid M] (z : ∀ i, G i) (S : Finset ι)
    (F : ∀ A : Finset ι, Fin (D A (Xf D T z A)).n → M) :
    ∑ x : (Σ a : {A // A ∈ S.ssubsets},
        {t : Fin (D a.1 (Xf D T z a.1)).n // ¬ (D a.1 (Xf D T z a.1)).J t ⊆ S}), F x.1.1 x.2.1 =
      ∑ A ∈ S.ssubsets, ∑ t ∈ univ.filter (fun t : Fin (D A (Xf D T z A)).n =>
        ¬ (D A (Xf D T z A)).J t ⊆ S), F A t := by
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort S.ssubsets (fun A => ∑ t ∈ univ.filter (fun t : Fin (D A (Xf D T z A)).n =>
        ¬ (D A (Xf D T z A)).J t ⊆ S), F A t)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (Finset.sum_subtype (univ.filter (fun t : Fin (D a.1 (Xf D T z a.1)).n =>
    ¬ (D a.1 (Xf D T z a.1)).J t ⊆ S)) (by simp) (F a.1)).symm

/-- **The deterministic core of Lemma G (step `Q(S)`)**: if `z` vanishes on the grid at `S` and the
decompositions below `S` are short, the pulled-back bias of `X_S(z)` is at least `p^{-k m_S}`. -/
theorem pullRe_ge_of_vanish (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (z : ∀ i, G i)
    (e : ∀ i, Fin s → G i) (f : Fin s → H) (S : Finset ι)
    (hvan : ∀ (c : ι → Fin s → ZMod p) (d : Fin s → ZMod p),
      T (S.piecewise z (ptHom (p := p) c e)) (hHom d f) = 0)
    (ρ : ℕ → ℕ) (hρ : ∀ A ⊂ S, (D A (Xf D T z A)).n ≤ ρ A.card) :
    ((p : ℝ) ^ (Fintype.card ι * mS ρ S))⁻¹ ≤ pullRe (Xf D T z S) e f := by
  classical
  -- validity of the decompositions below `S`
  have hval : ∀ A ⊂ S, (D A (Xf D T z A)).Valid A (Xf D T z A) := fun A hA =>
    hD A _ (ssubset_ne_univ hA) (isFormOnD_Xf D T z hD hT A)
  let τ := Σ a : {A // A ∈ S.ssubsets}, {t : Fin (D a.1 (Xf D T z a.1)).n // ¬ (D a.1 (Xf D T z a.1)).J t ⊆ S}
  have hAS : ∀ a : {A // A ∈ S.ssubsets}, a.1 ⊂ S := fun a => Finset.mem_ssubsets.1 a.2
  have hcard : Fintype.card τ ≤ mS ρ S := by
    unfold mS
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort S.ssubsets (fun A => ρ A.card)]
    refine Finset.sum_le_sum fun a _ => ?_
    calc Fintype.card {t : Fin (D a.1 (Xf D T z a.1)).n // ¬ (D a.1 (Xf D T z a.1)).J t ⊆ S}
        ≤ Fintype.card (Fin (D a.1 (Xf D T z a.1)).n) := Fintype.card_subtype_le _
      _ = (D a.1 (Xf D T z a.1)).n := Fintype.card_fin _
      _ ≤ ρ a.1.card := hρ a.1 (hAS a)
  have hbias := bias_broken_ge (p := p) (s := s) (ι := ι) (τ := τ)
    (fun x => (D x.1.1 (Xf D T z x.1.1)).J x.2.1 \ S)
    (fun x => by
      obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 x.2.2
      exact ⟨i, Finset.mem_sdiff.2 ⟨hi, hiS⟩⟩)
    (fun x c => (D x.1.1 (Xf D T z x.1.1)).μ x.2.1 (S.piecewise z (ptHom (p := p) c e)))
    (fun x => isFormOn_pull_piecewise ((hval x.1.1 (hAS x.1)).1 x.2.1).2.2.1 S z e)
    (fun x c d' => -((D x.1.1 (Xf D T z x.1.1)).ν x.2.1 (S.piecewise z (ptHom (p := p) c e)) (hHom d' f)))
    (fun x c d d' => by
      have := ((hval x.1.1 (hAS x.1)).1 x.2.1).2.2.2.2.2 (S.piecewise z (ptHom (p := p) c e))
        (hHom d f) (hHom d' f)
      simp only [hHom_add_left, this]
      ring)
    (fun v => (Xf D T z S) (gridPair e f v).1 (gridPair e f v).2)
    (fun v => by
      have hid := profile_identity D T z hD hT S (ptHom (p := p) v.1 e) (hHom v.2 f)
      rw [hvan v.1 v.2] at hid
      have h2 : (Xf D T z S) (ptHom (p := p) v.1 e) (hHom v.2 f) =
          -∑ A ∈ S.ssubsets, (D A (Xf D T z A)).Br z S (ptHom (p := p) v.1 e) (hHom v.2 f) := by
        linear_combination -hid
      show (Xf D T z S) (ptHom (p := p) v.1 e) (hHom v.2 f) = _
      rw [h2]
      have := sum_tau D T z S (fun A t => (D A (Xf D T z A)).μ t (S.piecewise z (ptHom (p := p) v.1 e)) *
        (-((D A (Xf D T z A)).ν t (S.piecewise z (ptHom (p := p) v.1 e)) (hHom v.2 f))))
      rw [this]
      simp only [Decomp.Br, mul_neg, Finset.sum_neg_distrib])
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact le_trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_left _ hcard))) hbias

/-- The level threshold exponent `a_S = (k+1) m_S + L`. -/
def aS (ρ : ℕ → ℕ) (L : ℕ) (S : Finset ι) : ℕ := (Fintype.card ι + 1) * mS ρ S + L

lemma card_le_pow (k : ℕ) : (k + 1 : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc (k + 1 : ℝ) ≤ 2 ^ (k + 1) := by
        have := Nat.lt_two_pow_self (n := k + 1)
        have h2 : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast this
        push_cast at h2
        linarith
    _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hp _

lemma div_pow_le_inv (k a s : ℕ) (hs : a + (k + 1) ≤ s) :
    ((k : ℝ) + 1) / (p : ℝ) ^ s ≤ ((p : ℝ) ^ a)⁻¹ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [div_le_iff₀ (by positivity)]
  have h1 : (k + 1 : ℝ) ≤ (p : ℝ) ^ (k + 1) := card_le_pow k
  have h2 : (p : ℝ) ^ (a + (k + 1)) ≤ (p : ℝ) ^ s := pow_le_pow_right₀ hp.le hs
  have h3 : ((p : ℝ) ^ a)⁻¹ * (p : ℝ) ^ (a + (k + 1)) ≤ ((p : ℝ) ^ a)⁻¹ * (p : ℝ) ^ s :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : ((p : ℝ) ^ a)⁻¹ * (p : ℝ) ^ (a + (k + 1)) = (p : ℝ) ^ (k + 1) := by
    rw [pow_add, inv_mul_cancel_left₀ (by positivity)]
  linarith

open Classical in
/-- **The union bound at a proper level (probabilities)**: the grids for which some member `Y` of the
family `𝔛_S` of small bias has a pulled-back bias `≥ p^{-k m_S}` have density `≤ 2 p^{-L}`. -/
theorem card_bad_level (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (ρ : ℕ → ℕ) (L : ℕ)
    (S : Finset ι) (hs : aS ρ L S + (Fintype.card ι + 1) ≤ s) :
    ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        ∃ Y ∈ fam D T ρ S, biasRe Y ≤ ((p : ℝ) ^ aS ρ L S)⁻¹ ∧
          ((p : ℝ) ^ (Fintype.card ι * mS ρ S))⁻¹ ≤ pullRe Y w.1 w.2).card : ℝ) ≤
      2 * ((p : ℝ) ^ L)⁻¹ * Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by
  set k := Fintype.card ι with hk
  set W : ℝ := (Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) : ℝ) with hW
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set q : ℝ := (p : ℝ) ^ (k * mS ρ S) with hq
  have hq0 : 0 < q := by positivity
  set F := (fam D T ρ S).filter fun Y => biasRe Y ≤ ((p : ℝ) ^ aS ρ L S)⁻¹ with hF
  have hsub : (Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        ∃ Y ∈ fam D T ρ S, biasRe Y ≤ ((p : ℝ) ^ aS ρ L S)⁻¹ ∧ q⁻¹ ≤ pullRe Y w.1 w.2) ⊆
      F.biUnion fun Y => Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        q⁻¹ ≤ pullRe Y w.1 w.2 := by
    intro w hw
    obtain ⟨Y, hY, hB, hP⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_biUnion.2 ⟨Y, Finset.mem_filter.2 ⟨hY, hB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩⟩
  have hterm : ∀ Y ∈ F, ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        q⁻¹ ≤ pullRe Y w.1 w.2).card : ℝ) ≤ q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹)) := by
    intro Y hYF
    obtain ⟨hY, hB⟩ := Finset.mem_filter.1 hYF
    obtain ⟨κ, rfl⟩ := exists_kap_of_mem_fam D T ρ hY
    have hadd := (isFormOnD_Yk D T hD hT (kapN ρ κ) S).2.2
    have hmk := card_badGrid_le (s := s) _ hadd q⁻¹
    have hks := div_pow_le_inv (p := p) k (aS ρ L S) s hs
    set N : ℝ := ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        q⁻¹ ≤ pullRe (Yk D T (kapN ρ κ) S) w.1 w.2).card : ℝ) with hN
    have h7 : q⁻¹ * N ≤ W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹) :=
      hmk.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc N = q * (q⁻¹ * N) := by field_simp
      _ ≤ q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹)) := mul_le_mul_of_nonneg_left h7 hq0.le
  have hFc : (F.card : ℝ) ≤ (p : ℝ) ^ mS ρ S := by
    have := card_fam_le D T ρ S
    have h2 : F.card ≤ (fam D T ρ S).card := Finset.card_filter_le _ _
    exact_mod_cast h2.trans this
  have hsum := Finset.card_biUnion_le (s := F) (t := fun Y => Finset.univ.filter
    fun w : (∀ i, Fin s → G i) × (Fin s → H) => q⁻¹ ≤ pullRe Y w.1 w.2)
  have hsum' : (((F.biUnion fun Y => Finset.univ.filter
      fun w : (∀ i, Fin s → G i) × (Fin s → H) => q⁻¹ ≤ pullRe Y w.1 w.2).card : ℕ) : ℝ) ≤
      (F.card : ℝ) * (q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹))) := by
    refine (Nat.cast_le.2 hsum).trans ?_
    push_cast
    calc _ ≤ ∑ Y ∈ F, q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹)) := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hfin : ((p : ℝ) ^ mS ρ S) * (q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹))) = 2 * ((p : ℝ) ^ L)⁻¹ * W := by
    have ha : (p : ℝ) ^ aS ρ L S = (p : ℝ) ^ mS ρ S * q * (p : ℝ) ^ L := by
      unfold aS
      rw [hq, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [ha]
    field_simp
  calc _ ≤ ((F.biUnion fun Y => Finset.univ.filter
      fun w : (∀ i, Fin s → G i) × (Fin s → H) => q⁻¹ ≤ pullRe Y w.1 w.2).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (F.card : ℝ) * (q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹))) := hsum'
    _ ≤ ((p : ℝ) ^ mS ρ S) * (q * (W * (2 * ((p : ℝ) ^ aS ρ L S)⁻¹))) :=
        mul_le_mul_of_nonneg_right hFc (by positivity)
    _ = _ := hfin

open Classical in
/-- A nonzero linear form on `H` vanishes on all of `s` independent uniform vectors with probability `p^{-s}`. -/
theorem card_grids_vanish (ℓ : H →+ ZMod p) (h0 : H) (hh0 : ℓ h0 ≠ 0) :
    ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => ∀ j, ℓ (w.2 j) = 0).card : ℝ) *
        (p : ℝ) ^ s = Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by
  have hsurj : Function.Surjective ℓ := by
    intro c
    refine ⟨((c * (ℓ h0)⁻¹).val) • h0, ?_⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hh0, mul_one]
  have hfib := card_fiber_mul_card ℓ hsurj 0
  rw [ZMod.card p] at hfib
  set K : Finset H := Finset.univ.filter fun a => ℓ a = 0 with hK
  have hset : (Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => ∀ j, ℓ (w.2 j) = 0) =
      (Finset.univ : Finset (∀ i, Fin s → G i)) ×ˢ Fintype.piFinset (fun _ : Fin s => K) := by
    ext w
    simp [hK, Fintype.mem_piFinset]
  rw [hset, Finset.card_product, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have : ((K.card : ℕ) : ℝ) * (p : ℝ) = Fintype.card H := by exact_mod_cast hfib
  push_cast
  calc ((Fintype.card (∀ i, Fin s → G i) : ℝ) * (K.card : ℝ) ^ s) * (p : ℝ) ^ s
      = (Fintype.card (∀ i, Fin s → G i) : ℝ) * ((K.card : ℝ) * p) ^ s := by ring
    _ = _ := by rw [this]

open Classical in
/-- **The last level (probabilities)**: a nonzero linear form of the family `𝔛_{[k]}` vanishes on the
grid in `H` with probability `p^{-s}`; union over `p^{m_{[k]}}` forms. -/
theorem card_bad_final (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (ρ : ℕ → ℕ) (L : ℕ)
    (hs : mS ρ (Finset.univ : Finset ι) + L ≤ s) :
    ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        ∃ Y ∈ fam D T ρ (Finset.univ : Finset ι), (∀ j, Y 0 (w.2 j) = 0) ∧ ∃ h, Y 0 h ≠ 0).card : ℝ) ≤
      ((p : ℝ) ^ L)⁻¹ * Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by
  set W : ℝ := (Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) : ℝ) with hW
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set F := (fam D T ρ (Finset.univ : Finset ι)).filter fun Y => ∃ h, Y 0 h ≠ 0 with hF
  have hsub : (Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        ∃ Y ∈ fam D T ρ (Finset.univ : Finset ι), (∀ j, Y 0 (w.2 j) = 0) ∧ ∃ h, Y 0 h ≠ 0) ⊆
      F.biUnion fun Y => Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => ∀ j, Y 0 (w.2 j) = 0 := by
    intro w hw
    obtain ⟨Y, hY, hv, hne⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_biUnion.2 ⟨Y, Finset.mem_filter.2 ⟨hY, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  have hterm : ∀ Y ∈ F, ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        ∀ j, Y 0 (w.2 j) = 0).card : ℝ) ≤ ((p : ℝ) ^ s)⁻¹ * W := by
    intro Y hYF
    obtain ⟨hY, h0, hh0⟩ := Finset.mem_filter.1 hYF
    obtain ⟨κ, rfl⟩ := exists_kap_of_mem_fam D T ρ hY
    have hadd := (isFormOnD_Yk D T hD hT (kapN ρ κ) Finset.univ).2.2
    have := card_grids_vanish (s := s) (G := G) (AddMonoidHom.mk' (Yk D T (kapN ρ κ) Finset.univ 0)
      (hadd 0)) h0 hh0
    simp only [AddMonoidHom.mk'_apply] at this
    have hpow : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    rw [hW, ← this]
    field_simp
    exact le_refl _
  have hFc : (F.card : ℝ) ≤ (p : ℝ) ^ mS ρ (Finset.univ : Finset ι) := by
    have := card_fam_le D T ρ Finset.univ
    have h2 : F.card ≤ (fam D T ρ (Finset.univ : Finset ι)).card := Finset.card_filter_le _ _
    exact_mod_cast h2.trans this
  have hsum := Finset.card_biUnion_le (s := F) (t := fun Y => Finset.univ.filter
    fun w : (∀ i, Fin s → G i) × (Fin s → H) => ∀ j, Y 0 (w.2 j) = 0)
  have hsum' : (((F.biUnion fun Y => Finset.univ.filter
      fun w : (∀ i, Fin s → G i) × (Fin s → H) => ∀ j, Y 0 (w.2 j) = 0).card : ℕ) : ℝ) ≤
      (F.card : ℝ) * (((p : ℝ) ^ s)⁻¹ * W) := by
    refine (Nat.cast_le.2 hsum).trans ?_
    push_cast
    calc _ ≤ ∑ Y ∈ F, ((p : ℝ) ^ s)⁻¹ * W := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hW0 : 0 ≤ W := by positivity
  have hfin : ((p : ℝ) ^ mS ρ (Finset.univ : Finset ι)) * (((p : ℝ) ^ s)⁻¹ * W) ≤ ((p : ℝ) ^ L)⁻¹ * W := by
    have h1 : (p : ℝ) ^ (mS ρ (Finset.univ : Finset ι) + L) ≤ (p : ℝ) ^ s := pow_le_pow_right₀ hp.le hs
    rw [pow_add] at h1
    have hpL : (0 : ℝ) < (p : ℝ) ^ L := by positivity
    have hpm : (0 : ℝ) < (p : ℝ) ^ mS ρ (Finset.univ : Finset ι) := by positivity
    have hps : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    have h2 : (p : ℝ) ^ mS ρ (Finset.univ : Finset ι) * ((p : ℝ) ^ s)⁻¹ ≤ ((p : ℝ) ^ L)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hps]
      calc (p : ℝ) ^ mS ρ (Finset.univ : Finset ι)
          = ((p : ℝ) ^ L)⁻¹ * ((p : ℝ) ^ mS ρ (Finset.univ : Finset ι) * (p : ℝ) ^ L) := by field_simp
        _ ≤ ((p : ℝ) ^ L)⁻¹ * (p : ℝ) ^ s := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (p : ℝ) ^ mS ρ (Finset.univ : Finset ι) * (((p : ℝ) ^ s)⁻¹ * W)
        = ((p : ℝ) ^ mS ρ (Finset.univ : Finset ι) * ((p : ℝ) ^ s)⁻¹) * W := by ring
      _ ≤ ((p : ℝ) ^ L)⁻¹ * W := mul_le_mul_of_nonneg_right h2 hW0
  calc _ ≤ ((F.biUnion fun Y => Finset.univ.filter
      fun w : (∀ i, Fin s → G i) × (Fin s → H) => ∀ j, Y 0 (w.2 j) = 0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (F.card : ℝ) * (((p : ℝ) ^ s)⁻¹ * W) := hsum'
    _ ≤ ((p : ℝ) ^ mS ρ (Finset.univ : Finset ι)) * (((p : ℝ) ^ s)⁻¹ * W) := mul_le_mul_of_nonneg_right hFc (by positivity)
    _ ≤ _ := hfin

/-- The good grids of Theorem B. -/
def GoodW (D : Finset ι → Frm p G H → Decomp (p := p) G H) (T : Frm p G H) (ρ : ℕ → ℕ) (L : ℕ)
    (w : (∀ i, Fin s → G i) × (Fin s → H)) : Prop :=
  (∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ → ∀ Y ∈ fam D T ρ S, biasRe Y ≤ ((p : ℝ) ^ aS ρ L S)⁻¹ →
      pullRe Y w.1 w.2 < ((p : ℝ) ^ (Fintype.card ι * mS ρ S))⁻¹) ∧
    (∀ Y ∈ fam D T ρ (Finset.univ : Finset ι), (∀ j, Y 0 (w.2 j) = 0) → ∀ h, Y 0 h = 0)

open Classical in
/-- **Theorem B, probabilistic part**: the grids that are not good have density at most `δ`. -/
theorem card_not_goodW (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (ρ : ℕ → ℕ) (L : ℕ) (δ : ℝ)
    (hδ : (2 : ℝ) ^ (Fintype.card ι + 2) ≤ δ * (p : ℝ) ^ L)
    (hs : ∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ → aS ρ L S + (Fintype.card ι + 1) ≤ s)
    (hsU : mS ρ (Finset.univ : Finset ι) + L ≤ s) :
    ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => ¬ GoodW D T ρ L w).card : ℝ) ≤
      δ * Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by
  set W : ℝ := (Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  set P : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter fun S => S ≠ ∅ ∧ S ≠ Finset.univ with hP
  let B : Finset ι → Finset ((∀ i, Fin s → G i) × (Fin s → H)) := fun S =>
    Finset.univ.filter fun w => ∃ Y ∈ fam D T ρ S, biasRe Y ≤ ((p : ℝ) ^ aS ρ L S)⁻¹ ∧
      ((p : ℝ) ^ (Fintype.card ι * mS ρ S))⁻¹ ≤ pullRe Y w.1 w.2
  let B2 : Finset ((∀ i, Fin s → G i) × (Fin s → H)) :=
    Finset.univ.filter fun w => ∃ Y ∈ fam D T ρ (Finset.univ : Finset ι), (∀ j, Y 0 (w.2 j) = 0) ∧ ∃ h, Y 0 h ≠ 0
  have hsub : (Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => ¬ GoodW D T ρ L w) ⊆
      P.biUnion B ∪ B2 := by
    intro w hw
    have hw' := (Finset.mem_filter.1 hw).2
    unfold GoodW at hw'
    rw [not_and_or] at hw'
    rcases hw' with h1 | h2
    · push Not at h1
      obtain ⟨S, hS0, hS1, Y, hY, hB, hP⟩ := h1
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨S, ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hS0.ne_empty, hS1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Y, hY, hB, hP⟩
    · push Not at h2
      obtain ⟨Y, hY, hv, h, hh⟩ := h2
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Y, hY, hv, h, hh⟩)
  have hPc : (P.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    have : P.card ≤ (Finset.univ : Finset (Finset ι)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_finset] at this
    exact_mod_cast this
  have hBc : ∀ S ∈ P, ((B S).card : ℝ) ≤ 2 * ((p : ℝ) ^ L)⁻¹ * W := fun S hS => by
    have hS' := Finset.mem_filter.1 hS
    exact card_bad_level D T hD hT ρ L S (hs S hS'.2.1 hS'.2.2)
  have hB2 : (B2.card : ℝ) ≤ ((p : ℝ) ^ L)⁻¹ * W := card_bad_final D T hD hT ρ L hsU
  have hbi : (((P.biUnion B).card : ℕ) : ℝ) ≤ (P.card : ℝ) * (2 * ((p : ℝ) ^ L)⁻¹ * W) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    calc _ ≤ ∑ S ∈ P, 2 * ((p : ℝ) ^ L)⁻¹ * W := Finset.sum_le_sum hBc
      _ = _ := by simp
  have hpL : (0 : ℝ) < (p : ℝ) ^ L := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hfin : (2 : ℝ) ^ Fintype.card ι * (2 * ((p : ℝ) ^ L)⁻¹ * W) + ((p : ℝ) ^ L)⁻¹ * W ≤ δ * W := by
    have h1 : (2 : ℝ) ^ (Fintype.card ι + 2) * ((p : ℝ) ^ L)⁻¹ ≤ δ := by
      rw [mul_inv_le_iff₀ hpL]; exact hδ
    have hX : 0 ≤ ((p : ℝ) ^ L)⁻¹ * W := by positivity
    have h2k : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
    have h3 : (2 : ℝ) ^ Fintype.card ι * (2 * ((p : ℝ) ^ L)⁻¹ * W) + ((p : ℝ) ^ L)⁻¹ * W ≤
        (2 : ℝ) ^ (Fintype.card ι + 2) * (((p : ℝ) ^ L)⁻¹ * W) := by
      rw [pow_add]
      nlinarith [mul_nonneg hX (sub_nonneg.2 h2k)]
    calc _ ≤ _ := h3
      _ = ((2 : ℝ) ^ (Fintype.card ι + 2) * ((p : ℝ) ^ L)⁻¹) * W := by ring
      _ ≤ δ * W := mul_le_mul_of_nonneg_right h1 hW0
  calc _ ≤ (((P.biUnion B ∪ B2).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (((P.biUnion B).card : ℕ) : ℝ) + (B2.card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ (P.card : ℝ) * (2 * ((p : ℝ) ^ L)⁻¹ * W) + ((p : ℝ) ^ L)⁻¹ * W := add_le_add hbi hB2
    _ ≤ (2 : ℝ) ^ Fintype.card ι * (2 * ((p : ℝ) ^ L)⁻¹ * W) + ((p : ℝ) ^ L)⁻¹ * W := by
        gcongr
    _ ≤ δ * W := hfin

lemma hHom_single (j : Fin s) (f : Fin s → H) : hHom (Pi.single j (1 : ZMod p)) f = f j := by
  show ∑ j', (Pi.single j (1 : ZMod p) : Fin s → ZMod p) j' • f j' = f j
  simp [Pi.single_apply]

/-- The input from the partition-vs-analytic rank theorem (`arankprank_specialize`), in the form used by Theorem B:
a form on `G_{[k+1]∖S}` of bias `≥ p^{-a_S}` has a decomposition with `h` on the right of length `≤ ρ(|S|)`. -/
def RankInput (ρ : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ → ∀ Y : Frm p G H, IsFormOnD p Sᶜ Y →
    ((p : ℝ) ^ aS ρ L S)⁻¹ ≤ biasRe Y → ∃ d : Decomp (p := p) G H, d.Valid S Y ∧ d.n ≤ ρ S.card

/-- **Theorem B, deterministic part**: on a good grid, every `z` in `Ṽ(T, E)` has `T(z, ·) = 0`. -/
theorem goodW_imp (T : Frm p G H) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) [Nonempty ι] (ρ : ℕ → ℕ) (L : ℕ)
    (hroot : ∃ d : Decomp (p := p) G H, d.Valid ∅ T ∧ d.n ≤ ρ 0) (hRI : RankInput (p := p) (G := G) (H := H) ρ L)
    (w : (∀ i, Fin s → G i) × (Fin s → H)) (hw : GoodW (minDecomp p) T ρ L w) (z : ∀ i, G i)
    (hz : GridVan T w.1 w.2 z) : ∀ h, T z h = 0 := by
  have hD : GoodChoice (minDecomp p (ι := ι) (G := G) (H := H)) := goodChoice_minDecomp
  -- Q(S) for all proper S
  have hQ : ∀ S : Finset ι, S ≠ Finset.univ → ((minDecomp p) S (Xf (minDecomp p) T z S)).n ≤ ρ S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSu
      by_cases hS0 : S = ∅
      · subst hS0
        obtain ⟨d, hd, hdn⟩ := hroot
        have hX : Xf (minDecomp p) T z ∅ = T := funext fun y => funext fun h => Xf_empty _ T z y h
        rw [hX]
        simpa using (minDecomp_le hd).trans hdn
      · have hρ : ∀ A ⊂ S, ((minDecomp p) A (Xf (minDecomp p) T z A)).n ≤ ρ A.card :=
          fun A hA => ih A hA (ssubset_ne_univ hA)
        have hpull := pullRe_ge_of_vanish (minDecomp p) T hD hT z w.1 w.2 S
          (hz S (Finset.ne_empty_iff_nonempty.1 hS0)) ρ hρ
        have hmem := Xf_mem_fam (minDecomp p) T ρ z S hρ
        by_contra hcon
        have hbias : ¬ biasRe (Xf (minDecomp p) T z S) ≤ ((p : ℝ) ^ aS ρ L S)⁻¹ := fun hle =>
          absurd (hw.1 S hS0 hSu _ hmem hle) (not_lt.2 hpull)
        obtain ⟨d, hd, hdn⟩ := hRI S hS0 hSu _ (isFormOnD_Xf (minDecomp p) T z hD hT S) (not_le.1 hbias).le
        exact hcon ((minDecomp_le hd).trans hdn)
  have hmemU := Xf_mem_fam (minDecomp p) T ρ z (Finset.univ : Finset ι)
    (fun A hA => hQ A (ssubset_ne_univ hA))
  have hvanF : ∀ j, Xf (minDecomp p) T z Finset.univ 0 (w.2 j) = 0 := fun j => by
    rw [← profile_top (minDecomp p) T z hD hT 0 (w.2 j)]
    have := hz Finset.univ Finset.univ_nonempty 0 (Pi.single j 1)
    rwa [Finset.piecewise_univ, hHom_single] at this
  intro h
  rw [profile_top (minDecomp p) T z hD hT 0 h]
  exact hw.2 _ hmemU hvanF h

open Classical in
/-- **Theorem B (Lemma G for every `k`; parametric form)**: let `T` be a form on `G_{[k]} × H` with a decomposition
of length `≤ ρ(0)` (root shape), `ρ` natural numbers satisfying the rank input `RankInput ρ L` (`arankprank`) and `s` large
(`hs`, `hsU`).  With probability at least `1 - δ` over the uniform grid `E = (e, f)`, every `z` with
`T(z_S, e') = 0` for all non-empty `S ⊆ [k]` and `e' ∈ E_{[k+1]∖S}` satisfies `T(z, ·) = 0`. -/
theorem lemmaG_count [Nonempty ι] (T : Frm p G H) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (ρ : ℕ → ℕ) (L : ℕ)
    (hroot : ∃ d : Decomp (p := p) G H, d.Valid ∅ T ∧ d.n ≤ ρ 0) (hRI : RankInput (p := p) (G := G) (H := H) ρ L)
    (δ : ℝ) (hδ : (2 : ℝ) ^ (Fintype.card ι + 2) ≤ δ * (p : ℝ) ^ L)
    (hs : ∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ → aS ρ L S + (Fintype.card ι + 1) ≤ s)
    (hsU : mS ρ (Finset.univ : Finset ι) + L ≤ s) :
    ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
        ¬ ∀ z, GridVan T w.1 w.2 z → ∀ h, T z h = 0).card : ℝ) ≤
      δ * Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by
  refine le_trans ?_ (card_not_goodW (minDecomp p) T goodChoice_minDecomp hT ρ L δ hδ hs hsU)
  refine Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)
  rw [Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, fun hgood => hw.2 fun z hz h => goodW_imp T hT ρ L hroot hRI w hgood z hz h⟩

end LemmaG

end RestrictedAPInverse.Mil26F
