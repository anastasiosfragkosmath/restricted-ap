module

public import RestrictedAPInverse.Mil26F.Phase2LemmaGRank

/-!
# [Mil26] Phase 2 (`changecategorystep`), Lemma G: the parameters and the unconditional statement

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419).

* `rhoSeq`: the sequence `ρ(0) = r`, `ρ(l) = ⌈C (log 2 + a_l log p)^A⌉`, `a_l = (k+1) m_l + L`, `m_l = ∑_{i<l} C(l,i) ρ(i)`;
* `rho_growth`: `ρ(i) ≤ K (r + L + 1)^{(A+1)^i}` (the exponent is at least `1`);
* `lemmaG_unconditional`: **Lemma G for every `k ≥ 1`**: for `s ≥ K (r + log (2/δ))^E`, the grids `(e, f)` for which some
  `z ∈ Ṽ(T, E)` has `T(z, ·) ≠ 0` have density at most `δ`.

Deviations from the source argument: the ceiling instead of the floor in `ρ`; the bilinear level goes through
`arankprank_specialize 1` (uniform at every level); the arity used at the level `S` is `k - |S| + 1` and the constants
are the sums over the arities `≤ k`; `L` is the natural number `⌈log_2 (2^{k+2}/δ)⌉ + 1`; `E = (A+1)^k` where `A` is the
sum of the exponents of `arankprank_specialize j`, `j ≤ k`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Seq

/-- `m_l = ∑_{i<l} C(l,i) ρ(i)` (`m_S = ∑_{A ⊊ S} ρ(|A|)`, `l = |S|`). -/
def mN (ρ : ℕ → ℕ) (l : ℕ) : ℕ := ∑ i ∈ Finset.range l, l.choose i * ρ i

lemma mS_eq_mN {ι : Type} [DecidableEq ι] (ρ : ℕ → ℕ) (S : Finset ι) : mS ρ S = mN ρ S.card := by
  unfold mS mN
  have h := Finset.sum_powerset_apply_card (fun n => ρ n) (x := S)
  have h2 := Finset.add_sum_erase S.powerset (fun B => ρ B.card) (Finset.mem_powerset_self S)
  have h3 : S.ssubsets = S.powerset.erase S := rfl
  rw [Finset.sum_range_succ] at h
  simp only [smul_eq_mul, Nat.choose_self, one_mul] at h
  rw [h3]
  omega

/-- The sequence `ρ`: `ρ(0) = r`, `ρ(l) = ⌈C (log 2 + a_l log p)^A⌉`, `a_l = (k+1) m_l + L`. (The source argument has
the floor; the ceiling is used so that `ρ(l)` is at least the real bound.) -/
def rhoSeq (Cm Am : ℝ) (p k r L : ℕ) (l : ℕ) : ℕ :=
  if l = 0 then r else
    ⌈Cm * (Real.log 2 + (((k + 1) * (∑ i : Fin l, l.choose i * rhoSeq Cm Am p k r L i) + L : ℕ) : ℝ) *
      Real.log p) ^ Am⌉₊
termination_by l
decreasing_by exact i.2

lemma rhoSeq_zero (Cm Am : ℝ) (p k r L : ℕ) : rhoSeq Cm Am p k r L 0 = r := by
  rw [rhoSeq]; simp

lemma rhoSeq_succ (Cm Am : ℝ) (p k r L l : ℕ) :
    rhoSeq Cm Am p k r L (l + 1) =
      ⌈Cm * (Real.log 2 + (((k + 1) * mN (rhoSeq Cm Am p k r L) (l + 1) + L : ℕ) : ℝ) * Real.log p) ^ Am⌉₊ := by
  rw [rhoSeq]
  simp only [Nat.add_one_ne_zero, ite_false]
  unfold mN
  rw [Fin.sum_univ_eq_sum_range (fun i => (l + 1).choose i * rhoSeq Cm Am p k r L i) (l + 1)]

lemma le_rhoSeq (Cm Am : ℝ) (p k r L l : ℕ) :
    Cm * (Real.log 2 + (((k + 1) * mN (rhoSeq Cm Am p k r L) (l + 1) + L : ℕ) : ℝ) * Real.log p) ^ Am ≤
      rhoSeq Cm Am p k r L (l + 1) := by
  rw [rhoSeq_succ]
  exact Nat.le_ceil _

lemma mN_le (ρ : ℕ → ℕ) (l : ℕ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i < l, (ρ i : ℝ) ≤ B) :
    (mN ρ l : ℝ) ≤ 2 ^ l * B := by
  unfold mN
  push_cast
  calc ∑ i ∈ Finset.range l, ((l.choose i : ℕ) : ℝ) * (ρ i : ℝ)
      ≤ ∑ i ∈ Finset.range l, ((l.choose i : ℕ) : ℝ) * B :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range l, ((l.choose i : ℕ) : ℝ)) * B := by rw [Finset.sum_mul]
    _ ≤ 2 ^ l * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        have h1 : ∑ i ∈ Finset.range l, l.choose i ≤ ∑ i ∈ Finset.range (l + 1), l.choose i :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ l))
        rw [Nat.sum_range_choose] at h1
        exact_mod_cast h1

lemma rho_growth (Cm Am : ℝ) (hCm : 0 < Cm) (hAm : 0 < Am) (p k : ℕ) [Fact p.Prime] :
    ∀ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ r L : ℕ, 1 ≤ L → ∀ i ≤ l,
      (rhoSeq Cm Am p k r L i : ℝ) ≤ K * ((r : ℝ) + L + 1) ^ ((Am + 1) ^ i) := by
  intro l
  induction l with
  | zero =>
    refine ⟨1, le_rfl, fun r L hL i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    rw [rhoSeq_zero]
    simp only [pow_zero, Real.rpow_one, one_mul]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  | succ l ih =>
    obtain ⟨K, hK, hKb⟩ := ih
    set M : ℝ := (k + 1) * 2 ^ (l + 1) * K + 1 with hM
    set Q : ℝ := Real.log 2 + M * Real.log p with hQ
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hM0 : 0 ≤ M := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    refine ⟨max K (Cm * Q ^ Am + 1), le_max_of_le_left hK, fun r L hL i hi => ?_⟩
    set X : ℝ := (r : ℝ) + L + 1 with hX
    have hX1 : 1 ≤ X := by rw [hX]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
    have hX0 : 0 ≤ X := by linarith
    set E : ℝ := Am + 1 with hE
    have hE1 : 1 ≤ E := by rw [hE]; linarith
    have hKm : K ≤ max K (Cm * Q ^ Am + 1) := le_max_left _ _
    rcases Nat.lt_or_ge i (l + 1) with hil | hil
    · have := hKb r L hL i (by omega)
      have h0 : 0 ≤ X ^ (E ^ i) := Real.rpow_nonneg hX0 _
      calc (rhoSeq Cm Am p k r L i : ℝ) ≤ K * X ^ (E ^ i) := this
        _ ≤ _ := mul_le_mul_of_nonneg_right hKm h0
    · have hi' : i = l + 1 := by omega
      subst hi'
      set Y : ℝ := X ^ (E ^ l) with hY
      have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
      have hXY : X ≤ Y := by
        calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ (E ^ l) := Real.rpow_le_rpow_of_exponent_le hX1 (one_le_pow₀ hE1)
      have hρi : ∀ j < l + 1, (rhoSeq Cm Am p k r L j : ℝ) ≤ K * Y := by
        intro j hj
        refine (hKb r L hL j (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        exact Real.rpow_le_rpow_of_exponent_le hX1 (pow_le_pow_right₀ hE1 (by omega))
      have hmN := mN_le (rhoSeq Cm Am p k r L) (l + 1) (K * Y) (by positivity) hρi
      have hLX : (L : ℝ) ≤ X := by rw [hX]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
      have ha : (((k + 1) * mN (rhoSeq Cm Am p k r L) (l + 1) + L : ℕ) : ℝ) ≤ M * Y := by
        push_cast
        have h1 : ((k : ℝ) + 1) * (mN (rhoSeq Cm Am p k r L) (l + 1) : ℝ) ≤
            ((k : ℝ) + 1) * (2 ^ (l + 1) * (K * Y)) :=
          mul_le_mul_of_nonneg_left hmN (by positivity)
        calc ((k : ℝ) + 1) * (mN (rhoSeq Cm Am p k r L) (l + 1) : ℝ) + L
            ≤ ((k : ℝ) + 1) * (2 ^ (l + 1) * (K * Y)) + Y := by linarith
          _ ≤ M * Y := by rw [hM]; nlinarith
      set a : ℝ := (((k + 1) * mN (rhoSeq Cm Am p k r L) (l + 1) + L : ℕ) : ℝ) with ha_def
      have ha0 : 0 ≤ a := Nat.cast_nonneg _
      have hlog : Real.log 2 + a * Real.log p ≤ Q * Y := by
        rw [hQ]
        have h1 : a * Real.log p ≤ M * Y * Real.log p := mul_le_mul_of_nonneg_right ha hlp
        nlinarith
      have hlogn : 0 ≤ Real.log 2 + a * Real.log p := by positivity
      have hpw : (Real.log 2 + a * Real.log p) ^ Am ≤ Q ^ Am * X ^ (E ^ (l + 1)) := by
        calc (Real.log 2 + a * Real.log p) ^ Am ≤ (Q * Y) ^ Am := Real.rpow_le_rpow hlogn hlog hAm.le
          _ = Q ^ Am * Y ^ Am := Real.mul_rpow hQ0 (by linarith)
          _ ≤ Q ^ Am * X ^ (E ^ (l + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hQ0 _)
              rw [hY, ← Real.rpow_mul hX0]
              exact Real.rpow_le_rpow_of_exponent_le hX1 (by
                rw [pow_succ]
                exact mul_le_mul_of_nonneg_left (by rw [hE]; linarith) (by positivity))
      have hz0 : 0 ≤ Cm * (Real.log 2 + a * Real.log p) ^ Am := by positivity
      have hXE1 : 1 ≤ X ^ (E ^ (l + 1)) := Real.one_le_rpow hX1 (by positivity)
      rw [rhoSeq_succ]
      calc (⌈Cm * (Real.log 2 + a * Real.log p) ^ Am⌉₊ : ℝ)
          ≤ Cm * (Real.log 2 + a * Real.log p) ^ Am + 1 := (Nat.ceil_lt_add_one hz0).le
        _ ≤ Cm * (Q ^ Am * X ^ (E ^ (l + 1))) + 1 := by
            have := mul_le_mul_of_nonneg_left hpw hCm.le
            linarith
        _ ≤ (Cm * Q ^ Am + 1) * X ^ (E ^ (l + 1)) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end Seq

section Final

open Classical in
/-- **Lemma G, unconditional (for every `k ≥ 1`, with `s` polynomial in `r + log (2/δ)`)**
(random subspaces in `changecategorystep`, arXiv:2609.33733v2/multihom2.tex L1417-L1419).

Let `T` be a form on `G_{[k]} × H` with a decomposition of length at most `r` (root shape: first factors on non-empty
subsets of `[k]`, `h` on the right).  Then for every `δ ∈ (0,1]` and every `s ≥ K (r + log (2/δ))^E`, with probability at
least `1 - δ` over the uniform grid `w = (e, f)` (`E_i = span e_{i,·}`, `E_{k+1} = span f`), every `z` in `Ṽ(T, E)` has
`T(z, ·) = 0`.  The exponent `E` depends on `k` only, the constant `K` on `k` and `p` (the convention of [Mil26] L443). -/
theorem lemmaG_unconditional (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (T : Frm p G H),
        IsFormOnD p (∅ : Finset ι)ᶜ T → ∀ r : ℕ, (∃ d : Decomp (p := p) G H, d.Valid ∅ T ∧ d.n ≤ r) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℕ, K * ((r : ℝ) + Real.log (2 / δ)) ^ E ≤ s →
        ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) =>
            ¬ ∀ z, GridVan T w.1 w.2 z → ∀ h, T z h = 0).card : ℝ) ≤
          δ * Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by
  classical
  obtain ⟨Cm, Am, hCm, hAm, hspec⟩ := exists_arpSpec_common k
  have hE1 : 1 ≤ (Am + 1) ^ k := one_le_pow₀ (by linarith)
  refine ⟨(Am + 1) ^ k, hE1, fun p _ => ?_⟩
  obtain ⟨K1, hK1, hgrow⟩ := rho_growth Cm Am hCm hAm p k k
  set K2 : ℝ := ((k : ℝ) + 1) * 2 ^ k * K1 + 1 + ((k : ℝ) + 1) with hK2
  set c1 : ℝ := 2 * k + 10 with hc1
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  refine ⟨K2 * c1 ^ ((Am + 1) ^ k), by positivity, ?_⟩
  intro ι _ _ hι G _ _ _ H _ _ _ T hT r hroot δ hδ0 hδ1 s hs
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  -- the choice of `L`
  set Λ : ℝ := Real.log (2 / δ) with hΛ
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hlogarg : Real.log (2 ^ (k + 2) / δ) = ((k : ℝ) + 1) * Real.log 2 + Λ := by
    have : (2 : ℝ) ^ (k + 2) / δ = 2 ^ (k + 1) * (2 / δ) := by ring
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, hΛ]
    push_cast
    ring
  set L : ℕ := ⌈Real.log (2 ^ (k + 2) / δ) / Real.log 2⌉₊ + 1 with hL
  have hL1 : 1 ≤ L := by omega
  have hLge : Real.log (2 ^ (k + 2) / δ) ≤ (L : ℝ) * Real.log 2 := by
    have h1 : Real.log (2 ^ (k + 2) / δ) / Real.log 2 ≤ ⌈Real.log (2 ^ (k + 2) / δ) / Real.log 2⌉₊ :=
      Nat.le_ceil _
    have h2 : (⌈Real.log (2 ^ (k + 2) / δ) / Real.log 2⌉₊ : ℝ) ≤ L := by rw [hL]; push_cast; linarith
    rw [div_le_iff₀ (by linarith)] at h1
    nlinarith
  have hLle : (L : ℝ) ≤ (k : ℝ) + 3 + 2 * Λ := by
    have hnn : 0 ≤ Real.log (2 ^ (k + 2) / δ) / Real.log 2 := by
      rw [hlogarg]; positivity
    have h1 := Nat.ceil_lt_add_one hnn
    have h2 : (L : ℝ) ≤ Real.log (2 ^ (k + 2) / δ) / Real.log 2 + 2 := by rw [hL]; push_cast; linarith
    refine h2.trans ?_
    rw [hlogarg, add_div, mul_div_assoc, div_self (by linarith), mul_one]
    have : Λ / Real.log 2 ≤ 2 * Λ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hδL : (2 : ℝ) ^ (k + 2) ≤ δ * (p : ℝ) ^ L := by
    have h1 : (2 : ℝ) ^ (k + 2) / δ ≤ 2 ^ L := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact hLge
    rw [div_le_iff₀ hδ0] at h1
    calc (2 : ℝ) ^ (k + 2) ≤ 2 ^ L * δ := h1
      _ ≤ (p : ℝ) ^ L * δ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp2 _) hδ0.le
      _ = _ := by ring
  -- comparison of `X = r + L + 1` with `Z = r + Λ`
  set X : ℝ := (r : ℝ) + L + 1 with hX
  set Z : ℝ := (r : ℝ) + Λ with hZ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hX1 : 1 ≤ X := by rw [hX]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hXZ : X ≤ c1 * Z := by
    have h1 : (1 : ℝ) ≤ 2 * Λ := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hX, hc1, hZ]
    nlinarith [mul_nonneg hk0 hΛ0.le, mul_nonneg hk0 hr0, mul_nonneg hk0 (sub_nonneg.2 h1)]
  have hZ0 : 0 ≤ Z := by rw [hZ]; linarith
  have hXE : X ^ ((Am + 1) ^ k) ≤ c1 ^ ((Am + 1) ^ k) * Z ^ ((Am + 1) ^ k) := by
    rw [← Real.mul_rpow hc10.le hZ0]
    exact Real.rpow_le_rpow (by linarith) hXZ (by linarith)
  set Yk : ℝ := X ^ ((Am + 1) ^ k) with hYk
  have hYk1 : 1 ≤ Yk := Real.one_le_rpow hX1 (by positivity)
  have hKs : K2 * Yk ≤ s := by
    refine le_trans ?_ hs
    calc K2 * Yk ≤ K2 * (c1 ^ ((Am + 1) ^ k) * Z ^ ((Am + 1) ^ k)) := mul_le_mul_of_nonneg_left hXE hK20.le
      _ = _ := by ring
  have hXY : X ≤ Yk := by
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ ((Am + 1) ^ k) := Real.rpow_le_rpow_of_exponent_le hX1 hE1
  set ρ : ℕ → ℕ := rhoSeq Cm Am p k r L with hρ
  -- the bound for `m_l`, `l ≤ k`
  have key : ∀ l ≤ k, (k + 1) * mN ρ l + L + (k + 1) ≤ s := by
    intro l hl
    have hρb : ∀ i < l, (ρ i : ℝ) ≤ K1 * Yk := by
      intro i hi
      refine (hgrow r L hL1 i (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.rpow_le_rpow_of_exponent_le hX1 (pow_le_pow_right₀ (by linarith) (by omega))
    have hm := mN_le ρ l (K1 * Yk) (by positivity) hρb
    have hm2 : (mN ρ l : ℝ) ≤ 2 ^ k * (K1 * Yk) :=
      hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
    have hLX : (L : ℝ) ≤ X := by rw [hX]; linarith
    have hreal : (((k + 1) * mN ρ l + L + (k + 1) : ℕ) : ℝ) ≤ s := by
      refine le_trans ?_ hKs
      push_cast
      have h1 : ((k : ℝ) + 1) * (mN ρ l : ℝ) ≤ ((k : ℝ) + 1) * (2 ^ k * (K1 * Yk)) :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      have h3 : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * Yk := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [hK2]
      nlinarith
    exact_mod_cast hreal
  have hRI : RankInput (p := p) (G := G) (H := H) ρ L := by
    refine rankInput_of_spec Cm Am (fun j hj => hspec j (hι ▸ hj)) ρ L hL1 ?_
    intro S hS0 hSu
    obtain ⟨l, hl⟩ : ∃ l, S.card = l + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS0))
    have haS : aS ρ L S = (k + 1) * mN ρ (l + 1) + L := by
      unfold aS; rw [mS_eq_mN, hl, hι]
    rw [haS, hl]
    exact le_rhoSeq Cm Am p k r L l
  have hs' : ∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ → aS ρ L S + (Fintype.card ι + 1) ≤ s := by
    intro S _ _
    have hSk : S.card ≤ k := hι ▸ Finset.card_le_univ S
    have haS : aS ρ L S = (k + 1) * mN ρ S.card + L := by
      unfold aS; rw [mS_eq_mN, hι]
    rw [haS, hι]
    have := key S.card hSk
    omega
  have hsU : mS ρ (Finset.univ : Finset ι) + L ≤ s := by
    rw [mS_eq_mN, Finset.card_univ, hι]
    have := key k le_rfl
    have h2 := Nat.le_mul_of_pos_left (mN ρ k) (by omega : 0 < k + 1)
    omega
  have hroot' : ∃ d : Decomp (p := p) G H, d.Valid ∅ T ∧ d.n ≤ ρ 0 := by
    obtain ⟨d, hd, hdn⟩ := hroot
    exact ⟨d, hd, by rw [hρ, rhoSeq_zero]; exact hdn⟩
  exact lemmaG_count T hT ρ L hroot' hRI δ (by rw [hι]; exact hδL) hs' hsU

end Final

end RestrictedAPInverse.Mil26F
