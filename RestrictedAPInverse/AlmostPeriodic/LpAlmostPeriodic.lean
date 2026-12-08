module

public import RestrictedAPInverse.AlmostPeriodic.CrootSisask

/-!
# [SchSis] `thm:Lp-ap`, repaired form

The specialisation of `L_p-local-left` (`arXiv:1408.2568v1/main.tex` L249-L252, proof from
`arXiv:1003.2978v2/prob-almost-periods.tex` L336-L359) and `SchSis.thm:Lp-ap`, in a repaired form
(the conclusion carries `|A + L|^{1/p}`, density `(2K)^{-25pk²/ε²}`,
`k ≥ 1`, `A` non-empty), for a finite abelian group in additive notation.
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise

namespace RestrictedAPInverse.AlmostPeriodic

section lpap

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma sum_convInd (A L : Finset G) : ∑ x, convInd A L x = (A.card : ℝ) * L.card := by
  unfold convInd convFn
  rw [Finset.sum_comm]
  have : ∀ y, ∑ x, indicatorFn A y * indicatorFn L (x - y) = indicatorFn A y * L.card := by
    intro y
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (Equiv.subRight y) (fun x => indicatorFn L (x - y)) (indicatorFn L) (fun x => rfl)]
    simp [indicatorFn, Finset.sum_ite_mem]
  simp_rw [this]
  rw [← Finset.sum_mul]
  simp [indicatorFn, Finset.sum_ite_mem]

lemma convInd_le_card (A L : Finset G) (x : G) : convInd A L x ≤ A.card := by
  rw [convInd_eq_card]
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_left)

lemma sum_convInd_rpow_le (A L : Finset G) {m : ℝ} (hm : 1 ≤ m) :
    ∑ x, convInd A L x ^ m ≤ (A.card : ℝ) ^ m * L.card := by
  have hm0 : 0 < m := by linarith
  have h1 : ∀ x, convInd A L x ^ m ≤ (A.card : ℝ) ^ (m - 1) * convInd A L x := by
    intro x
    have h0 := convInd_nonneg A L x
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hm0.ne']; simp
    · calc convInd A L x ^ m = convInd A L x ^ (m - 1) * convInd A L x := by
            rw [← Real.rpow_add_one h.ne']; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow h0 (convInd_le_card A L x) (by linarith)) h0
  calc ∑ x, convInd A L x ^ m ≤ ∑ x, (A.card : ℝ) ^ (m - 1) * convInd A L x := Finset.sum_le_sum fun x _ => h1 x
    _ = (A.card : ℝ) ^ (m - 1) * ((A.card : ℝ) * L.card) := by rw [← Finset.mul_sum, sum_convInd]
    _ = (A.card : ℝ) ^ m * L.card := by
        rcases Nat.eq_zero_or_pos A.card with h | h
        · simp [h, Real.zero_rpow hm0.ne']
        · rw [show (A.card : ℝ) ^ m = (A.card : ℝ) ^ (m - 1) * A.card by
            rw [← Real.rpow_add_one (by exact_mod_cast h.ne')]; congr 1; ring]
          ring

/-- **Specialisation for `thm:Lp-ap`** (`arXiv:1408.2568v1/main.tex` L249-L252; proof from
`arXiv:1003.2978v2/prob-almost-periods.tex` L336-L359), repaired form, abelian
case. `L_p-local-left` with `B := L`, `m := p/2`, `ε_CS := (ε/k)²` gives `T₀ ⊆ -S`, `|T₀| ≥ |S|/(2K)^{25pk²/ε²}` and
`‖1_A*1_L(·+t) − 1_A*1_L‖_p ≤ (ε/k)|A||A+L|^{1/p}` for `t ∈ T₀ - T₀`. -/
theorem lp_ap_specialize (A L S : Finset G) (hA : A.Nonempty) {p ε : ℝ} (hp : 2 ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : 1 ≤ k) {K : ℝ} (hK : ((S + A).card : ℝ) ≤ K * A.card) :
    ∃ T₀ ⊆ -S, (S.card : ℝ) / (2 * K) ^ (25 * p * (k : ℝ) ^ 2 / ε ^ 2) ≤ T₀.card ∧
      ∀ t ∈ T₀ - T₀, (∑ x, |convInd A L (t + x) - convInd A L x| ^ p) ^ (1 / p) ≤
        ε / k * A.card * ((A + L).card : ℝ) ^ (1 / p) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hεk0 : 0 < (ε / k) ^ 2 := by positivity
  have hεk1 : (ε / k) ^ 2 < 1 := by
    have : ε / k < 1 := by rw [div_lt_one hkpos]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                           linarith
    have h0 : 0 < ε / k := by positivity
    nlinarith
  obtain ⟨T, hTS, hTcard, hT⟩ := L_p_local_left A L hA hεk0 hεk1 (m := p / 2) (by linarith) S hK
  refine ⟨T, hTS, ?_, ?_⟩
  · have e : 50 * (p / 2) / (ε / k) ^ 2 = 25 * p * (k : ℝ) ^ 2 / ε ^ 2 := by
      field_simp
      ring
    rwa [e] at hTcard
  · intro t ht
    have h := hT t ht
    have e2 : 2 * (p / 2) = p := by ring
    rw [e2] at h
    have hp0 : 0 < p := by linarith
    have hmm : 1 ≤ p / 2 := by linarith
    have hAcard : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hLA : L.card ≤ (A + L).card := by
      obtain ⟨a, ha⟩ := hA
      calc L.card = (L.map (addLeftEmbedding a)).card := by simp
        _ ≤ (A + L).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [mem_map, addLeftEmbedding_apply] at hy
          obtain ⟨l, hl, rfl⟩ := hy
          exact Finset.add_mem_add ha hl
    have hsum := sum_convInd_rpow_le A L hmm
    have hAB : (0 : ℝ) ≤ ((A + L).card : ℝ) := Nat.cast_nonneg _
    have hLAr : (L.card : ℝ) ≤ (A + L).card := by exact_mod_cast hLA
    have hApm : 0 ≤ (A.card : ℝ) ^ (p / 2) := by positivity
    have hεm : ((ε / k) ^ 2) ^ (p / 2) ≤ 1 :=
      Real.rpow_le_one hεk0.le hεk1.le (by linarith)
    have hmax : max (((ε / k) ^ 2) ^ (p / 2) * ((A + L).card : ℝ) * (A.card : ℝ) ^ (p / 2))
        (∑ x, convInd A L x ^ (p / 2)) ≤ (A.card : ℝ) ^ (p / 2) * (A + L).card := by
      refine max_le ?_ (hsum.trans ?_)
      · nlinarith [mul_nonneg hApm hAB]
      · exact mul_le_mul_of_nonneg_left hLAr hApm
    have hbound : ∑ x, |convInd A L (t + x) - convInd A L x| ^ p ≤
        ((ε / k) * A.card) ^ p * (A + L).card := by
      refine h.trans ?_
      have hεpow : (((ε / k) ^ 2) ^ (p / 2)) = (ε / k) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1
      have hApow : (A.card : ℝ) ^ (p / 2) * (A.card : ℝ) ^ (p / 2) = (A.card : ℝ) ^ p := by
        rw [← Real.rpow_add' hAcard (by linarith)]; congr 1; ring
      calc _ ≤ ((A.card : ℝ) ^ (p / 2) * (A + L).card) * (((ε / k) ^ 2) ^ (p / 2) * A.card ^ (p / 2)) :=
            mul_le_mul_of_nonneg_right hmax (by positivity)
        _ = ((ε / k) * A.card) ^ p * (A + L).card := by
            rw [Real.mul_rpow (by positivity) hAcard, ← hεpow, ← hApow]; ring
    have hnn : 0 ≤ ∑ x, |convInd A L (t + x) - convInd A L x| ^ p :=
      Finset.sum_nonneg fun x _ => by positivity
    calc (∑ x, |convInd A L (t + x) - convInd A L x| ^ p) ^ (1 / p)
        ≤ (((ε / k) * A.card) ^ p * (A + L).card) ^ (1 / p) :=
          Real.rpow_le_rpow hnn hbound (by positivity)
      _ = ε / k * A.card * ((A + L).card : ℝ) ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) hAB, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hp0.ne', Real.rpow_one]

lemma lp_shift_add_le {p : ℝ} (hp : 1 ≤ p) (f : G → ℝ) (t1 t2 : G) :
    (∑ x, |f (t1 + t2 + x) - f x| ^ p) ^ (1 / p) ≤
      (∑ x, |f (t1 + x) - f x| ^ p) ^ (1 / p) + (∑ x, |f (t2 + x) - f x| ^ p) ^ (1 / p) := by
  have h := Real.Lp_add_le (Finset.univ : Finset G) (fun x => f (t1 + (t2 + x)) - f (t2 + x))
    (fun x => f (t2 + x) - f x) hp
  have e : ∀ x, f (t1 + (t2 + x)) - f (t2 + x) + (f (t2 + x) - f x) = f (t1 + t2 + x) - f x := by
    intro x; rw [add_assoc]; ring
  simp only [e] at h
  have h2 : ∑ x, |f (t1 + (t2 + x)) - f (t2 + x)| ^ p = ∑ x, |f (t1 + x) - f x| ^ p :=
    Fintype.sum_equiv (Equiv.addLeft t2) _ _ fun x => by simp
  rw [h2] at h
  exact h

lemma lp_nsmul_sub_le {p : ℝ} (hp : 1 ≤ p) (f : G → ℝ) (T : Finset G) {δ : ℝ}
    (hT : ∀ t ∈ T - T, (∑ x, |f (t + x) - f x| ^ p) ^ (1 / p) ≤ δ) (n : ℕ) :
    ∀ t ∈ n • T - n • T, (∑ x, |f (t + x) - f x| ^ p) ^ (1 / p) ≤ n * δ := by
  have hp0 : 0 < p := by linarith
  induction n with
  | zero =>
    intro t ht
    simp only [zero_nsmul, Finset.mem_sub, Finset.mem_zero] at ht
    obtain ⟨a, rfl, b, rfl, rfl⟩ := ht
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | succ n ih =>
    intro t ht
    rw [succ_nsmul] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp ht
    obtain ⟨u, hu, a, ha, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨v, hv, b, hb, rfl⟩ := Finset.mem_add.mp hy
    have e : u + a - (v + b) = (u - v) + (a - b) := by abel
    rw [e]
    refine (lp_shift_add_le hp f _ _).trans ?_
    have h1 := ih (u - v) (Finset.sub_mem_sub hu hv)
    have h2 := hT (a - b) (Finset.sub_mem_sub ha hb)
    push_cast
    linarith

/-- **SchSis.thm:Lp-ap** (`arXiv:1408.2568v1/main.tex` L249-L252), repaired form, for a finite
abelian group in additive notation; `C = 25` is the explicit absolute constant. Let `p ≥ 2`, `ε ∈ (0,1)`, `k ≥ 1`,
`A, L, S` finite, `A` non-empty, `|A + S| ≤ K|A|` (written `|S + A|`). There is `T ⊆ S` with
`|T| ≥ (2K)^{-25 p k²/ε²}|S|` and `‖1_A*1_L(· + t) − 1_A*1_L‖_p ≤ ε|A||A + L|^{1/p}` for all `t ∈ kT − kT`
(`kT` the `k`-fold sumset `k • T`). -/
theorem lp_ap (A L S : Finset G) (hA : A.Nonempty) {p ε : ℝ} (hp : 2 ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : 1 ≤ k) {K : ℝ} (hK : ((S + A).card : ℝ) ≤ K * A.card) :
    ∃ T ⊆ S, (S.card : ℝ) / (2 * K) ^ (25 * p * (k : ℝ) ^ 2 / ε ^ 2) ≤ T.card ∧
      ∀ t ∈ k • T - k • T, (∑ x, |convInd A L (t + x) - convInd A L x| ^ p) ^ (1 / p) ≤
        ε * A.card * ((A + L).card : ℝ) ^ (1 / p) := by
  obtain ⟨T₀, hTS, hcard, hT⟩ := lp_ap_specialize A L S hA hp hε0 hε1 hk hK
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨-T₀, ?_, by simpa using hcard, ?_⟩
  · intro x hx
    rw [Finset.mem_neg'] at hx
    have := hTS hx
    rwa [Finset.mem_neg', neg_neg] at this
  · intro t ht
    have h := lp_nsmul_sub_le (p := p) (by linarith) (convInd A L) (-T₀) (δ := ε / k * A.card * ((A + L).card : ℝ) ^ (1 / p))
      (by
        intro s hs
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hs
        rw [Finset.mem_neg'] at ha hb
        have e : a - b = -b - -a := by abel
        rw [e]
        exact hT _ (Finset.sub_mem_sub hb ha)) k t ht
    have e : (k : ℝ) * (ε / k * A.card * ((A + L).card : ℝ) ^ (1 / p)) =
        ε * A.card * ((A + L).card : ℝ) ^ (1 / p) := by field_simp
    rwa [e] at h

end lpap

end RestrictedAPInverse.AlmostPeriodic
