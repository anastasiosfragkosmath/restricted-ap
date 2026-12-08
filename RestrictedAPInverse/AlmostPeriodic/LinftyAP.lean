module

public import RestrictedAPInverse.AlmostPeriodic.LpAlmostPeriodic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# [SchSis] `thm:Linfty-ap`, repaired form

The Hölder step and the choice of `p`, and `SchSis.thm:Linfty-ap` (`arXiv:1408.2568v1/main.tex`
L512-L527), in a repaired form (`η₊ := |M|/|A+L|` in place
of `η = |M|/|L|`; `A`, `M`, `L` non-empty; `k ≥ 1`), for a finite abelian group in additive notation.
`1_A*1_M*1_L` is `convFn (convInd A M) (indicatorFn L)`.
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise

namespace RestrictedAPInverse.AlmostPeriodic

section linfty

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `1_A * 1_M * 1_L` (left bracketing). -/
def convThree (A M L : Finset G) : G → ℝ := convFn (convInd A M) (indicatorFn L)

lemma convThree_eq (A M L : Finset G) (x : G) :
    convThree A M L x = ∑ y, indicatorFn M y * convInd A L (x - y) := by
  unfold convThree convInd convFn
  have h1 : ∑ z, (∑ a, indicatorFn A a * indicatorFn M (z - a)) * indicatorFn L (x - z) =
      ∑ a, ∑ y, indicatorFn A a * indicatorFn M y * indicatorFn L (x - y - a) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun y => by
      simp only [Equiv.subRight_apply]
      rw [show x - (y - a) - a = x - y by abel])
  have h2 : ∑ y, indicatorFn M y * ∑ a, indicatorFn A a * indicatorFn L (x - y - a) =
      ∑ a, ∑ y, indicatorFn A a * indicatorFn M y * indicatorFn L (x - y - a) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1, h2]

/-- **Hölder step and choice of `p` for `thm:Linfty-ap`** (`arXiv:1408.2568v1/main.tex` L512-L527, proof), repaired form,
abelian case. Let `T` be a set of `L^p`-almost-periods of `1_A*1_L` with parameter `ε/2`
(the output of the repaired `thm:Lp-ap`, `lp_ap`), `p = 3 log(2|A+L|/|M|)`, `A, M, L` non-empty, `η₊ = |M|/|A+L| ≤ 1`.
Hölder gives, for all `t ∈ kT − kT` and every `x`,
`|1_A*1_M*1_L(t + x) − 1_A*1_M*1_L(x)| ≤ ‖1_M‖_q ‖1_A*1_L(· + t) − 1_A*1_L‖_p ≤ (ε/2)|A||M|(|A+L|/|M|)^{1/p}`,
and this is at most `ε|A||M|`. -/
theorem holder_and_choice_of_p (A M L T : Finset G) (hA : A.Nonempty) (hM : M.Nonempty) (hL : L.Nonempty)
    {ε p : ℝ} (hε0 : 0 < ε) {k : ℕ}
    (hη : (M.card : ℝ) / ((A + L).card : ℝ) ≤ 1)
    (hp : p = 3 * Real.log (2 * ((A + L).card : ℝ) / M.card))
    (hT : ∀ t ∈ k • T - k • T, (∑ x, |convInd A L (t + x) - convInd A L x| ^ p) ^ (1 / p) ≤
      ε / 2 * A.card * ((A + L).card : ℝ) ^ (1 / p)) :
    ∀ t ∈ k • T - k • T, ∀ x : G,
      |convThree A M L (t + x) - convThree A M L x| ≤
          ε / 2 * A.card * M.card * (((A + L).card : ℝ) / M.card) ^ (1 / p) ∧
        |convThree A M L (t + x) - convThree A M L x| ≤ ε * A.card * M.card := by
  have hMpos : (0 : ℝ) < M.card := by exact_mod_cast Finset.card_pos.mpr hM
  have hALne : (A + L).Nonempty := hA.add hL
  have hALpos : (0 : ℝ) < ((A + L).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hALne
  have hAcard : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hMAL : (M.card : ℝ) ≤ (A + L).card := by rwa [div_le_one hALpos] at hη
  have h2 : (2 : ℝ) ≤ 2 * ((A + L).card : ℝ) / M.card := by
    rw [le_div_iff₀ hMpos]; nlinarith
  have hlog2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogge : Real.log 2 ≤ Real.log (2 * ((A + L).card : ℝ) / M.card) := Real.log_le_log (by norm_num) h2
  have hp2 : 2 ≤ p := by rw [hp]; linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp1
  set q := Real.conjExponent p with hq
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  -- the exponent factor
  have hexp : (((A + L).card : ℝ) / M.card) ^ (1 / p) ≤ 2 := by
    have h1 : (((A + L).card : ℝ) / M.card) ≤ 2 * ((A + L).card : ℝ) / M.card := by
      rw [mul_div_assoc]; nlinarith [div_nonneg hALpos.le hMpos.le]
    calc (((A + L).card : ℝ) / M.card) ^ (1 / p)
        ≤ (2 * ((A + L).card : ℝ) / M.card) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = Real.exp (Real.log (2 * ((A + L).card : ℝ) / M.card) * (1 / p)) := by
          rw [Real.rpow_def_of_pos (by positivity)]
      _ = Real.exp (1 / 3) := by
          have hLg : Real.log (2 * ((A + L).card : ℝ) / M.card) ≠ 0 := by linarith
          congr 1; rw [hp]; field_simp
      _ ≤ 2 := by
          calc Real.exp (1 / 3) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
            _ = 2 := Real.exp_log (by norm_num)
  intro t ht x
  have hnn : ∀ z, 0 ≤ |convInd A L (t + z) - convInd A L z| := fun z => abs_nonneg _
  -- the Hölder estimate
  have hdelta : convThree A M L (t + x) - convThree A M L x =
      ∑ y, indicatorFn M y * (convInd A L (t + (x - y)) - convInd A L (x - y)) := by
    rw [convThree_eq, convThree_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show t + x - y = t + (x - y) by abel]; ring
  have hind : ∀ y, 0 ≤ indicatorFn M y := fun y => by unfold indicatorFn; split_ifs <;> norm_num
  have hH : |convThree A M L (t + x) - convThree A M L x| ≤
      (∑ z, |convInd A L (t + z) - convInd A L z| ^ p) ^ (1 / p) * (M.card : ℝ) ^ (1 / q) := by
    rw [hdelta]
    calc |∑ y, indicatorFn M y * (convInd A L (t + (x - y)) - convInd A L (x - y))|
        ≤ ∑ y, |indicatorFn M y * (convInd A L (t + (x - y)) - convInd A L (x - y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, |convInd A L (t + (x - y)) - convInd A L (x - y)| * indicatorFn M y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (hind y), mul_comm]
      _ ≤ (∑ y, |(|convInd A L (t + (x - y)) - convInd A L (x - y)|)| ^ p) ^ (1 / p) *
            (∑ y, |indicatorFn M y| ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq Finset.univ _ _ hpq
      _ = _ := by
          congr 2
          · refine (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_)
            simp only [Equiv.subLeft_apply, abs_abs]
          · have : ∑ y, |indicatorFn M y| ^ q = M.card := by
              simp only [indicatorFn, abs_ite, abs_one, abs_zero]
              rw [Finset.sum_congr rfl (g := fun y => if y ∈ M then (1 : ℝ) else 0)
                (fun y _ => by split_ifs <;> simp [Real.zero_rpow hq0.ne'])]
              simp [Finset.sum_ite_mem]
            rw [this]
  have hHp := hH.trans (mul_le_mul_of_nonneg_right (hT t ht) (by positivity))
  have hform : (M.card : ℝ) ^ (1 / q) * ((A + L).card : ℝ) ^ (1 / p) =
      M.card * (((A + L).card : ℝ) / M.card) ^ (1 / p) := by
    rw [Real.div_rpow hALpos.le hMpos.le, hinv]
    have ha : 0 < (M.card : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hMpos _
    calc (M.card : ℝ) ^ (1 - 1 / p) * ((A + L).card : ℝ) ^ (1 / p)
        = ((M.card : ℝ) ^ (1 - 1 / p) * (M.card : ℝ) ^ (1 / p)) *
            (((A + L).card : ℝ) ^ (1 / p) / (M.card : ℝ) ^ (1 / p)) := by
          rw [mul_assoc, mul_div_cancel₀ _ ha.ne']
      _ = M.card * (((A + L).card : ℝ) ^ (1 / p) / (M.card : ℝ) ^ (1 / p)) := by
          rw [← Real.rpow_add hMpos]; simp
  have h1 : |convThree A M L (t + x) - convThree A M L x| ≤
      ε / 2 * A.card * M.card * (((A + L).card : ℝ) / M.card) ^ (1 / p) := by
    refine hHp.trans (le_of_eq ?_)
    calc ε / 2 * (A.card : ℝ) * ((A + L).card : ℝ) ^ (1 / p) * (M.card : ℝ) ^ (1 / q)
        = ε / 2 * A.card * ((M.card : ℝ) ^ (1 / q) * ((A + L).card : ℝ) ^ (1 / p)) := by ring
      _ = ε / 2 * A.card * (M.card * (((A + L).card : ℝ) / M.card) ^ (1 / p)) := by rw [hform]
      _ = _ := by ring
  refine ⟨h1, h1.trans ?_⟩
  have : 0 ≤ ε / 2 * A.card * M.card := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexp this]

end linfty

universe u

/-- **SchSis.thm:Linfty-ap** (`arXiv:1408.2568v1/main.tex` L512-L527), repaired form, abelian
case. There is an absolute constant `C` (`C = 300` works) such that for `ε ∈ (0,1)`, `k ≥ 1`, finite `A, M, L, S`
(`A`, `M`, `L` non-empty), `|A + S| ≤ K|A|` and `η₊ := |M|/|A+L| ≤ 1`, there is `T ⊆ S` with
`|T| ≥ exp(−C k² ε⁻² log(2/η₊) log(2K)) |S|` and
`‖1_A*1_M*1_L(· + t) − 1_A*1_M*1_L‖_∞ ≤ ε|A||M|` (that is, for every `x`) for all `t ∈ kT − kT`. -/
theorem linfty_ap : ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (A M L S : Finset G),
      A.Nonempty → M.Nonempty → L.Nonempty → ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {k : ℕ}, 1 ≤ k →
      ∀ {K : ℝ}, ((S + A).card : ℝ) ≤ K * A.card →
      (M.card : ℝ) / ((A + L).card : ℝ) ≤ 1 →
        ∃ T ⊆ S, Real.exp (-(C * (k : ℝ) ^ 2 / ε ^ 2 * Real.log (2 / ((M.card : ℝ) / ((A + L).card : ℝ))) *
              Real.log (2 * K))) * S.card ≤ T.card ∧
          ∀ t ∈ k • T - k • T, ∀ x : G,
            |convThree A M L (t + x) - convThree A M L x| ≤ ε * A.card * M.card := by
  refine ⟨300, by norm_num, ?_⟩
  intro G _ _ _ A M L S hA hM hL ε hε0 hε1 k hk K hK hη
  have hMpos : (0 : ℝ) < M.card := by exact_mod_cast Finset.card_pos.mpr hM
  have hALpos : (0 : ℝ) < ((A + L).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hA.add hL)
  have hMAL : (M.card : ℝ) ≤ (A + L).card := by rwa [div_le_one hALpos] at hη
  have h2 : (2 : ℝ) ≤ 2 * ((A + L).card : ℝ) / M.card := by
    rw [le_div_iff₀ hMpos]; nlinarith
  have hlog2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogge : Real.log 2 ≤ Real.log (2 * ((A + L).card : ℝ) / M.card) :=
    Real.log_le_log (by norm_num) h2
  set p : ℝ := 3 * Real.log (2 * ((A + L).card : ℝ) / M.card) with hp
  have hp2 : 2 ≤ p := by rw [hp]; linarith
  obtain ⟨T, hTS, hcard, hT⟩ := lp_ap A L S hA hp2 (half_pos hε0) (by linarith) hk hK
  have hH := holder_and_choice_of_p A M L T hA hM hL hε0 (k := k) hη hp hT
  refine ⟨T, hTS, ?_, fun t ht x => (hH t ht x).2⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s0, hs0⟩ := hS
    obtain ⟨a0, ha0⟩ := hA
    have hAS : A.card ≤ (S + A).card := by
      calc A.card = (A.map (addLeftEmbedding s0)).card := by simp
        _ ≤ (S + A).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_map, addLeftEmbedding_apply] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact Finset.add_mem_add hs0 ha
    have hAc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨a0, ha0⟩
    have hK1 : 1 ≤ K := by
      have : (A.card : ℝ) ≤ (S + A).card := by exact_mod_cast hAS
      nlinarith
    have h2K : 0 < 2 * K := by linarith
    refine le_trans (le_of_eq ?_) hcard
    rw [Real.rpow_def_of_pos h2K, Real.exp_neg, div_eq_mul_inv, mul_comm]
    congr 3
    have e : 2 / ((M.card : ℝ) / ((A + L).card : ℝ)) = 2 * ((A + L).card : ℝ) / M.card := by
      field_simp
    rw [e, hp]
    field_simp
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

end RestrictedAPInverse.AlmostPeriodic
