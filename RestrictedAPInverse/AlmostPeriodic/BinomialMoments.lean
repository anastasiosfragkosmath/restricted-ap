module

public import RestrictedAPInverse.AlmostPeriodic.Distributions
public import RestrictedAPInverse.AlmostPeriodic.BinomialDeviations
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Exponential

/-!
# Moments of the binomial law
`CrootSisask.binomial_moments` ([CrootSisask] Appendix A, `arXiv:1003.2978v2/prob-almost-periods.tex` L734-L739,
L754-L777) and its proof steps: the layer-cake decomposition into the two tail integrals (`tail-integral-decomposition`),
the bounds for `I⁻`, `I₁`, `I₂` (`bound-I-minus`, `bound-I-plus-I1`, `bound-I-plus-I2`), their combination
(`combine-estimates`) and the final bound. All laws are the finite sums of `Distributions.lean`. The tail estimates come
from `BinomialDeviations.lean` (`binomial_deviations`). Helper lemmas carry the prefix `bmom_`.
-/

@[expose] public noncomputable section

open Finset Real MeasureTheory Set

namespace RestrictedAPInverse.AlmostPeriodic

lemma bmom_pmf_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) : 0 ≤ binomPMF n p j := by
  unfold binomPMF
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma bmom_expect_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    binomExpect n p f ≤ binomExpect n p g := by
  unfold binomExpect
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (bmom_pmf_nonneg hp0 hp1 j)

lemma bmom_expect_add (n : ℕ) (p : ℝ) (f g : ℝ → ℝ) :
    binomExpect n p (fun x => f x + g x) = binomExpect n p f + binomExpect n p g := by
  unfold binomExpect
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma bmom_expect_const_mul (n : ℕ) (p K : ℝ) (f : ℝ → ℝ) :
    binomExpect n p (fun x => K * f x) = K * binomExpect n p f := by
  unfold binomExpect
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma bmom_expect_exp (n : ℕ) (p c : ℝ) :
    binomExpect n p (fun x => exp (c * x)) = (1 - p + p * exp c) ^ n := by
  unfold binomExpect binomPMF
  rw [add_comm (1 - p), add_pow]
  refine sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [show c * (j:ℝ) = j * c by ring, Real.exp_natCast_mul]
  ring

lemma bmom_expect_exp_centered {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) :
    binomExpect n p (fun x => exp (c * (x - n * p))) ≤ exp (n * p * (exp c - 1 - c)) := by
  have h1 : (fun x : ℝ => exp (c * (x - n * p))) = fun x => exp (-(c * (n * p))) * exp (c * x) := by
    funext x; rw [← Real.exp_add]; congr 1; ring
  rw [h1, bmom_expect_const_mul, bmom_expect_exp]
  have h2 : 0 ≤ 1 - p + p * exp c := by
    have := exp_pos c; nlinarith
  have h3 : 1 - p + p * exp c ≤ exp (p * (exp c - 1)) := by
    have := Real.add_one_le_exp (p * (exp c - 1)); linarith
  calc exp (-(c * (n * p))) * (1 - p + p * exp c) ^ n
      ≤ exp (-(c * (n * p))) * (exp (p * (exp c - 1))) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h3 n) (exp_pos _).le
    _ = exp (n * p * (exp c - 1 - c)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- pointwise bound `y^q ≤ (q/(eλ))^q e^{λ y}` -/
lemma bmom_rpow_le_mul_exp {y q l : ℝ} (hy : 0 ≤ y) (hq : 0 < q) (hl : 0 < l) :
    y ^ q ≤ (q / (exp 1 * l)) ^ q * exp (l * y) := by
  have h1 : y ≤ q / (exp 1 * l) * exp (l * y / q) := by
    have := Real.add_one_le_exp (l * y / q - 1)
    have h2 : exp (l * y / q - 1) = exp (l * y / q) / exp 1 := Real.exp_sub _ _
    rw [h2] at this
    have h3 : l * y / q ≤ exp (l * y / q) / exp 1 := by linarith
    have e1 := exp_pos 1
    calc y = q / l * (l * y / q) := by field_simp
      _ ≤ q / l * (exp (l * y / q) / exp 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  calc y ^ q ≤ (q / (exp 1 * l) * exp (l * y / q)) ^ q := rpow_le_rpow hy h1 hq.le
    _ = _ := by
      rw [mul_rpow (by positivity) (exp_pos _).le, ← Real.exp_mul]
      congr 2; field_simp

lemma bmom_four_exp_third_le : 4 * exp (1 / 3) ≤ exp 1 ^ 2 := by
  have h : (4 : ℝ) ≤ exp (5 / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 5 / 3 by norm_num)
    nlinarith
  calc 4 * exp (1 / 3) ≤ exp (5 / 3) * exp (1 / 3) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = exp 1 ^ 2 := by rw [← Real.exp_add, sq, ← Real.exp_add]; norm_num

lemma bmom_final_alg {m v : ℝ} (hm : 1 ≤ m) (hv : 0 ≤ v) :
    (2 * m / (exp 1 * (1 / Real.sqrt (1 + 3 * v / m)))) ^ (2 * m) *
        exp (v * (1 / Real.sqrt (1 + 3 * v / m)) ^ 2) ≤ (3 * m * v + m ^ 2) ^ m := by
  have hm0 : 0 < m := by linarith
  set b := 1 + 3 * v / m with hb
  have hb1 : 1 ≤ b := by have : 0 ≤ 3 * v / m := by positivity
                         linarith
  have hb0 : 0 < b := by linarith
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hs0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have e1 := exp_pos 1
  set A := 2 * m / (exp 1 * (1 / Real.sqrt b)) with hA
  have hA0 : 0 < A := by positivity
  have hA2 : A ^ 2 = 4 * m ^ 2 * b / exp 1 ^ 2 := by
    rw [hA]; field_simp; rw [hsq]; norm_num
  have h1 : A ^ (2 * m) = (A ^ 2) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
  have h2 : v * (1 / Real.sqrt b) ^ 2 ≤ m * (1 / 3) := by
    rw [div_pow, hsq]
    have : v ≤ m * b / 3 := by rw [hb]; field_simp; linarith
    rw [one_pow, mul_one_div, div_le_iff₀ hb0]; nlinarith
  have h3 : exp (v * (1 / Real.sqrt b) ^ 2) ≤ exp (1 / 3) ^ m := by
    rw [← Real.exp_mul]; exact Real.exp_le_exp.2 (by linarith)
  have h4 : 3 * m * v + m ^ 2 = m ^ 2 * b := by rw [hb]; field_simp; ring
  rw [h1, h4]
  calc (A ^ 2) ^ m * exp (v * (1 / Real.sqrt b) ^ 2) ≤ (A ^ 2) ^ m * exp (1 / 3) ^ m :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (A ^ 2 * exp (1 / 3)) ^ m := by rw [Real.mul_rpow (by positivity) (exp_pos _).le]
    _ ≤ (m ^ 2 * b) ^ m := by
        apply Real.rpow_le_rpow (by positivity) _ hm0.le
        rw [hA2]
        have := bmom_four_exp_third_le
        have e2 : 0 < exp 1 ^ 2 := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ e2]
        have : 0 < m ^ 2 * b := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this.le this.le]

/-- The moment bound `E|X - np|^(2m) ≤ 2 (3m np + m²)^m` for the binomial law, proved directly from the moment
generating function (helper for `binomial_moments_combine_estimates` and `binomial_moments`). -/
theorem binomial_moments_aux {n : ℕ} {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 1 ≤ m) :
    binomExpect n p (fun x => |x - n * p| ^ (2 * m)) ≤ 2 * (3 * m * (n * p) + m ^ 2) ^ m := by
  have hm0 : 0 < m := by linarith
  have hv : 0 ≤ (n:ℝ) * p := by positivity
  set v := (n:ℝ) * p with hvdef
  set b := 1 + 3 * v / m with hb
  have hb1 : 1 ≤ b := by have : 0 ≤ 3 * v / m := by positivity
                         linarith
  have hs1 : 1 ≤ Real.sqrt b := by rw [Real.one_le_sqrt]; exact hb1
  set l := 1 / Real.sqrt b with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one (by linarith)]; exact hs1
  set K := (2 * m / (exp 1 * l)) ^ (2 * m) with hK
  have hpt : ∀ x : ℝ, |x - v| ^ (2 * m) ≤ K * (exp (l * (x - v)) + exp ((-l) * (x - v))) := by
    intro x
    have h := bmom_rpow_le_mul_exp (abs_nonneg (x - v)) (show 0 < 2 * m by linarith) hl0
    have h2 : exp (l * |x - v|) ≤ exp (l * (x - v)) + exp ((-l) * (x - v)) := by
      rcases le_total 0 (x - v) with h | h
      · rw [abs_of_nonneg h]; have := exp_pos ((-l) * (x - v)); linarith
      · rw [abs_of_nonpos h, show l * -(x - v) = (-l) * (x - v) by ring]
        have := exp_pos (l * (x - v)); linarith
    have hK0 : 0 ≤ K := by positivity
    calc |x - v| ^ (2 * m) ≤ K * exp (l * |x - v|) := h
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK0
  have hc : ∀ c : ℝ, |c| ≤ 1 → binomExpect n p (fun x => exp (c * (x - v))) ≤ exp (v * c ^ 2) := by
    intro c hc
    refine (bmom_expect_exp_centered hp0 hp1 c).trans (Real.exp_le_exp.2 ?_)
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hc)).2
    exact mul_le_mul_of_nonneg_left this hv
  have h1 := hc l (by rw [abs_of_pos hl0]; exact hl1)
  have h2 := hc (-l) (by rw [abs_neg, abs_of_pos hl0]; exact hl1)
  rw [neg_sq] at h2
  calc binomExpect n p (fun x => |x - v| ^ (2 * m))
      ≤ binomExpect n p (fun x => K * (exp (l * (x - v)) + exp ((-l) * (x - v)))) :=
        bmom_expect_mono hp0 hp1 hpt
    _ = K * (binomExpect n p (fun x => exp (l * (x - v))) + binomExpect n p (fun x => exp ((-l) * (x - v)))) := by
        rw [bmom_expect_const_mul, bmom_expect_add]
    _ ≤ K * (exp (v * l ^ 2) + exp (v * l ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = 2 * (K * exp (v * l ^ 2)) := by ring
    _ ≤ 2 * (3 * m * v + m ^ 2) ^ m := by
        have := bmom_final_alg hm hv
        linarith

open Classical in
lemma bmom_prob_eq (n : ℕ) (p : ℝ) (P : ℝ → Prop) :
    binomProb n p P = ∑ j ∈ range (n + 1), binomPMF n p j * (if P j then 1 else 0) := rfl

lemma bmom_ind_integrableOn (z : ℝ) : IntegrableOn (fun t : ℝ => if t < z then (1:ℝ) else 0) (Ioi 0) := by
  have h : IntegrableOn ((Ioo 0 z).indicator (fun _ : ℝ => (1:ℝ))) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  by_cases h : t < z <;> simp [indicator, h, ht]

lemma bmom_ind_integral (z : ℝ) (hz : 0 ≤ z) : ∫ t in Ioi (0:ℝ), (if t < z then (1:ℝ) else 0) = z := by
  have : ∫ t in Ioi (0:ℝ), (if t < z then (1:ℝ) else 0) = ∫ t in Ioi (0:ℝ), (Ioo 0 z).indicator (fun _ : ℝ => (1:ℝ)) t := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht : 0 < t := ht
    by_cases h : t < z <;> simp [indicator, h, ht]
  rw [this, integral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict measurableSet_Ioo]
  rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ]
  simp [Ioo_inter_Ioi]
  exact hz

lemma bmom_sum_ind_integrableOn (w z : ℕ → ℝ) (s : Finset ℕ) :
    IntegrableOn (fun t : ℝ => ∑ j ∈ s, w j * (if t < z j then (1:ℝ) else 0)) (Ioi 0) :=
  integrable_finsetSum _ fun j _ => (bmom_ind_integrableOn (z j)).const_mul (w j)

lemma bmom_sum_ind_integral (w z : ℕ → ℝ) (s : Finset ℕ) (hz : ∀ j ∈ s, 0 ≤ z j) :
    ∫ t in Ioi (0:ℝ), ∑ j ∈ s, w j * (if t < z j then (1:ℝ) else 0) = ∑ j ∈ s, w j * z j := by
  rw [integral_finsetSum _ fun j _ => (bmom_ind_integrableOn (z j)).const_mul (w j)]
  exact sum_congr rfl fun j hj => by rw [integral_const_mul, bmom_ind_integral _ (hz j hj)]

/-- for `t > 0`: `t^{1/(2m)} < a ↔ t < (max a 0)^{2m}` -/
lemma bmom_rpow_lt_iff {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (a : ℝ) :
    t ^ (1 / (2 * m)) < a ↔ t < (max a 0) ^ (2 * m) := by
  have h2 : 0 < 2 * m := by linarith
  rcases le_or_gt a 0 with h | h
  · rw [max_eq_right h, Real.zero_rpow h2.ne']
    constructor <;> intro h' <;> exfalso <;> [skip; skip]
    · have := Real.rpow_pos_of_pos ht (1 / (2 * m)); linarith
    · linarith
  · rw [max_eq_left h.le, one_div, Real.rpow_inv_lt_iff_of_pos ht.le h.le h2]

lemma bmom_tail_minus (n : ℕ) (p m : ℝ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    binomProb n p (fun x => x < n * p - t ^ (1 / (2 * m))) =
      ∑ j ∈ range (n + 1), binomPMF n p j *
        (if t < (max (n * p - j) 0) ^ (2 * m) then (1:ℝ) else 0) := by
  rw [bmom_prob_eq]
  refine sum_congr rfl fun j _ => ?_
  have : (↑j < n * p - t ^ (1 / (2 * m))) ↔ t < (max (n * p - j) 0) ^ (2 * m) := by
    rw [← bmom_rpow_lt_iff hm ht]; constructor <;> intro h <;> linarith
  simp only [this]

lemma bmom_tail_plus (n : ℕ) (p m : ℝ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x) =
      ∑ j ∈ range (n + 1), binomPMF n p j *
        (if t < (max (j - n * p) 0) ^ (2 * m) then (1:ℝ) else 0) := by
  rw [bmom_prob_eq]
  refine sum_congr rfl fun j _ => ?_
  have : (n * p + t ^ (1 / (2 * m)) < (j:ℝ)) ↔ t < (max (j - n * p) 0) ^ (2 * m) := by
    rw [← bmom_rpow_lt_iff hm ht]; constructor <;> intro h <;> linarith
  simp only [this]

/-- The probability that `|X - np|^{2m} > t`, for `t > 0`, splits into the two tails. -/
lemma bmom_tail_split (n : ℕ) (p m : ℝ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    binomProb n p (fun x => t < |x - n * p| ^ (2 * m)) =
      binomProb n p (fun x => x < n * p - t ^ (1 / (2 * m))) +
      binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x) := by
  simp only [bmom_prob_eq, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_add]
  congr 1
  have hs := Real.rpow_pos_of_pos ht (1 / (2 * m))
  have hP : t < |(j:ℝ) - n * p| ^ (2 * m) ↔
      ((j:ℝ) < n * p - t ^ (1 / (2 * m))) ∨ (n * p + t ^ (1 / (2 * m)) < (j:ℝ)) := by
    rw [← Real.rpow_inv_lt_iff_of_pos ht.le (abs_nonneg _) (by linarith : 0 < 2 * m), ← one_div,
      lt_abs]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hAB : ¬(((j:ℝ) < n * p - t ^ (1 / (2 * m))) ∧ (n * p + t ^ (1 / (2 * m)) < (j:ℝ))) := by
    rintro ⟨h1, h2⟩; linarith
  by_cases hA : (j:ℝ) < n * p - t ^ (1 / (2 * m)) <;>
    by_cases hB : n * p + t ^ (1 / (2 * m)) < (j:ℝ)
  · exact absurd ⟨hA, hB⟩ hAB
  all_goals rw [if_congr hP rfl rfl]
  all_goals simp only [hA, hB, or_false, false_or, ite_true, ite_false, add_zero, zero_add]

/-- (Local definition; [CrootSisask] arXiv:1003.2978v2/prob-almost-periods.tex L763.) The parameter
`λ := 1/3 + (1/3) √(1 + 6np/m)` of the upper-tail split in the proof of the moment bound for the binomial law (`n` is
the number of trials, `p` the success probability, `m` the moment parameter). -/
def momentLambda (n : ℕ) (p m : ℝ) : ℝ := 1 / 3 + (1 / 3) * Real.sqrt (1 + 6 * (n * p) / m)

/-- (Local definition; arXiv:1003.2978v2/prob-almost-periods.tex L755-L759.) The integral
`I⁻ = ∫_0^∞ P(X < np - t^(1/(2m))) dt` (lower-tail part of `E|X - np|^(2m)`), `X` binomial with parameters `n`, `p`. -/
def binomIminus (n : ℕ) (p m : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), binomProb n p (fun x => x < n * p - t ^ (1 / (2 * m)))

/-- (Local definition; arXiv:1003.2978v2/prob-almost-periods.tex L755-L759.) The integral
`I⁺ = ∫_0^∞ P(X > np + t^(1/(2m))) dt` (upper-tail part of `E|X - np|^(2m)`), `X` binomial with parameters `n`, `p`. -/
def binomIplus (n : ℕ) (p m : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x)

lemma bmom_integrableOn_minus (n : ℕ) (p m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => binomProb n p (fun x => x < n * p - t ^ (1 / (2 * m)))) (Ioi 0) := by
  refine (bmom_sum_ind_integrableOn (binomPMF n p) (fun j => (max (n * p - j) 0) ^ (2 * m))
    (range (n + 1))).congr_fun (fun t ht => ?_) measurableSet_Ioi
  exact (bmom_tail_minus n p m hm ht).symm

lemma bmom_integrableOn_plus (n : ℕ) (p m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x)) (Ioi 0) := by
  refine (bmom_sum_ind_integrableOn (binomPMF n p) (fun j => (max (j - n * p) 0) ^ (2 * m))
    (range (n + 1))).congr_fun (fun t ht => ?_) measurableSet_Ioi
  exact (bmom_tail_plus n p m hm ht).symm

/-- **CrootSisask.binomial_moments#tail-integral-decomposition**
(arXiv:1003.2978v2/prob-almost-periods.tex L755-L759): for `X` binomial with parameters `n`, `p` and `m ≥ 1`,
`E|X - np|^(2m) = ∫_0^∞ P(|X - np|^(2m) > t) dt = I⁻ + I⁺`, where
`P(|X - np| > t^(1/(2m))) = P(X < np - t^(1/(2m))) + P(X > np + t^(1/(2m)))` (equation `moment-integral`). The hypotheses
`0 ≤ p ≤ 1` say that `X` is a binomial variable; they are not needed for the identity itself. -/
theorem binomial_moments_tail_integral_decomposition {n : ℕ} {p m : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hm : 1 ≤ m) :
    binomExpect n p (fun x => |x - n * p| ^ (2 * m)) =
        ∫ t in Set.Ioi (0:ℝ), binomProb n p (fun x => t < |x - n * p| ^ (2 * m)) ∧
      (∫ t in Set.Ioi (0:ℝ), binomProb n p (fun x => t < |x - n * p| ^ (2 * m))) =
        binomIminus n p m + binomIplus n p m := by
  have hm0 : 0 < m := by linarith
  constructor
  · simp only [bmom_prob_eq]
    rw [bmom_sum_ind_integral (binomPMF n p) (fun j => |(j:ℝ) - n * p| ^ (2 * m)) _
      (fun j _ => by positivity)]
    rfl
  · unfold binomIminus binomIplus
    rw [← integral_add (bmom_integrableOn_minus n p m hm0) (bmom_integrableOn_plus n p m hm0)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => bmom_tail_split n p m hm0 ht)

lemma bmom_prob_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : ℝ → Prop}
    (h : ∀ x, P x → Q x) : binomProb n p P ≤ binomProb n p Q := by
  rw [bmom_prob_eq, bmom_prob_eq]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (bmom_pmf_nonneg hp0 hp1 j)
  by_cases hP : P j
  · simp [hP, h _ hP]
  · simp only [hP, ite_false]; split_ifs <;> norm_num

lemma bmom_prob_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ℝ → Prop) :
    0 ≤ binomProb n p P := by
  rw [bmom_prob_eq]
  exact sum_nonneg fun j _ => mul_nonneg (bmom_pmf_nonneg hp0 hp1 j) (by split_ifs <;> norm_num)

lemma bmom_sq_rpow {t m : ℝ} (ht : 0 ≤ t) (hm : 0 < m) :
    (t ^ (1 / (2 * m))) ^ 2 = t ^ (1 / m) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; field_simp

lemma bmom_exp_integral {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => exp (-(t ^ (1 / m) / c))) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), exp (-(t ^ (1 / m) / c)) = c ^ m * Real.Gamma (m + 1) := by
  have e : ∀ t : ℝ, exp (-(t ^ (1 / m) / c)) = t ^ (0:ℝ) * exp (-(1 / c) * t ^ (1 / m)) := by
    intro t; rw [Real.rpow_zero, one_mul]; congr 1; ring
  have hp : (0:ℝ) < 1 / m := by positivity
  have hb : (0:ℝ) < 1 / c := by positivity
  simp only [e]
  refine ⟨integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) hp hb, ?_⟩
  have := integral_exp_neg_mul_rpow hp hb
  simp only [Real.rpow_zero, one_mul]
  rw [this]
  have h1 : (-1 : ℝ) / (1 / m) = -m := by field_simp
  have h2 : (1 : ℝ) / (1 / m) = m := by field_simp
  rw [h1, h2, Real.rpow_neg (by positivity), one_div, inv_rpow hc.le, inv_inv]

/-- **CrootSisask.binomial_moments#bound-I-minus** (arXiv:1003.2978v2/prob-almost-periods.tex L760):
`I⁻ ≤ ∫_0^∞ exp(-t^(1/m)/(2np)) dt = (2np)^m Γ(m+1)` (for `np > 0`, `m ≥ 1`), from the lower-tail estimate
`binomial_deviations`. -/
theorem binomial_moments_bound_I_minus {n : ℕ} {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 1 ≤ m)
    (hnp : 0 < n * p) :
    binomIminus n p m ≤ ∫ t in Set.Ioi (0:ℝ), Real.exp (-(t ^ (1 / m) / (2 * (n * p)))) ∧
      (∫ t in Set.Ioi (0:ℝ), Real.exp (-(t ^ (1 / m) / (2 * (n * p))))) =
        (2 * (n * p)) ^ m * Real.Gamma (m + 1) := by
  have hm0 : 0 < m := by linarith
  have hI := bmom_exp_integral hm0 (show 0 < 2 * (n * p) by linarith)
  refine ⟨?_, hI.2⟩
  unfold binomIminus
  refine integral_mono_of_nonneg ?_ hI.1 ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t _ =>
      bmom_prob_nonneg hp0 hp1 _)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    have hs := Real.rpow_nonneg ht.le (1 / (2 * m))
    have h1 := (binomial_deviations n hp0 hp1 hs).1
    rw [bmom_sq_rpow ht.le hm0, neg_div] at h1
    refine le_trans (bmom_prob_mono hp0 hp1 fun x hx => le_of_lt hx) h1

/-- (Local definition; arXiv:1003.2978v2/prob-almost-periods.tex L762-L764.) `I₁`: the integral of the upper tail over
`0 < t ≤ (3 λ m)^(2m)`, with `λ = momentLambda n p m`. -/
def binomI1 (n : ℕ) (p m : ℝ) : ℝ :=
  ∫ t in Set.Ioc (0:ℝ) ((3 * momentLambda n p m * m) ^ (2 * m)),
    binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x)

/-- (Local definition; arXiv:1003.2978v2/prob-almost-periods.tex L762-L770.) `I₂`: the integral of the upper tail over
`t > (3 λ m)^(2m)`, with `λ = momentLambda n p m`. -/
def binomI2 (n : ℕ) (p m : ℝ) : ℝ :=
  ∫ t in Set.Ioi ((3 * momentLambda n p m * m) ^ (2 * m)),
    binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x)

lemma bmom_lambda_ge {n : ℕ} {p m : ℝ} (hm : 0 < m) (hv : 0 ≤ (n:ℝ) * p) :
    2 / 3 ≤ momentLambda n p m := by
  unfold momentLambda
  have : 1 ≤ Real.sqrt (1 + 6 * (n * p) / m) := by
    rw [Real.one_le_sqrt]; have : 0 ≤ 6 * ((n:ℝ) * p) / m := by positivity
    linarith
  linarith

/-- the identity `9(λm)²/(2(np+λm)) = 3m` of L763, in the form `2(np+λm) = 3λ²m`. -/
lemma bmom_lambda_id {n : ℕ} {p m : ℝ} (hm : 0 < m) (hv : 0 ≤ (n:ℝ) * p) :
    2 * ((n:ℝ) * p + momentLambda n p m * m) = 3 * momentLambda n p m ^ 2 * m := by
  unfold momentLambda
  set r := Real.sqrt (1 + 6 * ((n:ℝ) * p) / m) with hr
  have h1 : r ^ 2 = 1 + 6 * ((n:ℝ) * p) / m := Real.sq_sqrt (by positivity)
  have h2 : m * r ^ 2 = m + 6 * ((n:ℝ) * p) := by rw [h1]; field_simp
  linear_combination (-1 / 3) * h2

lemma bmom_lambda_pos_aux {n : ℕ} {p m : ℝ} (hm : 0 < m) (hv : 0 ≤ (n:ℝ) * p) :
    0 < 3 * momentLambda n p m * m := by
  have := bmom_lambda_ge (n := n) (p := p) hm hv
  positivity

lemma bmom_rpow_le_of_le {t c m : ℝ} (hm : 0 < m) (ht : 0 < t) (hc : 0 < c)
    (h : t ≤ c ^ (2 * m)) : t ^ (1 / (2 * m)) ≤ c := by
  have h2 : 0 < 2 * m := by linarith
  have := Real.rpow_le_rpow ht.le h (by positivity : 0 ≤ 1 / (2 * m))
  rwa [← Real.rpow_mul hc.le, mul_one_div_cancel h2.ne', Real.rpow_one] at this

/-- **CrootSisask.binomial_moments#bound-I-plus-I1** (arXiv:1003.2978v2/prob-almost-periods.tex L762-L764): with
`λ = momentLambda n p m` (`λ = 1/3 + (1/3)√(1 + 6np/m)`), `I⁺ = I₁ + I₂` (range split at `(3λm)^(2m)`) and
`I₁ ≤ (2np + 2λm)^m Γ(m+1)`, from the upper-tail estimate `binomial_deviations`. The identity
`9(λm)²/(2(np+λm)) = 3m` is `bmom_lambda_id`, in the form `2(np + λm) = 3λ²m`. -/
theorem binomial_moments_bound_I_plus_I1 {n : ℕ} {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 1 ≤ m)
    (hnp : 0 < n * p) :
    binomIplus n p m = binomI1 n p m + binomI2 n p m ∧
      binomI1 n p m ≤
        (2 * (n * p) + 2 * momentLambda n p m * m) ^ m * Real.Gamma (m + 1) := by
  have hm0 : 0 < m := by linarith
  have hlam := bmom_lambda_ge (n := n) (p := p) hm0 hnp.le
  have hid := bmom_lambda_id (n := n) (p := p) hm0 hnp.le
  set lam := momentLambda n p m with hlamdef
  have hc : 0 < 3 * lam * m := by positivity
  set c := 3 * lam * m with hcdef
  have hT : 0 ≤ c ^ (2 * m) := by positivity
  constructor
  · unfold binomIplus binomI1 binomI2
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((bmom_integrableOn_plus n p m hm0).mono_set Set.Ioc_subset_Ioi_self)
      ((bmom_integrableOn_plus n p m hm0).mono_set (Set.Ioi_subset_Ioi hT))]
    rw [Set.Ioc_union_Ioi_eq_Ioi hT]
  · have hI := bmom_exp_integral hm0 (show 0 < 2 * ((n:ℝ) * p + lam * m) by positivity)
    have hIeq : (2 * ((n:ℝ) * p + lam * m)) = 2 * (n * p) + 2 * lam * m := by ring
    rw [hIeq] at hI
    unfold binomI1
    calc ∫ t in Set.Ioc (0:ℝ) (c ^ (2 * m)), binomProb n p (fun x => n * p + t ^ (1 / (2 * m)) < x)
        ≤ ∫ t in Set.Ioc (0:ℝ) (c ^ (2 * m)), Real.exp (-(t ^ (1 / m) / (2 * (n * p) + 2 * lam * m))) := by
          refine setIntegral_mono_on
            ((bmom_integrableOn_plus n p m hm0).mono_set Set.Ioc_subset_Ioi_self)
            (hI.1.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc (fun t ht => ?_)
          have ht0 : 0 < t := ht.1
          have hs := Real.rpow_nonneg ht0.le (1 / (2 * m))
          have h1 := (binomial_deviations n hp0 hp1 hs).2
          have hsc := bmom_rpow_le_of_le hm0 ht0 hc ht.2
          rw [bmom_sq_rpow ht0.le hm0] at h1
          refine le_trans (bmom_prob_mono hp0 hp1 fun x hx => le_of_lt hx) (h1.trans ?_)
          refine Real.exp_le_exp.2 ?_
          rw [neg_div, neg_le_neg_iff]
          have hpos : 0 < 2 * ((n:ℝ) * p + t ^ (1 / (2 * m)) / 3) := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos]
          have : t ^ (1 / m) ≥ 0 := by positivity
          nlinarith
      _ ≤ ∫ t in Set.Ioi (0:ℝ), Real.exp (-(t ^ (1 / m) / (2 * (n * p) + 2 * lam * m))) :=
          setIntegral_mono_set hI.1 (ae_restrict_of_forall_mem measurableSet_Ioi
            fun t _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = _ := hI.2

/-- `x^q ≤ c^q exp(q (x-c)/c)` for `x ≥ c > 0`, `q ≥ 0`. -/
lemma bmom_rpow_le_exp {x c q : ℝ} (hc : 0 < c) (hx : c ≤ x) (hq : 0 ≤ q) :
    x ^ q ≤ c ^ q * Real.exp (q * (x - c) / c) := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have h1 : x ^ q = c ^ q * (x / c) ^ q := by
    rw [Real.div_rpow hx0.le hc.le]; field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_le_sub_one_of_pos (show 0 < x / c by positivity)
  have h3 : q * (x / c - 1) = q * (x - c) / c := by field_simp
  rw [mul_comm, ← h3]
  exact mul_le_mul_of_nonneg_left this hq

/-- **CrootSisask.binomial_moments#bound-I-plus-I2** (arXiv:1003.2978v2/prob-almost-periods.tex L765-L770):
`I₂ ≤ 2 (3λm)^(2m) e^(-3m)` for `λ = momentLambda n p m`, `np > 0`, `m ≥ 1`. The proof substitutes `z = t^(1/(2m))`
(`integral_comp_rpow_Ioi_of_pos'`) and bounds `x^(2m-1)` by `c^(2m-1) exp((2m-1)(x-c)/c)` with `c = 3λm` (a sharper but
equivalent way to evaluate the incomplete gamma integral of the source; it gives the factor `2m/(m+1) ≤ 2`). -/
theorem binomial_moments_bound_I_plus_I2 {n : ℕ} {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 1 ≤ m)
    (hnp : 0 < n * p) :
    binomI2 n p m ≤ 2 * (3 * momentLambda n p m * m) ^ (2 * m) * Real.exp (-3 * m) := by
  have hm0 : 0 < m := by linarith
  have hlam := bmom_lambda_ge (n := n) (p := p) hm0 hnp.le
  have hid := bmom_lambda_id (n := n) (p := p) hm0 hnp.le
  set lam := momentLambda n p m with hlamdef
  have hlam0 : 0 < lam := by linarith
  have hc : 0 < 3 * lam * m := by positivity
  set c := 3 * lam * m with hcdef
  have hT : 0 ≤ c ^ (2 * m) := by positivity
  have h2m : 0 < 2 * m := by linarith
  set g : ℝ → ℝ := fun t => Real.exp (-(1 / lam) * t ^ (1 / (2 * m))) with hg
  have hgint : IntegrableOn g (Ioi (c ^ (2 * m))) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1 / (2 * m)) (b := 1 / lam)
      (by norm_num) (by positivity) (by positivity)
    simp only [Real.rpow_zero, one_mul] at this
    exact this.mono_set (Set.Ioi_subset_Ioi hT)
  -- Step A
  have hA : binomI2 n p m ≤ ∫ t in Set.Ioi (c ^ (2 * m)), g t := by
    unfold binomI2
    refine integral_mono_of_nonneg ?_ hgint ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t _ =>
        bmom_prob_nonneg hp0 hp1 _)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht' : c ^ (2 * m) < t := ht
      have ht0 : 0 < t := lt_of_le_of_lt hT ht'
      have hs0 := Real.rpow_nonneg ht0.le (1 / (2 * m))
      have hsc : c ≤ t ^ (1 / (2 * m)) := by
        have := Real.rpow_le_rpow hT ht'.le (by positivity : 0 ≤ 1 / (2 * m))
        rwa [← Real.rpow_mul hc.le, mul_one_div_cancel h2m.ne', Real.rpow_one] at this
      have h1 := (binomial_deviations n hp0 hp1 hs0).2
      rw [bmom_sq_rpow ht0.le hm0] at h1
      refine le_trans (bmom_prob_mono hp0 hp1 fun x hx => le_of_lt hx) (h1.trans ?_)
      simp only [hg]
      refine Real.exp_le_exp.2 ?_
      set s := t ^ (1 / (2 * m)) with hs
      have hsq : s ^ 2 = t ^ (1 / m) := bmom_sq_rpow ht0.le hm0
      rw [← hsq]
      have hspos : 0 < s := lt_of_lt_of_le hc hsc
      have hpos : 0 < 2 * ((n:ℝ) * p + s / 3) := by positivity
      have key : s / lam ≤ s ^ 2 / (2 * ((n:ℝ) * p + s / 3)) := by
        rw [div_le_div_iff₀ hlam0 hpos]
        nlinarith [mul_nonneg (sub_nonneg.2 hsc) (sub_nonneg.2 (show 2 / 3 ≤ lam by linarith)), hspos]
      rw [neg_div, neg_mul]
      have e : 1 / lam * s = s / lam := by ring
      linarith [key, e]
  -- Step B
  have hB : ∫ t in Set.Ioi (c ^ (2 * m)), g t =
      ∫ x in Set.Ioi c, ((2 * m) * x ^ (2 * m - 1)) • g (x ^ (2 * m)) := by
    have := integral_comp_rpow_Ioi_of_pos' (g := g) h2m hT
    have hcc : (c ^ (2 * m)) ^ (2 * m)⁻¹ = c := by
      rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ h2m.ne', Real.rpow_one]
    rw [hcc] at this
    exact this.symm
  -- Step C
  set q := 2 * m - 1 with hq
  have hq0 : 0 ≤ q := by linarith
  have hlc : 1 / lam = 3 * m / c := by rw [hcdef]; field_simp
  set γ := (m + 1) / c with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ' : 1 / lam - q / c = γ := by rw [hlc, hγ, hq]; field_simp; ring
  set K := 2 * m * c ^ q * Real.exp (-(3 * m)) with hK
  have hC : ∫ x in Set.Ioi c, ((2 * m) * x ^ (2 * m - 1)) • g (x ^ (2 * m)) ≤
      ∫ x in Set.Ioi c, K * (Real.exp (γ * c) * Real.exp ((-γ) * x)) := by
    have hbint : IntegrableOn (fun x : ℝ => K * (Real.exp (γ * c) * Real.exp ((-γ) * x))) (Ioi c) :=
      ((integrableOn_exp_mul_Ioi (by linarith : -γ < 0) c).const_mul (Real.exp (γ * c))).const_mul K
    refine integral_mono_of_nonneg ?_ hbint ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 < x := lt_trans hc hx
      simp only [hg, smul_eq_mul]; positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hxc : c < x := hx
      have hx0 : 0 < x := lt_trans hc hxc
      simp only [hg, smul_eq_mul]
      have e1 : (x ^ (2 * m)) ^ (1 / (2 * m)) = x := by
        rw [← Real.rpow_mul hx0.le, mul_one_div_cancel h2m.ne', Real.rpow_one]
      rw [e1]
      have h1 := bmom_rpow_le_exp hc hxc.le hq0
      have e2 : Real.exp (-(1 / lam) * x) = Real.exp (-(3 * m)) * Real.exp (-(1 / lam) * (x - c)) := by
        rw [← Real.exp_add]; congr 1; rw [hlc]; field_simp; ring
      have e3 : K * (Real.exp (γ * c) * Real.exp ((-γ) * x)) =
          2 * m * c ^ q * Real.exp (-(3 * m)) * (Real.exp (q * (x - c) / c) *
            Real.exp (-(1 / lam) * (x - c))) := by
        have ex : Real.exp (γ * c) * Real.exp ((-γ) * x) =
            Real.exp (q * (x - c) / c) * Real.exp (-(1 / lam) * (x - c)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1
          rw [← hγ']; field_simp; ring
        rw [ex]
      rw [e3, e2]
      have : 0 ≤ Real.exp (-(3 * m)) * Real.exp (-(1 / lam) * (x - c)) := by positivity
      calc 2 * m * x ^ q * (Real.exp (-(3 * m)) * Real.exp (-(1 / lam) * (x - c)))
          ≤ 2 * m * (c ^ q * Real.exp (q * (x - c) / c)) *
              (Real.exp (-(3 * m)) * Real.exp (-(1 / lam) * (x - c))) := by
            gcongr
        _ = _ := by ring
  -- Step D
  have hD : ∫ x in Set.Ioi c, K * (Real.exp (γ * c) * Real.exp ((-γ) * x)) = K / γ := by
    rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith : -γ < 0) c]
    have : Real.exp (γ * c) * (-Real.exp (-γ * c) / -γ) = 1 / γ := by
      rw [neg_mul, neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]; simp
    rw [this]; ring
  have hKγ : K / γ ≤ 2 * c ^ (2 * m) * Real.exp (-3 * m) := by
    have hcq : c ^ q * c = c ^ (2 * m) := by
      rw [hq, ← Real.rpow_add_one hc.ne']; congr 1; ring
    have : K / γ = (2 * m / (m + 1)) * (c ^ q * c) * Real.exp (-(3 * m)) := by
      rw [hK, hγ]; field_simp
    rw [this, hcq, show -3 * m = -(3 * m) by ring]
    have : 2 * m / (m + 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ c ^ (2 * m) * Real.exp (-(3 * m)) := by positivity
    nlinarith
  linarith [hA, hB.le, hC, hD.le, hKγ]

/-- **CrootSisask.binomial_moments#combine-estimates** (arXiv:1003.2978v2/prob-almost-periods.tex L772-L776), for
`np > 0`, `m ≥ 1`, `X` binomial with parameters `n`, `p`, `λ = momentLambda n p m`: the combination of `I⁻`, `I₁`, `I₂`,
`E|X - np|^(2m) ≤ (2np)^m Γ(m+1) + (2np + 2λm)^m Γ(m+1) + 2 (9λ²m²/e³)^m`, and hence
`E|X - np|^(2m) ≤ 2 (3m np + m²)^m`.

Note: the source reduces the first bound to the second with `Γ(m+1) ≤ 2 (3m/5)^m` and "routine but
technical calculations". With that estimate the reduction fails (at `m = 1`, `np = 4/3` the right-hand side is
about `11.19 > 10`). The second conjunct is therefore proved by a different, self-contained route
(`binomial_moments_aux`): `|z|^(2m) ≤ (2m/(eℓ))^(2m) e^(ℓ|z|)` and the moment generating function bound
`E e^(±ℓ(X-np)) ≤ exp(np ℓ²)` for `ℓ = (1 + 3np/m)^(-1/2) ≤ 1`. Both conjuncts are as printed. -/
theorem binomial_moments_combine_estimates {n : ℕ} {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 1 ≤ m)
    (hnp : 0 < n * p) :
    binomExpect n p (fun x => |x - n * p| ^ (2 * m)) ≤
        (2 * (n * p)) ^ m * Real.Gamma (m + 1) +
          (2 * (n * p) + 2 * momentLambda n p m * m) ^ m * Real.Gamma (m + 1) +
          2 * (9 * momentLambda n p m ^ 2 * m ^ 2 / Real.exp 3) ^ m ∧
      binomExpect n p (fun x => |x - n * p| ^ (2 * m)) ≤ 2 * (3 * m * (n * p) + m ^ 2) ^ m := by
  refine ⟨?_, binomial_moments_aux hp0 hp1 hm⟩
  have hm0 : 0 < m := by linarith
  have h5 := binomial_moments_tail_integral_decomposition (n := n) hp0 hp1 hm
  have h6 := binomial_moments_bound_I_minus hp0 hp1 hm hnp
  have h7 := binomial_moments_bound_I_plus_I1 hp0 hp1 hm hnp
  have h8 := binomial_moments_bound_I_plus_I2 hp0 hp1 hm hnp
  have hEq : (2 * (3 * momentLambda n p m * m) ^ (2 * m)) * Real.exp (-3 * m) =
      2 * (9 * momentLambda n p m ^ 2 * m ^ 2 / Real.exp 3) ^ m := by
    have h1 : (3 * momentLambda n p m * m) ^ (2 * m) = (9 * momentLambda n p m ^ 2 * m ^ 2) ^ m := by
      rw [show 2 * m = (2:ℕ) * m by norm_num, Real.rpow_mul (by
        have := bmom_lambda_pos_aux (n := n) (p := p) hm0 hnp.le; positivity), Real.rpow_natCast]
      congr 1; ring
    have h2 : Real.exp 3 ^ m = Real.exp (3 * m) := by rw [← Real.exp_mul]
    rw [h1, Real.div_rpow (by positivity) (Real.exp_pos 3).le, h2, show -3 * m = -(3 * m) by ring,
      Real.exp_neg]
    field_simp
  rw [h5.1, h5.2, h7.1]
  rw [← hEq]
  linarith [h6.1, h6.2, h7.2, h8]

/-- **CrootSisask.binomial_moments** (arXiv:1003.2978v2/prob-almost-periods.tex L734-L739, proof L754-L777): for
`m ≥ 1` and `X` binomial with parameters `n`, `p`, `E|X - np|^(2m) ≤ 2 (3m np + m²)^m` (display
`binom_conditional_estimate`). For all `np ≥ 0`: the proof (`binomial_moments_aux`) is the self-contained moment
generating function argument described in `binomial_moments_combine_estimates`; the integral route of the source
(`tail-integral-decomposition` to `combine-estimates`) gives the first conjunct there. -/
theorem binomial_moments {n : ℕ} {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 1 ≤ m) :
    binomExpect n p (fun x => |x - n * p| ^ (2 * m)) ≤ 2 * (3 * m * (n * p) + m ^ 2) ^ m :=
  binomial_moments_aux hp0 hp1 hm

end RestrictedAPInverse.AlmostPeriodic
