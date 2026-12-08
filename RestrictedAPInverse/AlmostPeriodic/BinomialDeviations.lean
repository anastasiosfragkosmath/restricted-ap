module

public import RestrictedAPInverse.AlmostPeriodic.Distributions
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv

/-!
# Deviation estimates for the binomial law
`CrootSisask.binomial_deviations` ([CrootSisask] Appendix A, L743-L750), proved by the moment generating function,
together with the helper `Gamma_add_one_le_pow_self`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.AlmostPeriodic

open Finset Real

lemma binomPMF_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) : 0 ≤ binomPMF n p j := by
  unfold binomPMF
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma binomExpect_exp (n : ℕ) (p l : ℝ) :
    binomExpect n p (fun x => Real.exp (l * x)) = (p * Real.exp l + (1 - p)) ^ n := by
  unfold binomExpect binomPMF
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [mul_pow, ← Real.exp_natCast_mul, mul_comm l]; ring

lemma binomExpect_one (n : ℕ) (p : ℝ) : binomExpect n p (fun _ => 1) = 1 := by
  have := binomExpect_exp n p 0
  simpa using this.trans (by simp)

lemma binomExpect_mono (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : ℝ → ℝ}
    (h : ∀ x, f x ≤ g x) : binomExpect n p f ≤ binomExpect n p g := by
  unfold binomExpect
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (binomPMF_nonneg n hp0 hp1 j)

lemma binomExpect_const_mul (n : ℕ) (p c : ℝ) (f : ℝ → ℝ) :
    binomExpect n p (fun x => c * f x) = c * binomExpect n p f := by
  unfold binomExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma binomProb_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ℝ → Prop) (g : ℝ → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg : ∀ x, P x → 1 ≤ g x) : binomProb n p P ≤ binomExpect n p g := by
  classical
  unfold binomProb
  refine binomExpect_mono n hp0 hp1 fun x => ?_
  by_cases h : P x
  · simp [h, hg x h]
  · simp [h, hg0 x]

lemma binomProb_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ℝ → Prop) :
    binomProb n p P ≤ 1 := by
  have := binomProb_le n hp0 hp1 P (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => le_rfl)
  rwa [binomExpect_one] at this

lemma mgf_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    (p * Real.exp l + (1 - p)) ^ n ≤ Real.exp (n * p * (Real.exp l - 1)) := by
  have h0 : 0 ≤ p * Real.exp l + (1 - p) := by
    have := Real.exp_pos l
    have : 0 ≤ 1 - p := by linarith
    positivity
  have h1 : p * Real.exp l + (1 - p) ≤ Real.exp (p * (Real.exp l - 1)) := by
    have := Real.add_one_le_exp (p * (Real.exp l - 1))
    linarith
  calc (p * Real.exp l + (1 - p)) ^ n ≤ (Real.exp (p * (Real.exp l - 1))) ^ n :=
        pow_le_pow_left₀ h0 h1 n
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Markov, upper tail. -/
lemma upper_markov (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {l : ℝ} (hl : 0 ≤ l) (a : ℝ) :
    binomProb n p (fun x => a ≤ x) ≤ Real.exp (-(l * a) + n * p * (Real.exp l - 1)) := by
  refine (binomProb_le n hp0 hp1 _ (fun x => Real.exp (-(l * a)) * Real.exp (l * x))
    (fun x => by positivity) (fun x hx => ?_)).trans ?_
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  · rw [binomExpect_const_mul, binomExpect_exp, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mgf_le n hp0 hp1 l) (Real.exp_pos _).le

/-- Markov, lower tail. -/
lemma lower_markov (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {l : ℝ} (hl : 0 ≤ l) (a : ℝ) :
    binomProb n p (fun x => x ≤ a) ≤ Real.exp (l * a + n * p * (Real.exp (-l) - 1)) := by
  refine (binomProb_le n hp0 hp1 _ (fun x => Real.exp (l * a) * Real.exp ((-l) * x))
    (fun x => by positivity) (fun x hx => ?_)).trans ?_
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  · rw [binomExpect_const_mul, binomExpect_exp, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mgf_le n hp0 hp1 (-l)) (Real.exp_pos _).le

lemma exp_neg_sub_le {l : ℝ} (hl : 0 ≤ l) : Real.exp (-l) - 1 + l ≤ l ^ 2 / 2 := by
  have hmono : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      simp only [interior_Ici, Set.mem_Ioi] at hx
      have : deriv (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) x
          = -1 + x + Real.exp (-x) := by
        have h : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x))
            (0 - 1 + (2 * x) / 2 - (Real.exp (-x) * (-1))) x := by
          have h1 := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2)
          have h2 := h1.sub ((hasDerivAt_neg x).exp)
          convert h2 using 1
          · funext y; simp
          · norm_num
        rw [h.deriv]; ring
      rw [this]
      have := Real.add_one_le_exp (-x)
      linarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hl) hl
  simp at this
  linarith


lemma two_mul_three_pow_le_factorial (i : ℕ) : 2 * 3 ^ i ≤ (i + 2).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show i + 1 + 2 = (i + 2) + 1 by ring, Nat.factorial_succ]
    nlinarith

lemma exp_sub_one_sub_le {l : ℝ} (h0 : 0 ≤ l) (h3 : l < 3) :
    Real.exp l - 1 - l ≤ l ^ 2 / (2 * (1 - l / 3)) := by
  have hs : HasSum (fun j : ℕ => l ^ j / (j.factorial : ℝ)) (Real.exp l) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp l
  have hs2 : HasSum (fun i : ℕ => l ^ (i + 2) / ((i + 2).factorial : ℝ)) (Real.exp l - 1 - l) := by
    have h := (hasSum_nat_add_iff' 2).2 hs
    convert h using 1
    simp [Finset.sum_range_succ]; ring
  have hl3 : l / 3 < 1 := by linarith
  have hg : HasSum (fun i : ℕ => l ^ 2 / 2 * (l / 3) ^ i) (l ^ 2 / 2 * (1 - l / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hl3).mul_left _
  have := hasSum_le (fun i => ?_) hs2 hg
  · convert this using 1
    have : (0 : ℝ) < 1 - l / 3 := by linarith
    field_simp
  · have hf : (0 : ℝ) < (i + 2).factorial := by exact_mod_cast Nat.factorial_pos _
    have h2 : (2 : ℝ) * 3 ^ i ≤ ((i + 2).factorial : ℝ) := by exact_mod_cast two_mul_three_pow_le_factorial i
    rw [div_le_iff₀ hf, div_pow, pow_add]
    have : l ^ i * l ^ 2 = l ^ 2 / 2 * (l ^ i / 3 ^ i) * (2 * 3 ^ i) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)


/-- **CrootSisask.binomial_deviations** (arXiv:1003.2978v2/prob-almost-periods.tex L743-L750, display
`binom_small` and `binom_large`): for `X` binomial with parameters `n`, `p` and every `t ≥ 0`,
`P(X ≤ np - t) ≤ exp(-t²/(2np))` and `P(X ≥ np + t) ≤ exp(-t²/(2(np + t/3)))`.  (Source gap: proved here by the
moment generating function `E e^{λ(X-np)}`, as sketched at L751-L752; with Lean's `x/0 = 0` the degenerate
`np = 0` is the trivial bound `exp 0 = 1` on the lower tail.) -/
theorem binomial_deviations (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    binomProb n p (fun x => x ≤ n * p - t) ≤ Real.exp (-t ^ 2 / (2 * (n * p))) ∧
    binomProb n p (fun x => n * p + t ≤ x) ≤ Real.exp (-t ^ 2 / (2 * (n * p + t / 3))) := by
  have hv0 : 0 ≤ (n : ℝ) * p := by positivity
  rcases ht.eq_or_lt with rfl | htpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact ⟨binomProb_le_one n hp0 hp1 _, binomProb_le_one n hp0 hp1 _⟩
  rcases hv0.eq_or_lt with hv | hv
  · -- degenerate: n * p = 0
    rw [← hv]
    refine ⟨by simpa using binomProb_le_one n hp0 hp1 _, ?_⟩
    have h := upper_markov n hp0 hp1 (l := 3) (by norm_num) (0 + t)
    rw [← hv] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    have : -t ^ 2 / (2 * (0 + t / 3)) = -(3 * t / 2) := by field_simp; ring
    rw [this]; nlinarith
  · constructor
    · -- lower tail
      set v := (n : ℝ) * p with hvdef
      have hl : 0 ≤ t / v := by positivity
      refine (lower_markov n hp0 hp1 hl (v - t)).trans (Real.exp_le_exp.2 ?_)
      have h1 := exp_neg_sub_le hl
      have h2 : v * (Real.exp (-(t / v)) - 1) ≤ v * (-(t / v) + (t / v) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hv.le
      have e : t / v * (v - t) + v * (-(t / v) + (t / v) ^ 2 / 2) = -t ^ 2 / (2 * v) := by
        field_simp; ring
      linarith
    · set v := (n : ℝ) * p with hvdef
      set w := v + t / 3 with hw
      have hwpos : 0 < w := by positivity
      set l := t / w with hl
      have hl0 : 0 ≤ l := by positivity
      have hl3 : l < 3 := by
        rw [hl, div_lt_iff₀ hwpos]; rw [hw]; linarith
      refine (upper_markov n hp0 hp1 hl0 (v + t)).trans (Real.exp_le_exp.2 ?_)
      have h1 := exp_sub_one_sub_le hl0 hl3
      have h2 : v * (Real.exp l - 1) ≤ v * (l + l ^ 2 / (2 * (1 - l / 3))) :=
        mul_le_mul_of_nonneg_left (by linarith) hv.le
      have e1 : 1 - l / 3 = v / w := by rw [hl, hw]; field_simp; ring
      have e : -(l * (v + t)) + v * (l + l ^ 2 / (2 * (1 - l / 3))) = -t ^ 2 / (2 * w) := by
        rw [e1, hl]; field_simp; ring
      linarith



/-- Helper: `Γ(m+1) ≤ m^m` for `m ≥ 1`.  Used when combining the estimates in the binomial moment bound of the Croot–Sisask lemma
in place of the printed `Γ(m+1) ≤ 2(3m/5)^m`, which is too weak for the final combination (`m = 1`, `np = 4/3`). -/
theorem Gamma_add_one_le_pow_self {m : ℝ} (hm : 1 ≤ m) : Real.Gamma (m + 1) ≤ m ^ m := by
  set n : ℕ := ⌊m⌋₊ with hn
  have hn1 : 1 ≤ n := by
    rw [hn]; exact Nat.le_floor (by simpa using hm)
  have hnm : (n : ℝ) ≤ m := Nat.floor_le (by linarith)
  have hmn : m < n + 1 := Nat.lt_floor_add_one m
  set θ : ℝ := m - n with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfac : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  rcases hθ0.eq_or_lt with h0 | hpos
  · have : m = n := by linarith
    rw [this, Real.Gamma_nat_eq_factorial, Real.rpow_natCast]; exact hfac
  · have key : Real.Gamma (m + 1) ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ θ := by
      have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        (s := (n : ℝ) + 1) (t := (n : ℝ) + 2) (a := 1 - θ) (b := θ)
        (by positivity) (by positivity) (by linarith) hpos (by ring)
      have e : (1 - θ) * ((n : ℝ) + 1) + θ * ((n : ℝ) + 2) = m + 1 := by rw [hθ]; ring
      rw [e] at h
      have e2 : ((n : ℝ) + 2) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at h
      refine h.trans (le_of_eq ?_)
      rw [Nat.factorial_succ]; push_cast
      have hf0 : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [mul_comm ((n:ℝ)+1), Real.mul_rpow hf0.le (by positivity)]
      have : (n.factorial : ℝ) ^ (1 - θ) * (n.factorial : ℝ) ^ θ = n.factorial := by
        rw [← Real.rpow_add hf0]; simp
      rw [← mul_assoc, this]
    refine key.trans ?_
    -- n! (n+1)^θ ≤ (n+θ)^(n+θ)
    have hmpos : 0 < m := by linarith
    have h1 : (1 + θ) ≤ (m / n) ^ n := by
      have : m / n = 1 + θ / n := by rw [hθ]; field_simp; ring
      rw [this]
      have hq : 0 ≤ θ / n := by positivity
      have := one_add_mul_le_pow (a := θ / n) (by linarith) n
      rwa [show (n : ℝ) * (θ / n) = θ by field_simp] at this
    have h2 : ((n : ℝ) + 1) ^ θ ≤ (1 + θ) * m ^ θ := by
      have hx : ((n : ℝ) + 1) / m = 1 + ((n + 1 - m) / m) := by field_simp; ring
      have hb := rpow_one_add_le_one_add_mul_self (s := (n + 1 - m) / m)
        (by have : 0 ≤ (n + 1 - m) / m := div_nonneg (by linarith) hmpos.le; linarith) hpos.le hθ1.le
      have hle : (n + 1 - m) / m ≤ 1 := by
        rw [div_le_one hmpos]; linarith
      have : ((n : ℝ) + 1) ^ θ = (((n : ℝ) + 1) / m) ^ θ * m ^ θ := by
        rw [← Real.mul_rpow (by positivity) hmpos.le]; congr 1; field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hx]
      refine hb.trans ?_
      nlinarith
    calc (n.factorial : ℝ) * ((n : ℝ) + 1) ^ θ
        ≤ (n : ℝ) ^ n * ((1 + θ) * m ^ θ) :=
          mul_le_mul hfac h2 (by positivity) (by positivity)
      _ = ((n : ℝ) ^ n * (1 + θ)) * m ^ θ := by ring
      _ ≤ ((n : ℝ) ^ n * (m / n) ^ n) * m ^ θ := by gcongr
      _ = m ^ n * m ^ θ := by rw [← mul_pow]; congr 2; field_simp
      _ = m ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hmpos]; congr 1; rw [hθ]; ring

end RestrictedAPInverse.AlmostPeriodic
