module

public import RestrictedAP.Obstruction.Tensor
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation

/-!
# The one-coordinate norm deficit

Step 3 of Proposition 8.2.  For an integer-valued nonconstant `a : 𝔽_p → ℤ` and an irrational
`s`, the twist `q(u) = exp(2π i s a(u))` has `‖q‖_{U^r(𝔽_p)}^{2^r} < 1` for every `r ≥ 1`.
Instead of the Fourier argument of the source we use the elementary fact that a function on
`ℤ/p` killed by the `r`-th power of the difference operator is constant.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP.Obstruction

/-- The unit-modulus number `exp (i θ)`. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma conj_phase (θ : ℝ) : conj (phase θ) = phase (-θ) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma phase_mul (θ ψ : ℝ) : phase θ * phase ψ = phase (θ + ψ) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma prod_phase {ι : Type*} (s : Finset ι) (θ : ι → ℝ) :
    ∏ i ∈ s, phase (θ i) = phase (∑ i ∈ s, θ i) := by
  unfold phase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma eq_zero_of_phase_eq_one {s : ℝ} (hs : Irrational s) (m : ℤ)
    (h : phase (2 * Real.pi * s * m) = 1) : m = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him := congrArg Complex.im hn
  simp at him
  by_contra hm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : s = (n : ℝ) / (m : ℝ) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have h3 : s * m = n :=
      mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by linarith)
    rw [eq_div_iff hm']
    exact h3
  exact (irrational_iff_ne_rational s).mp hs n m hm h2

lemma norm_expect_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → ℂ)
    (hT : ∀ i, ‖T i‖ ≤ 1) : ‖𝔼 i, T i‖ ≤ 1 := by
  calc ‖𝔼 i, T i‖ ≤ 𝔼 i, ‖T i‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 _i : ι, (1 : ℝ) := Finset.expect_le_expect fun i _ => hT i
    _ = 1 := Finset.expect_const Finset.univ_nonempty _

lemma eq_one_of_expect_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → ℂ)
    (hT : ∀ i, ‖T i‖ ≤ 1) (h : 𝔼 i, T i = 1) : ∀ i, T i = 1 := by
  have hre : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ 1 - (T i).re := fun i _ => by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hT i))).2
    linarith
  have h0 : 𝔼 i, (1 - (T i).re) = 0 := by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Complex.re_expect,
      h]
    simp
  have key := (Finset.expect_eq_zero_iff_of_nonneg hre).mp h0
  intro i
  have hr : (T i).re = 1 := by linarith [key i (Finset.mem_univ i)]
  have hn : ‖T i‖ ^ 2 ≤ 1 := by
    have := hT i
    have := norm_nonneg (T i)
    nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply, hr] at hn
  have him : (T i).im = 0 := by nlinarith
  exact Complex.ext (by simpa using hr) (by simpa using him)

section diff

variable {p : ℕ} [NeZero p]

/-- The backward difference `f x - f (x + 1)` on `ℤ/p`. -/
def dif (f : ZMod p → ℤ) : ZMod p → ℤ := fun x => f x - f (x + 1)

lemma sum_dif (f : ZMod p → ℤ) : ∑ x, dif f x = 0 := by
  unfold dif
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) f).symm

lemma const_of_dif_eq_zero (f : ZMod p → ℤ) (h : dif f = 0) (x : ZMod p) : f x = f 0 := by
  have hs : ∀ n : ℕ, f (n : ZMod p) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrFun h (n : ZMod p)
      simp only [dif, Pi.zero_apply, sub_eq_zero] at this
      rw [Nat.cast_succ, ← this, ih]
  simpa using hs x.val

lemma dif_iterate_zero (a : ZMod p → ℤ) :
    ∀ m : ℕ, dif^[m + 1] a = 0 → dif a = 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    apply ih
    rw [Function.iterate_succ_apply'] at h
    have hsum : ∑ x, dif^[m + 1] a x = 0 := by
      rw [Function.iterate_succ_apply']
      exact sum_dif _
    have hc := const_of_dif_eq_zero _ h
    have : ∑ x, dif^[m + 1] a x = (p : ℤ) * dif^[m + 1] a 0 := by
      rw [Finset.sum_congr rfl fun x _ => hc x]
      simp
    rw [this] at hsum
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
    funext x
    rw [hc x]
    exact (mul_eq_zero.mp hsum).resolve_left hp

end diff

section twist

variable {p : ℕ} [NeZero p]

/-- The twist `u ↦ exp (2π i s a(u))` of an integer-valued function. -/
noncomputable def twist (s : ℝ) (a : ZMod p → ℤ) (u : ZMod p) : ℂ :=
  phase (2 * Real.pi * s * (a u : ℝ))

lemma norm_twist (s : ℝ) (a : ZMod p → ℤ) (u : ZMod p) : ‖twist s a u‖ = 1 := norm_phase _

lemma norm_cubeProd {G : Type*} [AddCommGroup G] (t : ℕ) (q : G → ℂ) (hq : ∀ y, ‖q y‖ = 1)
    (h : Fin t → G) (x : G) : ‖cubeProd t q h x‖ = 1 := by
  unfold cubeProd
  rw [norm_prod]
  exact Finset.prod_eq_one fun ω _ => by rw [norm_iterate_conj, hq]

lemma cubeProd_twist_ones (s : ℝ) (a : ZMod p → ℤ) :
    ∀ (t : ℕ) (x : ZMod p), cubeProd t (twist s a) (fun _ => (1 : ZMod p)) x
      = phase (2 * Real.pi * s * ((dif^[t] a x : ℤ) : ℝ))
  | 0, x => by simp [cubeProd, twist]
  | t + 1, x => by
    have hcons : (fun _ : Fin (t + 1) => (1 : ZMod p)) = Fin.cons 1 (fun _ : Fin t => (1 : ZMod p)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hcons, cubeProd_cons, cubeProd_twist_ones s a t x,
      cubeProd_twist_ones s a t (x + 1), conj_phase, phase_mul, Function.iterate_succ_apply']
    congr 1
    simp only [dif]
    push_cast
    ring

/-- **Step 3.** The one-coordinate Gowers norm of a nonconstant twist is strictly below one. -/
theorem gowersNorm_twist_pow_lt_one (r : ℕ) (hr : 1 ≤ r) {s : ℝ} (hs : Irrational s)
    (a : ZMod p → ℤ) (hna : ∃ u v, a u ≠ a v) :
    gowersNorm r (twist s a) ^ (2 ^ r) < 1 := by
  obtain ⟨hn0, hA⟩ := gowersCubeAvg_eq_ofReal r hr (twist s a)
  have hb0 : 0 ≤ gowersNorm r (twist s a) ^ (2 ^ r) := pow_nonneg hn0 _
  generalize hbdef : gowersNorm r (twist s a) ^ (2 ^ r) = b at hb0 hA
  have hbound : ∀ x h, ‖cubeProd r (twist s a) h x‖ = 1 := fun x h =>
    norm_cubeProd r _ (norm_twist s a) h x
  have hT : ‖(b : ℂ)‖ ≤ 1 := by
    rw [← hA, gowersCubeAvg_eq_expect_cubeProd]
    exact norm_expect_le_one _ fun x => norm_expect_le_one _ fun h => (hbound x h).le
  have hb1 : b ≤ 1 := by
    simpa [abs_of_nonneg hb0] using hT
  by_contra hlt
  rw [not_lt] at hlt
  have hb : b = 1 := le_antisymm hb1 hlt
  have hA1 : 𝔼 x : ZMod p, 𝔼 h : Fin r → ZMod p, cubeProd r (twist s a) h x = 1 := by
    rw [← gowersCubeAvg_eq_expect_cubeProd, hA, hb]
    simp
  have hx := eq_one_of_expect_eq_one (fun x : ZMod p => 𝔼 h : Fin r → ZMod p,
    cubeProd r (twist s a) h x) (fun x => norm_expect_le_one _ fun h => (hbound x h).le) hA1
  have hall : ∀ x h, cubeProd r (twist s a) h x = 1 := fun x h =>
    eq_one_of_expect_eq_one (fun h : Fin r → ZMod p => cubeProd r (twist s a) h x)
      (fun h => (hbound x h).le) (hx x) h
  have h1 : ∀ x, dif^[r] a x = 0 := fun x => by
    have := hall x (fun _ => 1)
    rw [cubeProd_twist_ones] at this
    exact eq_zero_of_phase_eq_one hs _ this
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hd : dif a = 0 := dif_iterate_zero a m (funext h1)
  obtain ⟨u, v, huv⟩ := hna
  exact huv ((const_of_dif_eq_zero a hd u).trans (const_of_dif_eq_zero a hd v).symm)

end twist

end RestrictedAP.Obstruction
