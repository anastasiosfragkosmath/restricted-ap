module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Fourier.U2
public import RestrictedAPInverse.Basic.GowersNorm
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The `k = 1` and `k = 2` bridges of the root theorem
`root_k1` and `root_k2` state the conclusion of the frozen root `RestrictedAPInverse.uk_inverse_quasipoly`
(`RestrictedAPInverse/Frozen/UkInverseQuasipoly.lean`) for `k = 1` and `k = 2`, with the body copied and `k` fixed.
The root assembly uses them for `k ≤ 2`, the [GM] §12.3 deduction covering `3 ≤ k ≤ p`.

* `k = 1`: `‖f‖_{U¹} = |𝔼 f|` and the constant polynomial `0`; the bound `exp(-log(2/c)) = c/2 ≤ c`.
* `k = 2`: the `U²` Fourier identity (`exists_norm_fourierCoeff_gt`) gives `ξ` with `|f̂(ξ)| > (c/2)²`; the linear phase
  `g = -ξ · X` has `|𝔼 f e_p(g)| = |f̂(ξ)|`, and `exp(-2 log(2/c)) = (c/2)²`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse
namespace GM

lemma cubeProd_zero {G : Type*} [AddCommGroup G] (f : G → ℂ) (h : Fin 0 → G) (x : G) :
    cubeProd 0 f h x = f x := by
  simp [cubeProd]

/-- `‖f‖_{U¹} = |𝔼 f|`. -/
lemma gowersNorm_one_eq {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    gowersNorm 1 f = ‖𝔼 x, f x‖ := by
  obtain ⟨h0, h1⟩ := gowersCubeAvg_eq_ofReal 1 le_rfl f
  have h2 := gowersCubeAvg_succ 0 f
  rw [h1] at h2
  simp only [cubeProd_zero] at h2
  have h3 : gowersNorm 1 f ^ 2 = ‖𝔼 x, f x‖ ^ 2 := by
    have := Complex.ofReal_injective h2
    simpa using this
  exact (pow_left_inj₀ h0 (norm_nonneg _) (by norm_num)).1 h3

/-- The root theorem's conclusion for `k = 1` (copied with `k := 1`). -/
theorem root_k1 :
    ∀ (p : ℕ) [Fact p.Prime], 1 ≤ 1 → 1 ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm 1 f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ 1 - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ := by
  intro p _ _ _
  refine ⟨1, 1, one_pos, le_rfl, ?_⟩
  intro n f _ c hc hcn
  refine ⟨0, by simp, ?_⟩
  have hexp : Real.exp (-(1 * Real.log (2 / c) ^ (1 : ℝ))) = c / 2 := by
    rw [Real.rpow_one, one_mul, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [hexp]
  have : ‖𝔼 x, f x * ep p (MvPolynomial.eval x (0 : MvPolynomial (Fin n) (ZMod p)))‖ = gowersNorm 1 f := by
    rw [gowersNorm_one_eq]
    simp [ep_zero]
  rw [this]
  linarith

lemma eval_linearPhase {p : ℕ} {n : ℕ} (ξ x : Fin n → ZMod p) :
    MvPolynomial.eval x (∑ i, MvPolynomial.C (-ξ i) * MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) =
      -(ξ ⬝ᵥ x) := by
  simp [dotProduct, Finset.sum_neg_distrib]

lemma totalDegree_linearPhase {p : ℕ} [Fact p.Prime] {n : ℕ} (ξ : Fin n → ZMod p) :
    (∑ i, MvPolynomial.C (-ξ i) * MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

/-- The root theorem's conclusion for `k = 2` (copied with `k := 2`). -/
theorem root_k2 :
    ∀ (p : ℕ) [Fact p.Prime], 1 ≤ 2 → 2 ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm 2 f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ 2 - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ := by
  intro p _ _ _
  refine ⟨2, 1, two_pos, le_rfl, ?_⟩
  intro n f hf c hc hcn
  obtain ⟨ξ, hξ⟩ := exists_norm_fourierCoeff_gt p f hf (t := c / 2) (by positivity) (by linarith)
  refine ⟨∑ i, MvPolynomial.C (-ξ i) * MvPolynomial.X i, totalDegree_linearPhase ξ, ?_⟩
  have hexp : Real.exp (-(2 * Real.log (2 / c) ^ (1 : ℝ))) = (c / 2) ^ 2 := by
    rw [Real.rpow_one, Real.exp_neg, show 2 * Real.log (2 / c) = Real.log ((2 / c) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    field_simp
  rw [hexp]
  have : 𝔼 x, f x * ep p (MvPolynomial.eval x
      (∑ i, MvPolynomial.C (-ξ i) * MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p))) =
        fourierCoeff p f ξ := by
    simp only [eval_linearPhase]
    rfl
  rw [this]
  exact hξ.le

end GM
end RestrictedAPInverse
