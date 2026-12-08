module

public import RestrictedAP.Frozen.Definitions
public import Mathlib.Algebra.MvPolynomial.CommRing
public import RestrictedAPInverse.Frozen.UkInverseQuasipoly
public import RestrictedAPInverse.Frozen.U3InverseOdd

/-!
# Glue between the inverse theorems of `restrictedAP-inverse` and `HasInverseBound`

The inverse theorems of `restrictedAP-inverse` use their own copies of `ep`, `gowersCubeAvg` and
`gowersNorm`, with identical bodies. This file identifies them and turns the two theorems into the
hypotheses `hinv` of `restricted_kap_bound_quasipoly` and `restricted_four_ap_bound_polynomial`.
-/

public section

namespace RestrictedAP

theorem ep_eq_inverse (p : ℕ) (t : ZMod p) : ep p t = RestrictedAPInverse.ep p t := rfl

theorem gowersNorm_eq_inverse {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) :
    gowersNorm s f = RestrictedAPInverse.gowersNorm s f := rfl

/-- The quasipolynomial inverse theorem, in the form `HasInverseBound`. -/
theorem hasInverseBound_of_quasipoly (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) (hsp : s ≤ p) :
    ∃ A C₀ : ℝ, 1 ≤ A ∧ 0 < C₀ ∧
      HasInverseBound p s (fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) := by
  obtain ⟨C, A, hC, hA, H⟩ := RestrictedAPInverse.uk_inverse_quasipoly s p hs hsp
  refine ⟨A, C, hA, hC, ?_⟩
  intro m _ h hh t ht _ hlt
  obtain ⟨g, hg, hcorr⟩ := H m h hh t ht (by rw [gowersNorm_eq_inverse] at hlt; exact hlt.le)
  refine ⟨-g, by rw [MvPolynomial.totalDegree_neg]; exact hg, ?_⟩
  simpa [map_neg, ep_eq_inverse] using hcorr

/-- The polynomial `U^3` inverse theorem for odd primes, in the form `HasInverseBound`. -/
theorem hasInverseBound_three_of_u3 :
    ∃ c B₀ : ℝ, 0 < c ∧ 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      HasInverseBound p 3 (fun t => c * min t (1 / 2) ^ (B₀ * (p : ℝ) ^ 3)) := by
  obtain ⟨c, C, hc, hC, H⟩ := RestrictedAPInverse.u3_inverse_odd
  refine ⟨c, C, hc, hC, ?_⟩
  intro p _ hp2 m _ h hh t ht _ hlt
  have hη : min t (1 / 2) ≤ gowersNorm 3 h := by
    exact (min_le_left _ _).trans hlt.le
  obtain ⟨φ, hφ, hcorr⟩ := H p hp2 m h hh (min t (1 / 2)) (lt_min ht (by norm_num))
    (min_le_right _ _) (by rw [← gowersNorm_eq_inverse]; exact hη)
  refine ⟨φ, by simpa using hφ, ?_⟩
  simpa [ep_eq_inverse] using hcorr

/-- Plugs into `hinv` of `restricted_kap_bound_quasipoly`. -/
theorem hinv_kap (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k) (hkp : k ≤ p) :
    ∃ A C₀ : ℝ, 1 ≤ A ∧
      HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A)) := by
  obtain ⟨A, C₀, hA, _, H⟩ := hasInverseBound_of_quasipoly p (k - 1) (by omega) (by omega)
  exact ⟨A, C₀, hA, H⟩

/-- Plugs into `hinv` of `restricted_four_ap_bound_polynomial`, with `c := c`, `B := B₀ * p ^ 3`. -/
theorem hinv_four :
    ∃ c B₀ : ℝ, 0 < c ∧ 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p →
      HasInverseBound p 3 fun t => c * min t (1 / 2) ^ (B₀ * (p : ℝ) ^ 3) := by
  obtain ⟨c, B₀, hc, hB, H⟩ := hasInverseBound_three_of_u3
  exact ⟨c, B₀, hc, hB, fun p _ hp => H p (by omega)⟩

end RestrictedAP
