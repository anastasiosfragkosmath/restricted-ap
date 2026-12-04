module

public import RestrictedAP.Assembly.Regimes
public import RestrictedAP.Assembly.PartitionGlue
public import RestrictedAP.InverseGlue.Basic
public import RestrictedAP.InverseGlue.Concrete
public import RestrictedAP.InverseGlue.Increment
public import RestrictedAP.InverseGlue.IncrementQuasi
public import RestrictedAP.InverseGlue.IncrementTower
public import RestrictedAP.Fourier.U2
public import RestrictedAP.Frozen.HasInverseBound
public import RestrictedAP.Frozen.RestrictedAPDensity

/-!
# The four main bounds, conditional on the local cube conclusion

Each theorem has the binders and conclusion of the corresponding frozen theorem plus the
hypothesis `hLC : LocalCubeConclusion p k`.
-/

public section

open Filter Topology

namespace RestrictedAP

/-- Theorem 1.1 (three-term bound), conditional on the local cube conclusion. -/
theorem restricted_three_ap_bound_of_localCube (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (hLC : LocalCubeConclusion p 3) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) := by
  obtain ⟨h1, h2, h3, h4⟩ := (hasInverseBound_two (p := p)).normalize sq_monotoneOn_Ioc sq_pos_Ioc
  obtain ⟨c, hc, hΔ⟩ := incrDelta_sq_lower
  have hpart := partitionHyp_of_partition p 3 le_rfl
  have hκ : (1 / (((3 : ℕ) - 2).factorial : ℝ)) = 1 := kappa_eq_one_of_three
  rw [hκ] at hpart
  exact restrictedAPDensity_three_le_of_delta hp hLC h1 h2 h3 h4
    (partitionConst_pos p _ (by norm_num)) hpart hc (fun α hα => by exact_mod_cast hΔ α hα)

/-- Theorem 1.2 (quasipolynomial), conditional on the local cube conclusion. -/
theorem restricted_kap_bound_quasipoly_of_localCube (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (A C₀ : ℝ) (hA : 1 ≤ A)
    (hinv : HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A)))
    (hLC : LocalCubeConclusion p k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv.normalize (quasiInverse_monotoneOn (by omega) hA hinv)
    (quasiInverse_pos C₀ A)
  obtain ⟨C₂, hΔ⟩ := incrDelta_quasi_lower (k := k) (by omega) (A := A) (C₀ := C₀) hA
  exact restrictedAPDensity_le_exp_of_kappa_lt_one (by omega) hkp hLC h1 h2 h3 h4
    (partitionExponent_pos_le_one k).1 (kappa_lt_one hk)
    (partitionConst_pos p _ (by omega)) (partitionHyp_of_partition p k (by omega)) hA hΔ

/-- Sharper four-term bound, conditional on the local cube conclusion. -/
theorem restricted_four_ap_bound_polynomial_of_localCube (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p)
    (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hinv : HasInverseBound p 3 fun t => c * min t (1 / 2) ^ B)
    (hLC : LocalCubeConclusion p 4) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) := by
  have hB1 : 1 ≤ B := one_le_of_hasInverseBound_powMin (by norm_num) hc hinv
  obtain ⟨h1, h2, h3, h4⟩ := hinv.normalize (powMin_monotoneOn hc hB) (powMin_pos hc B)
  obtain ⟨c', hc', hΔ⟩ := incrDelta_powMin_lower (k := 4) (by norm_num) hc hB1
  have e : ((4 : ℕ) : ℝ) * (((2 ^ (4 - 1) : ℕ) : ℝ) + B) = 4 * (8 + B) := by norm_num
  rw [e] at hΔ
  have hk4 : 4 ≤ 4 := le_rfl
  exact restrictedAPDensity_four_le_of_delta hp hLC h1 h2 h3 h4
    (partitionExponent_pos_le_one 4).1 (kappa_lt_one hk4)
    (partitionConst_pos p _ (by norm_num)) (partitionHyp_of_partition p 4 (by norm_num)) hc' hB hΔ

/-- Fixed-height tower bound, conditional on the local cube conclusion. -/
theorem restricted_kap_bound_tower_of_localCube (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (h : ℕ) (hh : 1 ≤ h) (C₀ : ℝ)
    (hinv : HasInverseBound p (k - 1) fun t => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹)
    (hLC : LocalCubeConclusion p k) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv.normalize (towerInverse_monotoneOn hh C₀)
    (towerInverse_pos hh C₀)
  obtain ⟨C₂, hΔ⟩ := incrDelta_tower_lower (k := k) (h := h) (by omega) hh C₀
  exact restrictedAPDensity_le_iterate_log_of_kappa_lt_one (by omega) hkp hLC h1 h2 h3 h4
    (partitionExponent_pos_le_one k).1 (kappa_lt_one hk)
    (partitionConst_pos p _ (by omega)) (partitionHyp_of_partition p k (by omega)) hh hΔ

end RestrictedAP
