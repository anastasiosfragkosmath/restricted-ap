module

public import RestrictedAP.Assembly.Bridge
public import RestrictedAP.Conversion.Polynomial
public import RestrictedAP.Conversion.Quasipolynomial
public import RestrictedAP.Conversion.Tower
public import RestrictedAP.Frozen.RestrictedAPDensity

/-!
# Assembly of the main bounds as generic conditional lemmas

Proofs of Theorems 1.1, 1.2 and Remark 7.2 (source lines 2146-2211), conditional on the local cube
conclusion `hLC`, an inverse bound `I`, a partition hypothesis and a lower bound on
`incrDelta I k`.  Each lemma has the shape of the corresponding frozen theorem.
-/

public section

open Filter

namespace RestrictedAP

/-- `κ = 1/(k-2)! < 1` for `k ≥ 4`. -/
theorem kappa_lt_one {k : ℕ} (hk : 4 ≤ k) : 1 / ((k - 2).factorial : ℝ) < 1 := by
  have h : 2 ≤ (k - 2).factorial :=
    le_trans (by omega) (Nat.self_le_factorial (k - 2))
  have h2 : (2 : ℝ) ≤ ((k - 2).factorial : ℝ) := by exact_mod_cast h
  rw [div_lt_one (by linarith)]
  linarith

/-- `κ = 1/(k-2)! = 1` for `k = 3`. -/
theorem kappa_eq_one_of_three : 1 / (((3 : ℕ) - 2).factorial : ℝ) = 1 := by
  norm_num

/-- The threshold is `O(log (2/α))` (Proposition 5.1 threshold, in the form needed by the
conversion lemmas). -/
theorem exists_threshold_bound {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (m₀ : ℕ) :
    ∃ C₁ : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      (fun α => (incrThreshold p k m₀ α : ℝ)) u ≤ C₁ * Real.log (2 / u) :=
  incrThreshold_le hk m₀

/-- Regime `κ = 1`, polynomial `Δ ≥ c α^K` (Theorem 1.1 shape). -/
theorem restrictedAPDensity_le_log_pow_of_kappa_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {c₀ : ℝ} {m₀ : ℕ} (hc₀ : 0 < c₀) (hpart : PartitionHyp p k 1 c₀ m₀)
    {c K : ℝ} (hc : 0 < c) (hK : 1 < K)
    (hΔ : ∀ α ∈ Set.Ioc (0 : ℝ) 1, c * α ^ K ≤ incrDelta I k α) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p k n ≤ C * Real.log n ^ (-(1 / (K - 1))) := by
  have h := iterationHyp_of_increment hk hkp hLC hI hImono hIpos hIle one_pos le_rfl hc₀ hpart
  obtain ⟨C₁, hB⟩ := exists_threshold_bound (p := p) hk m₀
  obtain ⟨C, hC⟩ := polynomial_density_bound_of_kappa_eq_one h rfl hc hK
    (fun u hu hu1 => hΔ u ⟨hu, hu1⟩) hB
  exact ⟨C, fun n hn => hC n _ (restrictedAPDensity_mem_apAchievable p k n (by omega))
    (restrictedAPDensity_pos p k n (by omega)) hn⟩

/-- Theorem 1.1 shape: `k = 3`, `Δ ≥ c α^18`, giving `(log n)^(-1/17)`. -/
theorem restrictedAPDensity_three_le_of_delta {p : ℕ} [Fact p.Prime] (hkp : 3 ≤ p)
    (hLC : LocalCubeConclusion p 3)
    {I : ℝ → ℝ} (hI : HasInverseBound p (3 - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {c₀ : ℝ} {m₀ : ℕ} (hc₀ : 0 < c₀) (hpart : PartitionHyp p 3 1 c₀ m₀)
    {c : ℝ} (hc : 0 < c)
    (hΔ : ∀ α ∈ Set.Ioc (0 : ℝ) 1, c * α ^ (18 : ℝ) ≤ incrDelta I 3 α) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) := by
  obtain ⟨C, hC⟩ := restrictedAPDensity_le_log_pow_of_kappa_one (le_refl 3) hkp hLC hI hImono
    hIpos hIle hc₀ hpart hc (K := 18) (by norm_num) hΔ
  refine ⟨C, fun n hn => ?_⟩
  have e : -(1 / ((18 : ℝ) - 1)) = -(1 : ℝ) / 17 := by norm_num
  rw [e] at hC
  exact hC n hn

/-- Regime `κ < 1`, polynomial `Δ ≥ c α^K`. -/
theorem restrictedAPDensity_le_loglog_pow_of_kappa_lt_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p k κ c₀ m₀)
    {c K : ℝ} (hc : 0 < c) (hK : 1 < K)
    (hΔ : ∀ α ∈ Set.Ioc (0 : ℝ) 1, c * α ^ K ≤ incrDelta I k α) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * Real.log (Real.log n) ^ (-(1 / (K - 1))) := by
  have h := iterationHyp_of_increment hk hkp hLC hI hImono hIpos hIle hκ0 hκ1.le hc₀ hpart
  obtain ⟨C₁, hB⟩ := exists_threshold_bound (p := p) hk m₀
  obtain ⟨C, hC⟩ := polynomial_density_bound_of_kappa_lt_one h hκ1 hc hK
    (fun u hu hu1 => hΔ u ⟨hu, hu1⟩) hB
  refine ⟨C, (eventually_ge_atTop 3).mono fun n hn => ?_⟩
  exact hC n _ (restrictedAPDensity_mem_apAchievable p k n (by omega))
    (restrictedAPDensity_pos p k n (by omega)) hn

/-- Sharper four-term bound shape: `k = 4`, `Δ ≥ c α^(4 (8 + B))`, giving
`(log log n)^(-1/(31 + 4B))`. -/
theorem restrictedAPDensity_four_le_of_delta {p : ℕ} [Fact p.Prime] (hkp : 4 ≤ p)
    (hLC : LocalCubeConclusion p 4)
    {I : ℝ → ℝ} (hI : HasInverseBound p (4 - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p 4 κ c₀ m₀)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hΔ : ∀ α ∈ Set.Ioc (0 : ℝ) 1, c * α ^ (4 * (8 + B)) ≤ incrDelta I 4 α) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) := by
  obtain ⟨C, hC⟩ := restrictedAPDensity_le_loglog_pow_of_kappa_lt_one (by norm_num : 3 ≤ 4)
    hkp hLC hI hImono hIpos hIle hκ0 hκ1 hc₀ hpart hc (K := 4 * (8 + B)) (by linarith) hΔ
  refine ⟨C, hC.mono fun n hn => ?_⟩
  have e : -(1 / (4 * (8 + B) - 1)) = -1 / (31 + 4 * B) := by
    have : 4 * (8 + B) - 1 = 31 + 4 * B := by ring
    rw [this, neg_div]
  rw [e] at hn
  exact hn

/-- Regime `κ < 1`, quasipolynomial `Δ ≥ exp (-(C₂ (log (2/α))^A))`. -/
theorem restrictedAPDensity_le_exp_of_kappa_lt_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p k κ c₀ m₀)
    {A C₂ : ℝ} (hA : 1 ≤ A)
    (hΔ : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      Real.exp (-(C₂ * Real.log (2 / α) ^ A)) ≤ incrDelta I k α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) := by
  have h := iterationHyp_of_increment hk hkp hLC hI hImono hIpos hIle hκ0 hκ1.le hc₀ hpart
  obtain ⟨C₁, hB⟩ := exists_threshold_bound (p := p) hk m₀
  obtain ⟨C, c, hC, hc, hev⟩ := quasipolynomial_density_bound_of_kappa_lt_one h hκ1 hA
    (fun u hu hu1 => hΔ u ⟨hu, hu1⟩) hB
  refine ⟨C, c, hC, hc, hev.mono fun n hn => ?_⟩
  exact hn _ (restrictedAPDensity_mem_apAchievable p k n (by omega))
    (restrictedAPDensity_pos p k n (by omega))

/-- Regime `κ < 1`, fixed-height tower `Δ ≥ (exp^[h] (C₂ α^(-C₂)))⁻¹`. -/
theorem restrictedAPDensity_le_iterate_log_of_kappa_lt_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p k κ c₀ m₀)
    {h : ℕ} (hh : 1 ≤ h) {C₂ : ℝ}
    (hΔ : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      (Real.exp^[h] (C₂ * α ^ (-C₂)))⁻¹ ≤ incrDelta I k α) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) := by
  have hIt := iterationHyp_of_increment hk hkp hLC hI hImono hIpos hIle hκ0 hκ1.le hc₀ hpart
  obtain ⟨C₁, hB⟩ := exists_threshold_bound (p := p) hk m₀
  obtain ⟨C, c, -, hc, hev⟩ := tower_density_bound_of_kappa_lt_one hIt hκ1 hh
    (fun u hu hu1 => hΔ u ⟨hu, hu1⟩) hB
  refine ⟨C, c, hc, hev.mono fun n hn => ?_⟩
  exact hn _ (restrictedAPDensity_mem_apAchievable p k n (by omega))
    (restrictedAPDensity_pos p k n (by omega))

end RestrictedAP
