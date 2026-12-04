module

public import RestrictedAP.Transfer.Increment
public import RestrictedAP.Transfer.Threshold
public import RestrictedAP.Iteration.Basic
public import RestrictedAP.Density.Basic

/-!
# Bridge from the density increment (Proposition 5.1) to the abstract iteration

For `p` prime, `3 ≤ k ≤ p`, the local cube conclusion, an inverse bound `I`, and a partition
hypothesis, the set `apAchievable p k` with threshold `incrThreshold`, increment `incrDelta I k`,
and `σ = min (incrSigma p k c₀ κ) (1/2)` satisfies `IterationHyp` (lines 1580-1612 of the source;
`σ` is decreased to be `< 1` as allowed at line 1583).
-/

public section

namespace RestrictedAP

lemma assembly_incrEps_pos {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα : 0 < α) : 0 < incrEps k α := by
  have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold incrEps; positivity

lemma assembly_incrEps_mono {k : ℕ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    incrEps k u ≤ incrEps k v := by
  unfold incrEps
  gcongr

lemma assembly_incrEps_le_one {k : ℕ} (hk : 3 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    incrEps k α ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  unfold incrEps
  rw [div_le_one (by positivity)]
  have : α ^ k ≤ 1 := pow_le_one₀ hα.le hα1
  linarith

lemma assembly_incrThreshold_ge_one (p k m₀ : ℕ) (α : ℝ) : (1 : ℝ) ≤ (incrThreshold p k m₀ α : ℝ) := by
  unfold incrThreshold
  exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_ceil _)

lemma assembly_incrThreshold_anti {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (m₀ : ℕ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) :
    (incrThreshold p k m₀ v : ℝ) ≤ (incrThreshold p k m₀ u : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hθ0, -⟩ := thetaPK_mem_Ioo hp2 hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlk : 0 < Real.log k := Real.log_pos hk1
  have hv : 0 < v := hu.trans_le huv
  have hεu := assembly_incrEps_pos hk hu
  have hεv := assembly_incrEps_pos hk hv
  have hεm := assembly_incrEps_mono (k := k) hu huv
  have h1 : Real.log (1 / v) ≤ Real.log (1 / u) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hu huv)
  have h2 : Real.log (4 / incrEps k v ^ (2 ^ (k - 1))) ≤
      Real.log (4 / incrEps k u ^ (2 ^ (k - 1))) := by
    apply Real.log_le_log (by positivity)
    gcongr
  have h3 : (Real.log 2 + (k - 1) * Real.log (1 / v)) / Real.log k ≤
      (Real.log 2 + (k - 1) * Real.log (1 / u)) / Real.log k := by
    gcongr
  have h4 : 8 / thetaPK p k * Real.log (4 / incrEps k v ^ (2 ^ (k - 1))) ≤
      8 / thetaPK p k * Real.log (4 / incrEps k u ^ (2 ^ (k - 1))) := by
    gcongr
  unfold incrThreshold
  exact_mod_cast Nat.ceil_mono (max_le_max le_rfl (max_le_max h3 h4))

lemma assembly_incrDelta_pos {k : ℕ} (hk : 3 ≤ k) {I : ℝ → ℝ}
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    0 < incrDelta I k α := by
  have hε := assembly_incrEps_pos hk hα
  have hε1 := assembly_incrEps_le_one hk hα hα1
  have : 0 < I (incrEps k α / 2) := hIpos _ ⟨by positivity, by linarith⟩
  unfold incrDelta incrB
  positivity

lemma assembly_incrDelta_mono {k : ℕ} (hk : 3 ≤ k) {I : ℝ → ℝ} (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hv1 : v ≤ 1) : incrDelta I k u ≤ incrDelta I k v := by
  have hv : 0 < v := hu.trans_le huv
  have hεu := assembly_incrEps_pos hk hu
  have hεv := assembly_incrEps_pos hk hv
  have hεm := assembly_incrEps_mono (k := k) hu huv
  have hεv1 := assembly_incrEps_le_one hk hv hv1
  have hIu : 0 < I (incrEps k u / 2) := hIpos _ ⟨by positivity, by linarith⟩
  have hIm : I (incrEps k u / 2) ≤ I (incrEps k v / 2) :=
    hImono ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
  unfold incrDelta incrB
  gcongr

/-- **Bridge** (Proposition 5.1 gives the abstract iteration hypotheses). -/
theorem iterationHyp_of_increment {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p)
    (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p k κ c₀ m₀) :
    IterationHyp (apAchievable p k) (fun α => (incrThreshold p k m₀ α : ℝ)) (incrDelta I k)
      (min (incrSigma p k c₀ κ) (1 / 2)) κ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hθ0, -⟩ := thetaPK_mem_Ioo hp2 hk
  have hσ : 0 < incrSigma p k c₀ κ := by
    unfold incrSigma; positivity
  refine ⟨lt_min hσ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), hκ0, hκ1,
    fun q hq => (apAchievable_mem_Icc hq).2, ?_, ?_, ?_⟩
  · rintro ⟨m, β⟩ hq hβ hB
    change ∃ A : Finset (Fin m → ZMod p), IsRestrictedAPFree p k m A ∧
      β = A.card / (p : ℝ) ^ m at hq
    obtain ⟨A, hA, hβdef⟩ := hq
    simp only at hB
    subst hβdef
    obtain ⟨h, a, v, -, h2, h3, h4⟩ := density_increment_of_localCube_free hk hkp hLC hI hImono
      hIpos hIle hκ0 hκ1 hc₀ hpart A hA hβ (by exact_mod_cast hB)
    refine ⟨(h, ((Finset.univ.filter fun t => affineCombMap a v t ∈ A).card : ℝ) / p ^ h),
      ⟨_, h4, rfl⟩, ?_, h3⟩
    calc _ ≤ incrSigma p k c₀ κ * (m : ℝ) ^ κ := by
          gcongr
          exact min_le_left _ _
      _ ≤ _ := h2
  · intro u v hu huv hv1
    exact ⟨assembly_incrDelta_mono hk hImono hIpos hu huv hv1, assembly_incrThreshold_anti hk m₀ hu huv⟩
  · intro u hu hu1
    exact ⟨assembly_incrDelta_pos hk hIpos hu hu1, assembly_incrThreshold_ge_one p k m₀ u⟩

end RestrictedAP
