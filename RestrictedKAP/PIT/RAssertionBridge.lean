module

public import RestrictedKAP.PIT.Interpolation
public import RestrictedKAP.PIT.CommonFactors

@[expose] public noncomputable section

open scoped ENNReal

namespace RestrictedKAP.PIT.Bridge

open RestrictedKAP.PIT

variable {p : ℕ} [Fact p.Prime] {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]

/-- Real-valued random subspace from a PMF. -/
def toRS (μ : PMF (Submodule (ZMod p) Λ)) : CommonFactors.RandomSubspace p Λ :=
  haveI : Finite (Submodule (ZMod p) Λ) := inferInstance
  haveI := Fintype.ofFinite (Submodule (ZMod p) Λ)
  { weight := Finsupp.ofSupportFinite (fun K => (μ K).toReal) (Set.toFinite _)
    nonneg := fun K => by simp [Finsupp.ofSupportFinite_coe]
    sum_eq_one := by
      have h := μ.tsum_coe
      rw [tsum_fintype] at h
      have h2 : (∑ K, (μ K).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun K _ => (μ.apply_ne_top K)), h]; simp
      rw [Finsupp.sum]
      rw [← h2]
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro K _ hK
      simpa [Finsupp.ofSupportFinite_coe] using hK }

theorem toRS_weight (μ : PMF (Submodule (ZMod p) Λ)) (K) : (toRS μ).weight K = (μ K).toReal := by
  simp [toRS, Finsupp.ofSupportFinite_coe]

theorem toRS_supp (μ : PMF (Submodule (ZMod p) Λ)) : (toRS μ).supp = μ.support := by
  ext K
  simp [CommonFactors.RandomSubspace.supp, toRS_weight, PMF.mem_support_iff, ENNReal.toReal_eq_zero_iff,
    μ.apply_ne_top]

theorem toRS_prob (μ : PMF (Submodule (ZMod p) Λ)) (S : Set (Submodule (ZMod p) Λ)) :
    (toRS μ).prob S = (μ.toOuterMeasure S).toReal := by
  classical
  haveI := Fintype.ofFinite (Submodule (ZMod p) Λ)
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum
    (fun K _ => by by_cases h : K ∈ S <;> simp [h, μ.apply_ne_top])]
  unfold CommonFactors.RandomSubspace.prob
  have : ∀ K, (S.indicator μ K).toReal = if K ∈ S then (toRS μ).weight K else 0 := by
    intro K
    by_cases h : K ∈ S <;> simp [h, toRS_weight]
  simp_rw [this]
  rw [← Finset.sum_filter]
  refine Finset.sum_subset (fun K hK => ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    exact hK.2
  · intro K hK hK'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff] at hK hK'
    by_contra hne
    exact hK' ⟨hne, hK⟩

theorem prank_le_of_PRLE {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    {α : (∀ i, G i) → ZMod p} {r : ℕ} (h : RestrictedAPInverse.PartitionRankLE p α r) :
    prank p α ≤ r := by
  have h' : ∃ r, RestrictedAPInverse.PartitionRankLE p α r := ⟨r, h⟩
  unfold prank
  classical
  rw [dif_pos h']
  exact Nat.find_min' h' h

theorem rAssertion_bridge (p q : ℕ) [Fact p.Prime] :
    CommonFactors.RAssertion p q → RestrictedKAP.PIT.RAssertion p q := by
  rintro ⟨C, hC, h⟩
  refine ⟨⌈C⌉₊, fun G _ _ _ Λ _ _ _ T μ r hform hrank => ?_⟩
  have hpen : CommonFactors.IsTensorPencil p (fun a => T a) :=
    ⟨fun a b x => by simp only [map_add, LinearMap.add_apply, Pi.add_apply], hform⟩
  obtain ⟨m, J, φ, hm, hJ, hprob⟩ := h G Λ (fun a => T a) hpen (toRS μ) r (by
    rw [toRS_supp]; intro K hK a ha; exact prank_le_of_PRLE (hrank K hK a ha))
  set N := 1 + Module.finrank (ZMod p) Λ + r with hN
  have hCle : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hNc : ((N : ℕ) : ℝ) = 1 + (Module.finrank (ZMod p) Λ : ℝ) + r := by simp [hN]
  refine ⟨m, J, φ, ?_, hJ, ?_⟩
  · have : (m : ℝ) ≤ ((⌈C⌉₊ * N : ℕ) : ℝ) := by
      push_cast
      rw [hNc] at *
      exact hm.trans (mul_le_mul_of_nonneg_right hCle (by positivity))
    exact_mod_cast this
  · rw [toRS_prob] at hprob
    have hfin : μ.toOuterMeasure {K | ∀ a ∈ K, InIdealOf p J φ (T a)} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        classical
        rw [PMF.toOuterMeasure_apply]
        calc _ ≤ ∑' x, μ x := ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self _ _ x)
          _ = 1 := μ.tsum_coe)
    have hpos : (0 : ℝ) < p := by linarith
    have h1 : (p : ℝ) ^ (-((⌈C⌉₊ : ℝ) * N)) ≤ (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ) + r))) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1
      rw [← hNc]
      nlinarith
    have h2 := h1.trans hprob
    have h3 : (((p : ℝ≥0∞) ^ (⌈C⌉₊ * N))⁻¹) = ENNReal.ofReal ((p : ℝ) ^ (-((⌈C⌉₊ : ℝ) * N))) := by
      have : (((⌈C⌉₊ : ℝ) * N)) = ((⌈C⌉₊ * N : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg hpos.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hpos.le, ENNReal.ofReal_natCast]
    rw [h3, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (by simpa using h2)

end RestrictedKAP.PIT.Bridge
