module

public import RestrictedKAP.Bounds.Polynomial
public import RestrictedKAP.PIT.Main

/-!
# Theorem 1.2 of the revision, unconditional, for `4 ≤ k ≤ p`

[PIT26, Theorem 1.1] at order `s = k - 1` gives a polynomial inverse bound
`I(t) = c min(t, 1/2)^{C_{p,k-1}}` (the revision uses `min(c,1) t^{C}`; both are at most
`c t^C`). Then `restricted_kap_bound_polynomial` gives
`r_{p,k}(n) ≤ C (log log n)^{-1/(K_{p,k}-1)}`, `K_{p,k} = k (2^{k-1} + C_{p,k-1})`.

For `k = 4` the inverse input is the case `s = 3`, i.e. GGMT, proved in the base. For
`5 ≤ k ≤ p` it is the new input.
-/

@[expose] public section

open Filter Topology

namespace RestrictedKAP

open RestrictedAP

/-- [PIT26, Theorem 1.1] as a `HasInverseBound` hypothesis (the glue of Section 7 of the
revision: "Hence `I_{p,k-1}(t) = …` is an inverse bound for `U^{k-1}`"). -/
theorem hasInverseBound_of_inverseHolds {p s : ℕ} [Fact p.Prime] {c C : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (h : PIT.InverseHolds p s c C) :
    HasInverseBound p s fun t => c * min t (1 / 2) ^ C := by
  intro m _ f hf t ht _ hlt
  obtain ⟨P, hP, hcorr⟩ := h m f hf t ht (by assumption) hlt.le
  refine ⟨P, hP, le_trans ?_ hcorr⟩
  have hmin : 0 ≤ min t (1 / 2) := le_min ht.le (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmin (min_le_left _ _) hC) hc.le

-- `restricted_kap_bound_polynomial_unconditional` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end RestrictedKAP
