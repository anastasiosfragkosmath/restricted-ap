module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Toolbox: a logarithm inequality

Lemma 2.12 of the source (`lem:log-ineq`, lines 577-588): `log u ≤ (u^(K-1) - 1)/(K-1)` for
`u ≥ 1` and `K > 1`.
-/

public section

namespace RestrictedAP

/-- **Lemma 2.12.** For every real `u ≥ 1` and `K > 1`, `log u ≤ (u ^ (K - 1) - 1) / (K - 1)`. -/
theorem log_le_rpow_sub_one_div {u K : ℝ} (hu : 1 ≤ u) (hK : 1 < K) :
    Real.log u ≤ (u ^ (K - 1) - 1) / (K - 1) := by
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < K - 1 := by linarith
  rw [le_div_iff₀ hK0]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (K - 1))
  rw [Real.log_rpow hu0] at h
  linarith

end RestrictedAP
