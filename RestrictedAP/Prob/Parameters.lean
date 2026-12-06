module

public import RestrictedAP.Frozen.Definitions
public import RestrictedAP.Prob.Mixture

/-!
# Parameter facts (eq:parameters)
-/

@[expose] public section

namespace RestrictedAP

/-- `q_p ≤ 1`. -/
theorem qP_le_one (p : ℕ) : qP p ≤ 1 := by
  unfold qP; exact Real.sin_sq_le_one _

/-- `0 < q_p` for `p ≥ 2`. -/
theorem qP_pos {p : ℕ} (hp : 2 ≤ p) : 0 < qP p := by
  unfold qP
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < Real.pi / p := by positivity
  have h1 : Real.pi / p < Real.pi := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have := Real.sin_pos_of_pos_of_lt_pi h0 h1
  positivity

/-- `q_p < 1` for `p ≥ 3`. -/
theorem qP_lt_one {p : ℕ} (hp : 3 ≤ p) : qP p < 1 := by
  unfold qP
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < Real.pi / p := by positivity
  have h1 : Real.pi / p < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos (Real.pi / p) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p), mul_pos hc hc]

/-- `0 < θ_{p,k} < 1` for `k ≥ 3`, `p ≥ 2` (in particular for `3 ≤ k ≤ p`, `p` prime). -/
theorem thetaPK_mem_Ioo {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    0 < thetaPK p k ∧ thetaPK p k < 1 := by
  unfold thetaPK
  have hq0 := qP_pos hp
  have hq1 := qP_le_one p
  have hpow0 : 0 < qP p ^ (k - 1) := pow_pos hq0 _
  have hpow1 : qP p ^ (k - 1) ≤ 1 := pow_le_one₀ hq0.le hq1
  have ht0 := tauK_pos hk
  have ht1 := tauK_lt_one hk
  exact ⟨mul_pos ht0 hpow0, by nlinarith⟩

end RestrictedAP
