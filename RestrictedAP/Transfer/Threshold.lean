module

public import RestrictedAP.Transfer.Defs
public import RestrictedAP.Prob.Parameters

/-!
# Proposition 5.1, Step 6: the size of the threshold

Lines 1564-1574: `B(α) ≤ C log (2/α)` with `C` depending only on `p`, `k`, `m₀` and not on `b(α)`.
-/

@[expose] public section

namespace RestrictedAP

/-- `B(α) ≤ C log(2/α)` for `0 < α ≤ 1`, with `C = C(p, k, m₀)` (lines 1421-1422, Step 6). -/
theorem incrThreshold_le {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (m₀ : ℕ) :
    ∃ C : ℝ, ∀ α : ℝ, 0 < α → α ≤ 1 →
      (incrThreshold p k m₀ α : ℝ) ≤ C * Real.log (2 / α) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hθ0, -⟩ := thetaPK_mem_Ioo hp2 hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hkpos : (0 : ℝ) < k := by linarith
  have hlk : 0 < Real.log k := Real.log_pos hk1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2k : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  set θ := thetaPK p k with hθ
  set Mr : ℝ := 2 ^ (k - 1) with hMr
  have hMr0 : 0 ≤ Mr := by positivity
  set c₁ : ℝ := 1 / Real.log 2 with hc₁
  set c₂ : ℝ := 2 * m₀ / θ / Real.log 2 with hc₂
  set c₃ : ℝ := k / Real.log k with hc₃
  set c₄ : ℝ := 8 / θ * (Real.log 4 / Real.log 2 + Mr * Real.log (2 * k) / Real.log 2 + Mr * k)
    with hc₄
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hc₄0 : 0 ≤ c₄ := by positivity
  refine ⟨c₁ + c₂ + c₃ + c₄ + c₁, ?_⟩
  intro α hα hα1
  set L := Real.log (2 / α) with hL
  have h2α : 2 ≤ 2 / α := by rw [le_div_iff₀ hα]; linarith
  have hlL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2α
  have hL0 : 0 ≤ L := hl2.le.trans hlL
  have hlogα : Real.log (1 / α) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hα]; norm_num
  have hlogα0 : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have hr : 1 ≤ L / Real.log 2 := (one_le_div hl2).2 hlL
  have hx : ∀ x : ℝ, 0 ≤ x → x ≤ x / Real.log 2 * L := by
    intro x hx0
    calc x = x / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ x / Real.log 2 * L := mul_le_mul_of_nonneg_left hlL (by positivity)
  have e1 : (1 : ℝ) ≤ c₁ * L := by rw [hc₁, one_div_mul_eq_div]; exact hr
  have e2 : 2 * (m₀ : ℝ) / θ ≤ c₂ * L := hx _ (by positivity)
  have e3 : (Real.log 2 + ((k : ℝ) - 1) * Real.log (1 / α)) / Real.log k ≤ c₃ * L := by
    rw [hc₃, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlk.le
    have := mul_le_mul_of_nonneg_left hlogα (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
    linarith
  have hlog4 : Real.log (4 / incrEps k α ^ (2 ^ (k - 1))) =
      Real.log 4 + Mr * (Real.log (2 * k) + k * Real.log (1 / α)) := by
    have hε : incrEps k α * ((2 * k) * (1 / α) ^ k) = 1 := by
      unfold incrEps; field_simp
      rw [one_div, inv_pow]; exact mul_inv_cancel₀ (by positivity)
    have hεpos : 0 < incrEps k α := by unfold incrEps; positivity
    have hprod : incrEps k α ^ (2 ^ (k - 1)) * (((2 * k) * (1 / α) ^ k) ^ (2 ^ (k - 1))) = 1 := by
      rw [← mul_pow, hε, one_pow]
    have h : 4 / incrEps k α ^ (2 ^ (k - 1)) = 4 * ((2 * k) * (1 / α) ^ k) ^ (2 ^ (k - 1)) := by
      rw [div_eq_iff (by positivity), mul_assoc, mul_comm (((2 * k) * (1 / α) ^ k) ^ _), hprod,
        mul_one]
    rw [h, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    simp [hMr]
  have e4 : 8 / θ * Real.log (4 / incrEps k α ^ (2 ^ (k - 1))) ≤ c₄ * L := by
    rw [hlog4, hc₄, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 := hx _ hl4
    have a2 := hx (Mr * Real.log (2 * k)) (by positivity)
    have a3 : Mr * (k * Real.log (1 / α)) ≤ Mr * k * L := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlogα (by positivity)
    have hexp : (Real.log 4 / Real.log 2 + Mr * Real.log (2 * k) / Real.log 2 + Mr * k) * L =
        Real.log 4 / Real.log 2 * L + Mr * Real.log (2 * k) / Real.log 2 * L + Mr * k * L := by
      ring
    have hexp2 : Real.log 4 + Mr * (Real.log (2 * k) + k * Real.log (1 / α)) =
        Real.log 4 + Mr * Real.log (2 * k) + Mr * (k * Real.log (1 / α)) := by ring
    rw [hexp, hexp2]
    linarith
  have hmax : max (max 1 (2 * (m₀ : ℝ) / θ))
      (max ((Real.log 2 + ((k : ℝ) - 1) * Real.log (1 / α)) / Real.log k)
        (8 / θ * Real.log (4 / incrEps k α ^ (2 ^ (k - 1))))) ≤ (c₁ + c₂ + c₃ + c₄) * L := by
    have p1 := mul_nonneg hc₁0 hL0
    have p2 := mul_nonneg hc₂0 hL0
    have p3 := mul_nonneg hc₃0 hL0
    have p4 := mul_nonneg hc₄0 hL0
    have hsum : (c₁ + c₂ + c₃ + c₄) * L = c₁ * L + c₂ * L + c₃ * L + c₄ * L := by ring
    rw [hsum]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  have hceil := Nat.ceil_lt_add_one (a := max (max 1 (2 * (m₀ : ℝ) / θ))
      (max ((Real.log 2 + ((k : ℝ) - 1) * Real.log (1 / α)) / Real.log k)
        (8 / θ * Real.log (4 / incrEps k α ^ (2 ^ (k - 1)))))) ((zero_le_one.trans (le_max_left _ _)).trans
        (le_max_left _ _))
  have hsum : (c₁ + c₂ + c₃ + c₄ + c₁) * L = (c₁ + c₂ + c₃ + c₄) * L + c₁ * L := by ring
  rw [hsum]
  unfold incrThreshold
  linarith

end RestrictedAP
