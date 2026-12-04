module

public import RestrictedAP.InverseGlue.Increment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The increment lower bound for the quasipolynomial inverse bound (Prop 6.5)

Lines 1843-1853: with `ε = α^k/(2k)`, `log(4/ε) ≤ C_k log(2/α)`, so
`Δ(α)⁻¹ ≤ exp(C (log (2/α))^A)` for `A ≥ 1`.
-/

public section

namespace RestrictedAP

lemma const_le_lin {a L u : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hu : L ≤ u) : a ≤ a / L * u :=
  calc a = a / L * L := by field_simp
    _ ≤ a / L * u := by gcongr

lemma const_le_rpow {a L u A : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hu : L ≤ u) (hA : 0 ≤ A) :
    a ≤ a / L ^ A * u ^ A := by
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  calc a = a / L ^ A * L ^ A := by field_simp
    _ ≤ a / L ^ A * u ^ A := by gcongr

lemma lin_le_rpow {L u A : ℝ} (hL : 0 < L) (hu : L ≤ u) (hA : 1 ≤ A) :
    u ≤ 1 / L ^ (A - 1) * u ^ A := by
  have hu0 : 0 < u := hL.trans_le hu
  have hδ : 0 < L ^ (A - 1) := Real.rpow_pos_of_pos hL _
  have h1 : u ^ A = u ^ (A - 1) * u := by
    rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
  have h2 : L ^ (A - 1) ≤ u ^ (A - 1) := Real.rpow_le_rpow hL.le hu (by linarith)
  rw [h1]
  calc u = 1 / L ^ (A - 1) * (L ^ (A - 1) * u) := by field_simp
    _ ≤ 1 / L ^ (A - 1) * (u ^ (A - 1) * u) := by gcongr

lemma incrEps_ge_exp {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    Real.exp (-((k : ℝ) * Real.log (2 / α) + Real.log (2 * k))) ≤ incrEps k α := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.exp (-((k : ℝ) * Real.log (2 / α))) ≤ α ^ k := by
    have : Real.exp (-((k : ℝ) * Real.log (2 / α))) = (α / 2) ^ k := by
      rw [show -((k : ℝ) * Real.log (2 / α)) = k * (-Real.log (2 / α)) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [this]
    gcongr
    linarith
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (2 * k)), Real.exp_log (by positivity)]
  unfold incrEps
  rw [div_eq_mul_inv (α ^ k)]
  gcongr

/-- Core of Prop 6.5 for `C₀ ≥ 0`. -/
theorem incrDelta_quasi_core {k : ℕ} (hk : 1 ≤ k) {A C₀ : ℝ} (hA : 1 ≤ A) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, ∀ α ∈ Set.Ioc (0 : ℝ) 1, Real.exp (-(C * Real.log (2 / α) ^ A)) ≤
      incrDelta (fun t => min (Real.exp (-(C₀ * Real.log (2 / t) ^ A))) t) k α := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L2 := Real.log 2 with hL2def
  set M : ℕ := 2 ^ (k - 1) with hM
  have hlog2k : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  set κ1 : ℝ := k + Real.log (2 * k) / L2 with hκ1
  set κ2 : ℝ := Real.log 4 / L2 + κ1 with hκ2
  have hκ1p : 0 ≤ κ1 := by positivity
  have hκ2p : 0 ≤ κ2 := by positivity
  refine ⟨(Real.log 8 / L2 ^ A + ((M : ℝ) * κ1 + κ2) * (1 / L2 ^ (A - 1))) + C₀ * κ2 ^ A, ?_⟩
  intro α ⟨hα0, hα1⟩
  have he0 : 0 < incrEps k α := incrEps_pos hk hα0
  have he1 : incrEps k α ≤ 1 / 2 := incrEps_le_half hk hα0 hα1
  have heX := incrEps_ge_exp hk hα0
  set u := Real.log (2 / α) with hu
  have huL : L2 ≤ u := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα0]; linarith)
  have hu0 : 0 < u := hL2.trans_le huL
  generalize he : incrEps k α = e at he0 he1 heX
  have hdelta : incrDelta (fun t => min (Real.exp (-(C₀ * Real.log (2 / t) ^ A))) t) k α =
      e ^ M * min (Real.exp (-(C₀ * Real.log (2 / (e / 2)) ^ A))) (e / 2) / 8 := by
    unfold incrDelta incrB; rw [he]
  set X : ℝ := k * u + Real.log (2 * k) with hX
  have hX0 : 0 ≤ X := by positivity
  set Y : ℝ := Real.log 4 + X with hY
  have hY0 : 0 ≤ Y := by positivity
  -- bounds in terms of `u`
  have hXu : X ≤ κ1 * u := by
    have := const_le_lin hlog2k hL2 huL
    calc X = k * u + Real.log (2 * k) := rfl
      _ ≤ k * u + Real.log (2 * k) / L2 * u := by linarith
      _ = κ1 * u := by rw [hκ1]; ring
  have hYu : Y ≤ κ2 * u := by
    have := const_le_lin hlog4 hL2 huL
    calc Y = Real.log 4 + X := rfl
      _ ≤ Real.log 4 / L2 * u + κ1 * u := by linarith
      _ = κ2 * u := by rw [hκ2]; ring
  have hYA : Y ^ A ≤ κ2 ^ A * u ^ A := by
    calc Y ^ A ≤ (κ2 * u) ^ A := Real.rpow_le_rpow hY0 hYu (by linarith)
      _ = κ2 ^ A * u ^ A := Real.mul_rpow hκ2p hu0.le
  have hu1 := lin_le_rpow hL2 huL hA
  have h8 := const_le_rpow hlog8 hL2 huL (by linarith : 0 ≤ A)
  -- the first factor
  have hP1 : Real.exp (-((M : ℝ) * X + Real.log 8)) ≤ e ^ M / 8 := by
    have : Real.exp (-((M : ℝ) * X + Real.log 8)) = Real.exp (-X) ^ M * 8⁻¹ := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 8), Real.exp_log (by norm_num),
        show -((M : ℝ) * X) = M * (-X) by ring, Real.exp_nat_mul]
    rw [this, div_eq_mul_inv]
    gcongr
  -- the second factor
  have hlg : Real.log (2 / (e / 2)) ≤ Y := by
    have h1 : 1 ≤ Real.exp X * e := by
      calc (1 : ℝ) = Real.exp X * Real.exp (-X) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp X * e := by gcongr
    have h2 : 2 / (e / 2) ≤ 4 * Real.exp X := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Real.log (2 / (e / 2)) ≤ Real.log (4 * Real.exp X) :=
          Real.log_le_log (by positivity) h2
      _ = Y := by rw [Real.log_mul (by norm_num) (Real.exp_pos X).ne', Real.log_exp]
  have hlg0 : 0 ≤ Real.log (2 / (e / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hP2 : Real.exp (-(C₀ * Y ^ A + Y)) ≤
      min (Real.exp (-(C₀ * Real.log (2 / (e / 2)) ^ A))) (e / 2) := by
    apply le_min
    · apply Real.exp_le_exp.mpr
      have := Real.rpow_le_rpow hlg0 hlg (by linarith : 0 ≤ A)
      nlinarith
    · have h3 : Real.exp (-(C₀ * Y ^ A + Y)) ≤ Real.exp (-Y) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ C₀ * Y ^ A := mul_nonneg hC₀ (Real.rpow_nonneg hY0 A)
        linarith
      have h4 : Real.exp (-Y) = 4⁻¹ * Real.exp (-X) := by
        rw [hY, neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num)]
      have h5 : 0 < Real.exp (-X) := Real.exp_pos _
      linarith
  have hfin : (M : ℝ) * X + Real.log 8 + (C₀ * Y ^ A + Y) ≤
      ((Real.log 8 / L2 ^ A + ((M : ℝ) * κ1 + κ2) * (1 / L2 ^ (A - 1))) + C₀ * κ2 ^ A) *
        u ^ A := by
    have e1 : (M : ℝ) * X ≤ (M : ℝ) * (κ1 * u) := by gcongr
    have e3 : C₀ * Y ^ A ≤ C₀ * (κ2 ^ A * u ^ A) := by gcongr
    have e4 : ((M : ℝ) * κ1 + κ2) * u ≤ ((M : ℝ) * κ1 + κ2) * (1 / L2 ^ (A - 1) * u ^ A) := by
      gcongr
    nlinarith
  rw [hdelta]
  calc Real.exp (-(((Real.log 8 / L2 ^ A + ((M : ℝ) * κ1 + κ2) * (1 / L2 ^ (A - 1))) +
          C₀ * κ2 ^ A) * u ^ A))
      ≤ Real.exp (-((M : ℝ) * X + Real.log 8 + (C₀ * Y ^ A + Y))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-((M : ℝ) * X + Real.log 8)) * Real.exp (-(C₀ * Y ^ A + Y)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (e ^ M / 8) * min (Real.exp (-(C₀ * Real.log (2 / (e / 2)) ^ A))) (e / 2) := by
        gcongr
    _ = e ^ M * min (Real.exp (-(C₀ * Real.log (2 / (e / 2)) ^ A))) (e / 2) / 8 := by ring

/-- **Prop 6.5.** For every `C₀` and `A ≥ 1`, `1 ≤ k`, there is `C` such that for all
`0 < α ≤ 1`, `Δ(α) ≥ exp (-(C (log (2/α))^A))`, for the normalized bound
`min (exp (-(C₀ (log (2/t))^A))) t`. -/
theorem incrDelta_quasi_lower {k : ℕ} (hk : 1 ≤ k) {A C₀ : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ α ∈ Set.Ioc (0 : ℝ) 1, Real.exp (-(C * Real.log (2 / α) ^ A)) ≤
      incrDelta (fun t => min (Real.exp (-(C₀ * Real.log (2 / t) ^ A))) t) k α := by
  obtain ⟨C, hC⟩ := incrDelta_quasi_core hk hA (le_max_right C₀ 0)
  refine ⟨C, fun α hα => (hC α hα).trans ?_⟩
  refine incrDelta_mono hk (fun t ht => min_le_min ?_ le_rfl) hα.1 hα.2
  apply Real.exp_le_exp.mpr
  have h0 : 0 ≤ Real.log (2 / t) ^ A := by
    apply Real.rpow_nonneg
    exact Real.log_nonneg (by rw [le_div_iff₀ ht.1]; linarith [ht.2])
  nlinarith [le_max_left C₀ 0]

end RestrictedAP
