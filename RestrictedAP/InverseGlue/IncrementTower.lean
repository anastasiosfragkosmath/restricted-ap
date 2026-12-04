module

public import RestrictedAP.InverseGlue.Increment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The increment lower bound for the tower inverse bound (Prop 6.6)

Lines 1897-1910: `Δ(α)⁻¹ = 8 ε^{-M} I(ε/2)⁻¹ ≤ exp^{(h)}(C α^{-C})`, using
`exp^{(h)}(x) exp^{(h)}(y) ≤ exp^{(h)}(x + y)` for `x, y ≥ 1`.
-/

public section

namespace RestrictedAP

lemma self_le_exp_iter (j : ℕ) (x : ℝ) : x ≤ Real.exp^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    linarith [Real.add_one_le_exp (Real.exp^[j] x)]

lemma exp_le_exp_iter {h : ℕ} (hh : 1 ≤ h) (x : ℝ) : Real.exp x ≤ Real.exp^[h] x := by
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact self_le_exp_iter j _

lemma two_le_exp_iter {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : 1 ≤ x) : 2 ≤ Real.exp^[h] x := by
  have := Real.add_one_le_exp (1 : ℝ)
  have h2 : Real.exp 1 ≤ Real.exp x := Real.exp_le_exp.mpr hx
  linarith [exp_le_exp_iter hh x]

/-- `exp^[h] x * exp^[h] y ≤ exp^[h] (x + y)` for `h ≥ 1` and `x, y ≥ 1`. -/
theorem exp_iter_mul_le {h : ℕ} (hh : 1 ≤ h) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.exp^[h] x * Real.exp^[h] y ≤ Real.exp^[h] (x + y) := by
  induction h, hh using Nat.le_induction with
  | base => simp [← Real.exp_add]
  | succ h hh ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha := two_le_exp_iter hh hx
    have hb := two_le_exp_iter hh hy
    nlinarith

lemma mul_pow_inv_le_exp {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    a * (1 / α) ^ n ≤ Real.exp ((a + n) / α) := by
  have h1 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have h2 : a ≤ Real.exp (a / α) :=
    calc a ≤ a * (1 / α) := by nlinarith
      _ = a / α := by ring
      _ ≤ a / α + 1 := by linarith
      _ ≤ Real.exp (a / α) := Real.add_one_le_exp _
  have h3 : (1 / α) ^ n ≤ Real.exp (n / α) := by
    calc (1 / α) ^ n ≤ Real.exp (1 / α) ^ n := by
          gcongr; linarith [Real.add_one_le_exp (1 / α)]
      _ = Real.exp (n / α) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc a * (1 / α) ^ n ≤ Real.exp (a / α) * Real.exp (n / α) := by gcongr
    _ = Real.exp ((a + n) / α) := by rw [← Real.exp_add]; congr 1; ring

/-- Core of Prop 6.6 for `C₀ ≥ 0`. -/
theorem incrDelta_tower_core {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, ∀ α ∈ Set.Ioc (0 : ℝ) 1, (Real.exp^[h] (C * α ^ (-C)))⁻¹ ≤
      incrDelta (fun t => min ((Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) t) k α := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set M : ℕ := 2 ^ (k - 1) with hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_two_pow
  set c1 : ℝ := 8 * (2 * k) ^ M + k * M with hc1
  have hc1p : 1 ≤ c1 := by
    have : (0 : ℝ) ≤ 8 * (2 * k) ^ M := by positivity
    nlinarith
  set D : ℝ := k * max C₀ 1 with hD
  have hD1 : 1 ≤ D := by
    have := le_max_right C₀ 1
    nlinarith
  set N : ℝ := c1 + 5 * k + C₀ * (4 * k) ^ C₀ with hN
  have hNp : 0 ≤ N := by positivity
  refine ⟨max N D, ?_⟩
  intro α ⟨hα0, hα1⟩
  have he0 : 0 < incrEps k α := incrEps_pos hk hα0
  have he1 : incrEps k α ≤ 1 / 2 := incrEps_le_half hk hα0 hα1
  have heq : incrEps k α = α ^ k / (2 * k) := rfl
  generalize he : incrEps k α = e at he0 he1 heq
  have hdelta : incrDelta (fun t => min ((Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) t) k α =
      e ^ M * min ((Real.exp^[h] (C₀ * (e / 2) ^ (-C₀)))⁻¹) (e / 2) / 8 := by
    unfold incrDelta incrB; rw [he]
  have hEpos : ∀ x : ℝ, 0 < Real.exp^[h] x := by
    intro x
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact Real.exp_pos _
  have hEmono : Monotone (Real.exp^[h]) := Real.exp_monotone.iterate h
  have hα' : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  -- the two basic estimates
  have hB1 : 8 / e ^ M ≤ Real.exp (c1 / α) := by
    have : 8 / e ^ M = 8 * (2 * k) ^ M * (1 / α) ^ ((k : ℕ) * M) := by
      rw [heq, div_pow, ← pow_mul, one_div, inv_pow]; field_simp
    rw [this]
    have := mul_pow_inv_le_exp (a := 8 * (2 * k) ^ M) (by positivity) (k * M) hα0 hα1
    simpa [hc1] using this
  have hB2 : 2 / e ≤ Real.exp (5 * k / α) := by
    have : 2 / e = 4 * k * (1 / α) ^ k := by
      rw [heq, one_div, inv_pow]; field_simp; norm_num
    rw [this]
    have := mul_pow_inv_le_exp (a := 4 * (k : ℝ)) (by positivity) k hα0 hα1
    have h5 : (4 * (k : ℝ) + k) = 5 * k := by ring
    rwa [h5] at this
  set g : ℝ := C₀ * (e / 2) ^ (-C₀) with hg
  have hg0 : 0 ≤ g := mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) _)
  have hg_le : g ≤ C₀ * (4 * k) ^ C₀ * α ^ (-D) := by
    have h1 : (e / 2) ^ (-C₀) = (4 * k) ^ C₀ * α ^ (-(k * C₀)) := by
      have h0 : e / 2 = α ^ k * (1 / (4 * k)) := by rw [heq]; field_simp; ring
      have h2 : (1 / (4 * (k : ℝ))) ^ (-C₀) = (4 * k) ^ C₀ := by
        rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity), inv_inv]
      have h3 : (α ^ k) ^ (-C₀) = α ^ (-(k * C₀)) := by
        rw [← Real.rpow_natCast α k, ← Real.rpow_mul hα0.le]; congr 1; ring
      rw [h0, Real.mul_rpow (by positivity) (by positivity), h2, h3, mul_comm]
    have h4 : α ^ (-(k * C₀)) ≤ α ^ (-D) := by
      apply Real.rpow_le_rpow_of_exponent_ge hα0 hα1
      have : C₀ ≤ max C₀ 1 := le_max_left _ _
      rw [hD]; nlinarith
    rw [hg, h1]
    calc C₀ * ((4 * k) ^ C₀ * α ^ (-(k * C₀))) ≤ C₀ * ((4 * k) ^ C₀ * α ^ (-D)) := by gcongr
      _ = _ := by ring
  have hα_inv : 1 / α ≤ α ^ (-D) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hα0 hα1 (by linarith)
  have hαD : 0 < α ^ (-D) := Real.rpow_pos_of_pos hα0 _
  -- the sum of the arguments
  have ha1 : 1 ≤ c1 / α := by
    calc (1 : ℝ) ≤ c1 * (1 / α) := by nlinarith
      _ = c1 / α := by ring
  have ha2 : 1 ≤ g + 5 * k / α := by
    have : 1 ≤ 5 * (k : ℝ) / α := by
      calc (1 : ℝ) ≤ 5 * k * (1 / α) := by nlinarith
        _ = 5 * k / α := by ring
    linarith
  have hsum : c1 / α + (g + 5 * k / α) ≤ max N D * α ^ (-max N D) := by
    have hCα : α ^ (-D) ≤ α ^ (-max N D) :=
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1 (by linarith [le_max_right N D])
    have hNα : N * α ^ (-D) ≤ max N D * α ^ (-max N D) := by
      have := le_max_left N D
      have hm0 : 0 ≤ max N D := le_max_of_le_left hNp
      calc N * α ^ (-D) ≤ max N D * α ^ (-D) := by gcongr
        _ ≤ max N D * α ^ (-max N D) := by gcongr
    refine le_trans ?_ hNα
    have e1 : c1 / α ≤ c1 * α ^ (-D) := by
      calc c1 / α = c1 * (1 / α) := by ring
        _ ≤ c1 * α ^ (-D) := by gcongr
    have e2 : 5 * (k : ℝ) / α ≤ 5 * k * α ^ (-D) := by
      calc 5 * (k : ℝ) / α = 5 * k * (1 / α) := by ring
        _ ≤ 5 * k * α ^ (-D) := by gcongr
    rw [hN]
    nlinarith
  -- assemble
  set a1 : ℝ := c1 / α with ha1def
  set a2 : ℝ := g + 5 * k / α with ha2def
  have hP1 : (Real.exp^[h] a1)⁻¹ ≤ e ^ M / 8 := by
    have h1 : (Real.exp^[h] a1)⁻¹ ≤ (Real.exp a1)⁻¹ :=
      inv_anti₀ (Real.exp_pos _) (exp_le_exp_iter hh a1)
    refine h1.trans ?_
    have h2 : (8 / e ^ M)⁻¹ ≤ (Real.exp a1)⁻¹ → True := fun _ => trivial
    have h3 := inv_anti₀ (by positivity) hB1
    have : (8 / e ^ M)⁻¹ = e ^ M / 8 := by rw [inv_div]
    rw [this] at h3
    exact h3
  have hP2 : (Real.exp^[h] a2)⁻¹ ≤ min ((Real.exp^[h] g)⁻¹) (e / 2) := by
    apply le_min
    · exact inv_anti₀ (hEpos g) (hEmono (by linarith [show 0 ≤ 5 * (k : ℝ) / α by positivity]))
    · have h1 : 2 / e ≤ Real.exp^[h] a2 :=
        hB2.trans ((exp_le_exp_iter hh _).trans (hEmono (by linarith)))
      have h3 := inv_anti₀ (by positivity) h1
      rw [inv_div] at h3
      exact h3
  rw [hdelta]
  calc (Real.exp^[h] (max N D * α ^ (-max N D)))⁻¹
      ≤ (Real.exp^[h] (a1 + a2))⁻¹ := inv_anti₀ (hEpos _) (hEmono hsum)
    _ ≤ (Real.exp^[h] a1 * Real.exp^[h] a2)⁻¹ :=
        inv_anti₀ (mul_pos (hEpos _) (hEpos _)) (exp_iter_mul_le hh ha1 ha2)
    _ = (Real.exp^[h] a1)⁻¹ * (Real.exp^[h] a2)⁻¹ := mul_inv _ _
    _ ≤ e ^ M / 8 * min ((Real.exp^[h] g)⁻¹) (e / 2) := by
        have := hEpos a2
        have : 0 ≤ (Real.exp^[h] a2)⁻¹ := by positivity
        gcongr
    _ = e ^ M * min ((Real.exp^[h] g)⁻¹) (e / 2) / 8 := by ring

/-- **Prop 6.6.** For every `C₀`, `h ≥ 1`, `1 ≤ k` there is `C` such that for all `0 < α ≤ 1`,
`Δ(α) ≥ (exp^[h] (C α^(-C)))⁻¹`, for the normalized bound
`min ((exp^[h] (C₀ t^(-C₀)))⁻¹) t`. -/
theorem incrDelta_tower_lower {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (C₀ : ℝ) :
    ∃ C : ℝ, ∀ α ∈ Set.Ioc (0 : ℝ) 1, (Real.exp^[h] (C * α ^ (-C)))⁻¹ ≤
      incrDelta (fun t => min ((Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) t) k α := by
  obtain ⟨C, hC⟩ := incrDelta_tower_core hk hh (le_max_right C₀ 0)
  refine ⟨C, fun α hα => (hC α hα).trans ?_⟩
  refine incrDelta_mono hk (fun t ht => min_le_min ?_ le_rfl) hα.1 hα.2
  have hpos : ∀ x : ℝ, 0 < Real.exp^[h] x := by
    intro x
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact Real.exp_pos _
  apply inv_anti₀ (hpos _)
  apply Real.exp_monotone.iterate h
  rcases le_or_gt 0 C₀ with hC | hC
  · rw [max_eq_left hC]
  · rw [max_eq_right hC.le, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hC.le (Real.rpow_nonneg ht.1.le _)

end RestrictedAP
