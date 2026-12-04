module

public import RestrictedAP.Transfer.Defs
public import RestrictedAP.InverseGlue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower bounds for the density increment `Δ(α)`

The estimates at the start of the proofs of Propositions 6.3, 6.5, 6.6 (lines 1795-1800,
1843-1853, 1897-1910) for the normalized inverse bound `I' t = min (I t) t`:
`incrDelta I' k α = ε^M I'(ε/2) / 8` with `ε = α^k/(2k)` and `M = 2^(k-1)`.
This file: general facts and the cases `I = t^2` (`k = 3`), `I = c min t (1/2)^B`, and the
quasipolynomial bound.
-/

public section

namespace RestrictedAP

lemma incrEps_pos {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) : 0 < incrEps k α := by
  unfold incrEps
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

lemma incrEps_le_half {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    incrEps k α ≤ 1 / 2 := by
  unfold incrEps
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : α ^ k ≤ 1 := pow_le_one₀ hα.le hα1
  nlinarith

/-- `incrDelta` is monotone in the inverse bound (on `(0, 1]`). -/
theorem incrDelta_mono {k : ℕ} (hk : 1 ≤ k) {I₁ I₂ : ℝ → ℝ}
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I₁ t ≤ I₂ t) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    incrDelta I₁ k α ≤ incrDelta I₂ k α := by
  have he := incrEps_pos hk hα
  have he1 := incrEps_le_half hk hα hα1
  have hx : incrEps k α / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have := h _ hx
  unfold incrDelta incrB
  have hp : 0 < incrEps k α ^ (2 ^ (k - 1)) := pow_pos he _
  gcongr

/-- **Prop 6.3, quadratic case (`k = 3`).** -/
theorem incrDelta_sq_lower : ∃ c : ℝ, 0 < c ∧ ∀ α ∈ Set.Ioc (0 : ℝ) 1,
    c * α ^ 18 ≤ incrDelta (fun t => min (t ^ 2) t) 3 α := by
  refine ⟨1 / (6 ^ 6 * 32), by norm_num, fun α hα => ?_⟩
  have h1 : incrDelta (fun t : ℝ => t ^ 2) 3 α ≤ incrDelta (fun t => min (t ^ 2) t) 3 α := by
    refine incrDelta_mono (by norm_num) (fun t ht => le_min le_rfl ?_) hα.1 hα.2
    nlinarith [ht.1, ht.2]
  refine le_trans (le_of_eq ?_) h1
  unfold incrDelta incrB incrEps
  norm_num
  ring

/-- **Prop 6.3.** For `I t = c min t (1/2) ^ B` with `c > 0`, `B ≥ 1`, and `1 ≤ k`:
`Δ(α) ≥ c' α^(k (2^(k-1) + B))` for the normalized bound `min (I t) t`. -/
theorem incrDelta_powMin_lower {k : ℕ} (hk : 1 ≤ k) {c B : ℝ} (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      c' * α ^ ((k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B)) ≤
        incrDelta (fun t => min (c * min t (1 / 2) ^ B) t) k α := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set M : ℕ := 2 ^ (k - 1) with hM
  set c1 := min c 1 with hc1def
  have hc1 : 0 < c1 := lt_min hc one_pos
  refine ⟨c1 / (8 * 2 ^ B * (2 * k) ^ ((M : ℝ) + B)), by positivity, ?_⟩
  intro α ⟨hα0, hα1⟩
  have he0 : 0 < incrEps k α := incrEps_pos hk hα0
  have he1 : incrEps k α ≤ 1 / 2 := incrEps_le_half hk hα0 hα1
  generalize he : incrEps k α = e at he0 he1
  have hdelta : incrDelta (fun t => min (c * min t (1 / 2) ^ B) t) k α =
      e ^ M * min (c * min (e / 2) (1 / 2) ^ B) (e / 2) / 8 := by
    unfold incrDelta incrB; rw [he]
  have hx0 : 0 < e / 2 := by positivity
  have hmin : min (e / 2) (1 / 2) = e / 2 := min_eq_left (by linarith)
  have hxB : (e / 2) ^ B ≤ e / 2 := by
    calc (e / 2) ^ B ≤ (e / 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith) hB
      _ = e / 2 := Real.rpow_one _
  have hI : c1 * (e / 2) ^ B ≤ min (c * min (e / 2) (1 / 2) ^ B) (e / 2) := by
    rw [hmin]
    apply le_min
    · have : 0 ≤ (e / 2) ^ B := (Real.rpow_pos_of_pos hx0 B).le
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) this
    · calc c1 * (e / 2) ^ B ≤ 1 * (e / 2) ^ B :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hx0 B).le
        _ ≤ e / 2 := by rw [one_mul]; exact hxB
  have h1 : e ^ M * e ^ B = e ^ ((M : ℝ) + B) := by
    rw [Real.rpow_add he0, Real.rpow_natCast]
  have h2 : e ^ ((M : ℝ) + B) = α ^ ((k : ℝ) * ((M : ℝ) + B)) / (2 * k) ^ ((M : ℝ) + B) := by
    rw [← he, incrEps, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast α k, ← Real.rpow_mul hα0.le]
  have hkey : (c1 / (8 * 2 ^ B * (2 * k) ^ ((M : ℝ) + B))) * α ^ ((k : ℝ) * ((M : ℝ) + B)) =
      e ^ M * (c1 * (e / 2) ^ B) / 8 := by
    have h3 : (2 : ℝ) ^ B ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) B).ne'
    have h4 : (2 * (k : ℝ)) ^ ((M : ℝ) + B) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc (c1 / (8 * 2 ^ B * (2 * k) ^ ((M : ℝ) + B))) * α ^ ((k : ℝ) * ((M : ℝ) + B))
        = c1 / (8 * 2 ^ B) * (α ^ ((k : ℝ) * ((M : ℝ) + B)) / (2 * k) ^ ((M : ℝ) + B)) := by
          field_simp
      _ = c1 / (8 * 2 ^ B) * (e ^ M * e ^ B) := by rw [h1, h2]
      _ = e ^ M * (c1 * (e / 2) ^ B) / 8 := by
          rw [Real.div_rpow he0.le (by norm_num)]; field_simp
  rw [hkey, hdelta]
  have hp : 0 < e ^ M := pow_pos he0 _
  gcongr

end RestrictedAP
