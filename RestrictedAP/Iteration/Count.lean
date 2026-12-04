module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dyadic counting of density increments (Proposition 6.2, Steps 1-3)

Pure real-sequence statement: a sequence `β` with `β (j+1) ≥ β j + c (β j)^K`, values in
`[x, 1]`, has length bounded by a dyadic sum.  Used in `RestrictedAP.Iteration.Refined`.
-/

@[expose] public section

namespace RestrictedAP

/-- Each update from a density `≥ x` adds at least `c x ^ K`. -/
theorem growth_of_step {c K x : ℝ} (hc : 0 < c) (hK : 0 < K) (hx : 0 < x) (t : ℕ)
    (β : ℕ → ℝ) (hstep : ∀ j < t, β j + c * β j ^ K ≤ β (j + 1)) (h0 : x ≤ β 0) :
    ∀ j ≤ t, x ≤ β j ∧ β 0 + j * (c * x ^ K) ≤ β j := by
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : x ^ K ≤ β j ^ K := Real.rpow_le_rpow hx.le h1 hK.le
    have h4 := hstep j (by omega)
    have h5 : c * x ^ K ≤ c * β j ^ K := by gcongr
    have h6 : 0 ≤ c * x ^ K := by positivity
    push_cast
    constructor <;> nlinarith

/-- Conversion of `t (c y^K) < y` into `t < c⁻¹ y^(1-K)`. -/
theorem lt_inv_mul_rpow_of_mul_lt {c K y : ℝ} (hc : 0 < c) (hy : 0 < y) (t : ℝ)
    (h : t * (c * y ^ K) < y) : t < c⁻¹ * y ^ (1 - K) := by
  have hyK : 0 < y ^ K := Real.rpow_pos_of_pos hy K
  have : t < y / (c * y ^ K) := by rw [lt_div_iff₀ (by positivity)]; exact h
  rw [Real.rpow_sub hy, Real.rpow_one]
  calc t < y / (c * y ^ K) := this
    _ = c⁻¹ * (y / y ^ K) := by field_simp

/-- Dyadic count: if `2^(L+1) x > 1`, the updates of a sequence in `[x,1]` number at most
`∑_{i ≤ L} (1 + c⁻¹ (2^i x)^(1-K))`. -/
theorem count_le_dyadic {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ (L : ℕ) (x : ℝ) (t : ℕ) (β : ℕ → ℝ), 0 < x → 1 < 2 ^ (L + 1) * x →
      (∀ j < t, β j + c * β j ^ K ≤ β (j + 1)) → (∀ j ≤ t, β j ≤ 1) → x ≤ β 0 →
      (t : ℝ) ≤ ∑ i ∈ Finset.range (L + 1), (1 + c⁻¹ * (2 ^ i * x) ^ (1 - K)) := by
  intro L
  induction L with
  | zero =>
    intro x t β hx hL hstep hle h0
    obtain ⟨_, hg⟩ := growth_of_step hc hK hx t β hstep h0 t le_rfl
    have hbt := hle t le_rfl
    have h1 : (t : ℝ) * (c * x ^ K) < x := by norm_num at hL; linarith
    have := lt_inv_mul_rpow_of_mul_lt hc hx _ h1
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
    linarith
  | succ L ih =>
    intro x t β hx hL hstep hle h0
    obtain ⟨_, hg⟩ := growth_of_step hc hK hx t β hstep h0 t le_rfl
    have hterm : ∀ i : ℕ, 0 ≤ 1 + c⁻¹ * (2 ^ i * x) ^ (1 - K) := fun i => by positivity
    have hsum0 : 1 + c⁻¹ * x ^ (1 - K) ≤
        ∑ i ∈ Finset.range (L + 1 + 1), (1 + c⁻¹ * (2 ^ i * x) ^ (1 - K)) := by
      have := Finset.single_le_sum (f := fun i : ℕ => 1 + c⁻¹ * (2 ^ i * x) ^ (1 - K))
        (fun i _ => hterm i) (Finset.mem_range.mpr (Nat.succ_pos (L + 1)) : 0 ∈ _)
      simpa using this
    by_cases hA : β t < 2 * x
    · have h1 : (t : ℝ) * (c * x ^ K) < x := by linarith
      have := lt_inv_mul_rpow_of_mul_lt hc hx _ h1
      linarith
    · rw [not_lt] at hA
      by_cases hB : 2 * x ≤ β 0
      · have hL' : 1 < 2 ^ (L + 1) * (2 * x) := by
          calc (1 : ℝ) < 2 ^ (L + 1 + 1) * x := hL
            _ = _ := by ring
        have := ih (2 * x) t β (by positivity) hL' hstep hle hB
        rw [Finset.sum_range_succ' _ (L + 1)]
        have e : ∀ i : ℕ, (2 : ℝ) ^ (i + 1) * x = 2 ^ i * (2 * x) := fun i => by ring
        simp only [e]
        linarith [hterm 0]
      · rw [not_le] at hB
        have hex : ∃ j, 2 * x ≤ β j := ⟨t, hA⟩
        classical
        set js := Nat.find hex with hjs
        have hjs1 : 2 * x ≤ β js := Nat.find_spec hex
        have hjst : js ≤ t := Nat.find_min' hex hA
        have hjs0 : js ≠ 0 := by
          intro h; rw [h] at hjs1; linarith
        obtain ⟨p, hp⟩ : ∃ p, js = p + 1 := ⟨js - 1, by omega⟩
        have hp2 : β p < 2 * x := by
          have := Nat.find_min hex (show p < js by omega)
          linarith [not_le.mp this]
        obtain ⟨_, hgp⟩ := growth_of_step hc hK hx t β hstep h0 p (by omega)
        have h1 : (p : ℝ) * (c * x ^ K) < x := by linarith
        have hp3 := lt_inv_mul_rpow_of_mul_lt hc hx _ h1
        have hL' : 1 < 2 ^ (L + 1) * (2 * x) := by
          calc (1 : ℝ) < 2 ^ (L + 1 + 1) * x := hL
            _ = _ := by ring
        have := ih (2 * x) (t - js) (fun i => β (js + i)) (by positivity) hL'
          (fun j hj => hstep (js + j) (by omega)) (fun j hj => hle (js + j) (by omega))
          (by simpa using hjs1)
        have ht : (t : ℝ) = ((t - js : ℕ) : ℝ) + js := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hjst]
        have hjr : (js : ℝ) = p + 1 := by rw [hp]; push_cast; ring
        rw [Finset.sum_range_succ' _ (L + 1)]
        have e : ∀ i : ℕ, (2 : ℝ) ^ (i + 1) * x = 2 ^ i * (2 * x) := fun i => by ring
        simp only [e]
        simp only [pow_zero, one_mul]
        linarith

end RestrictedAP
