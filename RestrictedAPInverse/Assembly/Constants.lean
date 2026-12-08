module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absolute constants for the `U³` inverse theorem in odd characteristic

Bounds the loss `(c * (δ / (p K^(256 p³+1))²))^5 / 2` from the doubling-graph assembly by an
absolute power `η ^ (C p³)`, for `c = η⁴/2`, `K = (2^90 η^{-384})²`, `δ ≥ η^64 / 2^14`.
-/

@[expose] public section

namespace RestrictedAPInverse.Assembly

/-- The key constants estimate: `(1/2) η^(3000000 p³) ≤ (c (δ/(p K^m)²))⁵ / 2`. -/
theorem const_bound (p : ℕ) (hp : 3 ≤ p) (η d : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hd : η ^ 64 / 2 ^ 14 ≤ d) :
    (1 / 2 : ℝ) * η ^ ((3000000 : ℝ) * (p : ℝ) ^ 3) ≤
      ((η ^ 4 / 2) * (d / ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ (256 * p ^ 3 + 1)) ^ 2)) ^ 5
        / 2 := by
  set m : ℕ := 256 * p ^ 3 + 1 with hm
  have hη1 : η ≤ 1 := by linarith
  have hu : (2 : ℝ) ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hη0]; linarith
  set u : ℝ := η⁻¹ with hu_def
  have hu0 : 0 < u := by positivity
  have hu1 : 1 ≤ u := by linarith
  -- K ≤ u^948
  have hK : (2 ^ 90 * (η ^ 384)⁻¹) ^ 2 ≤ u ^ 948 := by
    have h1 : (η ^ 384)⁻¹ = u ^ 384 := by rw [hu_def, inv_pow]
    rw [h1]
    have h2 : (2 : ℝ) ^ 90 ≤ u ^ 90 := pow_le_pow_left₀ (by norm_num) hu 90
    calc (2 ^ 90 * u ^ 384) ^ 2 ≤ (u ^ 90 * u ^ 384) ^ 2 := by gcongr
      _ = u ^ 948 := by ring
  -- p^2 ≤ u^(p^3)
  have hp2 : (p : ℝ) ^ 2 ≤ u ^ (p ^ 3) := by
    have a1 : p ^ 2 ≤ 2 ^ (p ^ 3) := by
      have h := Nat.lt_two_pow_self (n := p)
      have h2p : 2 * p ≤ p ^ 3 := by
        have h9 : 9 ≤ p * p := by nlinarith
        calc 2 * p ≤ 9 * p := by omega
          _ ≤ (p * p) * p := Nat.mul_le_mul_right p h9
          _ = p ^ 3 := by ring
      calc p ^ 2 ≤ 2 ^ p * 2 ^ p := by rw [sq]; exact Nat.mul_le_mul h.le h.le
        _ = 2 ^ (2 * p) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (p ^ 3) := Nat.pow_le_pow_right (by norm_num) h2p
    calc (p : ℝ) ^ 2 ≤ ((2 ^ (p ^ 3) : ℕ) : ℝ) := by exact_mod_cast a1
      _ = (2 : ℝ) ^ (p ^ 3) := by push_cast; ring
      _ ≤ u ^ (p ^ 3) := pow_le_pow_left₀ (by norm_num) hu _
  have hpos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  -- Q^2 ≤ u^S
  set S : ℕ := p ^ 3 + 948 * (2 * m) with hS
  have hQ : ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ m) ^ 2 ≤ u ^ S := by
    generalize hKdef : (2 ^ 90 * (η ^ 384)⁻¹ : ℝ) ^ 2 = K at hK ⊢
    have hK0 : 0 ≤ K := by rw [← hKdef]; positivity
    calc ((p : ℝ) * K ^ m) ^ 2 = (p : ℝ) ^ 2 * (K ^ m) ^ 2 := by ring
      _ ≤ u ^ (p ^ 3) * ((u ^ 948) ^ (2 * m)) := by
          have h3 : (K ^ m) ^ 2 ≤ (u ^ 948) ^ (2 * m) := by
            calc (K ^ m) ^ 2 ≤ ((u ^ 948) ^ m) ^ 2 := by gcongr
              _ = (u ^ 948) ^ (2 * m) := by ring
          exact mul_le_mul hp2 h3 (by positivity) (by positivity)
      _ = u ^ S := by rw [hS, pow_add, ← pow_mul]
  -- lower bound on the inner quantity
  have hηS : η ^ S ≤ 1 / ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ m) ^ 2 := by
    have hQpos : 0 < ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ m) ^ 2 := by positivity
    rw [le_div_iff₀ hQpos]
    calc η ^ S * _ ≤ η ^ S * u ^ S := by gcongr
      _ = 1 := by rw [hu_def, ← mul_pow, mul_inv_cancel₀ hη0.ne', one_pow]
  have hd' : η ^ 78 ≤ d := by
    refine le_trans ?_ hd
    have : η ^ 14 ≤ 1 / 2 ^ 14 := by
      rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ hη0.le (by linarith) 14
    calc η ^ 78 = η ^ 64 * η ^ 14 := by ring
      _ ≤ η ^ 64 * (1 / 2 ^ 14) := by gcongr
      _ = η ^ 64 / 2 ^ 14 := by ring
  have hc : η ^ 5 ≤ η ^ 4 / 2 := by
    have : η ≤ 1 / 2 := hη
    calc η ^ 5 = η ^ 4 * η := by ring
      _ ≤ η ^ 4 * (1 / 2) := by gcongr
      _ = η ^ 4 / 2 := by ring
  have hx : η ^ (5 + 78 + S) ≤ (η ^ 4 / 2) * (d / ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ m) ^ 2) := by
    have hd0 : 0 ≤ d := le_trans (by positivity) hd'
    rw [div_eq_mul_one_div d]
    calc η ^ (5 + 78 + S) = η ^ 5 * (η ^ 78 * η ^ S) := by ring
      _ ≤ _ := by gcongr
  have hN : 5 + 78 + S ≤ 485452 * p ^ 3 := by
    have h27 : 27 ≤ p ^ 3 := by
      have := Nat.pow_le_pow_left hp 3
      simpa using this
    rw [hS, hm]
    generalize p ^ 3 = q at h27 ⊢
    omega
  have hx2 : η ^ (485452 * p ^ 3) ≤ (η ^ 4 / 2) * (d / ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ m) ^ 2) :=
    le_trans (pow_le_pow_of_le_one hη0.le hη1 hN) hx
  have hx5 : η ^ (5 * (485452 * p ^ 3)) ≤ ((η ^ 4 / 2) * (d / ((p : ℝ) * ((2 ^ 90 * (η ^ 384)⁻¹) ^ 2) ^ m) ^ 2)) ^ 5 := by
    rw [mul_comm 5, pow_mul]; gcongr
  have hC : 5 * (485452 * p ^ 3) ≤ 3000000 * p ^ 3 := by omega
  have hr : η ^ ((3000000 : ℝ) * (p : ℝ) ^ 3) = η ^ (3000000 * p ^ 3) := by
    have h : ((3000000 * p ^ 3 : ℕ) : ℝ) = 3000000 * (p : ℝ) ^ 3 := by push_cast; ring
    rw [← h, Real.rpow_natCast]
  rw [hr]
  have := pow_le_pow_of_le_one hη0.le hη1 hC
  linarith

end RestrictedAPInverse.Assembly
