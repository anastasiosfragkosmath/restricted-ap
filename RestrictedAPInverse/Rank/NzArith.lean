module

public import RestrictedAPInverse.Rank.NzSetup

/-!
# Numerical facts for `nonzeroConn` ([LukaRank] L380-L384)

`eta p k r = 2^{-2k} p^{-(k+1)(3r+2)}`. With `s = √η` and `δ = 2 p^r s` the proof needs
* `eta_step`: `2 p^{3r+2} η_k ≤ η_{k-1}` (the threshold of the `(k-1)`-variable statement, L378);
* `delta_sq`: `δ² = 4 p^{2r} η`;
* `two_delta_lt`: `2δ < p^{-(k-1)r}` (so that `S_0`, of density `≥ p^{-(k-1)r}`, contains a vertex linked to both `x'` and
  `y'`, L382);
* `half_delta_lt`: `δ/2 < p^{-k(r+1)}` (so that the `p^{-k(r+1)}|G_{[k]}|` points near `x_{[k]}` are not all outside
  `X × G_k`, L384);
* `diam_le`: `(2k-1)(2^k-2) + 3 + 2k ≤ (2k+1)(2^k-1)` and `2((2k-1)(2^{k-1}-1)) + 3 = (2k-1)(2^k-2)+3`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Rank

lemma eta_step {p : ℕ} (hp : 0 < p) (m r : ℕ) :
    2 * (p : ℝ) ^ (3 * r + 2) * eta p (m + 1) r ≤ eta p m r := by
  unfold eta
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
  have e1 : (2 : ℝ) ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by rw [mul_add, pow_add]; norm_num
  have e2 : (p : ℝ) ^ ((m + 1 + 1) * (3 * r + 2)) = (p : ℝ) ^ ((m + 1) * (3 * r + 2)) * (p : ℝ) ^ (3 * r + 2) := by
    rw [← pow_add]; congr 1; ring
  rw [e1, e2]
  have h3 : (0 : ℝ) < (p : ℝ) ^ ((m + 1) * (3 * r + 2)) := by positivity
  have h4 : (0 : ℝ) < (p : ℝ) ^ (3 * r + 2) := by positivity
  rw [show (2 : ℝ) * (p : ℝ) ^ (3 * r + 2) * ((2 ^ (2 * m) * 4)⁻¹ * ((p : ℝ) ^ ((m + 1) * (3 * r + 2)) *
      (p : ℝ) ^ (3 * r + 2))⁻¹) = (1 / 2) * ((2 : ℝ) ^ (2 * m))⁻¹ * ((p : ℝ) ^ ((m + 1) * (3 * r + 2)))⁻¹ by
    field_simp; ring]
  have : (0 : ℝ) < ((2 : ℝ) ^ (2 * m))⁻¹ * ((p : ℝ) ^ ((m + 1) * (3 * r + 2)))⁻¹ := by positivity
  have e3 : (p : ℝ) ^ ((m + 1) * (3 * r + 2)) = (p : ℝ) ^ (m * (3 * r + 2)) * (p : ℝ) ^ (3 * r + 2) := by
    rw [← pow_add]; congr 1; ring
  nlinarith [this]

lemma delta_sq {p : ℕ} (k r : ℕ) :
    (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) ^ 2 = 4 * (p : ℝ) ^ (2 * r) * eta p k r := by
  have h : 0 ≤ eta p k r := by unfold eta; positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt h, ← pow_mul, mul_comm r 2]
  ring

lemma mul_sqrt_eta_lt_one {p : ℕ} (hp : 2 ≤ p) (k r e c : ℕ)
    (h : c ^ 2 * p ^ (2 * e) < 2 ^ (2 * k) * p ^ ((k + 1) * (3 * r + 2))) :
    (c : ℝ) * (p : ℝ) ^ e * Real.sqrt (eta p k r) < 1 := by
  have hη : 0 ≤ eta p k r := by unfold eta; positivity
  set s := Real.sqrt (eta p k r) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = eta p k r := Real.sq_sqrt hη
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlt : ((c : ℝ) * (p : ℝ) ^ e * s) ^ 2 < 1 := by
    rw [mul_pow, mul_pow, hs2, ← pow_mul]
    unfold eta
    have h' : ((c : ℝ) ^ 2 * (p : ℝ) ^ (2 * e)) < 2 ^ (2 * k) * (p : ℝ) ^ ((k + 1) * (3 * r + 2)) := by
      exact_mod_cast h
    have hpos : (0 : ℝ) < 2 ^ (2 * k) * (p : ℝ) ^ ((k + 1) * (3 * r + 2)) := by positivity
    calc (c : ℝ) ^ 2 * (p : ℝ) ^ (e * 2) * (((2 : ℝ) ^ (2 * k))⁻¹ * ((p : ℝ) ^ ((k + 1) * (3 * r + 2)))⁻¹)
        = ((c : ℝ) ^ 2 * (p : ℝ) ^ (2 * e)) / (2 ^ (2 * k) * (p : ℝ) ^ ((k + 1) * (3 * r + 2))) := by
          rw [mul_comm e 2]; field_simp
      _ < 1 := (div_lt_one hpos).2 h'
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg hp0.le e)) hs0]

lemma nat_ineq_two_delta {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    4 ^ 2 * p ^ (2 * (k * r)) < 2 ^ (2 * k) * p ^ ((k + 1) * (3 * r + 2)) := by
  have h1 : 16 ≤ 2 ^ (2 * k) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : p ^ (2 * (k * r)) < p ^ ((k + 1) * (3 * r + 2)) :=
    Nat.pow_lt_pow_right (by omega) (by nlinarith)
  calc 4 ^ 2 * p ^ (2 * (k * r)) = 16 * p ^ (2 * (k * r)) := by norm_num
    _ ≤ 2 ^ (2 * k) * p ^ (2 * (k * r)) := Nat.mul_le_mul_right _ h1
    _ < 2 ^ (2 * k) * p ^ ((k + 1) * (3 * r + 2)) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)

lemma nat_ineq_half_delta {p : ℕ} (hp : 2 ≤ p) (k r : ℕ) :
    1 ^ 2 * p ^ (2 * (r + k * (r + 1))) < 2 ^ (2 * k) * p ^ ((k + 1) * (3 * r + 2)) := by
  have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have h2 : p ^ (2 * (r + k * (r + 1))) < p ^ ((k + 1) * (3 * r + 2)) :=
    Nat.pow_lt_pow_right (by omega) (by nlinarith)
  calc 1 ^ 2 * p ^ (2 * (r + k * (r + 1))) = p ^ (2 * (r + k * (r + 1))) := by norm_num
    _ < p ^ ((k + 1) * (3 * r + 2)) := h2
    _ ≤ 2 ^ (2 * k) * p ^ ((k + 1) * (3 * r + 2)) := Nat.le_mul_of_pos_left _ (by positivity)

/-- `2δ < p^{-(k-1)r}` with `δ = 2 p^r √η` (needs `k ≥ 2`). -/
lemma two_delta_lt {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    2 * (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) < ((p : ℝ) ^ ((k - 1) * r))⁻¹ := by
  have h := mul_sqrt_eta_lt_one hp k r (k * r) 4 (nat_ineq_two_delta hp hk r)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hY : (0 : ℝ) < (p : ℝ) ^ ((k - 1) * r) := by positivity
  have e : 2 * (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) * (p : ℝ) ^ ((k - 1) * r) =
      ((4 : ℕ) : ℝ) * (p : ℝ) ^ (k * r) * Real.sqrt (eta p k r) := by
    have : (p : ℝ) ^ (k * r) = (p : ℝ) ^ ((k - 1) * r) * (p : ℝ) ^ r := by
      rw [← pow_add]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [add_mul]
    rw [this]; push_cast; ring
  calc 2 * (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r))
      = 2 * (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) * (p : ℝ) ^ ((k - 1) * r) *
          ((p : ℝ) ^ ((k - 1) * r))⁻¹ := by field_simp
    _ < 1 * ((p : ℝ) ^ ((k - 1) * r))⁻¹ := by
        rw [e]; exact mul_lt_mul_of_pos_right h (inv_pos.2 hY)
    _ = _ := one_mul _

/-- `δ/2 < p^{-k(r+1)}` with `δ = 2 p^r √η`. -/
lemma half_delta_lt {p : ℕ} (hp : 2 ≤ p) (k r : ℕ) :
    (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) / 2 < ((p : ℝ) ^ (k * (r + 1)))⁻¹ := by
  have h := mul_sqrt_eta_lt_one hp k r (r + k * (r + 1)) 1 (nat_ineq_half_delta hp k r)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hY : (0 : ℝ) < (p : ℝ) ^ (k * (r + 1)) := by positivity
  have e : (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) / 2 * (p : ℝ) ^ (k * (r + 1)) =
      ((1 : ℕ) : ℝ) * (p : ℝ) ^ (r + k * (r + 1)) * Real.sqrt (eta p k r) := by
    rw [pow_add]; push_cast; ring
  calc (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) / 2
      = (2 * (p : ℝ) ^ r * Real.sqrt (eta p k r)) / 2 * (p : ℝ) ^ (k * (r + 1)) *
          ((p : ℝ) ^ (k * (r + 1)))⁻¹ := by field_simp
    _ < 1 * ((p : ℝ) ^ (k * (r + 1)))⁻¹ := by
        rw [e]; exact mul_lt_mul_of_pos_right h (inv_pos.2 hY)
    _ = _ := one_mul _

lemma diam_ineq (m : ℕ) :
    (2 * (m + 2) - 1) * (2 ^ (m + 2) - 2) + 3 + 2 * (m + 2) ≤ (2 * (m + 2) + 1) * (2 ^ (m + 2) - 1) ∧
    2 * ((2 * (m + 2 - 1) + 1) * (2 ^ (m + 2 - 1) - 1)) + 3 = (2 * (m + 2) - 1) * (2 ^ (m + 2) - 2) + 3 := by
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨q, hq'⟩ : ∃ q, 2 ^ m = q := ⟨_, rfl⟩
  have e1 : 2 ^ (m + 2) = 4 * q := by rw [pow_add, hq']; ring
  have e2 : 2 ^ (m + 2 - 1) = 2 * q := by
    rw [show m + 2 - 1 = m + 1 by omega, pow_succ, hq']; ring
  rw [e1, e2]
  rw [hq'] at hq
  have e3 : 2 * (m + 2 - 1) + 1 = 2 * m + 3 := by omega
  have e4 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  rw [e3, e4]
  constructor
  · zify [show 2 ≤ 4 * q by omega, show 1 ≤ 4 * q by omega]
    nlinarith
  · zify [show 2 ≤ 4 * q by omega, show 1 ≤ 2 * q by omega]
    ring

end RestrictedAPInverse.Rank
