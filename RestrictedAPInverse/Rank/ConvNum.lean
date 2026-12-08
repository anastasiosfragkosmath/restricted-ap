module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The polynomial bound of the step of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L643-L648, the bounds): `step_numeric` closes the recurrence of the
constants in `y = r ℓ`, `ℓ = log_p(p/η)`, with the induction hypothesis at `ℓ_θ ≤ 8 ℓ` (the analogue of `weak_final_bound`).
The explicit constants of the source (`C_{k,l}^conv`, `D_{k,l}^conv`) are replaced by the existential `A', E'` of this lemma.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Rank

lemma rpow_le_pow_ceil {x : ℝ} (D : ℝ) (hx : 1 ≤ x) : x ^ D ≤ x ^ ⌈D⌉₊ := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil D)

/-- The polynomial closure of one step: `s' , t' ≤ A' y^{E'}` when `B0 ≤ A y^E` (`1 ≤ ℓ ≤ y`, `1 ≤ y`). -/
theorem step_numeric (A Ci Cc Di Dc : ℝ) (E : ℕ) (hA : 1 ≤ A) (hCi : 0 ≤ Ci) (hCc : 0 ≤ Cc) (hDi : 0 ≤ Di)
    (hDc : 0 ≤ Dc) :
    ∃ A' : ℝ, ∃ E' : ℕ, 1 ≤ A' ∧ 1 ≤ E' ∧ ∀ y ℓ B0 : ℝ, 1 ≤ y → 1 ≤ ℓ → ℓ ≤ y → 0 ≤ B0 → B0 ≤ A * y ^ E →
      2 * B0 + B0 * (2 * B0 + ℓ + 3) ≤ A' * y ^ E' ∧
      B0 * (2 * B0 + ℓ + 3) + Ci * (B0 * (B0 + ℓ + 3)) ^ Di + Cc * (B0 * (ℓ + 3)) ^ Dc ≤ A' * y ^ E' := by
  set Di' : ℕ := ⌈Di⌉₊ with hDi'
  set Dc' : ℕ := ⌈Dc⌉₊ with hDc'
  have hA0 : 0 ≤ A := by linarith
  refine ⟨8 * A ^ 2 + Ci * (5 * A ^ 2) ^ Di' + Cc * (4 * A) ^ Dc', (2 * E + 1) * (Di' + Dc' + 1),
    ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA
    have h2 : 0 ≤ Ci * (5 * A ^ 2) ^ Di' := mul_nonneg hCi (pow_nonneg (by positivity) _)
    have h3 : 0 ≤ Cc * (4 * A) ^ Dc' := mul_nonneg hCc (pow_nonneg (by positivity) _)
    linarith
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  intro y ℓ B0 hy hℓ hℓy hB0 hBX
  set X : ℝ := A * y ^ E with hXdef
  have hyE : 1 ≤ y ^ E := one_le_pow₀ hy
  have hX1 : 1 ≤ X := by nlinarith
  have hy0 : 0 ≤ y := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hℓ3 : ℓ + 3 ≤ 4 * y := by linarith
  have hXy : X + 4 * y ≤ 5 * X * y := by nlinarith
  have hXy2 : 2 * X + 4 * y ≤ 6 * X * y := by nlinarith
  -- the common exponent
  have hEE1 : 2 * E + 1 ≤ (2 * E + 1) * (Di' + Dc' + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hmono : ∀ a : ℕ, a ≤ (2 * E + 1) * (Di' + Dc' + 1) → y ^ a ≤ y ^ ((2 * E + 1) * (Di' + Dc' + 1)) :=
    fun a ha => pow_le_pow_right₀ hy ha
  -- term 1
  have hT1 : B0 * (2 * B0 + ℓ + 3) ≤ 6 * X ^ 2 * y := by
    calc B0 * (2 * B0 + ℓ + 3) ≤ X * (2 * X + 4 * y) :=
          mul_le_mul hBX (by linarith) (by linarith) hX0
      _ ≤ X * (6 * X * y) := mul_le_mul_of_nonneg_left hXy2 hX0
      _ = 6 * X ^ 2 * y := by ring
  have hXsq : X ≤ X ^ 2 * y := by nlinarith
  have hX2y : X ^ 2 * y = A ^ 2 * y ^ (2 * E + 1) := by rw [hXdef]; ring
  have hs1 : 2 * B0 + B0 * (2 * B0 + ℓ + 3) ≤ 8 * A ^ 2 * y ^ (2 * E + 1) := by
    nlinarith
  -- term 2
  have hT2 : B0 * (B0 + ℓ + 3) ≤ 5 * X ^ 2 * y := by
    calc B0 * (B0 + ℓ + 3) ≤ X * (X + 4 * y) := mul_le_mul hBX (by linarith) (by linarith) hX0
      _ ≤ X * (5 * X * y) := mul_le_mul_of_nonneg_left hXy hX0
      _ = 5 * X ^ 2 * y := by ring
  have h5 : 1 ≤ 5 * X ^ 2 * y := by nlinarith
  have hT2' : (B0 * (B0 + ℓ + 3)) ^ Di ≤ (5 * A ^ 2) ^ Di' * y ^ ((2 * E + 1) * Di') := by
    calc (B0 * (B0 + ℓ + 3)) ^ Di ≤ (5 * X ^ 2 * y) ^ Di :=
          Real.rpow_le_rpow (by positivity) hT2 hDi
      _ ≤ (5 * X ^ 2 * y) ^ Di' := rpow_le_pow_ceil Di h5
      _ = (5 * A ^ 2 * y ^ (2 * E + 1)) ^ Di' := by
          congr 1
          rw [hXdef]; ring
      _ = (5 * A ^ 2) ^ Di' * y ^ ((2 * E + 1) * Di') := by
          rw [mul_pow, ← pow_mul]
  -- term 3
  have hT3 : B0 * (ℓ + 3) ≤ 4 * X * y := by
    calc B0 * (ℓ + 3) ≤ X * (4 * y) := mul_le_mul hBX hℓ3 (by linarith) hX0
      _ = 4 * X * y := by ring
  have h4 : 1 ≤ 4 * X * y := by nlinarith
  have hT3' : (B0 * (ℓ + 3)) ^ Dc ≤ (4 * A) ^ Dc' * y ^ ((E + 1) * Dc') := by
    calc (B0 * (ℓ + 3)) ^ Dc ≤ (4 * X * y) ^ Dc := Real.rpow_le_rpow (by positivity) hT3 hDc
      _ ≤ (4 * X * y) ^ Dc' := rpow_le_pow_ceil Dc h4
      _ = (4 * A * y ^ (E + 1)) ^ Dc' := by
          congr 1
          rw [hXdef]; ring
      _ = (4 * A) ^ Dc' * y ^ ((E + 1) * Dc') := by
          rw [mul_pow, ← pow_mul]
  -- exponents
  have hD1 : (2 * E + 1) * Di' ≤ (2 * E + 1) * (Di' + Dc' + 1) := Nat.mul_le_mul_left _ (by omega)
  have hD2 : (E + 1) * Dc' ≤ (2 * E + 1) * (Di' + Dc' + 1) := by
    calc (E + 1) * Dc' ≤ (2 * E + 1) * Dc' := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hm0 := hmono _ hEE1
  have hm1 := hmono _ hD1
  have hm2 := hmono _ hD2
  have hA2 : 0 ≤ A ^ 2 := by positivity
  have hP1 : 0 ≤ (5 * A ^ 2) ^ Di' := by positivity
  have hP2 : 0 ≤ (4 * A) ^ Dc' := by positivity
  have hyp : 0 ≤ y ^ ((2 * E + 1) * (Di' + Dc' + 1)) := by positivity
  constructor
  · calc 2 * B0 + B0 * (2 * B0 + ℓ + 3) ≤ 8 * A ^ 2 * y ^ (2 * E + 1) := hs1
      _ ≤ 8 * A ^ 2 * y ^ ((2 * E + 1) * (Di' + Dc' + 1)) := mul_le_mul_of_nonneg_left hm0 (by positivity)
      _ ≤ _ := by
        have : 0 ≤ Ci * (5 * A ^ 2) ^ Di' := mul_nonneg hCi hP1
        have : 0 ≤ Cc * (4 * A) ^ Dc' := mul_nonneg hCc hP2
        nlinarith
  · have e1 : 6 * X ^ 2 * y = 6 * A ^ 2 * y ^ (2 * E + 1) := by rw [hXdef]; ring
    calc B0 * (2 * B0 + ℓ + 3) + Ci * (B0 * (B0 + ℓ + 3)) ^ Di + Cc * (B0 * (ℓ + 3)) ^ Dc
        ≤ 6 * A ^ 2 * y ^ (2 * E + 1) + Ci * ((5 * A ^ 2) ^ Di' * y ^ ((2 * E + 1) * Di')) +
          Cc * ((4 * A) ^ Dc' * y ^ ((E + 1) * Dc')) := by
          rw [← e1]
          have := mul_le_mul_of_nonneg_left hT2' hCi
          have := mul_le_mul_of_nonneg_left hT3' hCc
          linarith
      _ ≤ 6 * A ^ 2 * y ^ ((2 * E + 1) * (Di' + Dc' + 1)) +
          Ci * ((5 * A ^ 2) ^ Di' * y ^ ((2 * E + 1) * (Di' + Dc' + 1))) +
          Cc * ((4 * A) ^ Dc' * y ^ ((2 * E + 1) * (Di' + Dc' + 1))) := by
          have a1 := mul_le_mul_of_nonneg_left hm0 (by positivity : (0 : ℝ) ≤ 6 * A ^ 2)
          have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 hP1) hCi
          have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 hP2) hCc
          linarith
      _ ≤ _ := by nlinarith

end RestrictedAPInverse.Rank
