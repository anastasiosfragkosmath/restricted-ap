module

public import RestrictedAPInverse.Mil26E.TrivExtDenseU

/-!
# [Mil26] §3: the numerical requirements of the corrected proof of `trivialextensionsverydense`

Constants of the corrected proof, recomputed: if `a' ∈ (0, 1/2]` is the exponent of the induction hypothesis and `C'` its
constant, then for `C = 2C' + 10 + ⌈2(7k+6)/a'⌉` and `ε ≤ p^{-C(r+1)}` (all of them follow from `ε ≤ q^{-C}`,
`q = p^{r+1} ≥ 2`, by `rpow_le_inv_pow`):

* `√ε ≤ p^{-C'(r+1)}` (the induction hypothesis applies with parameter `η = √ε`);
* `ε^{a'/4} ≤ 1/2` (size of `A'`);
* `2 p^{3r} √ε < 1` (decomposition into two good slices);
* `6 η^{a'} + 8 p^r ε ≤ δ_U(k, 6r)` (Lemma Rel).
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Mil26E.TED

lemma rpow_le_inv_pow {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) {C : ℕ} (h : ε ≤ (q ^ C)⁻¹) {θ : ℝ} (hθ : 0 ≤ θ)
    {n : ℕ} (hn : (n : ℝ) ≤ C * θ) : ε ^ θ ≤ (q ^ n)⁻¹ := by
  have hq0 : 0 < q := by linarith
  calc ε ^ θ ≤ ((q ^ C)⁻¹) ^ θ := Real.rpow_le_rpow hε.le h hθ
    _ = (q ^ ((C : ℝ) * θ))⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    _ ≤ (q ^ (n : ℝ))⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hq hn
    _ = (q ^ n)⁻¹ := by rw [Real.rpow_natCast]

/-- The numerical requirements of the induction step, from `ε ≤ p^{-C(r+1)}` with `C` large. -/
lemma ted_numeric (k C' : ℕ) {a' : ℝ} (ha0 : 0 < a') (ha1 : a' ≤ 1 / 2) (p r : ℕ) (hp : 2 ≤ p)
    (ε : ℝ) (hε : 0 < ε)
    (hεC : ε ≤ ((p : ℝ) ^ ((2 * C' + 10 + ⌈2 * (7 * k + 6) / a'⌉₊) * (r + 1)))⁻¹) :
    Real.sqrt ε ≤ ((p : ℝ) ^ (C' * (r + 1)))⁻¹ ∧ ε ^ (a' / 4) ≤ 1 / 2 ∧
      2 * (p : ℝ) ^ (3 * r) * Real.sqrt ε < 1 ∧
      6 * Real.sqrt ε ^ a' + 8 * (p : ℝ) ^ r * ε ≤ deltaU p k (6 * r) := by
  set C : ℕ := 2 * C' + 10 + ⌈2 * (7 * k + 6) / a'⌉₊ with hC
  set q : ℝ := (p : ℝ) ^ (r + 1) with hq
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : 2 ≤ q := by
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ q := pow_le_pow_right₀ (by linarith) (by omega)
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hpr : (p : ℝ) ^ r ≤ q := pow_le_pow_right₀ (by linarith) (by omega)
  have hqC : ∀ n : ℕ, (p : ℝ) ^ (n * (r + 1)) = q ^ n := by
    intro n; rw [hq, ← pow_mul, mul_comm]
  have hεq : ε ≤ (q ^ C)⁻¹ := by rw [← hqC]; exact hεC
  have hceil0 : (0 : ℝ) ≤ (⌈2 * (7 * (k : ℝ) + 6) / a'⌉₊ : ℝ) := Nat.cast_nonneg _
  have hC' : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCcast : (C : ℝ) = 2 * C' + 10 + (⌈2 * (7 * (k : ℝ) + 6) / a'⌉₊ : ℝ) := by rw [hC]; push_cast; ring
  have hCa : 2 * (7 * (k : ℝ) + 6) ≤ C * a' := by
    have h1 : 2 * (7 * (k : ℝ) + 6) / a' ≤ ⌈2 * (7 * (k : ℝ) + 6) / a'⌉₊ := Nat.le_ceil _
    have h2 : (⌈2 * (7 * (k : ℝ) + 6) / a'⌉₊ : ℝ) ≤ C := by rw [hCcast]; linarith
    have := h1.trans h2
    rw [div_le_iff₀ ha0] at this
    exact this
  have hC10 : (10 : ℝ) ≤ C := by rw [hCcast]; linarith
  have hC2 : (2 * C' : ℝ) ≤ C := by rw [hCcast]; linarith
  have hε1 : ε ≤ 1 := by
    refine hεq.trans ?_
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
  have hsq : Real.sqrt ε = ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
  have hsqq : ∀ n : ℕ, (n : ℝ) ≤ C * (1 / 2) → Real.sqrt ε ≤ (q ^ n)⁻¹ := fun n hn => by
    rw [hsq]; exact rpow_le_inv_pow hq1 hε hεq (by norm_num) hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hqC C']; exact hsqq C' (by nlinarith)
  · calc ε ^ (a' / 4) ≤ (q ^ 1)⁻¹ := rpow_le_inv_pow hq1 hε hεq (by positivity) (by
          push_cast; nlinarith [ha0, hCa, hk0])
      _ ≤ 1 / 2 := by rw [pow_one]; exact (inv_anti₀ (by norm_num) hq2).trans (by norm_num)
  · have h5 := hsqq 5 (by nlinarith)
    have h1 : 2 * (p : ℝ) ^ (3 * r) ≤ q ^ 4 := by
      have : (p : ℝ) ^ (3 * r) ≤ q ^ 3 := by
        calc (p : ℝ) ^ (3 * r) = ((p : ℝ) ^ r) ^ 3 := by rw [← pow_mul, mul_comm]
          _ ≤ q ^ 3 := pow_le_pow_left₀ (by positivity) hpr 3
      have hq3 : 0 ≤ q ^ 3 := by positivity
      calc 2 * (p : ℝ) ^ (3 * r) ≤ q * q ^ 3 := by linarith [mul_le_mul_of_nonneg_right hq2 hq3]
        _ = q ^ 4 := by ring
    calc 2 * (p : ℝ) ^ (3 * r) * Real.sqrt ε ≤ q ^ 4 * (q ^ 5)⁻¹ := by
          gcongr
      _ = q⁻¹ := by field_simp
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hq2
      _ < 1 := by norm_num
  · -- the main numeric requirement
    have hηa : Real.sqrt ε ^ a' = ε ^ (a' / 2) := by
      rw [hsq, ← Real.rpow_mul hε.le]; congr 1; ring
    have hεle : ε ≤ ε ^ (a' / 2) := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ ε ^ (a' / 2) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
    have hm : ε ^ (a' / 2) ≤ (q ^ (7 * k + 6))⁻¹ :=
      rpow_le_inv_pow hq1 hε hεq (by positivity) (by push_cast; nlinarith)
    have hdelta : (q ^ (7 * k + 1))⁻¹ ≤ deltaU p k (6 * r) := by
      unfold deltaU
      apply inv_anti₀ (by positivity)
      have h1 : (2 : ℝ) ^ (k + 1) ≤ q ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hq2 _
      have h2 : (p : ℝ) ^ (k * (6 * r)) ≤ q ^ (6 * k) := by
        calc (p : ℝ) ^ (k * (6 * r)) = ((p : ℝ) ^ r) ^ (6 * k) := by rw [← pow_mul]; congr 1; ring
          _ ≤ q ^ (6 * k) := pow_le_pow_left₀ (by positivity) hpr _
      calc (2 : ℝ) ^ (k + 1) * (p : ℝ) ^ (k * (6 * r)) ≤ q ^ (k + 1) * q ^ (6 * k) := by gcongr
        _ = q ^ (7 * k + 1) := by rw [← pow_add]; congr 1; ring
    rw [hηa]
    have hmain : 6 * ε ^ (a' / 2) + 8 * (p : ℝ) ^ r * ε ≤ q ^ 5 * ε ^ (a' / 2) := by
      have h0 : 0 ≤ ε ^ (a' / 2) := by positivity
      have h14 : (6 : ℝ) + 8 * q ≤ q ^ 5 := by
        have : q ^ 5 = q * q ^ 4 := by ring
        have h4 : (16 : ℝ) ≤ q ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq2 4
        nlinarith
      calc 6 * ε ^ (a' / 2) + 8 * (p : ℝ) ^ r * ε ≤ 6 * ε ^ (a' / 2) + 8 * q * ε ^ (a' / 2) := by
            gcongr
        _ = (6 + 8 * q) * ε ^ (a' / 2) := by ring
        _ ≤ q ^ 5 * ε ^ (a' / 2) := by gcongr
    calc 6 * ε ^ (a' / 2) + 8 * (p : ℝ) ^ r * ε ≤ q ^ 5 * ε ^ (a' / 2) := hmain
      _ ≤ q ^ 5 * (q ^ (7 * k + 6))⁻¹ := by gcongr
      _ = (q ^ (7 * k + 1))⁻¹ := by
          rw [show 7 * k + 6 = 5 + (7 * k + 1) by ring, pow_add]; field_simp
      _ ≤ _ := hdelta

end RestrictedAPInverse.Mil26E.TED
