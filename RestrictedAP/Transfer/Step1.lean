module

public import RestrictedAP.Transfer.Defs
public import RestrictedAP.Toolbox.Telescope
public import RestrictedAP.Frozen.Definitions
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 5.1, Step 1: a centered mixed correlation

Lines 1425-1455. The restricted progression average `Λ_{k,n}` is a `k`-linear form; for a
restricted-`k`-AP-free set it takes the value `α k^{-n}` on `(1_A, …, 1_A)`, and the telescoping
identity (Lemma 2.11) together with the third entry of the threshold yields a summand of size at
least `ε(α)`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

variable {p : ℕ} [NeZero p] {k n : ℕ}

/-- The progression average as a multilinear form in its `k` function arguments. -/
noncomputable def progressionForm (p k n : ℕ) [NeZero p] (D : Finset (ZMod p)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => (Fin n → ZMod p) → ℂ) ℂ :=
  (((Fintype.card (Fin n → ZMod p) : ℂ))⁻¹) •
    ∑ x : Fin n → ZMod p,
      (((Fintype.piFinset (fun _ : Fin n => D)).card : ℂ)⁻¹) •
        ∑ d ∈ Fintype.piFinset (fun _ : Fin n => D),
          (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap
            (fun j => LinearMap.proj (R := ℂ) (φ := fun _ : Fin n → ZMod p => ℂ)
              (x + ((j : ℕ) : ZMod p) • d))

theorem progressionForm_apply (D : Finset (ZMod p)) (f : Fin k → (Fin n → ZMod p) → ℂ) :
    progressionForm p k n D f = progressionAvg p k n D f := by
  simp only [progressionForm, progressionAvg, smul_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.proj_apply, smul_eq_mul, Finset.expect_eq_sum_div_card, Finset.card_univ]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  simp [mul_comm]

omit [NeZero p] in
theorem card_stepAlphabet {k : ℕ} (hkp : k ≤ p) : (stepAlphabet p k).card = k := by
  unfold stepAlphabet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have h := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
  have ha' := lt_of_lt_of_le (Finset.mem_range.1 ha) hkp
  have hb' := lt_of_lt_of_le (Finset.mem_range.1 hb) hkp
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h

omit [NeZero p] in
theorem zero_mem_stepAlphabet {k : ℕ} (hk : 1 ≤ k) : (0 : ZMod p) ∈ stepAlphabet p k := by
  unfold stepAlphabet
  exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩

theorem progressionAvg_const (D : Finset (ZMod p)) (hD : D.Nonempty) (c : ℂ) :
    progressionAvg p k n D (fun _ _ => c) = c ^ k := by
  have hne : (Fintype.piFinset fun _ : Fin n => D).Nonempty :=
    Fintype.piFinset_nonempty.2 fun _ => hD
  simp [progressionAvg, Finset.expect_const hne]

/-- The indicator of `A` as a real function. -/
noncomputable def indReal (A : Finset (Fin n → ZMod p)) (x : Fin n → ZMod p) : ℝ :=
  if x ∈ A then 1 else 0

theorem progressionAvg_free (hk : 1 ≤ k) (hkp : k ≤ p) {A : Finset (Fin n → ZMod p)}
    (hA : IsRestrictedAPFree p k n A) :
    progressionAvg p k n (stepAlphabet p k) (fun _ x => ((indReal A x : ℝ) : ℂ)) =
      (((A.card : ℝ) / (p : ℝ) ^ n / (k : ℝ) ^ n : ℝ) : ℂ) := by
  have hcard : (Fintype.piFinset fun _ : Fin n => stepAlphabet p k).card = k ^ n := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_stepAlphabet hkp]
  have hx : ∀ x : Fin n → ZMod p,
      𝔼 d ∈ Fintype.piFinset (fun _ : Fin n => stepAlphabet p k),
        ∏ j : Fin k, ((indReal A (x + ((j : ℕ) : ZMod p) • d) : ℝ) : ℂ) =
      ((indReal A x : ℝ) : ℂ) / (k : ℂ) ^ n := by
    intro x
    rw [Finset.expect_eq_sum_div_card, hcard, Finset.sum_eq_single_of_mem (0 : Fin n → ZMod p)]
    · congr 1
      · simp only [smul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        by_cases hxA : x ∈ A
        · simp [indReal, hxA]
        · simp [indReal, hxA, show k ≠ 0 by omega]
      · push_cast; rfl
    · exact Fintype.mem_piFinset.2 fun _ => zero_mem_stepAlphabet hk
    · intro d hd hne
      have := hA x d (fun i => Fintype.mem_piFinset.1 hd i) hne
      push Not at this
      obtain ⟨j, hj⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [indReal, hj])
  simp only [progressionAvg, hx]
  rw [← Finset.expect_div, Finset.expect_eq_sum_div_card]
  have hsumR : ∑ x : Fin n → ZMod p, indReal A x = (A.card : ℝ) := by
    simp only [indReal, Finset.sum_boole]
    simp
  have hsum : ∑ x : Fin n → ZMod p, ((indReal A x : ℝ) : ℂ) = (A.card : ℂ) := by
    rw [← Complex.ofReal_sum, hsumR]; simp
  rw [hsum]
  simp [Finset.card_univ, Fintype.card_fin, ZMod.card]

theorem two_le_of_threshold (hk : 3 ≤ k) {α : ℝ} (hα : 0 < α)
    (h : (Real.log 2 + ((k : ℝ) - 1) * Real.log (1 / α)) / Real.log k ≤ n) :
    2 ≤ α ^ (k - 1) * (k : ℝ) ^ n := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlk : 0 < Real.log k := Real.log_pos hk1
  rw [div_le_iff₀ hlk] at h
  have h1 : Real.log (2 * (1 / α) ^ (k - 1)) ≤ Real.log ((k : ℝ) ^ n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub (by omega : 1 ≤ k)]
    simpa using h
  have h2 := (Real.log_le_log_iff (by positivity) (by positivity)).1 h1
  have h3 : 2 * (1 / α) ^ (k - 1) * α ^ (k - 1) ≤ (k : ℝ) ^ n * α ^ (k - 1) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : 2 * (1 / α) ^ (k - 1) * α ^ (k - 1) = 2 := by
    rw [mul_assoc, ← mul_pow]; field_simp; simp
  rw [h4] at h3
  linarith

/-- **Proposition 5.1, Step 1.** For a restricted-`k`-AP-free set of density `α` and `n` satisfying
the third entry of the threshold, one of the `k` telescoping summands has modulus at least
`ε(α) = α^k/(2k)`. -/
theorem exists_large_summand (hk : 3 ≤ k) (hkp : k ≤ p) {A : Finset (Fin n → ZMod p)}
    (hA : IsRestrictedAPFree p k n A) {α : ℝ} (hαdef : α = (A.card : ℝ) / (p : ℝ) ^ n)
    (hα : 0 < α) (hkn : 2 ≤ α ^ (k - 1) * (k : ℝ) ^ n) :
    ∃ i : Fin k, incrEps k α ≤ ‖progressionAvg p k n (stepAlphabet p k)
      (fun j => if j < i then (fun x => ((indReal A x : ℝ) : ℂ))
        else if j = i then (fun x => ((indReal A x - α : ℝ) : ℂ)) else (fun _ => (α : ℂ)))‖ := by
  have hfgh : (fun x => ((indReal A x : ℝ) : ℂ)) =
      (fun x => ((indReal A x - α : ℝ) : ℂ)) + (fun _ => (α : ℂ)) := by
    funext x; simp
  have htel := multilinear_telescope (progressionForm p k n (stepAlphabet p k)) hfgh
  simp only [progressionForm_apply] at htel
  have h1 := progressionAvg_free (p := p) (n := n) (k := k) (by omega) hkp hA
  have h2 := progressionAvg_const (p := p) (n := n) (k := k) (stepAlphabet p k)
    ⟨0, zero_mem_stepAlphabet (by omega)⟩ (α : ℂ)
  rw [h1, h2] at htel
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkn' : α / (k : ℝ) ^ n ≤ α ^ k / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : α ^ k = α * α ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    nlinarith [mul_pos hα hα]
  have hdens : (A.card : ℝ) / (p : ℝ) ^ n / (k : ℝ) ^ n = α / (k : ℝ) ^ n := by rw [hαdef]
  rw [hdens] at htel
  have hnorm : α ^ k / 2 ≤ ‖∑ i : Fin k, progressionAvg p k n (stepAlphabet p k)
      (fun j => if j < i then (fun x => ((indReal A x : ℝ) : ℂ))
        else if j = i then (fun x => ((indReal A x - α : ℝ) : ℂ)) else (fun _ => (α : ℂ)))‖ := by
    rw [← htel]
    have : (((α / (k : ℝ) ^ n : ℝ) : ℂ)) - (α : ℂ) ^ k = ((α / (k : ℝ) ^ n - α ^ k : ℝ) : ℂ) := by
      push_cast; ring
    have hpk : 0 < α ^ k := by positivity
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hsum := (norm_sum_le _ _).trans' hnorm
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => incrEps k α) (g := fun i => ‖progressionAvg p k n (stepAlphabet p k)
      (fun j => if j < i then (fun x => ((indReal A x : ℝ) : ℂ))
        else if j = i then (fun x => ((indReal A x - α : ℝ) : ℂ)) else (fun _ => (α : ℂ)))‖)
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) hsum
      unfold incrEps; field_simp)
  exact ⟨i, hi⟩

end RestrictedAP
