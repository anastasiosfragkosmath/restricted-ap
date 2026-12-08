module

public import RestrictedAPInverse.Mil26E.Basic
public import RestrictedAPInverse.Mil26E.ConnLayers3

/-!
# [Mil26] §3: the constant of `extension-to-U`

Step `extension-to-U` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1191-L1199).

`etu_const k`: a constant `c` (depending on `k` only) such that `η ≤ p^{-c (s_V+1)(m+t+1)}` implies the thresholds the proof
needs, for every `1 ≤ n ≤ k` (`n = |I|`): `η ≤ qrExtThreshold p n m'` whenever `m' + 1 ≤ 2 (s_V+1)(m+t+1)` (the single
slice `m' = s_V + m + t` and the pair of slices `m' = 2 (s_V + m) + t`), and `η ≤ p^{-connC n (t + (s_V + m) + 1)}`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ExtToUConst

lemma etu_threshold_of_le (p n m' E : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (η : ℝ)
    (hη : η ≤ ((p : ℝ) ^ E)⁻¹)
    (hE : (2 * n ^ 2 + n + 1) * (m' + 1) * 2 ^ (2 * n + 3) + 2 * n ^ 2 ≤ E) :
    η ≤ qrExtThreshold p n m' := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set E0 := (2 * n ^ 2 + n + 1) * (m' + 1) * 2 ^ (2 * n + 3) with hE0
  have h1 : ((p : ℝ) ^ E)⁻¹ ≤ ((p : ℝ) ^ (E0 + 2 * n ^ 2))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 hE)
  have hlt : 2 * n ^ 2 < 2 ^ (2 * n ^ 2) := Nat.lt_two_pow_self
  have h2 : ((2 * n ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ (2 * n ^ 2) := by
    have : (2 : ℝ) ^ (2 * n ^ 2) ≤ (p : ℝ) ^ (2 * n ^ 2) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).two_le) _
    have h3 : ((2 * n ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n ^ 2) := by exact_mod_cast hlt.le
    linarith
  have hn0 : (0 : ℝ) < ((2 * n ^ 2 : ℕ) : ℝ) := by
    have : 0 < 2 * n ^ 2 := by positivity
    exact_mod_cast this
  have h4 : ((p : ℝ) ^ (2 * n ^ 2))⁻¹ ≤ 1 / (2 * (n : ℝ) ^ 2) := by
    rw [one_div]
    have := inv_anti₀ hn0 h2
    push_cast at this
    exact this
  unfold qrExtThreshold
  refine hη.trans (h1.trans ?_)
  rw [pow_add, mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

lemma etu_const (k : ℕ) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n sV m t : ℕ), 1 ≤ n → n ≤ k → ∀ η : ℝ,
    η ≤ ((p : ℝ) ^ (c * ((sV + 1) * (m + t + 1))))⁻¹ →
    (∀ m' : ℕ, m' + 1 ≤ 2 * ((sV + 1) * (m + t + 1)) → η ≤ qrExtThreshold p n m') ∧
      η ≤ ((p : ℝ) ^ (connC n * (t + (sV + m) + 1)))⁻¹ := by
  refine ⟨(2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 4) + 2 * k ^ 2 + ∑ j ∈ Finset.range (k + 1), connC j, ?_⟩
  intro p _ n sV m t hn hnk η hη
  set X := (sV + 1) * (m + t + 1) with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set c := (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 4) + 2 * k ^ 2 + ∑ j ∈ Finset.range (k + 1), connC j with hc
  refine ⟨fun m' hm' => ?_, ?_⟩
  · refine etu_threshold_of_le p n m' (c * X) hn η hη ?_
    have h1 : 2 * n ^ 2 + n + 1 ≤ 2 * k ^ 2 + k + 1 := by nlinarith
    have h2 : 2 ^ (2 * n + 3) ≤ 2 ^ (2 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 * n ^ 2 + n + 1) * (m' + 1) * 2 ^ (2 * n + 3) ≤
        (2 * k ^ 2 + k + 1) * (2 * X) * 2 ^ (2 * k + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 hm') h2
    have h4 : (2 * k ^ 2 + k + 1) * (2 * X) * 2 ^ (2 * k + 3) = (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 4) * X := by
      ring
    have h5 : 2 * n ^ 2 ≤ 2 * k ^ 2 * X := by
      calc 2 * n ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        _ ≤ 2 * k ^ 2 * X := Nat.le_mul_of_pos_right _ hX1
    have h6 : (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 4) * X + 2 * k ^ 2 * X ≤ c * X := by
      calc (2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 4) * X + 2 * k ^ 2 * X
          = ((2 * k ^ 2 + k + 1) * 2 ^ (2 * k + 4) + 2 * k ^ 2) * X := by ring
        _ ≤ c * X := Nat.mul_le_mul_right _ (by rw [hc]; omega)
    omega
  · have hcn : connC n ≤ ∑ j ∈ Finset.range (k + 1), connC j :=
      Finset.single_le_sum (f := connC) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    have h1 : t + (sV + m) + 1 ≤ X := by
      rw [hX]; nlinarith
    have h2 : connC n * (t + (sV + m) + 1) ≤ c * X := by
      calc connC n * (t + (sV + m) + 1) ≤ (∑ j ∈ Finset.range (k + 1), connC j) * X := Nat.mul_le_mul hcn h1
        _ ≤ c * X := Nat.mul_le_mul_right _ (by rw [hc]; omega)
    exact hη.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 h2))

end ExtToUConst

end RestrictedAPInverse.Mil26E
