module

public import RestrictedAPInverse.Rank.StrongStep

/-!
# Bounds and base case for the induction on up-sets
* `logb_eta_le`: `log_p(p/η) ≤ (k+1)(3m+4)` for `η = 2^{-2s} p^{-(s+1)(3m+2)}`, `s ≤ k` (the estimate of [LukaRank] L478:
  `log η⁻¹ ≤ k(3 m_𝓕 + 4)`, here with the normalised `log`);
* `bound_arith`: the arithmetic of the recurrences `m' ≤ m + m² + m r`, `n' ≤ n + m + m n`;
* `stage_base` ([LukaRank] L403): the case `𝓕 = ∅`;
* `stage_insert_empty`: adding `∅` to the up-set changes nothing.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Bounds

variable {p : ℕ} [Fact p.Prime]

/-- `log_p(p/η) ≤ (k+1)(3m+4)` for `η = 2^{-2s} p^{-(s+1)(3m+2)}`, `s ≤ k`. -/
lemma logb_eta_le {s k : ℕ} (hs : s ≤ k) (m : ℕ) :
    Real.logb p (p / eta p s m) ≤ ((k : ℝ) + 1) * (3 * m + 4) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  unfold eta
  have h1 : (p : ℝ) / (((2 : ℝ) ^ (2 * s))⁻¹ * ((p : ℝ) ^ ((s + 1) * (3 * m + 2)))⁻¹) =
      (p : ℝ) * ((2 : ℝ) ^ (2 * s) * (p : ℝ) ^ ((s + 1) * (3 * m + 2))) := by
    field_simp
  rw [h1, Real.logb_mul hp0.ne' (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_self_eq_one hp1, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hp1]
  have h2 : Real.logb p 2 ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow hp1 (by norm_num), Real.rpow_one]; exact hp2
  have h3 : 0 ≤ Real.logb p 2 := Real.logb_nonneg hp1 (by norm_num)
  have hsk : (s : ℝ) ≤ k := by exact_mod_cast hs
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * s by positivity)]

lemma bound_arith {M c1 Dw : ℝ} (hM : 1 ≤ M) (hc1 : 0 ≤ c1) (hD : 0 ≤ Dw) {n m r : ℕ} (hn : (n : ℝ) ≤ M)
    (hm : (m : ℝ) ≤ M) (hr : (r : ℝ) ≤ c1 * M ^ Dw + 1) :
    ((n + m + m * n : ℕ) : ℝ) ≤ (3 + c1) * M ^ (Dw + 2) ∧
      ((m + m * m + m * r : ℕ) : ℝ) ≤ (3 + c1) * M ^ (Dw + 2) := by
  have hM0 : 0 < M := by linarith
  have hX : 1 ≤ M ^ Dw := Real.one_le_rpow hM hD
  have hexp : M ^ (Dw + 2) = M ^ Dw * M ^ 2 := by
    rw [Real.rpow_add hM0, Real.rpow_two]
  rw [hexp]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := M ^ Dw with hXdef
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hMX : M ^ 2 ≤ X * M ^ 2 := by nlinarith [sq_nonneg M]
  have hMM : M ≤ X * M ^ 2 := le_trans hM2 hMX
  constructor
  · push_cast
    have : (n : ℝ) * 0 = 0 := by ring
    nlinarith [mul_le_mul hm hn hn0 hM0.le, mul_nonneg hc1 (mul_nonneg (by linarith : (0:ℝ) ≤ X) (sq_nonneg M))]
  · push_cast
    have h1 : (m : ℝ) * r ≤ M * (c1 * X + 1) := mul_le_mul hm hr hr0 hM0.le
    have h2 : (m : ℝ) * m ≤ M * M := mul_le_mul hm hm hm0 hM0.le
    have h3 : M * (c1 * X + 1) ≤ c1 * (X * M ^ 2) + M := by nlinarith [mul_nonneg hc1 (by linarith : (0:ℝ) ≤ X)]
    nlinarith [mul_nonneg hc1 (mul_nonneg (by linarith : (0:ℝ) ≤ X) (sq_nonneg M))]

lemma eta_le_one {s r : ℕ} : eta p s r ≤ 1 := by
  unfold eta
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((s + 1) * (3 * r + 2)) := one_le_pow₀ hp1
  have h3 : ((2 : ℝ) ^ (2 * s))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h4 : ((p : ℝ) ^ ((s + 1) * (3 * r + 2)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  calc ((2 : ℝ) ^ (2 * s))⁻¹ * ((p : ℝ) ^ ((s + 1) * (3 * r + 2)))⁻¹ ≤ 1 * 1 :=
        mul_le_mul h3 h4 (by positivity) (by norm_num)
    _ = 1 := by norm_num

lemma logb_eta_nonneg {s r : ℕ} : 0 ≤ Real.logb p (p / eta p s r) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : 0 < eta p s r := eta_pos (Fact.out : p.Prime).pos _ _
  refine Real.logb_nonneg hp1 ?_
  rw [le_div_iff₀ hpos]
  have := (eta_le_one (p := p) (s := s) (r := r))
  nlinarith

end Bounds

section Induction

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **Base case of the induction on up-sets** ([LukaRank] L403): for `𝓕 = ∅`, take the forms of `Weak(k+1)` for
`α` (`n_∅ = 0`, `A^∅ = A`). -/
theorem stage_base {k : ℕ} {Cw Dw : ℝ} (hW : WeakWith k Cw Dw) {G : Fin (k + 1) → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α) {c : ℝ} (hc : 0 < c) (hcb : c ≤ (bias p α).re) :
    ∃ m : ℕ, (m : ℝ) ≤ Cw * Real.logb p (p / c) ^ Dw ∧ Stage α (Finset.univ.erase (Fin.last k)) ∅ 0 m := by
  obtain ⟨r, hr, I, β, hIβ, hconc⟩ := hW p G α hα c hc hcb
  refine ⟨r, hr, Empty, Fin r, inferInstance, inferInstance, by simp, by simp, fun e => e.elim, fun e => e.elim,
    fun e => e.elim, I, β, fun e => e.elim, fun u => ⟨(hIβ u).1, (hIβ u).2.1, Finset.notMem_empty _, (hIβ u).2.2⟩,
    fun x hx => ?_⟩
  simp [hconc x hx]

/-- Adding the empty set to the up-set changes nothing: the supports are non-empty. -/
theorem stage_insert_empty {E : Finset ι} {α : (∀ i, G i) → ZMod p} {𝓕 : Finset (Finset ι)} {n m : ℕ}
    (h : Stage α E 𝓕 n m) : Stage α E (insert ∅ 𝓕) n m := by
  obtain ⟨ν, κ, hν, hκ, hcν, hcκ, J, ρ, y, I, β, hJ, hI, hH⟩ := h
  refine ⟨ν, κ, hν, hκ, hcν, hcκ, J, ρ, y, I, β, hJ, fun u => ⟨(hI u).1, (hI u).2.1, ?_, (hI u).2.2.2⟩, hH⟩
  intro hmem
  rcases Finset.mem_insert.1 hmem with h | h
  · exact Finset.not_nonempty_empty (h ▸ (hI u).1)
  · exact (hI u).2.2.1 h

end Induction

end RestrictedAPInverse.Rank
