module

public import RestrictedAPInverse.Quasipoly.Basic

/-!
# Closure properties of quasipolynomial lower bounds
`QPL f` says that `f` is bounded below on `(0, 1]` by a quasipolynomial `exp(-C (log(2/c))^A)` with `C, A > 0`
(`qpLower`). It is the form in which [Mil26] writes `eplog(c) = exp(-log^{O(1)}(2c⁻¹))`. The lemmas
(`QPL.mul`, `QPL.pow`, `QPL.half_arg`, `QPL.half`, `QPL.mono`) are the bookkeeping used to combine the several `eplog`'s of the
pass step (`PassStepMain`): products, powers, the substitution `c ↦ c/2` and the factor `c/2`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Mil26E

/-- `f` is bounded below by a quasipolynomial `exp(-C (log(2/c))^A)`, `C, A > 0`, on `(0, 1]`. -/
def QPL (f : ℝ → ℝ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → qpLower C A c ≤ f c

lemma QPL.mono {f g : ℝ → ℝ} (hf : QPL f) (h : ∀ c, 0 < c → c ≤ 1 → f c ≤ g c) : QPL g := by
  obtain ⟨C, A, hC, hA, hf⟩ := hf
  exact ⟨C, A, hC, hA, fun c hc hc1 => (hf c hc hc1).trans (h c hc hc1)⟩

lemma QPL.pos {f : ℝ → ℝ} (hf : QPL f) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : 0 < f c := by
  obtain ⟨C, A, hC, hA, hf⟩ := hf
  exact (qpLower_pos C A c).trans_le (hf c hc hc1)

lemma QPL.mul {f g : ℝ → ℝ} (hf : QPL f) (hg : QPL g) : QPL (fun c => f c * g c) := by
  obtain ⟨C, A, hC, hA, hf'⟩ := hf
  obtain ⟨C', A', hC', hA', hg'⟩ := hg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.log 2 ^ (A - max A A') + C' * Real.log 2 ^ (A' - max A A'),
    max A A', add_pos (mul_pos hC (Real.rpow_pos_of_pos hl2 _)) (mul_pos hC' (Real.rpow_pos_of_pos hl2 _)),
    lt_max_of_lt_left hA, ?_⟩
  intro c hc hc1
  rw [← qpLower_mul]
  have h1 := (qpLower_le_of_exponent_le hC.le (le_max_left A A') hc hc1).trans (hf' c hc hc1)
  have h2 := (qpLower_le_of_exponent_le hC'.le (le_max_right A A') hc hc1).trans (hg' c hc hc1)
  exact mul_le_mul h1 h2 (qpLower_pos _ _ _).le ((qpLower_pos _ _ _).le.trans (hf' c hc hc1))

lemma QPL.one : QPL (fun _ => 1) :=
  ⟨1, 1, one_pos, one_pos, fun _ hc hc1 => qpLower_le_one zero_le_one hc hc1⟩

lemma QPL.pow {f : ℝ → ℝ} (hf : QPL f) (n : ℕ) : QPL (fun c => f c ^ n) := by
  induction n with
  | zero => simpa using QPL.one
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma qpLower_one_one {c : ℝ} (hc : 0 < c) : qpLower 1 1 c = c / 2 := by
  unfold qpLower
  rw [Real.rpow_one, one_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]

lemma QPL.half : QPL (fun c => c / 2) :=
  ⟨1, 1, one_pos, one_pos, fun _ hc _ => (qpLower_one_one hc).le⟩

lemma QPL.half_arg {f : ℝ → ℝ} (hf : QPL f) : QPL (fun c => f (c / 2)) := by
  obtain ⟨C, A, hC, hA, hf'⟩ := hf
  refine ⟨C * 2 ^ A, A, mul_pos hC (Real.rpow_pos_of_pos two_pos _), hA, fun c hc hc1 => ?_⟩
  refine le_trans ?_ (hf' (c / 2) (by positivity) (by linarith))
  unfold qpLower
  apply Real.exp_le_exp.2
  have hL := log_two_le_log_two_div hc hc1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLp : 0 < Real.log (2 / c) := by linarith
  have e : Real.log (2 / (c / 2)) = Real.log 2 + Real.log (2 / c) := by
    rw [show (2 : ℝ) / (c / 2) = 2 * (2 / c) by field_simp, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 / (c / 2)) ≤ 2 * Real.log (2 / c) := by rw [e]; linarith
  have h2 : Real.log (2 / (c / 2)) ^ A ≤ (2 * Real.log (2 / c)) ^ A :=
    Real.rpow_le_rpow (by rw [e]; linarith) h1 hA.le
  rw [Real.mul_rpow (by norm_num) hLp.le] at h2
  nlinarith

end RestrictedAPInverse.Mil26E
