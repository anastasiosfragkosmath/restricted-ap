module

public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.GM.L4Bound
public import RestrictedAPInverse.Fourier.U2

/-!
# [GM] §12.3: reduction of the `U^k` norm to maximal Fourier coefficients

* `GM.fourier_reduction` — the Fourier reduction claim ([GM] L4247-L4250):
  `δ^{2^k} ≤ ‖f‖_{U^k}^{2^k} = 𝔼_{a_1..a_{k-2}} ‖d_{a_1}⋯d_{a_{k-2}} f‖_{U²}⁴ ≤ 𝔼_a max_r |(d_{a_1}⋯d_{a_{k-2}} f)^(r)|²`.
  Here `k = m + 2` (so `k ≥ 2` and `a : Fin m → G`, `m = k - 2`), `G = 𝔽_pⁿ`, and `δ ≥ 0` (the source's `δ > 0`).
* `GM.dense_set_A` — the dense set claim ([GM] L4251-L4253): a maximising frequency map
  `φ : G^{k-2} → G` and a set `A` of density `≥ δ^{2^k}/2` on which `|(d_a f)^(φ a)| ≥ δ^{2^{k-1}}/2`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

section general

variable {G : Type*} [AddCommGroup G]

lemma norm_mder_le {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (a : G) (x : G) : ‖mder a f x‖ ≤ 1 := by
  simp only [mder, norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)

lemma norm_mderIter_le (m : ℕ) (a : Fin m → G) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) :
    ‖mderIter m a f x‖ ≤ 1 := by
  induction m generalizing x with
  | zero => exact hf x
  | succ m ih =>
    exact norm_mder_le (f := mderIter m (Fin.tail a) f) (fun y => ih (Fin.tail a) y) _ _

variable [Fintype G]

/-- The recursion on the first `m` derivatives:
`‖f‖_{U^{m+2}}^{2^{m+2}} = 𝔼_{a_1..a_m} ‖d_{a_1}⋯d_{a_m} f‖_{U²}⁴`. -/
lemma gowersCubeAvg_add_two (m : ℕ) (f : G → ℂ) :
    gowersCubeAvg (m + 2) f = 𝔼 a : Fin m → G, gowersCubeAvg 2 (mderIter m a f) := by
  induction m generalizing f with
  | zero =>
    rw [Finset.univ_unique, Finset.expect_singleton]
    rfl
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, gowersCubeAvg_succ_eq_expect (m + 2) f]
    have h1 : ∀ h : G, gowersCubeAvg (m + 2) (fun x => f x * conj (f (x + h))) =
        𝔼 a : Fin m → G, gowersCubeAvg 2 (mderIter m a (mder (-h) f)) := by
      intro h
      have hm : (fun x => f x * conj (f (x + h))) = mder (-h) f := by
        funext x; simp [mder]
      rw [hm, ih]
    simp only [h1]
    have e1 : (𝔼 h : G, 𝔼 a : Fin m → G, gowersCubeAvg 2 (mderIter m a (mder (-h) f))) =
        𝔼 h : G, 𝔼 a : Fin m → G, gowersCubeAvg 2 (mderIter m a (mder h f)) :=
      Fintype.expect_equiv (Equiv.neg G) _ _ (fun h => rfl)
    rw [e1]
    have e2 : (𝔼 q : G × (Fin m → G), gowersCubeAvg 2 (mderIter (m + 1) (Fin.cons q.1 q.2) f)) =
        𝔼 a : Fin (m + 1) → G, gowersCubeAvg 2 (mderIter (m + 1) a f) :=
      Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (m + 1) => G) _ _ (fun _ => rfl)
    rw [← e2, ← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun a _ => ?_
    rw [mderIter_succ']
    simp

end general

section fourier

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- `max_r |ĥ(r)|`. -/
def maxCoeff (h : (Fin n → ZMod p) → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun r : Fin n → ZMod p => ‖fourierCoeff p h r‖)

lemma norm_fourierCoeff_le_maxCoeff (h : (Fin n → ZMod p) → ℂ) (r : Fin n → ZMod p) :
    ‖fourierCoeff p h r‖ ≤ maxCoeff p h :=
  Finset.le_sup' (fun r : Fin n → ZMod p => ‖fourierCoeff p h r‖) (Finset.mem_univ r)

lemma maxCoeff_nonneg (h : (Fin n → ZMod p) → ℂ) : 0 ≤ maxCoeff p h :=
  (norm_nonneg _).trans (norm_fourierCoeff_le_maxCoeff p h 0)

lemma norm_fourierCoeff_le_one (h : (Fin n → ZMod p) → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) (r : Fin n → ZMod p) :
    ‖fourierCoeff p h r‖ ≤ 1 := by
  have h1 := sum_norm_fourierCoeff_sq_le_one p h hh
  have h2 : ‖fourierCoeff p h r‖ ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun r => ‖fourierCoeff p h r‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r)) h1
  nlinarith [norm_nonneg (fourierCoeff p h r)]

lemma maxCoeff_le_one (h : (Fin n → ZMod p) → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) : maxCoeff p h ≤ 1 :=
  Finset.sup'_le _ _ fun r _ => norm_fourierCoeff_le_one p h hh r

/-- `‖h‖_{U²}⁴ = ∑_r |ĥ(r)|⁴ ≤ (∑_r |ĥ(r)|²) max_r |ĥ(r)|² ≤ max_r |ĥ(r)|²` for `|h| ≤ 1` ([GM] L4248). -/
lemma gowersNorm_two_pow_four_le (h : (Fin n → ZMod p) → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) :
    gowersNorm 2 h ^ 4 ≤ maxCoeff p h ^ 2 := by
  rw [gowersNorm_two_pow_four]
  have hpars := sum_norm_fourierCoeff_sq_le_one p h hh
  set M := maxCoeff p h
  calc ∑ ξ, ‖fourierCoeff p h ξ‖ ^ 4 ≤ ∑ ξ, M ^ 2 * ‖fourierCoeff p h ξ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        have h1 : ‖fourierCoeff p h ξ‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_le_maxCoeff p h ξ) 2
        calc ‖fourierCoeff p h ξ‖ ^ 4 = ‖fourierCoeff p h ξ‖ ^ 2 * ‖fourierCoeff p h ξ‖ ^ 2 := by ring
          _ ≤ M ^ 2 * ‖fourierCoeff p h ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = M ^ 2 * ∑ ξ, ‖fourierCoeff p h ξ‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hpars (sq_nonneg _)
    _ = M ^ 2 := mul_one _

/-- **Fourier reduction** ([GM] L4247-L4250), `k = m + 2`, `G = 𝔽_pⁿ`, `f : G → 𝔻`,
`δ ≤ ‖f‖_{U^k}` (`δ ≥ 0`):
`δ^{2^k} ≤ ‖f‖_{U^k}^{2^k} = 𝔼_{a_1..a_{k-2}} ‖d_{a_1}⋯d_{a_{k-2}} f‖_{U²}⁴ ≤ 𝔼_a max_r |(d_{a_1}⋯d_{a_{k-2}} f)^(r)|²`. -/
theorem fourier_reduction (m : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ gowersNorm (m + 2) f) :
    δ ^ (2 ^ (m + 2)) ≤ gowersNorm (m + 2) f ^ (2 ^ (m + 2)) ∧
    gowersNorm (m + 2) f ^ (2 ^ (m + 2)) =
      𝔼 a : Fin m → (Fin n → ZMod p), gowersNorm 2 (mderIter m a f) ^ 4 ∧
    𝔼 a : Fin m → (Fin n → ZMod p), gowersNorm 2 (mderIter m a f) ^ 4 ≤
      𝔼 a : Fin m → (Fin n → ZMod p), maxCoeff p (mderIter m a f) ^ 2 := by
  refine ⟨pow_le_pow_left₀ hδ0 hδ _, ?_, ?_⟩
  · have h1 := (gowersCubeAvg_eq_ofReal (m + 2) (by omega) f).2
    rw [gowersCubeAvg_add_two] at h1
    have h2 : ∀ a : Fin m → (Fin n → ZMod p), gowersCubeAvg 2 (mderIter m a f) =
        ((gowersNorm 2 (mderIter m a f) ^ 4 : ℝ) : ℂ) :=
      fun a => (gowersCubeAvg_eq_ofReal 2 (by omega) _).2
    simp only [h2] at h1
    rw [← Complex.ofReal_expect] at h1
    exact (Complex.ofReal_injective h1).symm
  · exact Finset.expect_le_expect fun a _ =>
      gowersNorm_two_pow_four_le p _ (norm_mderIter_le m a hf)

/-- **Dense set `A`** ([GM] L4251-L4253), `k = m + 2`, `0 < δ`, `f : G → 𝔻` and
`δ^{2^k} ≤ 𝔼_a max_r |(d_a f)^(r)|²`: there are a map `φ : G^{k-2} → G` with `φ(a)` a maximising frequency of
`d_{a_1}⋯d_{a_{k-2}} f`, and `A ⊆ G^{k-2}` of size `≥ (δ^{2^k}/2) |G|^{k-2}` with `|(d_a f)^(φ(a))| ≥ δ^{2^{k-1}}/2`
for `a ∈ A`. -/
theorem dense_set_A (m : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hred : δ ^ (2 ^ (m + 2)) ≤ 𝔼 a : Fin m → (Fin n → ZMod p), maxCoeff p (mderIter m a f) ^ 2) :
    ∃ (φ : (Fin m → (Fin n → ZMod p)) → (Fin n → ZMod p)) (A : Finset (Fin m → (Fin n → ZMod p))),
      (∀ a r, ‖fourierCoeff p (mderIter m a f) r‖ ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖) ∧
      δ ^ (2 ^ (m + 2)) / 2 * (Fintype.card (Fin m → (Fin n → ZMod p)) : ℝ) ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, δ ^ (2 ^ (m + 1)) / 2 ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ := by
  classical
  have hmax : ∀ a : Fin m → (Fin n → ZMod p), ∃ r, ∀ s, ‖fourierCoeff p (mderIter m a f) s‖ ≤
      ‖fourierCoeff p (mderIter m a f) r‖ := fun a => by
    obtain ⟨r, -, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → ZMod p))
      (fun s => ‖fourierCoeff p (mderIter m a f) s‖) Finset.univ_nonempty
    exact ⟨r, fun s => hr s (Finset.mem_univ s)⟩
  choose φ hφ using hmax
  have hM : ∀ a, maxCoeff p (mderIter m a f) = ‖fourierCoeff p (mderIter m a f) (φ a)‖ := fun a =>
    le_antisymm (Finset.sup'_le _ _ fun s _ => hφ a s) (norm_fourierCoeff_le_maxCoeff p _ _)
  set T : ℝ := δ ^ (2 ^ (m + 2)) / 2 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨φ, Finset.univ.filter fun a => T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2, hφ, ?_, ?_⟩
  · set N : ℝ := (Fintype.card (Fin m → (Fin n → ZMod p)) : ℝ) with hN
    have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    set A := Finset.univ.filter fun a : Fin m → (Fin n → ZMod p) =>
      T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2 with hA
    have hsum : δ ^ (2 ^ (m + 2)) * N ≤ ∑ a, ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2 := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hred
      simp only [hM] at hred
      rw [le_div_iff₀ hN0] at hred
      exact hred
    have hc : ((Finset.univ.filter fun a : Fin m → (Fin n → ZMod p) =>
        ¬ T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2).card : ℝ) = N - A.card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → (Fin n → ZMod p))))
        (fun a => T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2)
      rw [Finset.card_univ] at this
      rw [hN, hA, eq_sub_iff_add_eq, add_comm]
      exact_mod_cast this
    have h1 : ∑ a, ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2 ≤ A.card * 1 + (N - A.card) * T := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a => T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2)]
      refine add_le_add ?_ ?_
      · calc _ ≤ ∑ _a ∈ A, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
              have := norm_fourierCoeff_le_one p _ (norm_mderIter_le m a hf) (φ a)
              exact pow_le_one₀ (norm_nonneg _) this
          _ = A.card * 1 := by simp
      · rw [← hc]
        calc _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin m → (Fin n → ZMod p) =>
              ¬ T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2), T :=
              Finset.sum_le_sum fun a ha => (not_le.1 (Finset.mem_filter.1 ha).2).le
          _ = _ := by simp [mul_comm]
    have : δ ^ (2 ^ (m + 2)) * N = 2 * T * N := by rw [hT]; ring
    nlinarith
  · intro a ha
    have h1 : T ≤ ‖fourierCoeff p (mderIter m a f) (φ a)‖ ^ 2 := (Finset.mem_filter.1 ha).2
    have h2 : (δ ^ (2 ^ (m + 1)) / 2) ^ 2 ≤ T := by
      rw [hT, div_pow, ← pow_mul, show 2 ^ (m + 1) * 2 = 2 ^ (m + 2) by ring]
      have : 0 ≤ δ ^ (2 ^ (m + 2)) := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 (h2.trans h1)

end fourier

end GM
end RestrictedAPInverse
