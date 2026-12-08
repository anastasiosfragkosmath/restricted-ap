module

public import RestrictedAPInverse.Fourier.U2

/-!
# [GM] Lemma `l4bound`: the Fourier `L^4` bound for correlation averages

Node `GM.l4bound` ([GM] L567-L574, implicit in Gowers' "A new proof of Szemerédi's theorem"): for `f, g : 𝔽_pᵐ → 𝔻`,
`(𝔼_d |𝔼_x conj f(x) g(x + d)|²)² ≤ min {∑_r |f̂(r)|⁴, ∑_r |ĝ(r)|⁴}`.

The proof follows the source: `𝔼_d |𝔼_x conj f(x) g(x+d)|² = ∑_r |ĝ(r)|²|f̂(r)|²` (the Fourier transform of the correlation
is `conj f̂ · ĝ`, then Parseval), Cauchy–Schwarz, and `∑_r |ĝ(r)|⁴ ≤ ∑_r |ĝ(r)|² ≤ 1`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

/-- The Fourier transform of the correlation `d ↦ 𝔼_x conj f(x) g(x + d)` is `conj f̂ · ĝ`. -/
lemma fourierCoeff_correlation (f g : (Fin m → ZMod p) → ℂ) (ξ : Fin m → ZMod p) :
    fourierCoeff p (fun d => 𝔼 x, conj (f x) * g (x + d)) ξ =
      conj (fourierCoeff p f ξ) * fourierCoeff p g ξ := by
  have inner : ∀ x : Fin m → ZMod p, 𝔼 d, conj (f x) * g (x + d) * ep p (-(ξ ⬝ᵥ d)) =
      conj (f x) * ep p (ξ ⬝ᵥ x) * fourierCoeff p g ξ := by
    intro x
    have h : fourierCoeff p g ξ = 𝔼 d, g (x + d) * ep p (-(ξ ⬝ᵥ (x + d))) :=
      (Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun d => rfl)).symm
    rw [h, Finset.mul_expect]
    refine Finset.expect_congr rfl fun d _ => ?_
    have : ep p (-(ξ ⬝ᵥ d)) = ep p (ξ ⬝ᵥ x) * ep p (-(ξ ⬝ᵥ (x + d))) := by
      rw [← ep_add, dotProduct_add]; congr 1; ring
    rw [this]; ring
  have hR : conj (fourierCoeff p f ξ) * fourierCoeff p g ξ =
      𝔼 x, conj (f x) * ep p (ξ ⬝ᵥ x) * fourierCoeff p g ξ := by
    rw [conj_fourierCoeff, Finset.expect_mul]
  rw [hR]
  show 𝔼 d, (𝔼 x, conj (f x) * g (x + d)) * ep p (-(ξ ⬝ᵥ d)) = _
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm]
  simp only [inner]

lemma expect_norm_correlation_sq (f g : (Fin m → ZMod p) → ℂ) :
    𝔼 d, ‖𝔼 x, conj (f x) * g (x + d)‖ ^ 2 = ∑ r, ‖fourierCoeff p f r‖ ^ 2 * ‖fourierCoeff p g r‖ ^ 2 := by
  rw [← sum_norm_fourierCoeff_sq p (fun d => 𝔼 x, conj (f x) * g (x + d))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [fourierCoeff_correlation, norm_mul, Complex.norm_conj, mul_pow, mul_comm]

lemma sum_norm_fourierCoeff_sq_le_one (g : (Fin m → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ r, ‖fourierCoeff p g r‖ ^ 2 ≤ 1 := by
  rw [sum_norm_fourierCoeff_sq]
  calc 𝔼 x, ‖g x‖ ^ 2 ≤ 𝔼 _x : Fin m → ZMod p, (1 : ℝ) :=
        Finset.expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hg x)
    _ = 1 := by simp

lemma l4bound_aux (f g : (Fin m → ZMod p) → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    (𝔼 d, ‖𝔼 x, conj (f x) * g (x + d)‖ ^ 2) ^ 2 ≤ ∑ r, ‖fourierCoeff p f r‖ ^ 4 := by
  rw [expect_norm_correlation_sq]
  have h1 : (∑ r, ‖fourierCoeff p f r‖ ^ 2 * ‖fourierCoeff p g r‖ ^ 2) ^ 2 ≤
      (∑ r, (‖fourierCoeff p f r‖ ^ 2) ^ 2) * ∑ r, (‖fourierCoeff p g r‖ ^ 2) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs := sum_norm_fourierCoeff_sq_le_one p g hg
  have h2 : ∑ r, (‖fourierCoeff p g r‖ ^ 2) ^ 2 ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun r _ => ?_) hs
    have hr : ‖fourierCoeff p g r‖ ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (f := fun r => ‖fourierCoeff p g r‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)) hs
    nlinarith [sq_nonneg (‖fourierCoeff p g r‖ ^ 2)]
  have h3 : 0 ≤ ∑ r, (‖fourierCoeff p f r‖ ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ _ := h1
    _ ≤ (∑ r, (‖fourierCoeff p f r‖ ^ 2) ^ 2) * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = ∑ r, ‖fourierCoeff p f r‖ ^ 4 := by
      rw [mul_one]; exact Finset.sum_congr rfl fun r _ => by ring

/-- **`GM.l4bound`** ([GM] L567-L568, proof L570-L574): for `f, g : 𝔽_pᵐ → 𝔻`,
`(𝔼_d |𝔼_x conj f(x) g(x + d)|²)² ≤ min {∑_r |f̂(r)|⁴, ∑_r |ĝ(r)|⁴}`. -/
theorem l4bound (f g : (Fin m → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    (𝔼 d, ‖𝔼 x, conj (f x) * g (x + d)‖ ^ 2) ^ 2 ≤
      min (∑ r, ‖fourierCoeff p f r‖ ^ 4) (∑ r, ‖fourierCoeff p g r‖ ^ 4) := by
  refine le_min (l4bound_aux p f g hg) ?_
  have h := l4bound_aux p g f hf
  have e : 𝔼 d, ‖𝔼 x, conj (g x) * f (x + d)‖ ^ 2 = 𝔼 d, ‖𝔼 x, conj (f x) * g (x + d)‖ ^ 2 := by
    rw [expect_norm_correlation_sq, expect_norm_correlation_sq]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  rwa [e] at h

end GM
end RestrictedAPInverse
