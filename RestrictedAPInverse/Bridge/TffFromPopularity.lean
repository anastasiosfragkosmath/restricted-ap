module

public import RestrictedAPInverse.Marton.PopularTranslate
public import RestrictedAPInverse.Symmetry.Step3

/-!
# [GGMT2] Appendix C: the (tff) hypothesis from popularity

[GGMT2] L1234-1236 (the source does not prove this step; it is proved here): if the per-point
correlations `|𝔼_x f(x+h) conj f(x) e_p(-ξ(h)·x)| ≥ c` hold for `h ∈ H'` and `ξ h = 2 M h + ξ₀` on
at least `ρ pⁿ` points of `H'`, then `c ρ ≤ 𝔼_h |𝔼_x f(x+h) conj f(x) e_p(-(2 M h + ξ₀)·x)|`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix Pointwise

namespace RestrictedAPInverse.Bridge

open RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

/-- **The `tff` step of [GGMT2] Appendix C.** -/
theorem tff_of_popular (f : (Fin n → ZMod p) → ℂ) (H' : Finset (Fin n → ZMod p))
    (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) (c : ℝ) (hc : 0 ≤ c)
    (hcorr : ∀ h ∈ H', c ≤ ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ : Fin n → ZMod p) (ρ : ℝ)
    (hρ : ρ ≤ ((H'.filter fun h => ξ h = (2 : ZMod p) • (M *ᵥ h) + ξ₀).card : ℝ) / (p : ℝ) ^ n) :
    c * ρ ≤ 𝔼 h, ‖𝔼 x, f (x + h) * conj (f x) *
      ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖ := by
  classical
  set S := H'.filter fun h => ξ h = (2 : ZMod p) • (M *ᵥ h) + ξ₀ with hS
  have hpt : ∀ h : Fin n → ZMod p, (if h ∈ S then c else 0) ≤ ‖𝔼 x, f (x + h) * conj (f x) *
      ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖ := by
    intro h
    by_cases hh : h ∈ S
    · simp only [hh, ↓reduceIte]
      obtain ⟨hH, he⟩ := Finset.mem_filter.1 hh
      rw [← he]; exact hcorr h hH
    · simp only [hh, ↓reduceIte]; exact norm_nonneg _
  have h1 : 𝔼 h : Fin n → ZMod p, (if h ∈ S then c else 0) ≤ _ :=
    Finset.expect_le_expect fun h _ => hpt h
  refine le_trans ?_ h1
  have hcard : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by simp [ZMod.card]
  have : 𝔼 h : Fin n → ZMod p, (if h ∈ S then c else 0) = c * (S.card : ℝ) / (p : ℝ) ^ n := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, hcard, mul_comm]
  rw [this, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hρ hc

/-- **Combined bridge**: doubling of the graph of `ξ` on `H'` plus per-point correlation `c` gives
(tff) with `δ = c · (|H'| / pⁿ) / (p K^(256 p³+1))²`. -/
theorem tff_of_graph_doubling (hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
    (H' : Finset (Fin n → ZMod p)) (hne : H'.Nonempty)
    (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) (c : ℝ) (hc : 0 ≤ c)
    (hcorr : ∀ h ∈ H', c ≤ ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖) {K : ℝ}
    (hK : Nat.card (Marton.graphSet H' ξ + Marton.graphSet H' ξ : Set _) ≤
      K * (Marton.graphSet H' ξ).ncard) :
    ∃ (M : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ : Fin n → ZMod p),
      c * (((H'.card : ℝ) / (p : ℝ) ^ n) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2) ≤
        𝔼 h, ‖𝔼 x, f (x + h) * conj (f x) *
          ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖ := by
  obtain ⟨M, ξ₀, hM⟩ := Marton.graph_popular_translate_matrix hp H' hne ξ hK
  refine ⟨M, ξ₀, tff_of_popular f H' ξ c hc hcorr M ξ₀ _ ?_⟩
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right hM (by positivity)

end RestrictedAPInverse.Bridge
