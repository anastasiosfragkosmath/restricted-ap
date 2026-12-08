module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Fourier.Basic

/-!
# Polynomial-bias norms

The quadratic-bias norms `u^d(B)` of [GT] §2 (Definition 2.1) are suprema of `|𝔼_{x∈B} f(x) e(-φ(x))|` over
(locally) polynomial phases `φ` of degree at most `d-1`. This project uses on `𝔽_pⁿ` the supremum over *global* polynomials `P` over `𝔽_p` of total degree at
most `d-1`, with the phase `e_p(-P(x))`. On a coset `y + W` this is at most [GT]'s `u^d(y+W)`; the root
theorem `RestrictedAPInverse.u3_inverse_odd` is stated directly in terms of such polynomials.

This is shared API: later files use it and add lemmas about it.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

/-- The polynomial-bias norm `‖f‖_{u^d(B)}`: the supremum over polynomials `P` over `𝔽_p` in `n`
variables of total degree at most `d - 1` of `|𝔼_{x∈B} f(x) e_p(-P(x))|`. -/
def polyBias (d : ℕ) (B : Finset (Fin n → ZMod p)) (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  ⨆ P : {P : MvPolynomial (Fin n) (ZMod p) // P.totalDegree ≤ d - 1},
    ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P.1)‖

/-- Every admissible polynomial phase is bounded by `‖f‖_∞`, so the supremum is a genuine supremum. -/
theorem bddAbove_polyBias (d : ℕ) (B : Finset (Fin n → ZMod p)) (f : (Fin n → ZMod p) → ℂ) :
    BddAbove (Set.range fun P : {P : MvPolynomial (Fin n) (ZMod p) // P.totalDegree ≤ d - 1} =>
      ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P.1)‖) := by
  refine ⟨∑ x : Fin n → ZMod p, ‖f x‖, ?_⟩
  rintro _ ⟨P, rfl⟩
  have hsum : ∑ x ∈ B, ‖f x‖ ≤ ∑ x : Fin n → ZMod p, ‖f x‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
  calc ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P.1)‖
      ≤ 𝔼 x ∈ B, ‖f x * ep p (-MvPolynomial.eval x P.1)‖ := RCLike.norm_expect_le (K := ℝ)
    _ = 𝔼 x ∈ B, ‖f x‖ := by simp only [norm_mul, norm_ep, mul_one]
    _ = (∑ x ∈ B, ‖f x‖) / B.card := Finset.expect_eq_sum_div_card _ _
    _ ≤ ∑ x ∈ B, ‖f x‖ := by
        rcases B.eq_empty_or_nonempty with rfl | hB
        · simp
        · exact div_le_self (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (by exact_mod_cast Finset.card_pos.mpr hB)
    _ ≤ ∑ x : Fin n → ZMod p, ‖f x‖ := hsum

/-- Each admissible polynomial phase is bounded by the polynomial-bias norm. -/
theorem le_polyBias (d : ℕ) (B : Finset (Fin n → ZMod p)) (f : (Fin n → ZMod p) → ℂ)
    (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ d - 1) :
    ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P)‖ ≤ polyBias d B f :=
  le_ciSup (bddAbove_polyBias d B f) ⟨P, hP⟩

open Classical in
/-- The coset `y + W` of a subspace `W ≤ 𝔽_pⁿ`, as a `Finset` (shared API for bias norms on cosets). -/
def cosetFinset (W : Submodule (ZMod p) (Fin n → ZMod p)) (y : Fin n → ZMod p) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter fun x => x - y ∈ W

theorem mem_cosetFinset (W : Submodule (ZMod p) (Fin n → ZMod p)) (y x : Fin n → ZMod p) :
    x ∈ cosetFinset W y ↔ x - y ∈ W := by
  classical
  simp [cosetFinset]

end RestrictedAPInverse
