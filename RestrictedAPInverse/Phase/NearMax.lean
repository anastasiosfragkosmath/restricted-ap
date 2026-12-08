module

public import RestrictedAPInverse.Phase.BiasProps

/-!
# From the `u³` bound to a quadratic polynomial ([GGMT2] Appendix C)

With `u³(𝔽_pⁿ)` read as the supremum over polynomials of total degree `≤ 2`,
`‖f‖_{u³} ≥ β > 0` gives a polynomial `φ` of total degree `≤ 2` with `|𝔼 f e_p(-φ)| ≥ β / 2`, in the
exact shape of the conclusion of `RestrictedAPInverse.u3_inverse_odd`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse
namespace Phase

variable {p n : ℕ} [Fact p.Prime]

theorem exists_quadratic_of_polyBias_three {f : (Fin n → ZMod p) → ℂ} {β : ℝ} (hβ : 0 < β)
    (h : β ≤ polyBias 3 Finset.univ f) :
    ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 2 ∧
      β / 2 ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x φ)‖ := by
  obtain ⟨P, hP, hb⟩ := exists_poly_ge_half 3 Finset.univ f hβ h
  exact ⟨P, by simpa using hP, hb⟩

end Phase
end RestrictedAPInverse
