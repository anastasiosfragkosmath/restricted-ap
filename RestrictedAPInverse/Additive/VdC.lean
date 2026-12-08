module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The two van der Corput steps used in [GT] Proposition 5.1

The inequality `vdc` of [GT] (line 724) is used in the proof of Proposition 5.1 (lines 822-831) in two
instances, eliminating first a factor `B(x, k)` (display `eq5.2c`) and then a factor `B(y, h₁, k)`
(display `eq5.2e`). This file proves exactly these two instances, in the form of one Cauchy-Schwarz
inequality and one expansion of a squared norm; the general statement `GT.cz` / `GT.eq.vdc` is the
business of other files. All names carry the suffix `Step` or the prefix `vdcStep` so as not to clash.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse.Additive

section cs

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Cauchy-Schwarz with a `1`-bounded factor: `|𝔼_i D_i T_i|² ≤ 𝔼_i |T_i|²`. -/
lemma norm_sq_expect_mul_le (D T : ι → ℂ) (hD : ∀ i, ‖D i‖ ≤ 1) :
    ‖𝔼 i, D i * T i‖ ^ 2 ≤ 𝔼 i, ‖T i‖ ^ 2 := by
  have h1 : ‖𝔼 i, D i * T i‖ ≤ 𝔼 i, ‖D i‖ * ‖T i‖ :=
    (RCLike.norm_expect_le (K := ℂ)).trans_eq (Finset.expect_congr rfl fun i _ => norm_mul _ _)
  calc ‖𝔼 i, D i * T i‖ ^ 2 ≤ (𝔼 i, ‖D i‖ * ‖T i‖) ^ 2 := by
        gcongr
    _ ≤ (𝔼 i, ‖D i‖ ^ 2) * 𝔼 i, ‖T i‖ ^ 2 := Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * 𝔼 i, ‖T i‖ ^ 2 := by
        gcongr
        calc 𝔼 i, ‖D i‖ ^ 2 ≤ 𝔼 _i : ι, (1 : ℝ) :=
              Finset.expect_le_expect fun i _ => pow_le_one₀ (norm_nonneg _) (hD i)
          _ = 1 := by simp
    _ = _ := one_mul _

end cs

section expansion

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Expansion of a squared norm of an average:
`|𝔼_h C(h)|² = 𝔼_{h, h₁} C(h + h₁) conj C(h)`. -/
lemma sq_norm_expect_eq (C : G → ℂ) :
    (((‖𝔼 h, C h‖ ^ 2 : ℝ)) : ℂ) = 𝔼 h, 𝔼 h₁, C (h + h₁) * conj (C h) := by
  have : ((‖𝔼 h, C h‖ ^ 2 : ℝ) : ℂ) = (𝔼 h, C h) * conj (𝔼 h, C h) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [this, map_expect, Finset.expect_mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ => ?_
  exact (Fintype.expect_equiv (Equiv.addLeft h) (fun h₁ => C (h + h₁) * conj (C h))
    (fun h' => C h' * conj (C h)) (fun _ => rfl)).symm

end expansion


section steps

variable {K G : Type*} [Fintype K] [Nonempty K] [AddCommGroup G] [Fintype G]

omit [Nonempty K] [AddCommGroup G] in
lemma expect_prod_eq {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (F : K → G → M) :
    𝔼 k, 𝔼 x, F k x = 𝔼 z : K × G, F z.1 z.2 := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- First van der Corput step (display `eq5.2c` of [GT]): Cauchy-Schwarz in `(k, x)`, which removes the
`1`-bounded factor `conj (a k x)`. -/
lemma vdcStep_first (a c : K → G → ℂ) (ha : ∀ k y, ‖a k y‖ ≤ 1) :
    ‖𝔼 k, 𝔼 x, 𝔼 h, c k h * a k (x + h) * conj (a k x)‖ ^ 2 ≤
      𝔼 k, 𝔼 x, ‖𝔼 h, c k h * a k (x + h)‖ ^ 2 := by
  have e1 : (𝔼 k, 𝔼 x, 𝔼 h, c k h * a k (x + h) * conj (a k x)) =
      𝔼 z : K × G, conj (a z.1 z.2) * 𝔼 h, c z.1 h * a z.1 (z.2 + h) := by
    rw [← expect_prod_eq (fun k x => conj (a k x) * 𝔼 h, c k h * a k (x + h))]
    refine Finset.expect_congr rfl fun k _ => Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun h _ => by ring
  rw [e1, expect_prod_eq (fun k x => ‖𝔼 h, c k h * a k (x + h)‖ ^ 2)]
  exact norm_sq_expect_mul_le (ι := K × G) _ _ (fun z => by simpa using ha z.1 z.2)

omit [Nonempty K] in
/-- The average appearing on the right of `vdcStep_first`, expanded (display `eq5.2d`): after the
substitution `y = x + h` the unknown bounded factor depends only on `(k, h₁)`. -/
lemma vdcStep_first_eq (a c : K → G → ℂ) :
    ((𝔼 k, 𝔼 x, ‖𝔼 h, c k h * a k (x + h)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 k, 𝔼 h₁, (𝔼 y, a k (y + h₁) * conj (a k y)) * 𝔼 h, c k (h + h₁) * conj (c k h) := by
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun k _ => ?_
  rw [Complex.ofReal_expect]
  have e1 : ∀ x, (((‖𝔼 h, c k h * a k (x + h)‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 h, 𝔼 h₁, (c k (h + h₁) * conj (c k h)) *
        (a k (x + h + h₁) * conj (a k (x + h))) := by
    intro x
    rw [sq_norm_expect_eq (fun h => c k h * a k (x + h))]
    refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun h₁ _ => ?_
    simp only [map_mul, add_assoc]
    ring
  simp_rw [e1]
  have e2 : ∀ h h₁ : G, (𝔼 x, (c k (h + h₁) * conj (c k h)) *
        (a k (x + h + h₁) * conj (a k (x + h)))) =
      (𝔼 y, a k (y + h₁) * conj (a k y)) * (c k (h + h₁) * conj (c k h)) := by
    intro h h₁
    rw [← Finset.mul_expect, mul_comm]
    congr 1
    exact Fintype.expect_equiv (Equiv.addRight h) _ _ (fun x => rfl)
  calc (𝔼 x, 𝔼 h, 𝔼 h₁, (c k (h + h₁) * conj (c k h)) *
          (a k (x + h + h₁) * conj (a k (x + h))))
      = 𝔼 h, 𝔼 h₁, 𝔼 x, (c k (h + h₁) * conj (c k h)) *
          (a k (x + h + h₁) * conj (a k (x + h))) := by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun h _ => ?_
        rw [Finset.expect_comm]
    _ = 𝔼 h, 𝔼 h₁, (𝔼 y, a k (y + h₁) * conj (a k y)) * (c k (h + h₁) * conj (c k h)) := by
        simp_rw [e2]
    _ = 𝔼 h₁, 𝔼 h, (𝔼 y, a k (y + h₁) * conj (a k y)) * (c k (h + h₁) * conj (c k h)) :=
        Finset.expect_comm _ _ _ |>.trans rfl
    _ = _ := by
        refine Finset.expect_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_expect]

/-- Second van der Corput step (display `eq5.2e`): Cauchy-Schwarz in `(k, h₁)`, which removes the
`1`-bounded factor `D k h₁`. -/
lemma vdcStep_second (D V : K → G → ℂ) (hD : ∀ k h, ‖D k h‖ ≤ 1) :
    ‖𝔼 k, 𝔼 h₁, D k h₁ * V k h₁‖ ^ 2 ≤ 𝔼 k, 𝔼 h₁, ‖V k h₁‖ ^ 2 := by
  rw [expect_prod_eq (fun k h₁ => D k h₁ * V k h₁),
    expect_prod_eq (fun k h₁ => ‖V k h₁‖ ^ 2)]
  exact norm_sq_expect_mul_le (ι := K × G) _ _ (fun z => hD z.1 z.2)

omit [Nonempty K] in
/-- The average on the right of `vdcStep_second`, expanded: the second-difference form of `eq5.2e`. -/
lemma vdcStep_second_eq (c : K → G → ℂ) :
    ((𝔼 k, 𝔼 h₁, ‖𝔼 h, c k (h + h₁) * conj (c k h)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 k, 𝔼 h₁, 𝔼 h, 𝔼 h₂, c k (h + h₁ + h₂) * conj (c k (h + h₂)) *
        conj (c k (h + h₁)) * c k h := by
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun k _ => ?_
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun h₁ _ => ?_
  rw [sq_norm_expect_eq (fun h => c k (h + h₁) * conj (c k h))]
  refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun h₂ _ => ?_
  simp only [map_mul, Complex.conj_conj]
  rw [add_right_comm h h₂ h₁]
  ring

/-- The two van der Corput steps of [GT] Proposition 5.1 together (`eq5.2b` to `eq5.2e`): for a
`1`-bounded family `a` and any weights `c`, the fourth power of
`|𝔼_{k,x,h} c(k,h) a(k, x+h) conj a(k, x)|` is bounded by the real number whose complex form is the
second-difference average. -/
theorem vdcStep_chain (a c : K → G → ℂ) (ha : ∀ k y, ‖a k y‖ ≤ 1) :
    ∃ r : ℝ, (r : ℂ) = 𝔼 k, 𝔼 h₁, 𝔼 h, 𝔼 h₂, c k (h + h₁ + h₂) * conj (c k (h + h₂)) *
        conj (c k (h + h₁)) * c k h ∧
      ‖𝔼 k, 𝔼 x, 𝔼 h, c k h * a k (x + h) * conj (a k x)‖ ^ 4 ≤ r := by
  set A1 : ℝ := 𝔼 k, 𝔼 x, ‖𝔼 h, c k h * a k (x + h)‖ ^ 2 with hA1
  set A2 : ℝ := 𝔼 k, 𝔼 h₁, ‖𝔼 h, c k (h + h₁) * conj (c k h)‖ ^ 2 with hA2
  have hA1nn : 0 ≤ A1 := Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  refine ⟨A2, (vdcStep_second_eq c).symm ▸ rfl, ?_⟩
  have h1 := vdcStep_first a c ha
  have hD : ∀ k h₁, ‖𝔼 y, a k (y + h₁) * conj (a k y)‖ ≤ 1 := by
    intro k h₁
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    calc 𝔼 y, ‖a k (y + h₁) * conj (a k y)‖ ≤ 𝔼 _y : G, (1 : ℝ) :=
          Finset.expect_le_expect fun y _ => by
            rw [norm_mul, Complex.norm_conj]
            nlinarith [ha k (y + h₁), ha k y, norm_nonneg (a k (y + h₁)), norm_nonneg (a k y)]
      _ = 1 := by simp
  have h2 := vdcStep_second (fun k h₁ => 𝔼 y, a k (y + h₁) * conj (a k y))
    (fun k h₁ => 𝔼 h, c k (h + h₁) * conj (c k h)) hD
  have h3 : ‖(A1 : ℂ)‖ ^ 2 ≤ A2 := by
    rw [hA1, vdcStep_first_eq]
    exact h2
  rw [Complex.norm_real, Real.norm_of_nonneg hA1nn] at h3
  calc ‖𝔼 k, 𝔼 x, 𝔼 h, c k h * a k (x + h) * conj (a k x)‖ ^ 4
      = (‖𝔼 k, 𝔼 x, 𝔼 h, c k h * a k (x + h) * conj (a k x)‖ ^ 2) ^ 2 := by ring
    _ ≤ A1 ^ 2 := by gcongr
    _ ≤ A2 := h3

end steps

end RestrictedAPInverse.Additive
