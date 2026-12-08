module

public import RestrictedAPInverse.Phase.Bias

/-!
# Elementary properties of the polynomial-bias norms ([GT] Definition 2.1)

Monotonicity in the degree, invariance under modulation by a polynomial phase of low degree,
conjugation symmetry, the triangle inequality, translation invariance (global and to a coset), and
extraction of a near-maximal polynomial ([GGMT2] Appendix C).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace Phase

variable {p n : ℕ} [Fact p.Prime]

local notation "𝔽" => (Fin n → ZMod p)

instance instNonemptyPoly (d : ℕ) :
    Nonempty {P : MvPolynomial (Fin n) (ZMod p) // P.totalDegree ≤ d - 1} :=
  ⟨⟨0, by simp⟩⟩

/-- The supremum is nonnegative. -/
theorem polyBias_nonneg (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ) : 0 ≤ polyBias d B f :=
  (norm_nonneg _).trans (le_polyBias d B f 0 (by simp))

/-- Monotonicity in the degree. -/
theorem polyBias_mono (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ) :
    polyBias d B f ≤ polyBias (d + 1) B f := by
  refine ciSup_le fun P => ?_
  exact le_polyBias (d + 1) B f P.1 (P.2.trans (by omega))

/-- To bound the bias norm it suffices to bound every admissible phase. -/
theorem polyBias_le_of_forall {d : ℕ} {B : Finset 𝔽} {f : 𝔽 → ℂ} {c : ℝ}
    (h : ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ d - 1 →
      ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P)‖ ≤ c) : polyBias d B f ≤ c :=
  ciSup_le fun P => h P.1 P.2

/-- Modulating by a polynomial phase of degree `≤ d - 1` does not increase the norm. -/
theorem polyBias_mul_ep_poly_le (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ)
    (Q : MvPolynomial (Fin n) (ZMod p)) (hQ : Q.totalDegree ≤ d - 1) :
    polyBias d B (fun x => f x * ep p (MvPolynomial.eval x Q)) ≤ polyBias d B f := by
  refine polyBias_le_of_forall fun P hP => ?_
  have h : ‖𝔼 x ∈ B, f x * ep p (MvPolynomial.eval x Q) * ep p (-MvPolynomial.eval x P)‖
      = ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x (P - Q))‖ := by
    congr 1
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [mul_assoc, ← ep_add]
    simp only [map_sub]
    congr 2; ring
  rw [h]
  exact le_polyBias d B f _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le hP hQ))

/-- Invariance under modulation by a polynomial phase of degree `≤ d - 1`. -/
theorem polyBias_mul_ep_poly (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ)
    (Q : MvPolynomial (Fin n) (ZMod p)) (hQ : Q.totalDegree ≤ d - 1) :
    polyBias d B (fun x => f x * ep p (MvPolynomial.eval x Q)) = polyBias d B f := by
  refine le_antisymm (polyBias_mul_ep_poly_le d B f Q hQ) ?_
  have := polyBias_mul_ep_poly_le d B (fun x => f x * ep p (MvPolynomial.eval x Q)) (-Q)
    (by simpa using hQ)
  convert this using 2
  funext x
  simp only [map_neg, mul_assoc, ← ep_add, add_neg_cancel, ep_zero, mul_one]

/-- Conjugation does not increase the norm. -/
theorem polyBias_conj_le (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ) :
    polyBias d B (fun x => conj (f x)) ≤ polyBias d B f := by
  refine polyBias_le_of_forall fun P hP => ?_
  have h : ‖𝔼 x ∈ B, conj (f x) * ep p (-MvPolynomial.eval x P)‖
      = ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x (-P))‖ := by
    rw [← Complex.norm_conj (𝔼 x ∈ B, conj (f x) * ep p (-MvPolynomial.eval x P))]
    congr 1
    simp only [map_expect, map_mul, conj_ep, Complex.conj_conj, map_neg, neg_neg]
  rw [h]
  exact le_polyBias d B f _ (by simpa using hP)

/-- Conjugation symmetry. -/
theorem polyBias_conj (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ) :
    polyBias d B (fun x => conj (f x)) = polyBias d B f := by
  refine le_antisymm (polyBias_conj_le d B f) ?_
  simpa using polyBias_conj_le d B (fun x => conj (f x))

/-- Triangle inequality. -/
theorem polyBias_add_le (d : ℕ) (B : Finset 𝔽) (f g : 𝔽 → ℂ) :
    polyBias d B (fun x => f x + g x) ≤ polyBias d B f + polyBias d B g := by
  refine polyBias_le_of_forall fun P hP => ?_
  have : 𝔼 x ∈ B, (f x + g x) * ep p (-MvPolynomial.eval x P)
      = (𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P))
        + 𝔼 x ∈ B, g x * ep p (-MvPolynomial.eval x P) := by
    simp only [add_mul, Finset.expect_add_distrib]
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (le_polyBias d B f P hP) (le_polyBias d B g P hP))

/-- Homogeneity. -/
theorem polyBias_smul (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ) (c : ℂ) :
    polyBias d B (fun x => c * f x) = ‖c‖ * polyBias d B f := by
  have key : ∀ (c : ℂ) (f : 𝔽 → ℂ), polyBias d B (fun x => c * f x) ≤ ‖c‖ * polyBias d B f := by
    intro c f
    refine polyBias_le_of_forall fun P hP => ?_
    have : 𝔼 x ∈ B, c * f x * ep p (-MvPolynomial.eval x P)
        = c * 𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P) := by
      rw [Finset.mul_expect]; simp only [mul_assoc]
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_polyBias d B f P hP) (norm_nonneg _)
  refine le_antisymm (key c f) ?_
  by_cases hc : c = 0
  · subst hc; simp only [norm_zero, zero_mul]; exact polyBias_nonneg _ _ _
  · have h := key c⁻¹ (fun x => c * f x)
    simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul, norm_inv] at h
    have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [le_inv_mul_iff₀ hn] at h
    exact h

/-- Near-maximal polynomial: from `polyBias d B f ≥ β > 0` extract an admissible phase with
`‖𝔼 f e(-P)‖ ≥ β / 2`. -/
theorem exists_poly_ge_half (d : ℕ) (B : Finset 𝔽) (f : 𝔽 → ℂ) {β : ℝ} (hβ : 0 < β)
    (h : β ≤ polyBias d B f) :
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ d - 1 ∧
      β / 2 ≤ ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P)‖ := by
  have hlt : β / 2 < ⨆ P : {P : MvPolynomial (Fin n) (ZMod p) // P.totalDegree ≤ d - 1},
      ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P.1)‖ := by
    have : ⨆ P : {P : MvPolynomial (Fin n) (ZMod p) // P.totalDegree ≤ d - 1},
      ‖𝔼 x ∈ B, f x * ep p (-MvPolynomial.eval x P.1)‖ = polyBias d B f := rfl
    rw [this]; linarith
  obtain ⟨P, hP⟩ := exists_lt_of_lt_ciSup hlt
  exact ⟨P.1, P.2, hP.le⟩


/-! ### Translation -/

/-- The polynomial `x ↦ P (x + s)`. -/
noncomputable def shiftPoly (s : 𝔽) (P : MvPolynomial (Fin n) (ZMod p)) : MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (s i)) P

theorem eval_shiftPoly (s x : 𝔽) (P : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial.eval x (shiftPoly s P) = MvPolynomial.eval (x + s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add a b ha hb => simp_all [shiftPoly]
  | mul_X a i ha => simp_all [shiftPoly]

theorem totalDegree_shiftPoly_le (s : 𝔽) (P : MvPolynomial (Fin n) (ZMod p)) :
    (shiftPoly s P).totalDegree ≤ P.totalDegree := by
  unfold shiftPoly
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun v hv => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((algebraMap (ZMod p) (MvPolynomial (Fin n) (ZMod p))) (P.coeff v)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ v.support, ((MvPolynomial.X i + MvPolynomial.C (s i) :
          MvPolynomial (Fin n) (ZMod p)) ^ v i).totalDegree
      ≤ ∑ i ∈ v.support, v i := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have : (MvPolynomial.X i + MvPolynomial.C (s i) :
            MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans
            (max_le (MvPolynomial.totalDegree_X i).le (by simp))
        nlinarith
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hv

theorem expect_coset_translate (W : Submodule (ZMod p) 𝔽) (y : 𝔽) (g : 𝔽 → ℂ) :
    𝔼 z ∈ cosetFinset W y, g z = 𝔼 x ∈ cosetFinset W 0, g (x + y) := by
  refine Finset.expect_nbij' (fun z => z - y) (fun x => x + y) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simpa [mem_cosetFinset] using (mem_cosetFinset W y z).1 hz
  · intro x hx; simpa [mem_cosetFinset] using (mem_cosetFinset W 0 x).1 hx
  · intro z _; simp
  · intro x _; simp
  · intro z _; simp

theorem polyBias_coset_translate_le (d : ℕ) (W : Submodule (ZMod p) 𝔽) (y : 𝔽) (f : 𝔽 → ℂ) :
    polyBias d (cosetFinset W 0) (fun x => f (x + y)) ≤ polyBias d (cosetFinset W y) f := by
  refine polyBias_le_of_forall fun P hP => ?_
  have h : 𝔼 x ∈ cosetFinset W 0, f (x + y) * ep p (-MvPolynomial.eval x P)
      = 𝔼 z ∈ cosetFinset W y, f z * ep p (-MvPolynomial.eval z (shiftPoly (-y) P)) := by
    rw [expect_coset_translate W y]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp [eval_shiftPoly]
  rw [h]
  exact le_polyBias d _ f _ ((totalDegree_shiftPoly_le _ _).trans hP)

theorem polyBias_coset_translate_ge (d : ℕ) (W : Submodule (ZMod p) 𝔽) (y : 𝔽) (f : 𝔽 → ℂ) :
    polyBias d (cosetFinset W y) f ≤ polyBias d (cosetFinset W 0) (fun x => f (x + y)) := by
  refine polyBias_le_of_forall fun P hP => ?_
  have h : 𝔼 z ∈ cosetFinset W y, f z * ep p (-MvPolynomial.eval z P)
      = 𝔼 x ∈ cosetFinset W 0, f (x + y) * ep p (-MvPolynomial.eval x (shiftPoly y P)) := by
    rw [expect_coset_translate W y]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp [eval_shiftPoly]
  rw [h]
  exact le_polyBias d _ _ _ ((totalDegree_shiftPoly_le _ _).trans hP)

/-- Translation to a coset: `‖f(· + y)‖_{u^d(W)} = ‖f‖_{u^d(y + W)}`. -/
theorem polyBias_coset_translate (d : ℕ) (W : Submodule (ZMod p) 𝔽) (y : 𝔽) (f : 𝔽 → ℂ) :
    polyBias d (cosetFinset W 0) (fun x => f (x + y)) = polyBias d (cosetFinset W y) f :=
  le_antisymm (polyBias_coset_translate_le d W y f) (polyBias_coset_translate_ge d W y f)

theorem cosetFinset_top (y : 𝔽) : cosetFinset (⊤ : Submodule (ZMod p) 𝔽) y = Finset.univ := by
  ext x; simp [mem_cosetFinset]

/-- Global translation invariance. -/
theorem polyBias_translate (d : ℕ) (y : 𝔽) (f : 𝔽 → ℂ) :
    polyBias d Finset.univ (fun x => f (x + y)) = polyBias d Finset.univ f := by
  have := polyBias_coset_translate d (⊤ : Submodule (ZMod p) 𝔽) y f
  simpa [cosetFinset_top] using this

end Phase
end RestrictedAPInverse
