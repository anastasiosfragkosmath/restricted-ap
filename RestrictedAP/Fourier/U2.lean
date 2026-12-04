module

public import RestrictedAP.Fourier.Basic
public import RestrictedAP.Frozen.HasInverseBound
public import RestrictedAP.Basic.GowersNorm

/-!
# The elementary `U²` inverse bound

Lemma 2.3 (`lem:u2-inverse`) of the source: on `𝔽_p^m`, `‖f‖_{U²}⁴ = ∑_ξ |f̂(ξ)|⁴`, and a
`1`-bounded `f` with `‖f‖_{U²} > t > 0` has some Fourier coefficient with `|f̂(ξ)| > t²`.
This gives `HasInverseBound p 2 (fun t => t ^ 2)`, with the linear phase `P = ∑ ξ_i X_i`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

section cube

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma gowersCubeAvg_two (f : G → ℂ) :
    gowersCubeAvg 2 f = 𝔼 x : G, 𝔼 a : G, 𝔼 b : G,
      f x * conj (f (x + a)) * conj (f (x + b)) * f (x + a + b) := by
  unfold gowersCubeAvg
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Fintype.expect_equiv (piFinTwoEquiv fun _ : Fin 2 => G).symm _ _ (fun q => rfl)]
  rw [Finset.univ_product_univ.symm, Finset.expect_product]
  refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
  rw [← Fintype.prod_equiv (piFinTwoEquiv fun _ : Fin 2 => Fin 2).symm
    (fun q : Fin 2 × Fin 2 => _) _ (fun q => rfl)]
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, add_assoc]
  simp
  ring

end cube

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

lemma expect_shift {G : Type*} [AddCommGroup G] [Fintype G] (x : G) (F : G → G → ℂ) :
    𝔼 z, 𝔼 y, F z y = 𝔼 a, 𝔼 b, F (x + a) (x + b) := by
  rw [← Fintype.expect_equiv (Equiv.addLeft x) (fun a => 𝔼 y, F (x + a) y) (fun z => 𝔼 y, F z y)
    (fun a => rfl)]
  refine Finset.expect_congr rfl fun a _ => ?_
  exact (Fintype.expect_equiv (Equiv.addLeft x) (fun b => F (x + a) (x + b)) (F (x + a))
    (fun b => rfl)).symm

lemma expect_four (a b c d : (Fin m → ZMod p) → ℂ) :
    (𝔼 w, a w) * ((𝔼 y, b y) * ((𝔼 z, c z) * 𝔼 x, d x)) =
      𝔼 x, 𝔼 z, 𝔼 y, 𝔼 w, a w * (b y * (c z * d x)) := by
  simp only [Finset.mul_expect, Finset.expect_mul]

/-- `‖f‖_{U²}⁴ = ∑_ξ |f̂(ξ)|⁴`, in complex form. -/
theorem gowersCubeAvg_two_eq_sum (f : (Fin m → ZMod p) → ℂ) :
    gowersCubeAvg 2 f = ∑ ξ, (fourierCoeff p f ξ * conj (fourierCoeff p f ξ)) ^ 2 := by
  classical
  have h1 : ∀ ξ : Fin m → ZMod p, (fourierCoeff p f ξ * conj (fourierCoeff p f ξ)) ^ 2 =
      𝔼 x, 𝔼 z, 𝔼 y, 𝔼 w, (f w * ep p (-(ξ ⬝ᵥ w))) * ((conj (f y) * ep p (ξ ⬝ᵥ y)) *
        ((conj (f z) * ep p (ξ ⬝ᵥ z)) * (f x * ep p (-(ξ ⬝ᵥ x))))) := by
    intro ξ
    rw [← expect_four]
    have : (fourierCoeff p f ξ * conj (fourierCoeff p f ξ)) ^ 2 =
        fourierCoeff p f ξ * (conj (fourierCoeff p f ξ) *
          (conj (fourierCoeff p f ξ) * fourierCoeff p f ξ)) := by ring
    rw [this, conj_fourierCoeff]
    rfl
  simp only [h1]
  have h2 : ∀ x z y : Fin m → ZMod p,
      𝔼 w : Fin m → ZMod p, ∑ ξ : Fin m → ZMod p, (f w * ep p (-(ξ ⬝ᵥ w))) *
        ((conj (f y) * ep p (ξ ⬝ᵥ y)) * ((conj (f z) * ep p (ξ ⬝ᵥ z)) *
          (f x * ep p (-(ξ ⬝ᵥ x))))) = f (y + z - x) * conj (f y) * conj (f z) * f x := by
    intro x z y
    rw [← expect_mul_sum_ep p (fun w => f w * conj (f y) * conj (f z) * f x) (y + z - x)]
    refine Finset.expect_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have : ep p (ξ ⬝ᵥ (y + z - x - w)) =
        ep p (-(ξ ⬝ᵥ w)) * ep p (ξ ⬝ᵥ y) * ep p (ξ ⬝ᵥ z) * ep p (-(ξ ⬝ᵥ x)) := by
      simp only [← ep_add]
      congr 1
      simp only [dotProduct_sub, dotProduct_add]
      ring
    rw [this]
    ring
  simp_rw [← Finset.expect_sum_comm]
  simp only [h2]
  rw [gowersCubeAvg_two]
  refine Finset.expect_congr rfl fun x _ => ?_
  symm
  refine (expect_shift x _).trans ?_
  refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
  have : x + b + (x + a) - x = x + a + b := by abel
  rw [this]
  ring

/-- `‖f‖_{U²}⁴ = ∑_ξ |f̂(ξ)|⁴`. -/
theorem gowersNorm_two_pow_four (f : (Fin m → ZMod p) → ℂ) :
    gowersNorm 2 f ^ 4 = ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 4 := by
  have h := (gowersCubeAvg_eq_ofReal 2 (by norm_num) f).2
  rw [gowersCubeAvg_two_eq_sum p f] at h
  simp only [Complex.mul_conj'] at h
  have h' : ((∑ ξ, ‖fourierCoeff p f ξ‖ ^ 4 : ℝ) : ℂ) = ((gowersNorm 2 f ^ 4 : ℝ) : ℂ) := by
    push_cast at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  exact (Complex.ofReal_injective h').symm

/-- **Lemma 2.3 (`lem:u2-inverse`).** A `1`-bounded `f` with `‖f‖_{U²} > t > 0` has a Fourier
coefficient `|f̂(ξ)| > t²`. -/
theorem exists_norm_fourierCoeff_gt (f : (Fin m → ZMod p) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) (hN : t < gowersNorm 2 f) :
    ∃ ξ, t ^ 2 < ‖fourierCoeff p f ξ‖ := by
  obtain ⟨ξ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → ZMod p))
    (fun ξ => ‖fourierCoeff p f ξ‖) Finset.univ_nonempty
  refine ⟨ξ₀, ?_⟩
  set M := ‖fourierCoeff p f ξ₀‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hpars : ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 2 ≤ 1 := by
    rw [sum_norm_fourierCoeff_sq]
    calc 𝔼 x, ‖f x‖ ^ 2 ≤ 𝔼 _x : Fin m → ZMod p, (1 : ℝ) :=
          Finset.expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
      _ = 1 := by simp
  have h4 : gowersNorm 2 f ^ 4 ≤ M ^ 2 := by
    rw [gowersNorm_two_pow_four]
    calc ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 4 ≤ ∑ ξ, M ^ 2 * ‖fourierCoeff p f ξ‖ ^ 2 := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          have h1 : ‖fourierCoeff p f ξ‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hmax ξ (Finset.mem_univ _)) 2
          calc ‖fourierCoeff p f ξ‖ ^ 4 = ‖fourierCoeff p f ξ‖ ^ 2 * ‖fourierCoeff p f ξ‖ ^ 2 := by
                ring
            _ ≤ M ^ 2 * ‖fourierCoeff p f ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = M ^ 2 * ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hpars (sq_nonneg _)
      _ = M ^ 2 := mul_one _
  by_contra hcon
  have hle : M ≤ t ^ 2 := not_lt.1 hcon
  have : M ^ 2 ≤ t ^ 4 := by
    calc M ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ hM0 hle 2
      _ = t ^ 4 := by ring
  have h5 : t ^ 4 < gowersNorm 2 f ^ 4 := pow_lt_pow_left₀ hN ht.le (by norm_num)
  linarith

/-- The `U²` inverse bound over `𝔽_p`, dimension-independently, with `I(t) = t²`. -/
theorem hasInverseBound_two : HasInverseBound p 2 (fun t => t ^ 2) := by
  intro m _ h hh t ht0 _ htN
  obtain ⟨ξ, hξ⟩ := exists_norm_fourierCoeff_gt p h hh ht0 htN
  refine ⟨∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  · have : ∀ u : Fin m → ZMod p,
        MvPolynomial.eval u (∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i) = ξ ⬝ᵥ u := by
      intro u
      simp [dotProduct]
    simp only [this]
    exact hξ.le

end RestrictedAP
