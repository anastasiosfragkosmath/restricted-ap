module

public import RestrictedAPInverse.Fourier.U2
public import RestrictedAPInverse.Toolbox.GowersRecursion
public import RestrictedAPInverse.Additive.AddQuad
public import RestrictedAPInverse.Phase.Bias

/-!
# Fourier and `U²` statements of [GT] §1-2, in the form used by Proposition 5.1

Thin corollaries mapping these statements to the shared API of `RestrictedAPInverse.Fourier.*`,
`RestrictedAPInverse.Basic.GowersNorm` and `RestrictedAPInverse.Toolbox.GowersRecursion`:

* `GT.definition.1.5`: `shiftOp`, `nablaOp`;
* `GT.gundef`: the frozen `gowersCubeAvg`/`gowersNorm` (`gowersCubeAvg_eq_shiftOp_form`);
* `GT.eq.plancherel`: `fourier_inversion_and_plancherel`;
* `GT.eq.u24`: `u2_pow_four_eq_sum`;
* `GT.eq.u2-infty`: `fourierSup` (the supremum of the Fourier coefficients; see the note on `polyBias`);
* `GT.u2-inverse`: `u2_inverse`;
* `GT.eq.ud-recursive`: `gowersNorm_one_eq`, `gowersNorm_pow_eq_expect_shift`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse.Additive

/-- **`GT.definition.1.5`**: the shift operator `T^h f (x) = f (x + h)`. -/
def shiftOp {G H : Type*} [Add G] (h : G) (f : G → H) : G → H := fun x => f (x + h)

/-- **`GT.definition.1.5`**: the difference operator `(h · ∇) f (x) = f (x + h) - f (x)`. -/
def nablaOp {G H : Type*} [Add G] [Sub H] (h : G) (f : G → H) : G → H :=
  fun x => f (x + h) - f x

/-- **`GT.gundef`**: the cube average of the frozen definition is the average of
`∏_ω 𝒞^{|ω|} T^{ω·h} f (x)` (the definition `gowersCubeAvg` of `RestrictedAPInverse.Frozen.Definitions`). -/
theorem gowersCubeAvg_eq_shiftOp_form {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ)
    (f : G → ℂ) :
    gowersCubeAvg s f = 𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Fin 2,
      (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (shiftOp (∑ j, (ω j : ℕ) • h j) f x) := rfl

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- **`GT.eq.plancherel`**: Fourier inversion and Plancherel on `𝔽_pⁿ`. -/
theorem fourier_inversion_and_plancherel (f : (Fin n → ZMod p) → ℂ) :
    (∀ x, f x = ∑ ξ, fourierCoeff p f ξ * ep p (ξ ⬝ᵥ x)) ∧
      𝔼 x, ‖f x‖ ^ 2 = ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 2 :=
  ⟨fun x => fourier_inversion p f x, (sum_norm_fourierCoeff_sq p f).symm⟩

/-- **`GT.eq.u24`**: `‖f‖_{U²}⁴ = ∑_ξ |f̂(ξ)|⁴`. -/
theorem u2_pow_four_eq_sum (f : (Fin n → ZMod p) → ℂ) :
    gowersNorm 2 f ^ 4 = ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 4 :=
  gowersNorm_two_pow_four p f

/-- The supremum `sup_ξ |f̂(ξ)|` of the Fourier coefficients: the right-hand side of `GT.eq.u2-infty`,
`‖f‖_{u²} = sup_ξ |f̂(ξ)|`. -/
noncomputable def fourierSup (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  ⨆ ξ : Fin n → ZMod p, ‖fourierCoeff p f ξ‖

lemma norm_fourierCoeff_le_fourierSup (f : (Fin n → ZMod p) → ℂ) (ξ : Fin n → ZMod p) :
    ‖fourierCoeff p f ξ‖ ≤ fourierSup p f := by
  unfold fourierSup
  exact le_ciSup (f := fun ξ : Fin n → ZMod p => ‖fourierCoeff p f ξ‖)
    (Set.finite_range _).bddAbove ξ

lemma exists_norm_fourierCoeff_eq_fourierSup (f : (Fin n → ZMod p) → ℂ) :
    ∃ ξ, ‖fourierCoeff p f ξ‖ = fourierSup p f := by
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → ZMod p))
    (fun ξ => ‖fourierCoeff p f ξ‖) Finset.univ_nonempty
  refine ⟨ξ, le_antisymm (norm_fourierCoeff_le_fourierSup p f ξ) ?_⟩
  unfold fourierSup
  exact ciSup_le fun ξ' => hξ ξ' (Finset.mem_univ _)

/-- **`GT.u2-inverse`** ([GT] Proposition 2.2): for `1`-bounded `f`,
`sup_ξ |f̂(ξ)| ≤ ‖f‖_{U²} ≤ (sup_ξ |f̂(ξ)|)^{1/2}`. -/
theorem u2_inverse (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    fourierSup p f ≤ gowersNorm 2 f ∧ gowersNorm 2 f ≤ Real.sqrt (fourierSup p f) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_norm_fourierCoeff_eq_fourierSup p f
  have hU0 : 0 ≤ gowersNorm 2 f := (gowersCubeAvg_eq_ofReal 2 (by norm_num) f).1
  have hM0 : 0 ≤ fourierSup p f := hξ₀ ▸ norm_nonneg _
  have h4 := u2_pow_four_eq_sum p f
  constructor
  · have : fourierSup p f ^ 4 ≤ gowersNorm 2 f ^ 4 := by
      rw [h4, ← hξ₀]
      exact Finset.single_le_sum (f := fun ξ => ‖fourierCoeff p f ξ‖ ^ 4)
        (fun ξ _ => by positivity) (Finset.mem_univ ξ₀)
    exact le_of_pow_le_pow_left₀ (by norm_num) hU0 this
  · have hmax : ∀ ξ, ‖fourierCoeff p f ξ‖ ≤ ‖fourierCoeff p f ξ₀‖ := fun ξ =>
      hξ₀ ▸ norm_fourierCoeff_le_fourierSup p f ξ
    have h1 := gowersNorm_two_pow_four_le p f hf ξ₀ hmax
    rw [hξ₀] at h1
    have h2 : (gowersNorm 2 f ^ 2) ^ 2 ≤ fourierSup p f ^ 2 := by
      calc (gowersNorm 2 f ^ 2) ^ 2 = gowersNorm 2 f ^ 4 := by ring
        _ ≤ _ := h1
    have h3 : gowersNorm 2 f ^ 2 ≤ fourierSup p f :=
      le_of_pow_le_pow_left₀ (by norm_num) hM0 h2
    exact Real.le_sqrt_of_sq_le h3

section poly

omit [Fact p.Prime] in
lemma finsupp_deg_le_one {n : ℕ} (m : Fin n →₀ ℕ) (hm : Multiset.card (Finsupp.toMultiset m) ≤ 1) :
    m = 0 ∨ ∃ i, m = Finsupp.single i 1 := by
  have hm' : Multiset.toFinsupp (Finsupp.toMultiset m) = m := Finsupp.toMultiset_toFinsupp m
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h | h
  · left
    rw [Multiset.card_eq_zero] at h
    rw [← hm', h]; simp
  · right
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.1 h
    refine ⟨i, ?_⟩
    rw [← hm', hi]; simp

lemma exists_affine_of_totalDegree_le_one {n p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin n) (ZMod p))
    (hP : P.totalDegree ≤ 1) :
    ∃ (c : ZMod p) (ξ : Fin n → ZMod p), ∀ x : Fin n → ZMod p,
      MvPolynomial.eval x P = c + ξ ⬝ᵥ x := by
  classical
  refine ⟨P.coeff 0, fun i => P.coeff (Finsupp.single i 1), fun x => ?_⟩
  have hPeq : P = MvPolynomial.C (P.coeff 0) +
      ∑ i, MvPolynomial.C (P.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
    ext m
    rw [show ∀ a b : MvPolynomial (Fin n) (ZMod p), (a + b).coeff m = a.coeff m + b.coeff m from
      fun a b => rfl, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hm : m ∈ P.support
    · have hd : Multiset.card (Finsupp.toMultiset m) ≤ 1 := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.card_toMultiset]
        exact this.trans hP
      rcases finsupp_deg_le_one m hd with rfl | ⟨j, rfl⟩
      · simp [Finsupp.single_eq_zero]
      · have : ∀ i, (Finsupp.single i 1 = Finsupp.single j 1) ↔ i = j := fun i =>
          Finsupp.single_left_inj one_ne_zero
        have h0 : ¬ (0 = Finsupp.single j (1 : ℕ)) := fun h => by
          have := congrArg (fun f => f j) h; simp at this
        simp [this, h0]
    · have hc : P.coeff m = 0 := by simpa using hm
      rw [hc]
      have e1 : (if (0 : Fin n →₀ ℕ) = m then P.coeff 0 else 0) = 0 := by
        split_ifs with h
        · subst h; simpa using hm
        · rfl
      have e2 : ∑ i, P.coeff (Finsupp.single i 1) * (if Finsupp.single i 1 = m then (1 : ZMod p) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          split_ifs with hi
          · subst hi; simp at hm; simp [hm]
          · simp
      rw [e1, e2]; simp
  have := congrArg (MvPolynomial.eval x) hPeq
  rw [this]
  simp [dotProduct]

/-- **`GT.eq.u2-infty`**: the polynomial-bias norm `‖f‖_{u²}` of
`RestrictedAPInverse.polyBias` (global polynomials of degree `≤ 1`) is the supremum of the Fourier
coefficients, `‖f‖_{u²} = sup_ξ |f̂(ξ)|`. -/
theorem polyBias_two_univ_eq_fourierSup (f : (Fin n → ZMod p) → ℂ) :
    polyBias 2 (Finset.univ : Finset (Fin n → ZMod p)) f = fourierSup p f := by
  apply le_antisymm
  · unfold polyBias
    have : Nonempty {P : MvPolynomial (Fin n) (ZMod p) // P.totalDegree ≤ 2 - 1} :=
      ⟨⟨0, by simp⟩⟩
    refine ciSup_le fun P => ?_
    obtain ⟨c, ξ, hξ⟩ := exists_affine_of_totalDegree_le_one P.1 (by simpa using P.2)
    have : 𝔼 x ∈ (Finset.univ : Finset (Fin n → ZMod p)), f x * ep p (-MvPolynomial.eval x P.1) =
        ep p (-c) * fourierCoeff p f ξ := by
      unfold fourierCoeff
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [hξ x, neg_add, ep_add]
      ring
    rw [this, norm_mul, norm_ep, one_mul]
    exact norm_fourierCoeff_le_fourierSup p f ξ
  · unfold fourierSup
    refine ciSup_le fun ξ => ?_
    have hdeg : (∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i :
        MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 2 - 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X i).le
    have := le_polyBias 2 (Finset.univ : Finset (Fin n → ZMod p)) f _ hdeg
    refine le_trans (le_of_eq ?_) this
    unfold fourierCoeff
    refine congrArg _ (Finset.expect_congr rfl fun x _ => ?_)
    simp [dotProduct]

end poly

section recursion

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma gowersCubeAvg_conj (t : ℕ) (g : G → ℂ) :
    gowersCubeAvg t (fun x => conj (g x)) = conj (gowersCubeAvg t g) := by
  unfold gowersCubeAvg
  rw [map_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [map_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_conj]

lemma gowersNorm_conj (t : ℕ) (g : G → ℂ) :
    gowersNorm t (fun x => conj (g x)) = gowersNorm t g := by
  unfold gowersNorm
  rw [gowersCubeAvg_conj, Complex.norm_conj]

/-- **`GT.eq.ud-recursive`** for `d = 1`: `‖f‖_{U¹} = |𝔼 f|`. -/
theorem gowersNorm_one_eq (f : G → ℂ) : gowersNorm 1 f = ‖𝔼 x, f x‖ := by
  have h := gowersCubeAvg_succ 0 f
  have hc : ∀ (h : Fin 0 → G) (x : G), cubeProd 0 f h x = f x := fun h x => by
    simp [cubeProd]
  unfold gowersNorm
  rw [h, Complex.norm_real]
  simp only [hc, Finset.expect_const Finset.univ_nonempty, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _), pow_one]
  simpa using Real.pow_rpow_inv_natCast (norm_nonneg (𝔼 x, f x)) (two_ne_zero)

/-- **`GT.eq.ud-recursive`** in the form of [GT] (with `T^h f conj f` and not `f conj T^h f`): for `s ≥ 2`,
`‖f‖_{U^s}^{2^s} = 𝔼_h ‖T^h f · conj f‖_{U^{s-1}}^{2^{s-1}}`. -/
theorem gowersNorm_pow_eq_expect_shift (s : ℕ) (hs : 2 ≤ s) (f : G → ℂ) :
    gowersNorm s f ^ (2 ^ s) =
      𝔼 h : G, gowersNorm (s - 1) (fun x => shiftOp h f x * conj (f x)) ^ (2 ^ (s - 1)) := by
  rw [gowersNorm_pow_eq_expect s hs f]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [← gowersNorm_conj (s - 1) (fun x => f x * conj (f (x + h)))]
  simp only [shiftOp, map_mul, Complex.conj_conj]
  congr 2
  funext x
  ring

end recursion

end RestrictedAPInverse.Additive
