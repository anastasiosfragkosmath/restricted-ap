module

public import RestrictedKAP.PIT.ScalarAnalyticProofs
public import RestrictedKAP.PIT.ScalarRowNorm
public import RestrictedKAP.PIT.ScalarSymm
public import RestrictedKAP.PIT.ScalarDefect
public import RestrictedKAP.PIT.AffineFitFinal

/-!
# Assembly of [PIT26, Proposition 1.2] from the Section 6 steps

`norm_induction_of_steps` chains the steps stated in `ScalarInduction` and proved in
`ScalarAnalyticProofs`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedKAP.PIT

open RestrictedAP RestrictedKAP.PIT.Analytic RestrictedKAP.PIT.RowNorm RestrictedKAP.PIT.Symm
  RestrictedKAP.PIT.Defect

section Assembly

/-- **[PIT26, Proposition 1.2] assembled from the steps of Section 6.** The conclusion is
identical to `norm_induction`; the proof uses only the (sorried) statements above. -/
theorem norm_induction_of_steps_of (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s) (hps : s - 1 < p)
    (hRan : ∀ q, 2 ≤ q → q ≤ s - 3 → CommonFactors.CommonFactorsRan p q) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ c' C' : ℝ, 0 < c' → c' ≤ 1 → 0 ≤ C' → InverseHolds p (s - 1) c' C' →
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
            ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ s - 1 ∧
              (p : ℝ) ^ (-(D * (1 + C' + Real.logb p (1 / c')) * (1 + Real.logb p (1 / δ)))) ≤
                gowersNorm (s - 1) fun x => f x * ep p (-MvPolynomial.eval x Q) := by
  have hpp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have h4 : p = 4 := by omega
    subst h4
    exact absurd hpp (by norm_num)
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
  have hj : 2 ≤ j := by omega
  have hjp : j + 1 < p := by omega
  have e1 : j + 2 - 2 = j := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  obtain ⟨C6, hC6, H6⟩ := defectDensity_of_quadBias p j hj
  obtain ⟨C61, hC61, H61⟩ := AffineSteps.affine_fit_final_of p hp5 j hj (by omega)
    (fun q h1 h2 => hRan q h1 (by omega))
  obtain ⟨C14, hC14, H14⟩ := prank_sub_symmForm p (j + 1) (by omega) hjp
  set E2 : ℝ := C61 * (1 + 2 ^ j * (j.factorial : ℝ)) * (6 + 5 * C6) * 2 ^ (j + 3) + 2 ^ (j + 2)
    with hE2
  have hE2ge : (2 : ℝ) ^ (j + 2) ≤ E2 := by
    have : 0 ≤ C61 * (1 + 2 ^ j * (j.factorial : ℝ)) * (6 + 5 * C6) * 2 ^ (j + 3) := by positivity
    linarith
  have h2j : (1 : ℝ) ≤ 2 ^ (j + 2) := one_le_pow₀ (by norm_num)
  refine ⟨(1 + 2 * C14) * E2, ?_, ?_⟩
  · have : (1 : ℝ) ≤ 1 + 2 * C14 := by linarith
    nlinarith
  intro c' C' hc' hc'1 hC' hprev n f hf δ hδ hδ1 hfδ
  have hp1 : (1 : ℝ) < p := one_lt_real hpp
  have hp0 : (0 : ℝ) < p := by linarith
  have hlam : 0 ≤ Real.logb p (1 / δ) :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hδ]; linarith)
  have hlc : 0 ≤ Real.logb p (1 / c') :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hc']; linarith)
  set k : ℝ := 1 + Real.logb p (1 / δ) with hk
  set A0 : ℝ := 1 + C' + Real.logb p (1 / c') with hA0
  set K : ℝ := rowExponent p (j + 2) c' C' δ with hK
  have hk1 : 1 ≤ k := by linarith
  have hA01 : 1 ≤ A0 := by linarith
  obtain ⟨hKk, hKA⟩ := rowExponent_bounds hpp (j + 2) (by omega) hc' hc'1 hC' hδ hδ1
  set Λ : ℝ := A0 * k with hΛ
  have hΛ1 : k ≤ Λ := by nlinarith
  have hKΛ : K ≤ 2 ^ (j + 2) * Λ := by
    have : K ≤ 2 ^ (j + 2) * A0 * k := hKA
    linarith
  -- Step 1: phases for many derivatives
  obtain ⟨H, Q, hHd, hQdeg, hrow⟩ :=
    phases_for_derivatives p (j + 2) hs hc' hc'1 hC' hprev f hf δ hδ hδ1 hfδ
  simp only [e1] at hQdeg hrow
  have hQpoly : ∀ h, IsPolyDeg p j (fun x => MvPolynomial.eval x (Q h)) :=
    fun h => ⟨Q h, hQdeg h, fun x => rfl⟩
  let T : (Fin n → ZMod p) → (Fin j → (Fin n → ZMod p)) → ZMod p :=
    fun h z => topDiff p j (fun x => MvPolynomial.eval x (Q h)) z
  have hTform : ∀ h, IsMForm p j (T h) := fun h => (topDiff_isForm_symm p _ (hQpoly h)).1
  have hTsym : ∀ h (σ : Equiv.Perm (Fin j)) z, T h (z ∘ σ) = T h z :=
    fun h => (topDiff_isForm_symm p _ (hQpoly h)).2
  let nrow : (Fin n → ZMod p) → ℝ := fun h =>
    gowersNorm j (fun x => mderiv h f x * ep p (-MvPolynomial.eval x (Q h))) ^ (2 ^ j)
  have hnrow0 : ∀ h, 0 ≤ nrow h := fun h => pow_nonneg (gowersNorm_nonneg' _ _) _
  have hrowId : ∀ h, ((nrow h : ℝ) : ℂ) =
      𝔼 z : Fin j → (Fin n → ZMod p), 𝔼 x, iterMDeriv j z (mderiv h f) x * ep p (-T h z) :=
    fun h => rowNorm_pow_eq_expect_topDiff p j (by omega) (mderiv h f) _ (hQpoly h)
  -- Step 2: the test against the table
  set X1 : ℝ := K + 2 ^ (j + 2) * k with hX1
  have hX1ge : 1 ≤ X1 := by
    have : 0 ≤ (2 : ℝ) ^ (j + 2) * k := by positivity
    linarith
  have hX1le : X1 ≤ 2 ^ (j + 3) * Λ := by
    have h1 : (2 : ℝ) ^ (j + 2) * k ≤ 2 ^ (j + 2) * Λ :=
      mul_le_mul_of_nonneg_left hΛ1 (by positivity)
    have : (2 : ℝ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
    rw [this]; linarith
  have hHdens : (p : ℝ) ^ (-((2 : ℝ) ^ (j + 2) * k)) ≤ (H.card : ℝ) / Fintype.card (Fin n → ZMod p) :=
    (delta_pow_ge hpp (j + 2) hδ hδ1).trans hHd
  have hA_ge : (p : ℝ) ^ (-X1) ≤ 𝔼 h, (if h ∈ H then nrow h else 0) := by
    have := expect_ge_of_subset (fun h => if h ∈ H then nrow h else 0) H ((p : ℝ) ^ (-K))
      (fun h => by by_cases hh : h ∈ H <;> simp [hh, hnrow0 h])
      (fun h hh => by simp only [hh, ↓reduceIte]; exact hrow h hh)
    refine le_trans ?_ this
    have e : (p : ℝ) ^ (-X1) = (p : ℝ) ^ (-K) * (p : ℝ) ^ (-((2 : ℝ) ^ (j + 2) * k)) := by
      rw [hX1]; exact (rpow_neg_mul_rpow_neg hp0 _ _).symm
    rw [e]
    have hpK : 0 ≤ (p : ℝ) ^ (-K) := (Real.rpow_pos_of_pos hp0 _).le
    exact mul_le_mul_of_nonneg_left hHdens hpK
  have hA : (𝔼 h, 𝔼 z : Fin j → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
      (if h ∈ H then iterMDeriv j z (mderiv h f) x * ep p (-T h z) else 0)) =
      ((𝔼 h, (if h ∈ H then nrow h else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun h _ => ?_
    by_cases hh : h ∈ H
    · simp only [hh, ↓reduceIte]; exact (hrowId h).symm
    · simp [hh]
  have hAnonneg : 0 ≤ 𝔼 h, (if h ∈ H then nrow h else 0) :=
    Finset.expect_nonneg fun h _ => by split_ifs; exacts [hnrow0 h, le_rfl]
  have htest : (p : ℝ) ^ (-X1) ≤ ‖𝔼 h, 𝔼 z : Fin j → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
      (if h ∈ H then iterMDeriv j z (mderiv h f) x * ep p (-T h z) else 0)‖ := by
    rw [hA, Complex.norm_real, Real.norm_of_nonneg hAnonneg]; exact hA_ge
  have hquad := quadBias_of_test p j f hf H T _ (by positivity) htest
  -- Step 3: the quadruples
  have hη1 : ((p : ℝ) ^ (-X1)) ^ 4 = (p : ℝ) ^ (-(4 * X1)) := by
    rw [rpow_neg_pow hp0]; norm_num
  set η1 : ℝ := (p : ℝ) ^ (-(4 * X1)) with hη1def
  have hη1pos : 0 < η1 := Real.rpow_pos_of_pos hp0 _
  have hη1le : η1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
  rw [hη1] at hquad
  obtain ⟨r, hr, hdd⟩ := H6 (Fin n → ZMod p) (fun _ => Fin n → ZMod p) H T hTform η1 hη1pos hη1le
    hquad
  have hlog : Real.logb p (1 / η1) = 4 * X1 := logb_one_div_rpow_neg hp1 _
  rw [hlog] at hr
  -- Step 4: Proposition 6.1
  set θ : ℝ := η1 / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by linarith
  obtain ⟨P, H', hH'H, hPform, haff, hdens, hrank⟩ :=
    H61 (Fin n → ZMod p) (fun _ => Fin n → ZMod p) H T hTform θ r hθ0 hθ1 hdd
  have hθeq : 1 / θ = 2 * (p : ℝ) ^ (4 * X1) := by
    rw [hθ, hη1def, Real.rpow_neg hp0.le]
    field_simp
  have hlogθ : Real.logb p (1 / θ) ≤ 1 + 4 * X1 := by
    rw [Real.logb_le_iff_le_rpow hp1 (by positivity), hθeq, Real.rpow_add hp0, Real.rpow_one]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have : 0 < (p : ℝ) ^ (4 * X1) := Real.rpow_pos_of_pos hp0 _
    nlinarith
  have hlogθ0 : 0 ≤ Real.logb p (1 / θ) :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hθ0]; linarith)
  set B : ℝ := 1 + r + Real.logb p (1 / θ) with hBdef
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith
  have hB : B ≤ (6 + 5 * C6) * X1 := by
    have h1 : B ≤ 2 + C6 * (1 + 4 * X1) + 4 * X1 := by rw [hBdef]; linarith
    linarith [mul_nonneg hC6.le (sub_nonneg.2 hX1ge)]
  have hBΛ : B ≤ (6 + 5 * C6) * (2 ^ (j + 3) * Λ) :=
    hB.trans (mul_le_mul_of_nonneg_left hX1le (by positivity))
  -- Step 5: symmetrization
  set Rn : ℕ := ⌊C61 * B⌋₊ with hRn
  have hRnle : (Rn : ℝ) ≤ C61 * B := Nat.floor_le (by positivity)
  let P' : (Fin n → ZMod p) → (Fin j → (Fin n → ZMod p)) → ZMod p := fun h => symmForm p j (P h)
  have hP'form : ∀ h, IsMForm p j (P' h) := fun h => (symmForm_isForm_symm p j (P h) (hPform h)).1
  have hP'sym : ∀ h (σ : Equiv.Perm (Fin j)) z, P' h (z ∘ σ) = P' h z :=
    fun h => (symmForm_isForm_symm p j (P h) (hPform h)).2
  have hP'aff : ∀ a b x, P' (a + b) x + P' 0 x = P' a x + P' b x := symmForm_affine p j P haff
  set r2 : ℕ := j.factorial * Rn with hr2def
  have hr2le : (r2 : ℝ) ≤ j.factorial * (C61 * B) := by
    rw [hr2def]; push_cast
    exact mul_le_mul_of_nonneg_left hRnle (by positivity)
  have hrk2 : ∀ h ∈ H', mrank p j (fun z => topDiff p j (fun x => MvPolynomial.eval x (Q h)) z - P' h z) ≤ r2 := by
    intro h hh
    have h1 : mrank p j (fun z => T h z - P h z) ≤ Rn := Nat.le_floor (hrank h hh)
    exact prank_symmForm p j hj (by omega) (T h) (P h) (hTform h) (hPform h) (hTsym h) Rn h1
  -- Step 6: replace Q_h by S_h
  let nrowS : (Fin n → ZMod p) → ℝ := fun h =>
    gowersNorm j (fun x => mderiv h f x * ep p (-diagForm p j (P' h) x)) ^ (2 ^ j)
  have hnrowS0 : ∀ h, 0 ≤ nrowS h := fun h => pow_nonneg (gowersNorm_nonneg' _ _) _
  have hS_id : ∀ h, ((nrowS h : ℝ) : ℂ) =
      𝔼 z : Fin j → (Fin n → ZMod p), 𝔼 x, iterMDeriv j z (mderiv h f) x * ep p (-P' h z) := by
    intro h
    have := rowNorm_pow_eq_expect_topDiff p j (by omega) (mderiv h f) (diagForm p j (P' h))
      (diagForm_isPolyDeg p j (by omega) (P' h) (hP'form h))
    rw [topDiff_diagForm p j (by omega) (P' h) (hP'form h) (hP'sym h)] at this
    exact this
  have hnrowS_ge : ∀ h ∈ H', (p : ℝ) ^ (-((2 : ℝ) ^ j * r2 + K)) ≤ nrowS h := by
    intro h hh
    obtain ⟨R, u, v, hR, huv, hQS⟩ := polynomial_split p j hj (by omega)
      (fun x => MvPolynomial.eval x (Q h)) (hQpoly h) (P' h) (hP'form h) r2 (hrk2 h hh)
    have hrep := rowNorm_replace p j hj (mderiv h f) (fun x => MvPolynomial.eval x (Q h))
      (diagForm p j (P' h)) R r2 u v hR huv hQS
    have hnn : 0 ≤ (p : ℝ) ^ (-(r2 : ℝ)) * gowersNorm j
        (fun x => mderiv h f x * ep p (-MvPolynomial.eval x (Q h))) :=
      mul_nonneg (Real.rpow_nonneg hp0.le _) (gowersNorm_nonneg' _ _)
    have hpow := pow_le_pow_left₀ hnn hrep (2 ^ j)
    rw [mul_pow, rpow_neg_pow hp0] at hpow
    have h1 : (p : ℝ) ^ (-((2 : ℝ) ^ j * r2)) * (p : ℝ) ^ (-K) ≤
        (p : ℝ) ^ (-(((2 ^ j : ℕ) : ℝ) * r2)) * nrow h := by
      push_cast
      exact mul_le_mul_of_nonneg_left (hrow h (hH'H hh)) (Real.rpow_nonneg hp0.le _)
    rw [rpow_neg_mul_rpow_neg hp0] at h1
    exact h1.trans hpow
  set X2 : ℝ := C61 * B + ((2 : ℝ) ^ j * r2 + K) with hX2
  have hX20 : 0 ≤ X2 := by
    have : 0 ≤ K := by linarith
    positivity
  have hEnrowS : (p : ℝ) ^ (-X2) ≤ 𝔼 h, nrowS h := by
    have := expect_ge_of_subset nrowS H' ((p : ℝ) ^ (-((2 : ℝ) ^ j * r2 + K))) hnrowS0 hnrowS_ge
    refine le_trans ?_ this
    have e : (p : ℝ) ^ (-X2) = (p : ℝ) ^ (-(C61 * B)) * (p : ℝ) ^ (-((2 : ℝ) ^ j * r2 + K)) := by
      rw [hX2]; exact (rpow_neg_mul_rpow_neg hp0 _ _).symm
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left hdens (Real.rpow_nonneg hp0.le _)
  have htest2 : (p : ℝ) ^ (-X2) ≤
      ‖𝔼 h, 𝔼 z : Fin j → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        iterMDeriv j z (mderiv h f) x * ep p (-P' h z)‖ := by
    have : (𝔼 h, 𝔼 z : Fin j → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        iterMDeriv j z (mderiv h f) x * ep p (-P' h z)) = ((𝔼 h, nrowS h : ℝ) : ℂ) := by
      rw [Complex.ofReal_expect]
      exact Finset.expect_congr rfl fun h _ => (hS_id h).symm
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun h _ => hnrowS0 h)]
    exact hEnrowS
  -- Step 7: from the test to a cube average
  have hμ := test_le_cubeAverage p j f P' hP'aff
  set μc : ℂ := 𝔼 x : Fin n → ZMod p, 𝔼 w : Fin (j + 1) → (Fin n → ZMod p),
    iterMDeriv (j + 1) w f x * ep p (-affinePart p j P' w) with hμc
  have hμ2 : (p : ℝ) ^ (-X2) ≤ ‖μc‖ := htest2.trans (hμ.trans (Complex.re_le_norm _))
  have hM : IsMForm p (j + 1) (affinePart p j P') := affinePart_isForm p j P' hP'form hP'aff
  -- Step 8: transposition inequality and symmetrization
  have hη2le : (p : ℝ) ^ (-(2 * X2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
  have hswap : ∀ a b : Fin (j + 1), a ≠ b →
      (p : ℝ) ^ (-(2 * X2)) ≤ (RestrictedAPInverse.bias (G := fun _ : Fin (j + 1) => Fin n → ZMod p) p
        (fun w => affinePart p j P' w - affinePart p j P' (w ∘ Equiv.swap a b))).re := by
    intro a b hab
    have h1 := cubeAverage_sq_le_bias p (j + 1) f hf (affinePart p j P') hM a b hab
    have h2 : (p : ℝ) ^ (-(2 * X2)) = ((p : ℝ) ^ (-X2)) ^ 2 := by
      rw [rpow_neg_pow hp0]; norm_num
    rw [h2]
    exact (pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hμ2 2).trans h1
  have hrkM := H14 (Fin n → ZMod p) (affinePart p j P') hM ((p : ℝ) ^ (-(2 * X2)))
    (Real.rpow_pos_of_pos hp0 _) hη2le hswap
  rw [logb_one_div_rpow_neg hp1] at hrkM
  set R3 : ℕ := ⌊C14 * (2 * X2)⌋₊ with hR3
  have hR3le : (R3 : ℝ) ≤ C14 * (2 * X2) := Nat.floor_le (by positivity)
  have hrkR3 : mrank p (j + 1) (fun w => affinePart p j P' w - symmForm p (j + 1) (affinePart p j P') w)
      ≤ R3 := Nat.le_floor hrkM
  -- Step 9: integration
  have hint := cubeAverage_le_norm p (j + 1) (by omega) hjp f hf (affinePart p j P') hM R3 hrkR3
  obtain ⟨q, hqdeg, hq⟩ := diagForm_isPolyDeg p (j + 1) hjp (symmForm p (j + 1) (affinePart p j P'))
    (symmForm_isForm_symm p (j + 1) _ hM).1
  refine ⟨q, by omega, ?_⟩
  have hfun : (fun x => f x * ep p (-MvPolynomial.eval x q)) =
      (fun x => f x * ep p (-diagForm p (j + 1) (symmForm p (j + 1) (affinePart p j P')) x)) :=
    funext fun x => by rw [hq x]
  rw [e2, hfun]
  set u := gowersNorm (j + 1) (fun x =>
    f x * ep p (-diagForm p (j + 1) (symmForm p (j + 1) (affinePart p j P')) x)) with hu
  have hpR : (0 : ℝ) < (p : ℝ) ^ R3 := by positivity
  have hu1 : (p : ℝ) ^ (-((R3 : ℝ))) * ‖μc‖ ≤ u := by
    rw [Real.rpow_neg hp0.le, Real.rpow_natCast, ← div_eq_inv_mul, div_le_iff₀ hpR]
    linarith
  -- the final bookkeeping of exponents
  have hfinal : X2 + R3 ≤ (1 + 2 * C14) * E2 * A0 * k := by
    have := exponent_bookkeeping j C61 C6 C14 B K Λ X2 r2 R3 hC61 hC6 hC14 hB0 hBΛ hKΛ
      (by positivity) hr2le hX2 hR3le hX20
    rw [hE2, hΛ] at *
    linarith
  calc (p : ℝ) ^ (-((1 + 2 * C14) * E2 * A0 * k))
      ≤ (p : ℝ) ^ (-(X2 + R3)) := rpow_neg_le_rpow_neg hp1.le hfinal
    _ = (p : ℝ) ^ (-(R3 : ℝ)) * (p : ℝ) ^ (-X2) := by
        rw [add_comm, ← rpow_neg_mul_rpow_neg hp0]
    _ ≤ (p : ℝ) ^ (-(R3 : ℝ)) * ‖μc‖ :=
        mul_le_mul_of_nonneg_left hμ2 (Real.rpow_nonneg hp0.le _)
    _ ≤ u := hu1

-- `norm_induction_of_steps` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end Assembly

end RestrictedKAP.PIT
