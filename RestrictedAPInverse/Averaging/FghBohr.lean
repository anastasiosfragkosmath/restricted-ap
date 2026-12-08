module

public import RestrictedAPInverse.Phase.Bias
public import RestrictedAPInverse.Fourier.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# [GT] Lemma 4.4 (`fgh-bohr`): a large trilinear form gives a linear phase

The Fourier bound of [GT] Lemma 4.4 is `exists_fourier_bound` and the lemma itself is `polyBias_two_ge_trilinear`
(with the intermediate `exists_fourier_bound_ratio`).  The source's `𝔼(1_B)/𝔼(1_{B+B'})` is the cardinality
ratio `|B| / |B + B'|`.  The exact Hölder step gives the factor `√(|B|/|B+B'|)`; the stated bound follows from
the comparison `|B| ≤ |B + B'|` (`card_le_card_add'`), which the source does not prove and which is proved here.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Pointwise

namespace RestrictedAPInverse.Averaging

open RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

/-- The comparison step not proved in the source of the Fourier bound: `E(1_B) ≤ E(1_{B+B'})`. -/
theorem card_le_card_add' {G : Type*} [AddCommGroup G] [DecidableEq G] (B B' : Finset G)
    (hB' : B'.Nonempty) : B.card ≤ (B + B').card :=
  Finset.card_le_card_add_right hB'

private lemma sum_norm_sq_indicator_le (B : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ x : Fin n → ZMod p, ‖(if x ∈ B then g x else 0)‖ ^ 2 ≤ B.card := by
  classical
  calc ∑ x : Fin n → ZMod p, ‖(if x ∈ B then g x else 0)‖ ^ 2
      ≤ ∑ x : Fin n → ZMod p, (if x ∈ B then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ B
        · simp only [hx, ite_true]
          exact pow_le_one₀ (norm_nonneg _) (hg x)
        · simp [hx]
    _ = B.card := by simp [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- The Fourier bound of [GT] Lemma 4.4 (with the supremum attained): there is a frequency `ξ` with
`|𝔼_{z∈B', x∈B} f(z) 𝔅₁(x) 𝔅₂(z+x)| √|B| ≤ √|B+B'| · |𝔼_{z∈B'} f(z) e_p(-ξ·z)|`. -/
theorem exists_fourier_bound (B B' : Finset (Fin n → ZMod p)) (hB : B.Nonempty) (hB' : B'.Nonempty)
    (f φ₁ φ₂ : (Fin n → ZMod p) → ℂ) (h₁ : ∀ x, ‖φ₁ x‖ ≤ 1) (h₂ : ∀ x, ‖φ₂ x‖ ≤ 1) :
    ∃ ξ : Fin n → ZMod p,
      ‖𝔼 z ∈ B', 𝔼 x ∈ B, f z * φ₁ x * φ₂ (z + x)‖ * Real.sqrt B.card ≤
        Real.sqrt (B + B').card * ‖𝔼 z ∈ B', f z * ep p (-(ξ ⬝ᵥ z))‖ := by
  classical
  obtain ⟨ξ₀, hξ₀⟩ := Finite.exists_max
    (fun ξ : Fin n → ZMod p => ‖𝔼 z ∈ B', f z * ep p (-(ξ ⬝ᵥ z))‖)
  refine ⟨ξ₀, ?_⟩
  set F := ‖𝔼 z ∈ B', f z * ep p (-(ξ₀ ⬝ᵥ z))‖ with hF
  obtain ⟨a, ha⟩ : ∃ a : (Fin n → ZMod p) → ℂ, ∀ z, a z = if z ∈ B' then f z else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Fin n → ZMod p) → ℂ, ∀ x, b x = if x ∈ B then φ₁ x else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin n → ZMod p) → ℂ, ∀ w, c w = if w ∈ B + B' then φ₂ w else 0 :=
    ⟨_, fun _ => rfl⟩
  set N : ℝ := (Fintype.card (Fin n → ZMod p) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hm' : (0 : ℝ) < B'.card := by exact_mod_cast hB'.card_pos
  have hk : (0 : ℝ) < (B + B').card := by exact_mod_cast (hB.add hB').card_pos
  -- the sum `S`
  set S : ℂ := ∑ z ∈ B', ∑ x ∈ B, f z * φ₁ x * φ₂ (z + x) with hS
  have hE : 𝔼 z ∈ B', 𝔼 x ∈ B, f z * φ₁ x * φ₂ (z + x) = S / (B'.card * B.card) := by
    simp only [Finset.expect_eq_sum_div_card, hS, ← Finset.sum_div]
    push_cast
    field_simp
  have hS1 : S = ∑ z : Fin n → ZMod p, ∑ x : Fin n → ZMod p, a z * b x * c (z + x) := by
    rw [hS]
    have h1 : ∀ z ∈ B', ∑ x ∈ B, f z * φ₁ x * φ₂ (z + x) =
        ∑ x : Fin n → ZMod p, a z * b x * c (z + x) := by
      intro z hz
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hzx : z + x ∈ B + B' := by
          have := Finset.add_mem_add hx hz
          rwa [add_comm x z] at this
        rw [ha, hb, hc, if_pos hz, if_pos hx, if_pos hzx]
      · intro x _ hx
        simp [hb, hx]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_subset (Finset.subset_univ B')]
    intro z _ hz
    simp [ha, hz]
  -- Fourier inversion for `c`
  have hinv : ∀ w, c w = ∑ ξ, fourierCoeff p c ξ * ep p (ξ ⬝ᵥ w) := fourier_inversion p c
  have hS2 : S = ∑ ξ, fourierCoeff p c ξ *
      ((∑ z, a z * ep p (ξ ⬝ᵥ z)) * ∑ x, b x * ep p (ξ ⬝ᵥ x)) := by
    have e : ∀ z x, a z * b x * c (z + x) = ∑ ξ, fourierCoeff p c ξ *
        (a z * ep p (ξ ⬝ᵥ z) * (b x * ep p (ξ ⬝ᵥ x))) := by
      intro z x
      rw [hinv (z + x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [dotProduct_add, ep_add]; ring
    rw [hS1]
    simp_rw [e]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    calc _ = ∑ z : Fin n → ZMod p, ∑ ξ : Fin n → ZMod p, ∑ x : Fin n → ZMod p, _ :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- bounds on the two linear forms
  have hA : ∀ ξ, ‖∑ z, a z * ep p (ξ ⬝ᵥ z)‖ ≤ B'.card * F := by
    intro ξ
    have : ∑ z, a z * ep p (ξ ⬝ᵥ z) = (B'.card : ℂ) * 𝔼 z ∈ B', f z * ep p (-((-ξ) ⬝ᵥ z)) := by
      rw [Finset.expect_eq_sum_div_card, mul_div_cancel₀ _ (by exact_mod_cast hm'.ne')]
      rw [← Finset.sum_subset (Finset.subset_univ B')]
      · refine Finset.sum_congr rfl fun z hz => ?_
        simp [ha, hz]
      · intro z _ hz; simp [ha, hz]
    rw [this, norm_mul]
    simp only [Complex.norm_natCast]
    gcongr
    exact hξ₀ _
  have hBx : ∀ ξ, ∑ x, b x * ep p (ξ ⬝ᵥ x) = N * fourierCoeff p b (-ξ) := by
    intro ξ
    simp only [fourierCoeff, neg_dotProduct, neg_neg, Finset.expect_eq_sum_div_card,
      Finset.card_univ, ← Finset.sum_div]
    rw [hN]; push_cast
    field_simp
  -- Parseval
  have hPb : ∑ ξ, ‖fourierCoeff p b (-ξ)‖ ^ 2 ≤ B.card / N := by
    rw [Fintype.sum_equiv (Equiv.neg _) (fun ξ => ‖fourierCoeff p b (-ξ)‖ ^ 2)
      (fun ξ => ‖fourierCoeff p b ξ‖ ^ 2) (fun _ => rfl), sum_norm_fourierCoeff_sq,
      Finset.expect_eq_sum_div_card, Finset.card_univ]
    gcongr
    simp only [hb]; exact sum_norm_sq_indicator_le B φ₁ h₁
  have hPc : ∑ ξ, ‖fourierCoeff p c ξ‖ ^ 2 ≤ (B + B').card / N := by
    rw [sum_norm_fourierCoeff_sq, Finset.expect_eq_sum_div_card, Finset.card_univ]
    gcongr
    simp only [hc]; exact sum_norm_sq_indicator_le (B + B') φ₂ h₂
  -- Main estimate
  have hmain : ‖S‖ ≤ B'.card * F * (Real.sqrt B.card * Real.sqrt (B + B').card) := by
    have h1 : ‖S‖ ≤ ∑ ξ, ‖fourierCoeff p c ξ‖ * ((B'.card * F) * (N * ‖fourierCoeff p b (-ξ)‖)) := by
      rw [hS2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
      rw [norm_mul, norm_mul, hBx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNpos.le]
      gcongr
      exact hA ξ
    have h2 : ∑ ξ, ‖fourierCoeff p c ξ‖ * ((B'.card * F) * (N * ‖fourierCoeff p b (-ξ)‖)) =
        (B'.card * F * N) * ∑ ξ, ‖fourierCoeff p c ξ‖ * ‖fourierCoeff p b (-ξ)‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_; ring
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun ξ => ‖fourierCoeff p c ξ‖)
      (fun ξ => ‖fourierCoeff p b (-ξ)‖)
    have h4 : Real.sqrt (∑ ξ, ‖fourierCoeff p c ξ‖ ^ 2) * Real.sqrt (∑ ξ, ‖fourierCoeff p b (-ξ)‖ ^ 2)
        ≤ Real.sqrt ((B + B').card / N) * Real.sqrt (B.card / N) :=
      mul_le_mul (Real.sqrt_le_sqrt hPc) (Real.sqrt_le_sqrt hPb) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have h5 : N * (Real.sqrt ((B + B').card / N) * Real.sqrt (B.card / N)) =
        Real.sqrt B.card * Real.sqrt (B + B').card := by
      rw [Real.sqrt_div hk.le, Real.sqrt_div hm.le]
      have : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hNpos).ne'
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      calc N * (Real.sqrt (B + B').card / Real.sqrt N * (Real.sqrt B.card / Real.sqrt N))
          = (Real.sqrt N * Real.sqrt N) *
            (Real.sqrt (B + B').card / Real.sqrt N * (Real.sqrt B.card / Real.sqrt N)) := by
            rw [hsq]
        _ = _ := by field_simp
    have hF0 : 0 ≤ F := norm_nonneg _
    calc ‖S‖ ≤ _ := h1
      _ = _ := h2
      _ ≤ (B'.card * F * N) * (Real.sqrt ((B + B').card / N) * Real.sqrt (B.card / N)) := by
          gcongr
          exact h3.trans h4
      _ = B'.card * F * (N * (Real.sqrt ((B + B').card / N) * Real.sqrt (B.card / N))) := by ring
      _ = _ := by rw [h5]
  have hnorm : ‖S / ((B'.card : ℂ) * B.card)‖ = ‖S‖ / (B'.card * B.card) := by
    rw [norm_div, norm_mul]; simp
  rw [hE, hnorm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc ‖S‖ * Real.sqrt B.card
      ≤ B'.card * F * (Real.sqrt B.card * Real.sqrt (B + B').card) * Real.sqrt B.card := by
        gcongr
    _ = B'.card * F * Real.sqrt (B + B').card * (Real.sqrt B.card * Real.sqrt B.card) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hm.le]; ring

/-- [GT] Lemma 4.4 before the comparison `|B| ≤ |B + B'|`: with the Hölder factor `√(|B|/|B+B'|)`. -/
theorem exists_fourier_bound_ratio (B B' : Finset (Fin n → ZMod p)) (hB : B.Nonempty)
    (hB' : B'.Nonempty) (f φ₁ φ₂ : (Fin n → ZMod p) → ℂ) (h₁ : ∀ x, ‖φ₁ x‖ ≤ 1)
    (h₂ : ∀ x, ‖φ₂ x‖ ≤ 1) :
    ∃ ξ : Fin n → ZMod p,
      (B.card / (B + B').card : ℝ) * ‖𝔼 z ∈ B', 𝔼 x ∈ B, f z * φ₁ x * φ₂ (z + x)‖ ≤
        ‖𝔼 z ∈ B', f z * ep p (-(ξ ⬝ᵥ z))‖ := by
  classical
  obtain ⟨ξ, hξ⟩ := exists_fourier_bound B B' hB hB' f φ₁ φ₂ h₁ h₂
  refine ⟨ξ, ?_⟩
  have hm : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hk : (0 : ℝ) < (B + B').card := by exact_mod_cast (hB.add hB').card_pos
  have hle : (B.card : ℝ) ≤ (B + B').card := by exact_mod_cast card_le_card_add' B B' hB'
  set E := ‖𝔼 z ∈ B', 𝔼 x ∈ B, f z * φ₁ x * φ₂ (z + x)‖
  set F := ‖𝔼 z ∈ B', f z * ep p (-(ξ ⬝ᵥ z))‖
  have hsm := Real.sqrt_pos.2 hm
  have hsk := Real.sqrt_pos.2 hk
  have hsq : Real.sqrt B.card ≤ Real.sqrt (B + B').card := Real.sqrt_le_sqrt hle
  -- (m/k) E = (√m/√k)(√m E/√k) ≤ (√m/√k) F ≤ F
  have h1 : E * Real.sqrt B.card / Real.sqrt (B + B').card ≤ F := by
    rw [div_le_iff₀ hsk]; linarith
  have h2 : (B.card : ℝ) / (B + B').card * E =
      (Real.sqrt B.card / Real.sqrt (B + B').card) *
        (E * Real.sqrt B.card / Real.sqrt (B + B').card) := by
    rw [show (Real.sqrt B.card / Real.sqrt (B + B').card) *
        (E * Real.sqrt B.card / Real.sqrt (B + B').card) =
        E * (Real.sqrt B.card * Real.sqrt B.card) /
          (Real.sqrt (B + B').card * Real.sqrt (B + B').card) by ring,
      Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hk.le]
    ring
  rw [h2]
  have h3 : Real.sqrt B.card / Real.sqrt (B + B').card ≤ 1 := (div_le_one hsk).2 hsq
  calc _ ≤ 1 * (E * Real.sqrt B.card / Real.sqrt (B + B').card) := by
        gcongr
    _ ≤ F := by rw [one_mul]; exact h1

/-- The linear polynomial `ξ · X` has total degree at most `1`. -/
theorem totalDegree_linearPoly_le (ξ : Fin n → ZMod p) :
    (∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem eval_linearPoly (ξ x : Fin n → ZMod p) :
    MvPolynomial.eval x (∑ i, MvPolynomial.C (ξ i) * MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p))
      = ξ ⬝ᵥ x := by
  simp [dotProduct]

/-- A linear phase is an admissible test phase of `polyBias 2`. -/
theorem norm_expect_linear_le_polyBias_two (B : Finset (Fin n → ZMod p))
    (f : (Fin n → ZMod p) → ℂ) (ξ : Fin n → ZMod p) :
    ‖𝔼 z ∈ B, f z * ep p (-(ξ ⬝ᵥ z))‖ ≤ polyBias 2 B f := by
  have := le_polyBias 2 B f _ (totalDegree_linearPoly_le (p := p) ξ)
  simp only [eval_linearPoly] at this
  exact this

/-- [GT] Lemma 4.4: `‖f‖_{u²(B')} ≥ (𝔼 1_B / 𝔼 1_{B+B'}) |𝔼_{z∈B', x∈B} f(z) 𝔅₁(x) 𝔅₂(z+x)|`,
with `𝔼 1_B / 𝔼 1_{B+B'} = |B| / |B + B'|` and `u²` the bias norm `polyBias 2`. -/
theorem polyBias_two_ge_trilinear (B B' : Finset (Fin n → ZMod p)) (hB : B.Nonempty)
    (hB' : B'.Nonempty) (f φ₁ φ₂ : (Fin n → ZMod p) → ℂ) (h₁ : ∀ x, ‖φ₁ x‖ ≤ 1)
    (h₂ : ∀ x, ‖φ₂ x‖ ≤ 1) :
    (B.card / (B + B').card : ℝ) * ‖𝔼 z ∈ B', 𝔼 x ∈ B, f z * φ₁ x * φ₂ (z + x)‖ ≤
      polyBias 2 B' f := by
  obtain ⟨ξ, hξ⟩ := exists_fourier_bound_ratio B B' hB hB' f φ₁ φ₂ h₁ h₂
  exact hξ.trans (norm_expect_linear_le_polyBias_two B' f ξ)

end RestrictedAPInverse.Averaging
