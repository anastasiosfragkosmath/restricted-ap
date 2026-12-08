module

public import RestrictedAPInverse.Phase.Bias
public import RestrictedAPInverse.Fourier.Basic
public import RestrictedAPInverse.Averaging.Basic
public import RestrictedAPInverse.Averaging.FghBohr
public import RestrictedAPInverse.Symmetry.Quad
public import RestrictedAPInverse.Symmetry.Step2

/-!
# [GT] §6 Step 3: eliminating the quadratic phase (specialised to `V = 𝔽_pⁿ`, `x₀ = 0`)

Given (tff) and a subspace `W` on which `M` is self-adjoint, `𝔼_y ‖f‖_{u³(y+W)} ≥ δ`, where `u³` is the bias
norm `polyBias 3`.  Sign and constant typos of [GT] are corrected: the quadratic phase is
`e_p(+Mx·x)` throughout, and the constant is `δ` (not `2^{C₂} η^{-C₂'}`).

Steps of the proof in [GT]: `rewrite-tff` (`exists_unit_mul_eq_norm`), `restrict-to-W` (`Averaging.exists_expect_le_expect_add`),
`translate-triangle` (`Averaging.expect_expect_add_eq` and the triangle inequality in `expect_polyBias_coset_ge`),
`complete-square` (`phase_identity`), `fgh-bohr-application` and `u3-invariance`
(`norm_trilinear_le_polyBias_three`, `expect_cosetFinset`, `Quad.norm_expect_quad_le_polyBias_three`).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix Pointwise

namespace RestrictedAPInverse.Symmetry

open RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

theorem exists_unit_mul_eq_norm (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm]
      exact (div_self (norm_ne_zero_iff.2 hz)).le
    · field_simp

theorem bil_add_left (M : Matrix (Fin n) (Fin n) (ZMod p)) (a b c : Fin n → ZMod p) :
    bil M (a + b) c = bil M a c + bil M b c := by
  simp [bil, Matrix.mulVec_add, add_dotProduct]

theorem bil_add_right (M : Matrix (Fin n) (Fin n) (ZMod p)) (a b c : Fin n → ZMod p) :
    bil M a (b + c) = bil M a b + bil M a c := by
  simp [bil, dotProduct_add]

/-- `𝔼_{t ∈ y + W} g(t) = 𝔼_{z ∈ W} g(y + z)`. -/
theorem expect_cosetFinset (W : Submodule (ZMod p) (Fin n → ZMod p)) (y : Fin n → ZMod p)
    (g : (Fin n → ZMod p) → ℂ) :
    𝔼 t ∈ cosetFinset W y, g t = 𝔼 z ∈ cosetFinset W 0, g (y + z) := by
  symm
  refine Finset.expect_nbij (fun z => y + z) ?_ (fun z _ => rfl) ?_ ?_
  · intro z hz
    rw [mem_cosetFinset] at hz ⊢
    simpa using hz
  · intro a _ b _ h
    exact add_left_cancel h
  · intro t ht
    refine ⟨t - y, ?_, by simp⟩
    rw [Finset.mem_coe, mem_cosetFinset] at ht ⊢
    simpa using ht

/-- `complete-square` (the identity of [GT] L1066, with the sign of the phase fixed): for `z, a` in a
subspace on which `M` is self-adjoint, the phase of tff splits into functions of `z`, of `a`, and of `z + a`. -/
theorem phase_identity (M : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ h' y z a : Fin n → ZMod p)
    (hsym : bil M z a = bil M a z) :
    -(((2 : ZMod p) • (M *ᵥ (h' + a)) + ξ₀) ⬝ᵥ (y + z)) =
      -(2 * bil M h' y + ξ₀ ⬝ᵥ y) +
      (bil M z z - ((2 : ZMod p) • (M *ᵥ h') + ξ₀) ⬝ᵥ z) +
      (bil M a a - 2 * bil M a y) + -bil M (z + a) (z + a) := by
  have hs : (M *ᵥ z) ⬝ᵥ a = (M *ᵥ a) ⬝ᵥ z := hsym
  simp only [bil, Matrix.mulVec_add, add_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul]
  linear_combination (1 : ZMod p) * hs


section main

variable (M : Matrix (Fin n) (Fin n) (ZMod p)) (W : Submodule (ZMod p) (Fin n → ZMod p))

theorem mem_cosetFinset_zero (z : Fin n → ZMod p) : z ∈ cosetFinset W 0 ↔ z ∈ W := by
  rw [mem_cosetFinset, sub_zero]

/-- `fgh-bohr-application` and `u3-invariance` for one `y`: with `W` self-adjoint for `M`,
`|𝔼_{z,a∈W} 𝔅(a) F(h'+a)(y+z)| ≤ ‖f‖_{u³(y+W)}`, where `F k t = f(t+k) conj f(t) e_p(-(2Mk+ξ₀)·t)`. -/
theorem norm_trilinear_le_polyBias_three
    (hW : ∀ w ∈ W, ∀ w' ∈ W, (M *ᵥ w) ⬝ᵥ w' = (M *ᵥ w') ⬝ᵥ w)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ξ₀ h' y : Fin n → ZMod p)
    (c : (Fin n → ZMod p) → ℂ) (hc : ∀ a, ‖c a‖ ≤ 1) :
    ‖𝔼 z ∈ cosetFinset W 0, 𝔼 a ∈ cosetFinset W 0, c a *
        (f (y + z + (h' + a)) * conj (f (y + z)) *
          ep p (-(((2 : ZMod p) • (M *ᵥ (h' + a)) + ξ₀) ⬝ᵥ (y + z))))‖ ≤
      polyBias 3 (cosetFinset W y) f := by
  classical
  set W0 := cosetFinset W 0 with hW0
  have hmem : ∀ z, z ∈ W0 ↔ z ∈ W := mem_cosetFinset_zero W
  have hne : W0.Nonempty := ⟨0, (hmem 0).2 W.zero_mem⟩
  -- the three bounded functions
  set ft : (Fin n → ZMod p) → ℂ := fun z => conj (f (y + z)) *
    ep p (bil M z z - ((2 : ZMod p) • (M *ᵥ h') + ξ₀) ⬝ᵥ z) with hft
  set φ₁ : (Fin n → ZMod p) → ℂ := fun a => c a * ep p (bil M a a - 2 * bil M a y) with hφ₁
  set φ₂ : (Fin n → ZMod p) → ℂ := fun w => f (y + h' + w) * ep p (-bil M w w) with hφ₂
  set κ : ℂ := ep p (-(2 * bil M h' y + ξ₀ ⬝ᵥ y)) with hκ
  have hφ₁b : ∀ a, ‖φ₁ a‖ ≤ 1 := fun a => by
    simp only [hφ₁, norm_mul, norm_ep, mul_one]; exact hc a
  have hφ₂b : ∀ w, ‖φ₂ w‖ ≤ 1 := fun w => by
    simp only [hφ₂, norm_mul, norm_ep, mul_one]; exact hf _
  have hpt : ∀ z ∈ W0, ∀ a ∈ W0, c a *
      (f (y + z + (h' + a)) * conj (f (y + z)) *
        ep p (-(((2 : ZMod p) • (M *ᵥ (h' + a)) + ξ₀) ⬝ᵥ (y + z)))) =
      κ * (ft z * φ₁ a * φ₂ (z + a)) := by
    intro z hz a ha
    have hsym : bil M z a = bil M a z := hW z ((hmem z).1 hz) a ((hmem a).1 ha)
    have e1 : y + z + (h' + a) = y + h' + (z + a) := by abel
    have hp := phase_identity M ξ₀ h' y z a hsym
    rw [hp, ep_add, ep_add, ep_add, e1]
    simp only [hft, hφ₁, hφ₂, hκ]
    ring
  have hZ : 𝔼 z ∈ W0, 𝔼 a ∈ W0, c a *
      (f (y + z + (h' + a)) * conj (f (y + z)) *
        ep p (-(((2 : ZMod p) • (M *ᵥ (h' + a)) + ξ₀) ⬝ᵥ (y + z)))) =
      κ * 𝔼 z ∈ W0, 𝔼 a ∈ W0, ft z * φ₁ a * φ₂ (z + a) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun z hz => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun a ha => hpt z hz a ha
  rw [hZ, norm_mul, hκ, norm_ep, one_mul]
  -- fgh-bohr
  obtain ⟨ξ, hξ⟩ := Averaging.exists_fourier_bound_ratio W0 W0 hne hne ft φ₁ φ₂ hφ₁b hφ₂b
  have hcl : ∀ a ∈ W0, ∀ b ∈ W0, a + b ∈ W0 := fun a ha b hb =>
    (hmem _).2 (W.add_mem ((hmem a).1 ha) ((hmem b).1 hb))
  have hsub : W0 + W0 ⊆ W0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    exact hcl a ha b hb
  have hcard : ((W0 + W0).card : ℝ) ≤ W0.card := by exact_mod_cast Finset.card_le_card hsub
  have hpos : (0 : ℝ) < (W0 + W0).card := by exact_mod_cast (hne.add hne).card_pos
  have hratio : (1 : ℝ) ≤ (W0.card / (W0 + W0).card : ℝ) := by
    rw [le_div_iff₀ hpos]; simpa using hcard
  have h1 : ‖𝔼 z ∈ W0, 𝔼 a ∈ W0, ft z * φ₁ a * φ₂ (z + a)‖ ≤
      ‖𝔼 z ∈ W0, ft z * ep p (-(ξ ⬝ᵥ z))‖ := by
    refine le_trans ?_ hξ
    exact le_mul_of_one_le_left (norm_nonneg _) hratio
  refine h1.trans ?_
  -- translate to the coset and use `polyBias 3`
  set ℓ : Fin n → ZMod p := -((2 : ZMod p) • (M *ᵥ h') + ξ₀) - ξ with hℓ
  have h2 : ‖𝔼 z ∈ W0, ft z * ep p (-(ξ ⬝ᵥ z))‖ =
      ‖𝔼 z ∈ W0, f (y + z) * ep p (-((M *ᵥ (y + z - y)) ⬝ᵥ (y + z - y) + ℓ ⬝ᵥ (y + z - y)))‖ := by
    rw [← RCLike.norm_conj (𝔼 z ∈ W0, ft z * ep p (-(ξ ⬝ᵥ z))), map_expect]
    refine congrArg _ (Finset.expect_congr rfl fun z _ => ?_)
    simp only [hft, map_mul, conj_ep, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_conj, add_sub_cancel_left, neg_neg]
    rw [mul_assoc, ← ep_add]
    congr 2
    simp only [hℓ, bil, neg_dotProduct, sub_dotProduct]
    ring
  rw [h2, ← expect_cosetFinset W y (fun t => f t * ep p (-((M *ᵥ (t - y)) ⬝ᵥ (t - y) + ℓ ⬝ᵥ (t - y))))]
  obtain ⟨ℓ', c', hq⟩ := quad_shift M ℓ y
  simp only [hq]
  exact norm_expect_quad_le_polyBias_three _ f M ℓ' c'

end main


/-- **[GT] §6, Step 3** (specialised: `V = 𝔽_pⁿ`, `x₀ = 0`; [GGMT2] Appendix C form).
Let `f` be `1`-bounded, `M` a matrix, `ξ₀` a frequency and `W` a subspace on which `M` is self-adjoint, and
suppose (tff) `δ ≤ 𝔼_h |𝔼_x f(x+h) conj f(x) e_p(-(2Mh + ξ₀)·x)|`.  Then
`δ ≤ 𝔼_y ‖f‖_{u³(y+W)}` (with `u³ = polyBias 3`).  No hypothesis on `δ` or on the size of `W` is needed. -/
theorem expect_polyBias_coset_ge (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ : Fin n → ZMod p) (δ : ℝ)
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hW : ∀ w ∈ W, ∀ w' ∈ W, (M *ᵥ w) ⬝ᵥ w' = (M *ᵥ w') ⬝ᵥ w)
    (hT : δ ≤ 𝔼 h, ‖𝔼 x, f (x + h) * conj (f x) *
      ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖) :
    δ ≤ 𝔼 y, polyBias 3 (cosetFinset W y) f := by
  classical
  set W0 := cosetFinset W 0 with hW0
  have hmem : ∀ z, z ∈ W0 ↔ z ∈ W := mem_cosetFinset_zero W
  have hne : W0.Nonempty := ⟨0, (hmem 0).2 W.zero_mem⟩
  set F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun k t =>
    f (t + k) * conj (f t) * ep p (-(((2 : ZMod p) • (M *ᵥ k) + ξ₀) ⬝ᵥ t)) with hF
  -- `restrict-to-W`: average over cosets of `W`
  obtain ⟨h', -, hh'⟩ := Averaging.exists_expect_le_expect_add (Finset.univ : Finset (Fin n → ZMod p))
    W0 Finset.univ_nonempty hne (by simp) (fun k => ‖𝔼 t, F k t‖)
  have hδ' : δ ≤ 𝔼 a ∈ W0, ‖𝔼 t, F (h' + a) t‖ := hT.trans hh'
  -- `rewrite-tff`: bounded phases
  choose c hc1 hc2 using fun a => exists_unit_mul_eq_norm (𝔼 t, F (h' + a) t)
  have e1 : ((𝔼 a ∈ W0, ‖𝔼 t, F (h' + a) t‖ : ℝ) : ℂ) = 𝔼 a ∈ W0, c a * 𝔼 t, F (h' + a) t := by
    rw [Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun a _ => (hc2 a).symm
  have hI : ∀ k, (𝔼 t, F k t) = 𝔼 y, 𝔼 z ∈ W0, F k (y + z) := fun k =>
    (Averaging.expect_expect_add_eq Finset.univ W0 hne (by simp) (F k)).symm
  set Z : (Fin n → ZMod p) → ℂ := fun y => 𝔼 z ∈ W0, 𝔼 a ∈ W0, c a * F (h' + a) (y + z) with hZ
  have e2 : (𝔼 a ∈ W0, c a * 𝔼 t, F (h' + a) t) = 𝔼 y, Z y := by
    simp only [hI, Finset.mul_expect]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun y _ => Finset.expect_comm _ _ _
  have h3 : δ ≤ ‖𝔼 y, Z y‖ := by
    rw [← e2, ← e1, Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => norm_nonneg _)]
    exact hδ'
  -- `translate-triangle`
  have h4 : ‖𝔼 y, Z y‖ ≤ 𝔼 y, ‖Z y‖ := RCLike.norm_expect_le (K := ℂ)
  refine h3.trans (h4.trans (Finset.expect_le_expect fun y _ => ?_))
  exact norm_trilinear_le_polyBias_three M W hW f hf ξ₀ h' y c hc1

end RestrictedAPInverse.Symmetry
