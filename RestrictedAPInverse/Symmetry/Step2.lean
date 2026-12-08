module

public import RestrictedAPInverse.Phase.Bias
public import RestrictedAPInverse.Fourier.Basic
public import RestrictedAPInverse.Averaging.Basic
public import RestrictedAPInverse.Symmetry.Quad
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# [GT] §6 Step 2: the symmetry argument (specialised to `V = 𝔽_pⁿ`, `x₀ = 0`)

The matrix form of the antisymmetric form `{x,y} = Mx·y - My·x` of [GT] is `x ⬝ᵥ (Λ *ᵥ y)` with
`Λ = 2 (M - Mᵀ)` (this is where odd characteristic is used: `2` is invertible, so `ker Λ = ker (M - Mᵀ)`).
The signs in [GT]'s displays are re-derived.  The chain of this file, in terms of the steps of the proof in [GT]:

* `translate-avg` (tff-1 to tff-3): the hypothesis is used with `x₀ = 0`; the modulation `e(-ξ₀·x)` is absorbed in
  the bounded function `u` (`norm_expect_mul_phase_eq`).
* `cz-eliminate-h` (tff-4): Jensen/Cauchy-Schwarz and `Averaging.ofReal_expect_norm_sq_eq`, inside `pow_four_le_card_ker`.
* `antisym-form` (tff-5, tff-5a): `expect_cube_eq_expect_antisym` (with `cubeA`, `cubeB`).
* `freeze-z` (tff-6): `exists_norm_expect_cube_ge`.
* `cz-eliminate-x`, `triangle-density` (tff-7 to tff-9): `norm_sq_expect_antisym_le`.
* `kernel-W`, `codim-W`: `exists_selfAdjoint_subspace`, `exists_selfAdjoint_subspace_codim`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace RestrictedAPInverse.Symmetry

open RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

/-- The bilinear form `(a, b) ↦ (M a) · b`. -/
def bil (M : Matrix (Fin n) (Fin n) (ZMod p)) (a b : Fin n → ZMod p) : ZMod p := (M *ᵥ a) ⬝ᵥ b

/-- The matrix of the (doubled) antisymmetric form `2{x, y}` up to sign: `Λ = 2 (M - Mᵀ)`. -/
def antiMat (M : Matrix (Fin n) (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  (2 : ZMod p) • (M - Mᵀ)

theorem bil_sub_left (M : Matrix (Fin n) (Fin n) (ZMod p)) (a b c : Fin n → ZMod p) :
    bil M (a - b) c = bil M a c - bil M b c := by
  simp [bil, Matrix.mulVec_sub, sub_dotProduct]

theorem bil_sub_right (M : Matrix (Fin n) (Fin n) (ZMod p)) (a b c : Fin n → ZMod p) :
    bil M a (b - c) = bil M a b - bil M a c := by
  simp [bil, dotProduct_sub]

/-- `x · Λ y = 2 (M y · x - M x · y)`: the antisymmetric form. -/
theorem dotProduct_antiMat (M : Matrix (Fin n) (Fin n) (ZMod p)) (x y : Fin n → ZMod p) :
    x ⬝ᵥ (antiMat M *ᵥ y) = 2 * (bil M y x - bil M x y) := by
  have h1 : bil M x y = (Mᵀ *ᵥ y) ⬝ᵥ x := mulVec_dotProduct_comm M x y
  have h2 : x ⬝ᵥ (Mᵀ *ᵥ y) = bil M x y := by rw [dotProduct_comm, h1]
  have h3 : x ⬝ᵥ (M *ᵥ y) = bil M y x := dotProduct_comm _ _
  simp only [antiMat, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, h2, h3,
    smul_eq_mul]

private lemma mul_le_one_aux {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : 0 ≤ b) :
    a * b ≤ 1 := by nlinarith

section lemmaA

variable (Λ : Matrix (Fin n) (Fin n) (ZMod p))

private lemma expect_ite_ker (y : Fin n → ZMod p) :
    𝔼 y', (if Λ *ᵥ (y' - y) = 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun k : Fin n → ZMod p => Λ *ᵥ k = 0).card : ℝ) /
        Fintype.card (Fin n → ZMod p) := by
  classical
  rw [Fintype.expect_equiv (Equiv.addRight y) (fun k => if Λ *ᵥ k = 0 then (1 : ℝ) else 0)
    (fun y' => if Λ *ᵥ (y' - y) = 0 then (1 : ℝ) else 0) (fun k => by simp)|>.symm]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_boole]

/-- The core of `cz-eliminate-x` and `triangle-density` (tff-6 to tff-9):
`|𝔼_{x,y} a(y) b(x) e_p(x · Λ y)|² ≤ |ker Λ| / pⁿ` for `1`-bounded `a`, `b`. -/
theorem norm_sq_expect_antisym_le (a b : (Fin n → ZMod p) → ℂ) (ha : ∀ y, ‖a y‖ ≤ 1)
    (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, a y * b x * ep p (x ⬝ᵥ (Λ *ᵥ y))‖ ^ 2 ≤
      ((Finset.univ.filter fun k : Fin n → ZMod p => Λ *ᵥ k = 0).card : ℝ) /
        Fintype.card (Fin n → ZMod p) := by
  classical
  set F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun x y => a y * ep p (x ⬝ᵥ (Λ *ᵥ y)) with hF
  have h0 : (𝔼 x, 𝔼 y, a y * b x * ep p (x ⬝ᵥ (Λ *ᵥ y))) = 𝔼 x, 𝔼 y, F x y * b x := by
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
    simp only [hF]; ring
  rw [h0]
  refine (Averaging.norm_expect_expect_mul_sq_le F b hb).trans ?_
  have h1 : ∀ x y y', F x y' * conj (F x y) =
      a y' * conj (a y) * ep p ((Λ *ᵥ (y' - y)) ⬝ᵥ x) := by
    intro x y y'
    simp only [hF, map_mul, conj_ep]
    have : ep p (x ⬝ᵥ (Λ *ᵥ y')) * ep p (-(x ⬝ᵥ (Λ *ᵥ y))) = ep p ((Λ *ᵥ (y' - y)) ⬝ᵥ x) := by
      rw [← ep_add, Matrix.mulVec_sub, sub_dotProduct, dotProduct_comm x, dotProduct_comm x]
      congr 1; ring
    calc a y' * ep p (x ⬝ᵥ (Λ *ᵥ y')) * (conj (a y) * ep p (-(x ⬝ᵥ (Λ *ᵥ y))))
        = a y' * conj (a y) * (ep p (x ⬝ᵥ (Λ *ᵥ y')) * ep p (-(x ⬝ᵥ (Λ *ᵥ y)))) := by ring
      _ = _ := by rw [this]
  have h2 : (𝔼 x, 𝔼 y, 𝔼 y', F x y' * conj (F x y)) =
      𝔼 y, 𝔼 y', a y' * conj (a y) * (if Λ *ᵥ (y' - y) = 0 then (1 : ℂ) else 0) := by
    simp only [h1]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y' _ => ?_
    rw [← Finset.mul_expect, expect_ep_dotProduct]
  rw [h2]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  have h3 : ∀ y, ‖𝔼 y', a y' * conj (a y) * (if Λ *ᵥ (y' - y) = 0 then (1 : ℂ) else 0)‖ ≤
      ((Finset.univ.filter fun k : Fin n → ZMod p => Λ *ᵥ k = 0).card : ℝ) /
        Fintype.card (Fin n → ZMod p) := by
    intro y
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    rw [← expect_ite_ker Λ y]
    refine Finset.expect_le_expect fun y' _ => ?_
    split_ifs
    · simp only [mul_one, norm_mul, RCLike.norm_conj]
      exact mul_le_one_aux (norm_nonneg _) (ha y') (ha y) (norm_nonneg _)
    · simp
  calc _ ≤ 𝔼 _y : Fin n → ZMod p, ((Finset.univ.filter fun k : Fin n → ZMod p => Λ *ᵥ k = 0).card : ℝ) /
        Fintype.card (Fin n → ZMod p) := Finset.expect_le_expect fun y _ => h3 y
    _ = _ := by simp

end lemmaA



section chain

variable (M : Matrix (Fin n) (Fin n) (ZMod p))

/-- The two bounded functions of `antisym-form` (tff-5a), after the substitution `z = x + y + h`. -/
noncomputable def cubeA (u v : (Fin n → ZMod p) → ℂ) (z s : Fin n → ZMod p) : ℂ :=
  u (z - s) * conj (v s) * ep p (2 * bil M z s - 2 * bil M s s)

noncomputable def cubeB (u v : (Fin n → ZMod p) → ℂ) (z t : Fin n → ZMod p) : ℂ :=
  v t * conj (u (z - t)) * ep p (-(2 * bil M z t) + 2 * bil M t t)

theorem norm_cubeA_le (u v : (Fin n → ZMod p) → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (z s : Fin n → ZMod p) : ‖cubeA M u v z s‖ ≤ 1 := by
  simp only [cubeA, norm_mul, RCLike.norm_conj, norm_ep, mul_one]
  exact mul_le_one_aux (norm_nonneg _) (hu _) (hv _) (norm_nonneg _)

theorem norm_cubeB_le (u v : (Fin n → ZMod p) → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (z t : Fin n → ZMod p) : ‖cubeB M u v z t‖ ≤ 1 := by
  simp only [cubeB, norm_mul, RCLike.norm_conj, norm_ep, mul_one]
  exact mul_le_one_aux (norm_nonneg _) (hv _) (hu _) (norm_nonneg _)

/-- `antisym-form` (tff-4 to tff-5a): after `h = z - s - t` the summand of tff-4 is
`a(z,s) b(z,t) e_p(t · Λ s)`. -/
theorem expect_cube_eq_expect_antisym (u v : (Fin n → ZMod p) → ℂ) (z s t : Fin n → ZMod p) :
    (u (t + (z - s - t)) * v t * ep p (-(2 * bil M (z - s - t) t))) *
        conj (u (s + (z - s - t)) * v s * ep p (-(2 * bil M (z - s - t) s))) =
      cubeA M u v z s * cubeB M u v z t * ep p (t ⬝ᵥ (antiMat M *ᵥ s)) := by
  have e1 : t + (z - s - t) = z - s := by abel
  have e2 : s + (z - s - t) = z - t := by abel
  rw [e1, e2]
  have hp : ep p (-(2 * bil M (z - s - t) t)) * ep p (-(-(2 * bil M (z - s - t) s))) =
      ep p (2 * bil M z s - 2 * bil M s s) * ep p (-(2 * bil M z t) + 2 * bil M t t) *
        ep p (t ⬝ᵥ (antiMat M *ᵥ s)) := by
    rw [← ep_add, ← ep_add, ← ep_add, dotProduct_antiMat]
    congr 1
    simp only [bil_sub_left, bil_sub_right]
    ring
  simp only [cubeA, cubeB, map_mul, conj_ep]
  linear_combination (u (z - s) * v t * conj (u (z - t)) * conj (v s)) * hp

private lemma reorder_cube (X : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ) :
    𝔼 h, 𝔼 s, 𝔼 t, X h s t = 𝔼 z, 𝔼 s, 𝔼 t, X (z - s - t) s t := by
  rw [Finset.expect_comm]
  have : ∀ s : Fin n → ZMod p, (𝔼 h, 𝔼 t, X h s t) = 𝔼 z, 𝔼 t, X (z - s - t) s t := by
    intro s
    rw [Finset.expect_comm]
    have : ∀ t : Fin n → ZMod p, (𝔼 h, X h s t) = 𝔼 z, X (z - s - t) s t := by
      intro t
      exact Fintype.expect_equiv (Equiv.addRight (s + t)) _ _ (fun h => by
        congr 1; simp only [Equiv.coe_addRight]; abel)
    rw [Finset.expect_congr rfl fun t _ => this t, Finset.expect_comm]
  rw [Finset.expect_congr rfl fun s _ => this s, Finset.expect_comm]

/-- `freeze-z` (tff-5a to tff-6): some frozen `z` loses nothing. -/
theorem exists_norm_expect_cube_ge (u v : (Fin n → ZMod p) → ℂ) :
    ∃ z : Fin n → ZMod p,
      ‖𝔼 h, 𝔼 s, 𝔼 t, (u (t + h) * v t * ep p (-(2 * bil M h t))) *
        conj (u (s + h) * v s * ep p (-(2 * bil M h s)))‖ ≤
      ‖𝔼 t, 𝔼 s, cubeA M u v z s * cubeB M u v z t * ep p (t ⬝ᵥ (antiMat M *ᵥ s))‖ := by
  classical
  rw [reorder_cube]
  simp only [expect_cube_eq_expect_antisym]
  have h1 := (RCLike.norm_expect_le (K := ℂ) (s := (Finset.univ : Finset (Fin n → ZMod p)))
    (f := fun z => 𝔼 s, 𝔼 t, cubeA M u v z s * cubeB M u v z t * ep p (t ⬝ᵥ (antiMat M *ᵥ s))))
  obtain ⟨z, -, hz⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty h1
  refine ⟨z, hz.trans_eq ?_⟩
  rw [Finset.expect_comm]

/-- `cz-eliminate-h` to `triangle-density` assembled (tff-3 to tff-9): the fourth power of the averaged
modulus is at most the density `|ker Λ| / pⁿ`. -/
theorem pow_four_le_card_ker (u v : (Fin n → ZMod p) → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ 1) :
    (𝔼 h, ‖𝔼 x, u (x + h) * v x * ep p (-(2 * bil M h x))‖) ^ 4 ≤
      ((Finset.univ.filter fun k : Fin n → ZMod p => antiMat M *ᵥ k = 0).card : ℝ) /
        Fintype.card (Fin n → ZMod p) := by
  classical
  set F : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ :=
    fun h t => u (t + h) * v t * ep p (-(2 * bil M h t)) with hF
  set T := 𝔼 h, ‖𝔼 x, F h x‖ with hT
  have h1 : T ^ 2 ≤ 𝔼 h, ‖𝔼 x, F h x‖ ^ 2 := by
    have := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod p))
      (fun _ => (1 : ℝ)) (fun h => ‖𝔼 x, F h x‖)
    simpa using this
  have hT0 : 0 ≤ T := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have h2 := Averaging.ofReal_expect_norm_sq_eq F
  set r : ℝ := 𝔼 h, ‖𝔼 x, F h x‖ ^ 2 with hr
  have hr0 : 0 ≤ r := Finset.expect_nonneg fun _ _ => by positivity
  have hRn : ‖𝔼 h, 𝔼 s, 𝔼 t, F h t * conj (F h s)‖ = r := by
    rw [← h2, Complex.norm_real, Real.norm_of_nonneg hr0]
  obtain ⟨z, hz⟩ := exists_norm_expect_cube_ge M u v
  have hA := norm_sq_expect_antisym_le (antiMat M) (cubeA M u v z) (cubeB M u v z)
    (norm_cubeA_le M u v hu hv z) (norm_cubeB_le M u v hu hv z)
  calc T ^ 4 = (T ^ 2) ^ 2 := by ring
    _ ≤ r ^ 2 := by gcongr
    _ ≤ ‖𝔼 t, 𝔼 s, cubeA M u v z s * cubeB M u v z t * ep p (t ⬝ᵥ (antiMat M *ᵥ s))‖ ^ 2 := by
        rw [← hRn]; gcongr
    _ ≤ _ := by
        convert hA using 4

end chain


section main

theorem two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')

/-- `translate-avg` (tff to tff-3 with `x₀ = 0`): the modulation `e_p(-ξ₀ · x)` is absorbed into the
bounded functions `u(w) = f(w) e_p(-ξ₀ · w)` and `v = conj f`. -/
theorem norm_expect_mul_phase_eq (f : (Fin n → ZMod p) → ℂ) (M : Matrix (Fin n) (Fin n) (ZMod p))
    (ξ₀ h : Fin n → ZMod p) :
    ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖ =
      ‖𝔼 x, (f (x + h) * ep p (-(ξ₀ ⬝ᵥ (x + h)))) * conj (f x) *
        ep p (-(2 * bil M h x))‖ := by
  have : ∀ x, f (x + h) * conj (f x) * ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x)) =
      ep p (ξ₀ ⬝ᵥ h) * ((f (x + h) * ep p (-(ξ₀ ⬝ᵥ (x + h)))) * conj (f x) *
        ep p (-(2 * bil M h x))) := by
    intro x
    have hp : ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x)) =
        ep p (ξ₀ ⬝ᵥ h) * ep p (-(ξ₀ ⬝ᵥ (x + h))) * ep p (-(2 * bil M h x)) := by
      rw [← ep_add, ← ep_add]
      congr 1
      simp only [add_dotProduct, smul_dotProduct, dotProduct_add, bil, smul_eq_mul]
      ring
    rw [hp]; ring
  simp only [this, ← Finset.mul_expect, norm_mul, norm_ep, one_mul]

/-- **[GT] §6, Step 2** (specialised: `V = 𝔽_pⁿ`, `x₀ = 0`; [GGMT2] Appendix C form).
Let `f` be `1`-bounded, `M` a matrix over `𝔽_p`, `ξ₀ ∈ 𝔽_pⁿ`, `p` odd, and suppose (tff)
`δ ≤ 𝔼_h |𝔼_x f(x+h) conj f(x) e_p(-(2Mh + ξ₀)·x)|` with `δ > 0`.  Then there is a subspace `W` with
`|W| / pⁿ ≥ δ⁴` such that `M` is self-adjoint on `W`. -/
theorem exists_selfAdjoint_subspace (hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ : Fin n → ZMod p) (δ : ℝ) (hδ : 0 < δ)
    (hT : δ ≤ 𝔼 h, ‖𝔼 x, f (x + h) * conj (f x) *
      ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      δ ^ 4 ≤ (Nat.card W : ℝ) / (p : ℝ) ^ n ∧
      ∀ w ∈ W, ∀ w' ∈ W, (M *ᵥ w) ⬝ᵥ w' = (M *ᵥ w') ⬝ᵥ w := by
  classical
  refine ⟨LinearMap.ker (Matrix.mulVecLin (antiMat M)), ?_, ?_⟩
  · have hu : ∀ w, ‖f w * ep p (-(ξ₀ ⬝ᵥ w))‖ ≤ 1 := fun w => by rw [norm_mul, norm_ep, mul_one]; exact hf w
    have hv : ∀ x, ‖conj (f x)‖ ≤ 1 := fun x => by simpa using hf x
    have h4 := pow_four_le_card_ker M (fun w => f w * ep p (-(ξ₀ ⬝ᵥ w))) (fun x => conj (f x)) hu hv
    simp only [← norm_expect_mul_phase_eq] at h4
    have h5 : δ ^ 4 ≤ (𝔼 h, ‖𝔼 x, f (x + h) * conj (f x) *
        ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖) ^ 4 := by gcongr
    refine h5.trans (h4.trans_eq ?_)
    have hc : Fintype.card (Fin n → ZMod p) = p ^ n := by simp
    have hk : Nat.card (LinearMap.ker (Matrix.mulVecLin (antiMat M))) =
        (Finset.univ.filter fun k : Fin n → ZMod p => antiMat M *ᵥ k = 0).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext k
      simp
    rw [hk, hc]; push_cast; rfl
  · have h2 := two_ne_zero_zmod hp
    have key : ∀ w ∈ LinearMap.ker (Matrix.mulVecLin (antiMat M)), Mᵀ *ᵥ w = M *ᵥ w := by
      intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, antiMat, Matrix.smul_mulVec,
        Matrix.sub_mulVec, smul_eq_zero] at hw
      rcases hw with h | h
      · exact absurd h h2
      · exact (sub_eq_zero.1 h).symm
    intro w hw w' hw'
    have := mulVec_dotProduct_comm M w w'
    rw [this, key w' hw', dotProduct_comm]

/-- `codim-W` (vacuous at `V = 𝔽_pⁿ` except for the density translation): the subspace of
`exists_selfAdjoint_subspace` has `pⁿ ≤ δ⁻⁴ p^{dim W}`, i.e. codimension at most `4 log_p (1/δ)`. -/
theorem exists_selfAdjoint_subspace_codim (hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (M : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ : Fin n → ZMod p) (δ : ℝ)
    (hδ : 0 < δ)
    (hT : δ ≤ 𝔼 h, ‖𝔼 x, f (x + h) * conj (f x) *
      ep p (-(((2 : ZMod p) • (M *ᵥ h) + ξ₀) ⬝ᵥ x))‖) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      (p : ℝ) ^ n ≤ (δ ^ 4)⁻¹ * (p : ℝ) ^ Module.finrank (ZMod p) W ∧
      ∀ w ∈ W, ∀ w' ∈ W, (M *ᵥ w) ⬝ᵥ w' = (M *ᵥ w') ⬝ᵥ w := by
  obtain ⟨W, hW, hsa⟩ := exists_selfAdjoint_subspace hp f hf M ξ₀ δ hδ hT
  refine ⟨W, ?_, hsa⟩
  have hpp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hcard : (Nat.card W : ℝ) = (p : ℝ) ^ Module.finrank (ZMod p) W := by
    classical
    letI : Fintype W := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := W)]
    simp
  rw [hcard, le_div_iff₀ hpp] at hW
  have h4 : 0 < δ ^ 4 := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ h4]
  linarith

end main

end RestrictedAPInverse.Symmetry
