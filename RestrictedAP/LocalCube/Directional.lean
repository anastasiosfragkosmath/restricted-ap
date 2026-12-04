module

public import RestrictedAP.Fourier.Basic
public import RestrictedAP.Basic.GowersNorm

/-!
# Directional comparison (Lemma 3.2)

The comparison form `𝒬(f; η_1, …, η_s)` (lines 624-630 of the source) and Lemma 3.2
(`lem:kap-direction-psd`, lines 636-690): if `η̂ ≤ η̂'` are real multipliers then replacing
the `j`-th direction law `η` by `η'` can only increase `𝒬`, and both values are real.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- The comparison form `𝒬(f; η_1, …, η_s) = 𝔼_x ∑_h (∏_j η_j(h_j)) ∏_ω 𝒞^{|ω|} f(x + ω·h)`
(source lines 624-630), for laws `η_j` on `𝔽_p^n` given by real weight functions. -/
noncomputable def localCubeForm (s : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (η : Fin s → (Fin n → ZMod p) → ℝ) : ℂ :=
  𝔼 x : Fin n → ZMod p, ∑ h : Fin s → (Fin n → ZMod p), (∏ j, (η j (h j) : ℂ)) *
    ∏ ω : Fin s → Fin 2, (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (x + ∑ j, (ω j : ℕ) • h j))

/-- A probability law on `𝔽_p^n`, as a weight function. -/
def IsProbLaw (η : (Fin n → ZMod p) → ℝ) : Prop := (∀ h, 0 ≤ η h) ∧ ∑ h, η h = 1

/-- The Fourier multiplier `η̂(ξ) = ∑_h η(h) e_p(-ξ·h) = 𝔼_{h∼η} e_p(-ξ·h)`. -/
noncomputable def dirFourier (η : (Fin n → ZMod p) → ℝ) (ξ : Fin n → ZMod p) : ℂ :=
  ∑ h, (η h : ℂ) * ep p (-(ξ ⬝ᵥ h))

section core

variable {G : Type*} [AddCommGroup G]

lemma cubeProd_insertNth (t : ℕ) (j : Fin (t + 1)) (f : G → ℂ) (a : G) (h : Fin t → G) (x : G) :
    cubeProd (t + 1) f (Fin.insertNth j a h) x =
      cubeProd t f h x * conj (cubeProd t f h (x + a)) := by
  unfold cubeProd
  rw [← (Fin.insertNthEquiv (fun _ => Fin 2) j).prod_comp, Fintype.prod_prod_type,
    Fin.prod_univ_two, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp [Fin.insertNthEquiv, Fin.sum_univ_succAbove _ j]
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succAbove _ j,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [show ((1 : Fin 2) : ℕ) + ∑ i, ((ω i : Fin 2) : ℕ) = (∑ i, (ω i : ℕ)) + 1 by
      simp [add_comm], Function.iterate_succ_apply']
    simp [add_assoc, add_comm, add_left_comm]

end core

section fourier

lemma expect_mul_conj_shift (g : (Fin n → ZMod p) → ℂ) (h : Fin n → ZMod p) :
    𝔼 x, g x * conj (g (x + h)) =
      ∑ ξ, ((‖fourierCoeff p g ξ‖ ^ 2 : ℝ) : ℂ) * ep p (-(ξ ⬝ᵥ h)) := by
  have h1 : ∀ x, g x * conj (g (x + h)) = ∑ ξ, (conj (fourierCoeff p g ξ) * ep p (-(ξ ⬝ᵥ h))) *
      (g x * ep p (-(ξ ⬝ᵥ x))) := by
    intro x
    conv_lhs => rw [show conj (g (x + h)) = conj (∑ ξ, fourierCoeff p g ξ * ep p (ξ ⬝ᵥ (x + h)))
      from congrArg _ (fourier_inversion p g (x + h))]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [map_mul, conj_ep, dotProduct_add, neg_add, ep_add]
    ring
  simp_rw [h1]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Finset.mul_expect]
  have : 𝔼 x, g x * ep p (-(ξ ⬝ᵥ x)) = fourierCoeff p g ξ := rfl
  rw [this]
  have hc := Complex.mul_conj' (fourierCoeff p g ξ)
  push_cast
  rw [← hc]
  ring

lemma expect_sum_weight_mul_conj (g : (Fin n → ZMod p) → ℂ) (a : (Fin n → ZMod p) → ℝ) :
    𝔼 x, ∑ h, (a h : ℂ) * (g x * conj (g (x + h))) =
      ∑ ξ, ((‖fourierCoeff p g ξ‖ ^ 2 : ℝ) : ℂ) * dirFourier p a ξ := by
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, expect_mul_conj_shift p]
  simp_rw [Finset.mul_sum, dirFourier]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

end fourier

section main

/-- Slot-`j` expansion of `𝒬`: the form is a weighted sum, over the other directions `h'`, of
the spectral quantity `∑_ξ |ĝ_{h'}(ξ)|² η̂(ξ)` with `g_{h'}` the cube product of the remaining
directions (Steps 1 of the proof of Lemma 3.2). -/
lemma localCubeForm_update_eq (t : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (η : Fin (t + 1) → (Fin n → ZMod p) → ℝ) (j : Fin (t + 1)) (a : (Fin n → ZMod p) → ℝ) :
    localCubeForm p (t + 1) f (Function.update η j a) =
      ∑ h' : Fin t → (Fin n → ZMod p),
        ((∏ i, η (j.succAbove i) (h' i) : ℝ) : ℂ) *
          ∑ ξ, ((‖fourierCoeff p (cubeProd t f h') ξ‖ ^ 2 : ℝ) : ℂ) * dirFourier p a ξ := by
  have hrw : ∀ x, ∑ h : Fin (t + 1) → (Fin n → ZMod p),
      (∏ i, ((Function.update η j a i (h i) : ℝ) : ℂ)) * cubeProd (t + 1) f h x =
      ∑ h' : Fin t → (Fin n → ZMod p), ((∏ i, η (j.succAbove i) (h' i) : ℝ) : ℂ) *
        ∑ u, (a u : ℂ) * (cubeProd t f h' x * conj (cubeProd t f h' (x + u))) := by
    intro x
    rw [← (Fin.insertNthEquiv (fun _ => (Fin n → ZMod p)) j).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ j,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
      cubeProd_insertNth]
    have : ∀ i, Function.update η j a (j.succAbove i) = η (j.succAbove i) :=
      fun i => Function.update_of_ne (Fin.succAbove_ne j i) _ _
    simp only [this]
    push_cast
    ring
  unfold localCubeForm
  change 𝔼 x, ∑ h : Fin (t + 1) → (Fin n → ZMod p),
      (∏ i, ((Function.update η j a i (h i) : ℝ) : ℂ)) * cubeProd (t + 1) f h x = _
  simp_rw [hrw]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  exact expect_sum_weight_mul_conj p (cubeProd t f h') a

/-- **Lemma 3.2 (directional comparison)** (source lines 636-690).  If `η, η'` have real Fourier
multipliers with `η̂ ≤ η̂'` pointwise, then replacing the `j`-th law by `η'` (all other laws
arbitrary real weight functions) increases the real quantity `𝒬`. -/
theorem localCubeForm_update_le (s : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (η : Fin s → (Fin n → ZMod p) → ℝ) (j : Fin s)
    (hη : ∀ i, i ≠ j → ∀ h, 0 ≤ η i h) (a b : (Fin n → ZMod p) → ℝ)
    (ha : ∀ ξ, (dirFourier p a ξ).im = 0) (hb : ∀ ξ, (dirFourier p b ξ).im = 0)
    (hab : ∀ ξ, (dirFourier p a ξ).re ≤ (dirFourier p b ξ).re) :
    (localCubeForm p s f (Function.update η j a)).im = 0 ∧
      (localCubeForm p s f (Function.update η j b)).im = 0 ∧
      (localCubeForm p s f (Function.update η j a)).re ≤
        (localCubeForm p s f (Function.update η j b)).re := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := j.pos; omega⟩
  have key : ∀ c : (Fin n → ZMod p) → ℝ, (∀ ξ, (dirFourier p c ξ).im = 0) →
      ∀ h' : Fin t → (Fin n → ZMod p),
      (∑ ξ, ((‖fourierCoeff p (cubeProd t f h') ξ‖ ^ 2 : ℝ) : ℂ) * dirFourier p c ξ) =
        ((∑ ξ, ‖fourierCoeff p (cubeProd t f h') ξ‖ ^ 2 * (dirFourier p c ξ).re : ℝ) : ℂ) := by
    intro c hc h'
    push_cast
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    exact Complex.ext (by simp) (by simp [hc ξ])
  have hform : ∀ c : (Fin n → ZMod p) → ℝ, (∀ ξ, (dirFourier p c ξ).im = 0) →
      localCubeForm p (t + 1) f (Function.update η j c) =
        ((∑ h' : Fin t → (Fin n → ZMod p), (∏ i, η (j.succAbove i) (h' i)) *
          ∑ ξ, ‖fourierCoeff p (cubeProd t f h') ξ‖ ^ 2 * (dirFourier p c ξ).re : ℝ) : ℂ) := by
    intro c hc
    rw [localCubeForm_update_eq]
    simp_rw [key c hc]
    push_cast
    rfl
  rw [hform a ha, hform b hb]
  refine ⟨Complex.ofReal_im _, Complex.ofReal_im _, ?_⟩
  simp only [Complex.ofReal_re]
  refine Finset.sum_le_sum fun h' _ => ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_)
    (Finset.prod_nonneg fun i _ => hη _ (Fin.succAbove_ne j i) _)
  exact mul_le_mul_of_nonneg_left (hab ξ) (by positivity)

end main

end RestrictedAP
