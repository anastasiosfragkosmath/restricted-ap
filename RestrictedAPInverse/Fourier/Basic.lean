/-
Ported from restrictedAP (`RestrictedAP/Fourier/Basic.lean`, same author, Apache-2.0) to Lean v4.37.0-rc1 and the
namespace `RestrictedAPInverse`; the definitions it uses are textually identical.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Expect
public import RestrictedAPInverse.Frozen.Definitions

/-!
# Elementary Fourier analysis on `𝔽_p^m`

Lemma 2.2 (`lem:parseval`) of the source: orthogonality of the characters
`x ↦ e_p(η · x)`, Fourier inversion and Parseval, for the Fourier transform
`f̂(ξ) = 𝔼_x f(x) e_p(-ξ · x)` on `Fin m → ZMod p`.  The frozen `RestrictedAPInverse.ep` is identified
with Mathlib's `ZMod.stdAddChar`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse

section ep

variable (p : ℕ) [Fact p.Prime]


lemma ep_eq_stdAddChar (t : ZMod p) : ep p t = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ep]
  congr 1
  ring

lemma ep_add (s t : ZMod p) : ep p (s + t) = ep p s * ep p t := by
  simp only [ep_eq_stdAddChar, AddChar.map_add_eq_mul]

lemma ep_zero : ep p 0 = 1 := by
  simp only [ep_eq_stdAddChar, AddChar.map_zero_eq_one]

lemma norm_ep (t : ZMod p) : ‖ep p t‖ = 1 := by
  rw [ep_eq_stdAddChar, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_ep (t : ZMod p) : conj (ep p t) = ep p (-t) := by
  rw [ep_eq_stdAddChar, ep_eq_stdAddChar, AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv]

lemma ep_ne_one {t : ZMod p} (ht : t ≠ 0) : ep p t ≠ 1 := by
  rw [ep_eq_stdAddChar, ← AddChar.map_zero_eq_one (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ))]
  exact fun h => ht (ZMod.injective_stdAddChar h)

end ep

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

/-- The Fourier transform `f̂(ξ) = 𝔼_x f(x) e_p(-ξ · x)` on `𝔽_p^m`. -/
noncomputable def fourierCoeff (f : (Fin m → ZMod p) → ℂ) (ξ : Fin m → ZMod p) : ℂ :=
  𝔼 x, f x * ep p (-(ξ ⬝ᵥ x))

/-- Orthogonality: `𝔼_x e_p(η · x) = 1_{η = 0}`. -/
theorem expect_ep_dotProduct (η : Fin m → ZMod p) :
    𝔼 x : Fin m → ZMod p, ep p (η ⬝ᵥ x) = if η = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · subst h
    simp [ep_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hi : η i ≠ 0 := hi
    have hshift : (𝔼 x : Fin m → ZMod p, ep p (η ⬝ᵥ x)) =
        ep p (η i) * 𝔼 x : Fin m → ZMod p, ep p (η ⬝ᵥ x) := by
      have := Fintype.expect_equiv (Equiv.addRight (Pi.single i (1 : ZMod p)))
        (fun x : Fin m → ZMod p => ep p (η ⬝ᵥ (x + Pi.single i 1)))
        (fun y : Fin m → ZMod p => ep p (η ⬝ᵥ y)) (fun x => by rw [Equiv.coe_addRight])
      refine this.symm.trans ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [dotProduct_add, dotProduct_single, mul_one, ep_add, mul_comm]
    have h1 : (ep p (η i) - 1) * (𝔼 x : Fin m → ZMod p, ep p (η ⬝ᵥ x)) = 0 := by
      rw [sub_mul, ← hshift]; ring
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) (ep_ne_one p hi)
    · exact h2

/-- Orthogonality in the dual variable: `∑_ξ e_p(ξ · v) = p^m 1_{v = 0}`. -/
theorem sum_ep_dotProduct (v : Fin m → ZMod p) :
    ∑ ξ : Fin m → ZMod p, ep p (ξ ⬝ᵥ v) =
      if v = 0 then (Fintype.card (Fin m → ZMod p) : ℂ) else 0 := by
  classical
  have h := expect_ep_dotProduct p v
  simp only [dotProduct_comm _ v]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h
  have hc : (Fintype.card (Fin m → ZMod p) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  split_ifs at h ⊢
  · exact (div_eq_one_iff_eq hc).1 h
  · exact (div_eq_zero_iff.1 h).resolve_right hc

lemma expect_mul_sum_ep (g : (Fin m → ZMod p) → ℂ) (x : Fin m → ZMod p) :
    𝔼 y, g y * ∑ ξ : Fin m → ZMod p, ep p (ξ ⬝ᵥ (x - y)) = g x := by
  classical
  have hc : (Fintype.card (Fin m → ZMod p) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [sum_ep_dotProduct, sub_eq_zero]
  rw [Finset.expect_eq_sum_div_card]
  simp only [mul_ite, mul_zero, eq_comm (a := x), Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.card_univ]
  field_simp

/-- Fourier inversion: `f(x) = ∑_ξ f̂(ξ) e_p(ξ · x)`. -/
theorem fourier_inversion (f : (Fin m → ZMod p) → ℂ) (x : Fin m → ZMod p) :
    f x = ∑ ξ, fourierCoeff p f ξ * ep p (ξ ⬝ᵥ x) := by
  classical
  rw [← expect_mul_sum_ep p f x]
  simp only [fourierCoeff, Finset.mul_sum, Finset.expect_mul]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.expect_congr rfl fun y _ => ?_
  rw [mul_assoc, ← ep_add, ← dotProduct_neg, ← dotProduct_add]
  simp [sub_eq_add_neg, add_comm]

lemma conj_fourierCoeff (f : (Fin m → ZMod p) → ℂ) (ξ : Fin m → ZMod p) :
    conj (fourierCoeff p f ξ) = 𝔼 y, conj (f y) * ep p (ξ ⬝ᵥ y) := by
  simp only [fourierCoeff, map_expect, map_mul, conj_ep, neg_neg]

/-- Parseval (complex form): `∑_ξ f̂(ξ) conj f̂(ξ) = 𝔼_x f(x) conj f(x)`. -/
theorem sum_fourierCoeff_mul_conj (f : (Fin m → ZMod p) → ℂ) :
    ∑ ξ, fourierCoeff p f ξ * conj (fourierCoeff p f ξ) = 𝔼 x, f x * conj (f x) := by
  classical
  have h1 : 𝔼 y, f y * conj (f y) = 𝔼 y, 𝔼 x, (conj (f y) * f x) *
      ∑ ξ : Fin m → ZMod p, ep p (ξ ⬝ᵥ (y - x)) := by
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [expect_mul_sum_ep p (fun x => conj (f y) * f x) y, mul_comm]
  rw [h1]
  simp only [conj_fourierCoeff]
  simp only [fourierCoeff, Finset.expect_mul_expect, Finset.mul_sum]
  simp_rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun x _ => ?_
  have : ep p (ξ ⬝ᵥ (y - x)) = ep p (-(ξ ⬝ᵥ x)) * ep p (ξ ⬝ᵥ y) := by
    rw [← ep_add, dotProduct_sub]; congr 1; ring
  rw [this]; ring

/-- Parseval: `∑_ξ ‖f̂(ξ)‖² = 𝔼_x ‖f(x)‖²`. -/
theorem sum_norm_fourierCoeff_sq (f : (Fin m → ZMod p) → ℂ) :
    ∑ ξ, ‖fourierCoeff p f ξ‖ ^ 2 = 𝔼 x, ‖f x‖ ^ 2 := by
  have h := sum_fourierCoeff_mul_conj p f
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

end RestrictedAPInverse
