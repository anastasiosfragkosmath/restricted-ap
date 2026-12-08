/-
Ported from restrictedAP (`RestrictedAP/Toolbox/GowersRecursion.lean`, same author, Apache-2.0) to Lean v4.37.0-rc1 and the
namespace `RestrictedAPInverse`; the definitions it uses are textually identical.
-/
module

public import RestrictedAPInverse.Basic.GowersNorm
import Mathlib.Basic.Complex.BigOperators

/-!
# Toolbox: recursive form and sup-bound of the Gowers norm

Lemma 2.1 (`lem:gowers-nonneg`, lines 239-274), the parts beyond nonnegativity (which is
`RestrictedAPInverse.gowersCubeAvg_eq_ofReal`):

* `gowersCubeAvg_succ_eq_expect`: `‖f‖_{U^{t+1}}^{2^{t+1}} = 𝔼_h ‖f · conj(T_h f)‖_{U^t}^{2^t}`
  as an identity of `gowersCubeAvg` (valid for all `t`, in particular for `s = t + 1 ≥ 2`);
* `gowersNorm_pow_succ_eq_expect`: the same identity for real powers of `gowersNorm`, `s ≥ 2`;
* `gowersNorm_le_of_norm_le`: `‖f‖_{U^s} ≤ M` whenever `‖f x‖ ≤ M` for all `x`, `s ≥ 1`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse

variable {G : Type*} [AddCommGroup G]

lemma iterate_conj_mul (k : ℕ) (a b : ℂ) :
    (starRingEnd ℂ)^[k] (a * b) = (starRingEnd ℂ)^[k] a * (starRingEnd ℂ)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_mul]

lemma iterate_conj_conj (k : ℕ) (a : ℂ) :
    (starRingEnd ℂ)^[k] (conj a) = conj ((starRingEnd ℂ)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]

lemma norm_iterate_conj (k : ℕ) (a : ℂ) : ‖(starRingEnd ℂ)^[k] a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]

/-- Squeezing the shifted conjugate into the cube product: the cube product of
`f · conj (T_{h₀} f)` is the one-direction split of the cube product of `f`. -/
lemma cubeProd_mul_conj_shift (t : ℕ) (f : G → ℂ) (h₀ : G) (h : Fin t → G) (x : G) :
    cubeProd t (fun y => f y * conj (f (y + h₀))) h x =
      cubeProd (t + 1) f (Fin.cons h₀ h) x := by
  rw [cubeProd_cons]
  unfold cubeProd
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_mul, iterate_conj_conj]
  congr 3
  rw [add_right_comm]

variable [Fintype G]

/-- **Lemma 2.1 (recursive form).** The defining average of `‖f‖_{U^{t+1}}^{2^{t+1}}` is
`𝔼_h` of the defining average of `‖f · conj(T_h f)‖_{U^t}^{2^t}`, where `(T_h f)(x) = f(x + h)`. -/
theorem gowersCubeAvg_succ_eq_expect (t : ℕ) (f : G → ℂ) :
    gowersCubeAvg (t + 1) f = 𝔼 h : G, gowersCubeAvg t (fun x => f x * conj (f (x + h))) := by
  rw [gowersCubeAvg_eq_expect_cubeProd]
  have hsplit : ∀ x : G, 𝔼 h : Fin (t + 1) → G, cubeProd (t + 1) f h x =
      𝔼 h₀ : G, 𝔼 h : Fin t → G, cubeProd (t + 1) f (Fin.cons h₀ h) x := by
    intro x
    rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (t + 1) => G)
      (fun q : G × (Fin t → G) => cubeProd (t + 1) f (Fin.cons q.1 q.2) x) _ (fun _ => rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [hsplit]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun h₀ _ => ?_
  rw [gowersCubeAvg_eq_expect_cubeProd]
  simp_rw [cubeProd_mul_conj_shift]

/-- **Lemma 2.1 (recursive form, real powers).** For `s ≥ 2`,
`‖f‖_{U^s}^{2^s} = 𝔼_h ‖f · conj(T_h f)‖_{U^{s-1}}^{2^{s-1}}`. -/
theorem gowersNorm_pow_eq_expect (s : ℕ) (hs : 2 ≤ s) (f : G → ℂ) :
    gowersNorm s f ^ (2 ^ s) =
      𝔼 h : G, gowersNorm (s - 1) (fun x => f x * conj (f (x + h))) ^ (2 ^ (s - 1)) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h1 := gowersCubeAvg_succ_eq_expect t f
  have hpos : 1 ≤ t := by omega
  have hl := (gowersCubeAvg_eq_ofReal (t + 1) (by omega) f).2
  have hr : ∀ h : G, gowersCubeAvg t (fun x => f x * conj (f (x + h))) =
      ((gowersNorm t (fun x => f x * conj (f (x + h))) ^ (2 ^ t) : ℝ) : ℂ) :=
    fun h => (gowersCubeAvg_eq_ofReal t hpos _).2
  simp_rw [hr] at h1
  rw [hl, ← Complex.ofReal_expect] at h1
  simpa using Complex.ofReal_injective h1

/-- **Lemma 2.1 (sup bound).** For `s ≥ 1` and `0 ≤ M` with `‖f x‖ ≤ M` for all `x`,
`‖f‖_{U^s} ≤ M`. -/
theorem gowersNorm_le_of_norm_le (s : ℕ) (hs : 1 ≤ s) (f : G → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M) : gowersNorm s f ≤ M := by
  obtain ⟨h0, h1⟩ := gowersCubeAvg_eq_ofReal s hs f
  have hnorm : gowersNorm s f ^ (2 ^ s) ≤ M ^ (2 ^ s) := by
    have h2 : ‖gowersCubeAvg s f‖ = gowersNorm s f ^ (2 ^ s) := by
      rw [h1, Complex.norm_of_nonneg (pow_nonneg h0 _)]
    have hP : ∀ x : G, ∀ h : Fin s → G, ‖∏ ω : Fin s → Fin 2, (starRingEnd ℂ)^[∑ j, (ω j : ℕ)]
        (f (x + ∑ j, (ω j : ℕ) • h j))‖ ≤ M ^ (2 ^ s) := by
      intro x h
      rw [norm_prod]
      calc ∏ ω : Fin s → Fin 2, ‖(starRingEnd ℂ)^[∑ j, (ω j : ℕ)]
            (f (x + ∑ j, (ω j : ℕ) • h j))‖ ≤ ∏ _ω : Fin s → Fin 2, M :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun ω _ => by rw [norm_iterate_conj]; exact hf _)
        _ = M ^ (2 ^ s) := by simp [Finset.prod_const, Finset.card_univ]
    rw [← h2, gowersCubeAvg]
    calc _ ≤ 𝔼 x : G, ‖𝔼 h : Fin s → G, ∏ ω : Fin s → Fin 2, (starRingEnd ℂ)^[∑ j, (ω j : ℕ)]
            (f (x + ∑ j, (ω j : ℕ) • h j))‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 x : G, M ^ (2 ^ s) := Finset.expect_le_expect fun x _ =>
          RCLike.norm_expect_le (K := ℂ).trans
            ((Finset.expect_le_expect fun h _ => hP x h).trans_eq (by simp))
      _ = M ^ (2 ^ s) := by simp
  exact (pow_le_pow_iff_left₀ h0 hM (by positivity)).1 hnorm

end RestrictedAPInverse
