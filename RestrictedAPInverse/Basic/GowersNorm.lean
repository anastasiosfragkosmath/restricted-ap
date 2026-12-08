/-
Ported from restrictedAP (`RestrictedAP/Basic/GowersNorm.lean`, same author, Apache-2.0) to Lean v4.37.0-rc1 and the
namespace `RestrictedAPInverse`; the definitions it uses are textually identical.
-/
module

public import RestrictedAPInverse.Frozen.Definitions
import Mathlib.Basic.Complex.BigOperators

/-!
# The Gowers cube average is a nonnegative real number

Source characterization of `RestrictedAPInverse.gowersNorm` (Lemma 2.1, `lem:gowers-nonneg`,
lines 239-274): for `s ≥ 1` the defining average `gowersCubeAvg s f` is a nonnegative real
number, so `gowersNorm s f` is its `2^s`-th root and `gowersNorm s f ^ 2^s = gowersCubeAvg s f`.

The proof splits the cube average over one direction, as in the source: with
`F_{h'}(x) = ∏_{ω' ∈ {0,1}^{s-1}} 𝒞^{|ω'|} f(x + ω'·h')`,
`gowersCubeAvg s f = 𝔼_{h'} |𝔼_x F_{h'}(x)|²`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse

variable {G : Type*} [AddCommGroup G]

/-- The cube product `∏_{ω ∈ {0,1}^t} 𝒞^{|ω|} f(x + ω·h)` at fixed directions `h`. -/
@[expose] noncomputable def cubeProd (t : ℕ) (f : G → ℂ) (h : Fin t → G) (x : G) : ℂ :=
  ∏ ω : Fin t → Fin 2, (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (x + ∑ j, (ω j : ℕ) • h j))

lemma gowersCubeAvg_eq_expect_cubeProd [Fintype G] (t : ℕ) (f : G → ℂ) :
    gowersCubeAvg t f = 𝔼 x : G, 𝔼 h : Fin t → G, cubeProd t f h x := rfl

/-- Splitting off the first direction of the cube. -/
lemma cubeProd_cons (t : ℕ) (f : G → ℂ) (h₀ : G) (h : Fin t → G) (x : G) :
    cubeProd (t + 1) f (Fin.cons h₀ h) x = cubeProd t f h x * conj (cubeProd t f h (x + h₀)) := by
  unfold cubeProd
  rw [← (Fin.consEquiv fun _ : Fin (t + 1) => Fin 2).prod_comp, Fintype.prod_prod_type,
    Fin.prod_univ_two, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp [Fin.consEquiv, Fin.sum_univ_succ]
  · refine Finset.prod_congr rfl fun ω _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [show ((1 : Fin 2) : ℕ) + ∑ j, (ω j : ℕ) = (∑ j, (ω j : ℕ)) + 1 by simp [add_comm],
      Function.iterate_succ_apply']
    simp [add_assoc]

variable [Fintype G]

/-- The one-direction recursion: `gowersCubeAvg (t+1) f = 𝔼_{h} |𝔼_x F_h(x)|²`. -/
lemma gowersCubeAvg_succ (t : ℕ) (f : G → ℂ) :
    gowersCubeAvg (t + 1) f =
      ((𝔼 h : Fin t → G, ‖𝔼 x : G, cubeProd t f h x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersCubeAvg_eq_expect_cubeProd]
  have hsplit : ∀ x : G, 𝔼 h : Fin (t + 1) → G, cubeProd (t + 1) f h x =
      𝔼 h₀ : G, 𝔼 h : Fin t → G, cubeProd t f h x * conj (cubeProd t f h (x + h₀)) := by
    intro x
    rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (t + 1) => G)
      (fun q : G × (Fin t → G) => cubeProd (t + 1) f (Fin.cons q.1 q.2) x) _ (fun _ => rfl)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [cubeProd_cons]
  simp_rw [hsplit]
  rw [Finset.expect_comm]
  simp_rw [Finset.expect_comm (Finset.univ : Finset G) (Finset.univ : Finset (Fin t → G))]
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [Finset.expect_comm]
  have hshift : ∀ x : G, 𝔼 h₀ : G, conj (cubeProd t f h (x + h₀)) =
      conj (𝔼 y : G, cubeProd t f h y) := by
    intro x
    rw [map_expect]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  simp_rw [← Finset.mul_expect, hshift, ← Finset.expect_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- **Lemma 2.1 (nonnegativity), as the characterization of `gowersNorm`.** For `s ≥ 1` the
defining average `gowersCubeAvg s f` is the nonnegative real number `gowersNorm s f ^ 2^s`. -/
theorem gowersCubeAvg_eq_ofReal (s : ℕ) (hs : 1 ≤ s) (f : G → ℂ) :
    0 ≤ gowersNorm s f ∧ gowersCubeAvg s f = ((gowersNorm s f ^ (2 ^ s) : ℝ) : ℂ) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  set r : ℝ := 𝔼 h : Fin t → G, ‖𝔼 x : G, cubeProd t f h x‖ ^ 2 with hr_def
  have hr : 0 ≤ r := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hcube : gowersCubeAvg (t + 1) f = (r : ℂ) := gowersCubeAvg_succ t f
  have hnorm : gowersNorm (t + 1) f = r ^ ((1 : ℝ) / 2 ^ (t + 1)) := by
    rw [gowersNorm, hcube, Complex.norm_of_nonneg hr]
  refine ⟨hnorm ▸ Real.rpow_nonneg hr _, ?_⟩
  rw [hcube, hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

end RestrictedAPInverse
