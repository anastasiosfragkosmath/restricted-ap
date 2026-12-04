module

public import RestrictedAP.Basic.GowersNorm
import Mathlib.Algebra.BigOperators.Expect

/-!
# Tensorization of the Gowers cube average

For a finite index type `ι` and `q : G → ℂ`, the cube average of the tensor product
`u ↦ ∏_ℓ q (u ℓ)` on `ι → G` is the `|ι|`-th power of the cube average of `q`
(Step 4 of Proposition 8.2).  Multiplication by a unimodular constant does not change the cube
average of order at least one.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP.Obstruction

lemma expect_prod_pi {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (g : ι → κ → ℂ) : 𝔼 w : ι → κ, ∏ ℓ, g ℓ (w ℓ) = ∏ ℓ, 𝔼 y : κ, g ℓ y := by
  have h1 : ∏ ℓ, ∑ y : κ, g ℓ y = ∑ w : ι → κ, ∏ ℓ, g ℓ (w ℓ) := by
    have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset κ)) g
    simpa [Fintype.piFinset_univ] using this
  simp only [Finset.expect, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.prod_smul]
  rw [← h1]
  simp [Nat.cast_pow, inv_pow]

lemma iterate_conj_prod {ι : Type*} (s : Finset ι) (g : ι → ℂ) (k : ℕ) :
    (starRingEnd ℂ)^[k] (∏ ℓ ∈ s, g ℓ) = ∏ ℓ ∈ s, (starRingEnd ℂ)^[k] (g ℓ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_prod]; simp [Function.iterate_succ_apply']

lemma iterate_conj_mul (k : ℕ) (a b : ℂ) :
    (starRingEnd ℂ)^[k] (a * b) = (starRingEnd ℂ)^[k] a * (starRingEnd ℂ)^[k] b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_mul]; simp [Function.iterate_succ_apply']

lemma norm_iterate_conj (k : ℕ) (a : ℂ) : ‖(starRingEnd ℂ)^[k] a‖ = ‖a‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]

section cube

variable {G : Type*} [AddCommGroup G]

lemma cubeProd_pi_prod {ι : Type*} [Fintype ι] (r : ℕ) (q : G → ℂ) (h : Fin r → ι → G)
    (x : ι → G) :
    cubeProd r (fun u : ι → G => ∏ ℓ, q (u ℓ)) h x
      = ∏ ℓ, cubeProd r q (fun j => h j ℓ) (x ℓ) := by
  unfold cubeProd
  simp_rw [iterate_conj_prod]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ℓ _ => Finset.prod_congr rfl fun ω _ => ?_
  simp [Finset.sum_apply]

variable [Fintype G]

/-- The cube average of a tensor power on `ι → G` is the power of the cube average. -/
theorem gowersCubeAvg_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : G → ℂ) :
    gowersCubeAvg r (fun u : ι → G => ∏ ℓ, q (u ℓ)) = gowersCubeAvg r q ^ Fintype.card ι := by
  rw [gowersCubeAvg_eq_expect_cubeProd]
  let e : (ι → G × (Fin r → G)) ≃ (ι → G) × (Fin r → ι → G) :=
    { toFun := fun w => (fun ℓ => (w ℓ).1, fun j ℓ => (w ℓ).2 j)
      invFun := fun p ℓ => (p.1 ℓ, fun j => p.2 j ℓ)
      left_inv := fun w => rfl
      right_inv := fun p => rfl }
  have h1 : 𝔼 x : ι → G, 𝔼 h : Fin r → ι → G,
      cubeProd r (fun u : ι → G => ∏ ℓ, q (u ℓ)) h x
      = 𝔼 w : ι → G × (Fin r → G), ∏ ℓ, cubeProd r q (w ℓ).2 (w ℓ).1 := by
    rw [Fintype.expect_equiv e (fun w : ι → G × (Fin r → G) =>
        ∏ ℓ, cubeProd r q (w ℓ).2 (w ℓ).1)
      (fun p : (ι → G) × (Fin r → ι → G) =>
        cubeProd r (fun u : ι → G => ∏ ℓ, q (u ℓ)) p.2 p.1) (fun w => ?_)]
    · have := Finset.expect_product' (Finset.univ : Finset (ι → G))
        (Finset.univ : Finset (Fin r → ι → G))
        (fun x h => cubeProd r (fun u : ι → G => ∏ ℓ, q (u ℓ)) h x)
      rw [Finset.univ_product_univ] at this
      exact this.symm
    · rw [cubeProd_pi_prod]; rfl
  rw [h1, expect_prod_pi (fun _ : ι => fun y : G × (Fin r → G) => cubeProd r q y.2 y.1)]
  simp only [Finset.prod_const, Finset.card_univ]
  have := Finset.expect_product' (Finset.univ : Finset G) (Finset.univ : Finset (Fin r → G))
    (fun x h => cubeProd r q h x)
  rw [Finset.univ_product_univ] at this
  rw [gowersCubeAvg_eq_expect_cubeProd, ← this]

lemma cubeProd_const_mul (t : ℕ) (f : G → ℂ) (c : ℂ) (h : Fin t → G) (x : G) :
    cubeProd t (fun y => c * f y) h x
      = (∏ ω : Fin t → Fin 2, (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] c) * cubeProd t f h x := by
  unfold cubeProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_mul]

/-- A unimodular constant factor does not change the cube average of order `≥ 1`. -/
theorem gowersCubeAvg_const_mul (s : ℕ) (hs : 1 ≤ s) (f : G → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    gowersCubeAvg s (fun y => c * f y) = gowersCubeAvg s f := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [gowersCubeAvg_succ, gowersCubeAvg_succ]
  congr 1
  refine Finset.expect_congr rfl fun h _ => ?_
  have hu : ‖∏ ω : Fin t → Fin 2, (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] c‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun ω _ => by rw [norm_iterate_conj, hc]
  simp_rw [cubeProd_const_mul, ← Finset.mul_expect, norm_mul, hu, one_mul]

end cube

end RestrictedAP.Obstruction
