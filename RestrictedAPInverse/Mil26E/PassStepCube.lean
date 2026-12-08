module

public import RestrictedAPInverse.Mil26E.GCS
public import RestrictedAPInverse.Mil26E.PassStepIdent

/-!
# [Mil26] §2.3: the cube count and the zero-set bound

Step `multilinear-parts-zero-set` of `mlmaps-pass-step-proposition` (arXiv:2609.33733v2/multihom2.tex L725-L728), the
part the source does not prove: a set `T ⊆ G_{[k]}` of density `τ` contains all `2^k` mixed points `(y_I, z_{[k]∖I})` of at least
`τ^{2^k}|G_{[k]}|²` pairs `(y, z)`. The printed text asserts "at least `eplog(c)|G_{[k]}|²` choices" without proof. The count is
the box-norm lower bound `‖1_T‖_{□^k}^{2^k} ≥ (𝔼 1_T)^{2^k}`, the case `f_I = 1` for `I ≠ [k]`, `f_{[k]} = 1_T` of the
Gowers-Cauchy-Schwarz inequality `gowers_cauchy_schwarz` (`gowers-cauchy-schwarz-inequality` of [Mil26]).

* `cube_count_le`: `(|T|/N)^{2^k} ≤ cubeCount T / N²`;
* `card_zero_ge`: for multiaffine `α₁, …, α₄` with `α₁ - α₂ + α₃ - α₄ = 0` on `T`, the multilinear part combination
  `φ₁ - φ₂ + φ₃ - φ₄` vanishes at at least `θ^{2^k} N` points when `|T| ≥ θ N` (via the identity
  `multilinPart_univ_sub_eq_mixedDiff` at `y - z` for the good pairs and the injection `(y, z) ↦ (z, y - z)`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate
open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Cube

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]

open Classical in
/-- The number of pairs `(y, z)` all of whose `2^{|ι|}` mixed points `(y_I, z_{I^c})` lie in `T`. -/
def cubeCount (T : Finset (∀ i, G i)) : ℕ :=
  (Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) => ∀ I : Finset ι, I.piecewise q.1 q.2 ∈ T).card

open Classical in
/-- **Box-norm lower bound** (the "cube count" asserted at [Mil26] L727 and L733, via the Gowers-Cauchy-Schwarz
inequality `gowers_cauchy_schwarz`): a set `T ⊆ G_ι` has `(|T|/N)^{2^{|ι|}} ≤ cubeCount T / N²`, `N = |G_ι|`. -/
theorem cube_count_le (T : Finset (∀ i, G i)) :
    ((T.card : ℝ) / Fintype.card (∀ i, G i)) ^ 2 ^ Fintype.card ι ≤
      (cubeCount T : ℝ) / (Fintype.card (∀ i, G i) : ℝ) ^ 2 := by
  set N : ℕ := Fintype.card (∀ i, G i) with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  let ind : (∀ i, G i) → ℂ := fun w => if w ∈ T then 1 else 0
  let f : Finset ι → (∀ i, G i) → ℂ := fun I x => if I = Finset.univ then ind x else 1
  have hdep : ∀ I (x y : ∀ i, G i), (∀ i ∈ I, x i = y i) → f I x = f I y := by
    intro I x y h
    by_cases hI : I = Finset.univ
    · subst hI
      have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    · simp [f, hI]
  have hbd : ∀ I x, ‖f I x‖ ≤ 1 := by
    intro I x
    by_cases hI : I = Finset.univ
    · simp only [f, hI, ite_true, ind]
      split_ifs <;> simp
    · simp [f, hI]
  have hmain := gowers_cauchy_schwarz f hdep hbd
  have hL : ∀ x, ∏ I : Finset ι, f I x = ind x := by
    intro x
    rw [Finset.prod_eq_single Finset.univ]
    · simp [f]
    · intro I _ hI; simp [f, hI]
    · simp
  simp only [hL] at hmain
  have h1 : 𝔼 x : ∀ i, G i, ind x = (((T.card : ℝ) / N : ℝ) : ℂ) := by
    rw [Finset.expect_eq_sum_div_card]
    simp only [ind, Finset.sum_boole, Finset.card_univ, Finset.filter_mem_eq_inter, Finset.univ_inter]
    push_cast
    rfl
  have hR : ∀ x y : ∀ i, G i, ∏ I : Finset ι,
      (starRingEnd ℂ)^[Fintype.card ι - I.card] (f Finset.univ (I.piecewise x y)) =
        if ∀ I : Finset ι, I.piecewise x y ∈ T then 1 else 0 := by
    intro x y
    have : ∀ I : Finset ι, (starRingEnd ℂ)^[Fintype.card ι - I.card] (f Finset.univ (I.piecewise x y)) =
        if I.piecewise x y ∈ T then 1 else 0 := by
      intro I
      simp only [f, ite_true, ind]
      apply Function.iterate_fixed
      split_ifs <;> simp
    simp only [this]
    rw [Finset.prod_boole]
    simp
  simp only [hR] at hmain
  have h2 : 𝔼 x : ∀ i, G i, 𝔼 y : ∀ i, G i, (if ∀ I : Finset ι, I.piecewise x y ∈ T then (1 : ℂ) else 0) =
      (((cubeCount T : ℝ) / (N : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
    rw [← Finset.sum_div]
    unfold cubeCount
    rw [← hN]
    have : ∑ x : ∀ i, G i, ∑ y : ∀ i, G i,
        (if ∀ I : Finset ι, I.piecewise x y ∈ T then (1 : ℂ) else 0) =
        (((Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) =>
          ∀ I : Finset ι, I.piecewise q.1 q.2 ∈ T).card : ℕ) : ℂ) := by
      rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_boole]
    rw [this]
    push_cast
    ring
  rw [h1, h2] at hmain
  have ha : 0 ≤ (T.card : ℝ) / N := by positivity
  have hb : 0 ≤ (cubeCount T : ℝ) / (N : ℝ) ^ 2 := by positivity
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hmain
  have hm : (1 : ℝ) / 2 ^ Fintype.card ι = (((2 ^ Fintype.card ι : ℕ) : ℝ))⁻¹ := by simp
  rw [hm] at hmain
  have := pow_le_pow_left₀ ha hmain (2 ^ Fintype.card ι)
  rwa [Real.rpow_inv_natCast_pow hb (by positivity)] at this

end Cube

section ZeroSet

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H]

lemma mixedDiff_comb (α₁ α₂ α₃ α₄ : (∀ i, G i) → H) (y z : ∀ i, G i) :
    mixedDiff α₁ y z - mixedDiff α₂ y z + mixedDiff α₃ y z - mixedDiff α₄ y z =
      ∑ I : Finset ι, ((-1 : ℤ) ^ (Fintype.card ι - I.card)) •
        (α₁ (I.piecewise y z) - α₂ (I.piecewise y z) + α₃ (I.piecewise y z) - α₄ (I.piecewise y z)) := by
  simp only [mixedDiff, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

open Classical in
/-- **`mlmaps-pass-step-proposition` (`multilinear-parts-zero-set`)** ([Mil26] L725-L728), the zero-set bound: if
`α₁, …, α₄ : G_{[k]} → H` are multiaffine and `α₁ - α₂ + α₃ - α₄ = 0` on a set `T` with `|T| ≥ θ N`, then the multilinear
parts `φ_i = (α_i)_{[k]}` satisfy `|Z(φ₁ - φ₂ + φ₃ - φ₄)| ≥ θ^{2^k} N`. -/
theorem card_zero_ge (α₁ α₂ α₃ α₄ : (∀ i, G i) → H) (h₁ : IsMultiaffine α₁) (h₂ : IsMultiaffine α₂)
    (h₃ : IsMultiaffine α₃) (h₄ : IsMultiaffine α₄) (T : Finset (∀ i, G i))
    (hT : ∀ w ∈ T, α₁ w - α₂ w + α₃ w - α₄ w = 0) (θ : ℝ) (hθ : 0 ≤ θ)
    (hθT : θ * Fintype.card (∀ i, G i) ≤ T.card) :
    θ ^ 2 ^ Fintype.card ι * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun w : ∀ i, G i =>
        multilinPart α₁ Finset.univ w - multilinPart α₂ Finset.univ w + multilinPart α₃ Finset.univ w -
          multilinPart α₄ Finset.univ w = 0).card : ℝ) := by
  haveI : ∀ i, Nonempty (G i) := fun i => ⟨0⟩
  set N : ℕ := Fintype.card (∀ i, G i) with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  set Zs : Finset (∀ i, G i) := Finset.univ.filter fun w : ∀ i, G i =>
    multilinPart α₁ Finset.univ w - multilinPart α₂ Finset.univ w + multilinPart α₃ Finset.univ w -
      multilinPart α₄ Finset.univ w = 0 with hZs
  have hcube := cube_count_le T
  have hθ1 : θ ≤ (T.card : ℝ) / N := by rw [le_div_iff₀ hN0]; exact hθT
  have hθp : θ ^ 2 ^ Fintype.card ι ≤ ((T.card : ℝ) / N) ^ 2 ^ Fintype.card ι :=
    pow_le_pow_left₀ hθ hθ1 _
  have hA : θ ^ 2 ^ Fintype.card ι * (N : ℝ) ^ 2 ≤ cubeCount T := by
    have := hθp.trans hcube
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hinj : cubeCount T ≤ ((Finset.univ : Finset (∀ i, G i)) ×ˢ Zs).card := by
    unfold cubeCount
    apply Finset.card_le_card_of_injOn (fun q => (q.2, q.1 - q.2))
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, hZs, Finset.mem_filter]
      rw [multilinPart_univ_sub_eq_mixedDiff h₁, multilinPart_univ_sub_eq_mixedDiff h₂,
        multilinPart_univ_sub_eq_mixedDiff h₃, multilinPart_univ_sub_eq_mixedDiff h₄, mixedDiff_comb]
      exact Finset.sum_eq_zero fun I _ => by rw [hT _ (hq I), smul_zero]
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine Prod.ext ?_ h1
      rw [h1] at h2
      exact sub_left_inj.1 h2
  have hB : (cubeCount T : ℝ) ≤ N * Zs.card := by
    have := hinj
    rw [Finset.card_product, Finset.card_univ (α := ∀ i, G i)] at this
    exact_mod_cast this
  have : θ ^ 2 ^ Fintype.card ι * (N : ℝ) * N ≤ (Zs.card : ℝ) * N := by nlinarith
  exact le_of_mul_le_mul_right this hN0

end ZeroSet

end RestrictedAPInverse.Mil26E
