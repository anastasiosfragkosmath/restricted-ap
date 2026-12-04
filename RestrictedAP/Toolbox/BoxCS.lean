module

public import RestrictedAP.Toolbox.GowersRecursion
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Toolbox: Cauchy-Schwarz for cubes

Lemma 2.4 (`lem:one-step-cs`, lines 350-374) and Lemma 2.5 (`lem:box-cs`, lines 376-439).

## Modelling

A finite probability space `(Ω, μ)` is a `Fintype Ω` with weights `μ : Ω → ℝ`, `0 ≤ μ`,
`∑ μ = 1`; the expectation is `wExp μ G = ∑ x, μ x * G x`. For Lemma 2.5 the index set is an
arbitrary finite type `ι` (`ι = Fin s` for the source), the spaces `Ω i` may differ with
`i : ι`, and `b : ∀ i, Ω i` carries the product law `prodWeight μ b = ∏ i, μ i (b i)`.
The companions `F_j` are functions of the whole tuple `b` that do not depend on the coordinate
`b j` (hypothesis `hdep`); this is equivalent to a function on `∏_{ℓ ≠ j} Ω ℓ` (precompose with
the restriction) and is exactly how Theorem 3.1 produces them. The cube average
`cubeAvg μ F = 𝔼_{b⁰,b¹} ∏_{ω ∈ {0,1}^ι} 𝒞^{|ω|} F(b^ω)` uses two independent copies.
-/

public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

/-- Expectation with respect to the weights `w` on a finite type: `∑ x, w x * G x`. -/
@[expose] noncomputable def wExp {X : Type*} [Fintype X] (w : X → ℝ) (G : X → ℂ) : ℂ :=
  ∑ x, (w x : ℂ) * G x

/-- The product law of independent coordinates `b i ∼ μ i`. -/
@[expose] noncomputable def prodWeight {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (μ : ∀ i, Ω i → ℝ) (b : ∀ i, Ω i) : ℝ :=
  ∏ i, μ i (b i)

/-- The vertex `b^ω = (b_i^{ω_i})_i` of the cube spanned by two copies `b⁰, b¹`. -/
@[expose] def cubeVertex {ι : Type*} {Ω : ι → Type*} (b₀ b₁ : ∀ i, Ω i) (ω : ι → Fin 2) :
    ∀ i, Ω i :=
  fun i => if ω i = 0 then b₀ i else b₁ i

/-- The cube average `𝔼_{b⁰,b¹} ∏_{ω ∈ {0,1}^ι} 𝒞^{|ω|} F(b^ω)` for independent copies
`b⁰, b¹` of the product law of `μ`. -/
@[expose] noncomputable def cubeAvg {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (F : (∀ i, Ω i) → ℂ) : ℂ :=
  wExp (prodWeight μ) fun b₀ => wExp (prodWeight μ) fun b₁ =>
    ∏ ω : ι → Fin 2, (starRingEnd ℂ)^[∑ i, (ω i : ℕ)] (F (cubeVertex b₀ b₁ ω))

/-- Weighted Jensen for the power function. -/
lemma pow_wsum_le {X : Type*} [Fintype X] (w : X → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) (n : ℕ) :
    (∑ x, w x * a x) ^ n ≤ ∑ x, w x * a x ^ n := by
  exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ w a (fun x _ => hw0 x) hw1
    (fun x _ => ha x) n

/-- **Lemma 2.4 (one-step duplication).** For finite probability spaces `(X, w)` and `(Y, v)`,
`f : X × Y → ℂ` and `g : X → ℂ` with `|g| ≤ 1`,
`|𝔼_x g(x) 𝔼_y f(x,y)|² ≤ 𝔼_x 𝔼_{y⁰,y¹} f(x,y⁰) conj f(x,y¹)`, and the right side is a real
number. (Only the weights `w` need to be a probability law; the law `v` is arbitrary.) -/
theorem one_step_cs {X Y : Type*} [Fintype X] [Fintype Y] (w : X → ℝ) (v : Y → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (f : X → Y → ℂ) (g : X → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖wExp w fun x => g x * wExp v fun y => f x y‖ ^ 2 ≤
        (wExp w fun x => wExp v fun y₀ => wExp v fun y₁ => f x y₀ * conj (f x y₁)).re ∧
      (wExp w fun x => wExp v fun y₀ => wExp v fun y₁ => f x y₀ * conj (f x y₁)).im = 0 := by
  set Fx : X → ℂ := fun x => wExp v fun y => f x y with hFx
  have hinner : ∀ x, (wExp v fun y₀ => wExp v fun y₁ => f x y₀ * conj (f x y₁)) =
      ((‖Fx x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    calc (wExp v fun y₀ => wExp v fun y₁ => f x y₀ * conj (f x y₁))
        = ∑ y₀, ∑ y₁, ((v y₀ : ℂ) * f x y₀) * conj ((v y₁ : ℂ) * f x y₁) := by
          simp only [wExp, Finset.mul_sum, map_mul, Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₁ _ => ?_
          ring
      _ = Fx x * conj (Fx x) := by
          simp only [hFx, wExp, map_sum, Finset.sum_mul_sum]
  have hT : (wExp w fun x => wExp v fun y₀ => wExp v fun y₁ => f x y₀ * conj (f x y₁)) =
      ((∑ x, w x * ‖Fx x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hinner]
    simp only [wExp]
    push_cast
    rfl
  rw [hT]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  have hpt : ∀ x, ‖(w x : ℂ) * (g x * Fx x)‖ ≤ w x * ‖Fx x‖ := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x), norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
    calc ‖g x‖ * ‖Fx x‖ ≤ 1 * ‖Fx x‖ := mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
      _ = ‖Fx x‖ := one_mul _
  have h1 : ‖wExp w fun x => g x * Fx x‖ ≤ ∑ x, w x * ‖Fx x‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hpt x)
  calc ‖wExp w fun x => g x * Fx x‖ ^ 2 ≤ (∑ x, w x * ‖Fx x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ ∑ x, w x * ‖Fx x‖ ^ 2 := pow_wsum_le w hw0 hw1 _ (fun x => norm_nonneg _) 2

section Split

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

lemma prodWeight_nonneg (μ : ∀ i, Ω i → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x) (b : ∀ i, Ω i) :
    0 ≤ prodWeight μ b :=
  Finset.prod_nonneg fun i _ => hμ0 i _

lemma sum_prodWeight (μ : ∀ i, Ω i → ℝ) (hμ1 : ∀ i, ∑ x, μ i x = 1) :
    ∑ b, prodWeight μ b = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum (fun i x => μ i x)]
  simp [hμ1]

lemma prodWeight_piSplitAt_symm (j₀ : ι) (μ : ∀ i, Ω i → ℝ) (y : Ω j₀)
    (x : ∀ i : {i // i ≠ j₀}, Ω i) :
    prodWeight μ ((Equiv.piSplitAt j₀ Ω).symm (y, x)) =
      μ j₀ y * prodWeight (fun i : {i // i ≠ j₀} => μ i.1) x := by
  unfold prodWeight
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j₀]
  congr 1
  · simp [Equiv.piSplitAt_symm_apply]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.piSplitAt_symm_apply, i.2]

lemma piSplitAt_symm_apply_ne (j₀ : ι) (y : Ω j₀) (x : ∀ i : {i // i ≠ j₀}, Ω i) (i : ι)
    (hi : i ≠ j₀) : (Equiv.piSplitAt j₀ Ω).symm (y, x) i = x ⟨i, hi⟩ := by
  simp [Equiv.piSplitAt_symm_apply, hi]

lemma piSplitAt_symm_apply_self (j₀ : ι) (y : Ω j₀) (x : ∀ i : {i // i ≠ j₀}, Ω i) :
    (Equiv.piSplitAt j₀ Ω).symm (y, x) j₀ = y := by
  simp [Equiv.piSplitAt_symm_apply]

lemma wExp_prodWeight_split (j₀ : ι) (μ : ∀ i, Ω i → ℝ) (G : (∀ i, Ω i) → ℂ) :
    wExp (prodWeight μ) G =
      wExp (μ j₀) fun y => wExp (prodWeight (fun i : {i // i ≠ j₀} => μ i.1)) fun x =>
        G ((Equiv.piSplitAt j₀ Ω).symm (y, x)) := by
  unfold wExp
  rw [← (Equiv.piSplitAt j₀ Ω).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prodWeight_piSplitAt_symm]
  push_cast
  ring

lemma wExp_comm {X Y : Type*} [Fintype X] [Fintype Y] (w : X → ℝ) (v : Y → ℝ)
    (G : X → Y → ℂ) :
    (wExp w fun x => wExp v fun y => G x y) = wExp v fun y => wExp w fun x => G x y := by
  simp only [wExp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The companion functions of a cube average split along one coordinate `j₀`: the function on
the remaining coordinates obtained by duplicating the coordinate `j₀` into `y₀, y₁`. -/
@[expose] noncomputable def splitFun (j₀ : ι) (F : (∀ i, Ω i) → ℂ) (y₀ y₁ : Ω j₀) :
    (∀ i : {i // i ≠ j₀}, Ω i) → ℂ :=
  fun x => F ((Equiv.piSplitAt j₀ Ω).symm (y₀, x)) * conj (F ((Equiv.piSplitAt j₀ Ω).symm (y₁, x)))

lemma cubeVertex_piSplitAt_symm (j₀ : ι) (y₀ y₁ : Ω j₀) (x₀ x₁ : ∀ i : {i // i ≠ j₀}, Ω i)
    (a : Fin 2) (ω' : {i // i ≠ j₀} → Fin 2) :
    cubeVertex ((Equiv.piSplitAt j₀ Ω).symm (y₀, x₀)) ((Equiv.piSplitAt j₀ Ω).symm (y₁, x₁))
        ((Equiv.piSplitAt j₀ fun _ => Fin 2).symm (a, ω')) =
      (Equiv.piSplitAt j₀ Ω).symm ((if a = 0 then y₀ else y₁),
        cubeVertex (Ω := fun i : {i // i ≠ j₀} => Ω i.1) x₀ x₁ ω') := by
  funext i
  by_cases hi : i = j₀
  · subst hi
    by_cases ha : a = 0 <;>
      simp [cubeVertex, Equiv.piSplitAt_symm_apply, ha]
  · simp [cubeVertex, Equiv.piSplitAt_symm_apply, hi]

lemma sum_piSplitAt_symm (j₀ : ι) (a : Fin 2) (ω' : {i // i ≠ j₀} → Fin 2) :
    ∑ i, (((Equiv.piSplitAt j₀ fun _ => Fin 2).symm (a, ω')) i : ℕ) =
      (a : ℕ) + ∑ i : {i // i ≠ j₀}, (ω' i : ℕ) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀]
  congr 1
  · simp [Equiv.piSplitAt_symm_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Equiv.piSplitAt_symm_apply, i.2]

lemma cubeProd_split (j₀ : ι) (F : (∀ i, Ω i) → ℂ) (y₀ y₁ : Ω j₀)
    (x₀ x₁ : ∀ i : {i // i ≠ j₀}, Ω i) :
    ∏ ω : ι → Fin 2, (starRingEnd ℂ)^[∑ i, (ω i : ℕ)]
        (F (cubeVertex ((Equiv.piSplitAt j₀ Ω).symm (y₀, x₀))
          ((Equiv.piSplitAt j₀ Ω).symm (y₁, x₁)) ω)) =
      ∏ ω' : {i // i ≠ j₀} → Fin 2, (starRingEnd ℂ)^[∑ i, (ω' i : ℕ)]
        (splitFun j₀ F y₀ y₁ (cubeVertex (Ω := fun i : {i // i ≠ j₀} => Ω i.1) x₀ x₁ ω')) := by
  rw [← (Equiv.piSplitAt j₀ fun _ => Fin 2).symm.prod_comp, Fintype.prod_prod_type,
    Fin.prod_univ_two]
  simp only [cubeVertex_piSplitAt_symm, sum_piSplitAt_symm]
  simp only [splitFun, iterate_conj_mul, iterate_conj_conj, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun ω' _ => ?_
    simp
  · refine Finset.prod_congr rfl fun ω' _ => ?_
    simp only [Fin.val_one]
    rw [Function.iterate_add_apply]
    rfl

lemma cubeAvg_split (j₀ : ι) (μ : ∀ i, Ω i → ℝ) (F : (∀ i, Ω i) → ℂ) :
    cubeAvg μ F = wExp (μ j₀) fun y₀ => wExp (μ j₀) fun y₁ =>
      cubeAvg (Ω := fun i : {i // i ≠ j₀} => Ω i.1) (fun i : {i // i ≠ j₀} => μ i.1)
        (splitFun j₀ F y₀ y₁) := by
  unfold cubeAvg
  simp only [wExp_prodWeight_split j₀ μ, cubeProd_split]
  congr 1
  funext y₀
  rw [wExp_comm]

/-- The companion functions after duplicating the coordinate `j₀` into `y₀, y₁`. -/
@[expose] noncomputable def splitComp (j₀ : ι) (Fj : ι → (∀ i, Ω i) → ℂ) (y₀ y₁ : Ω j₀)
    (j : {i // i ≠ j₀}) : (∀ i : {i // i ≠ j₀}, Ω i) → ℂ :=
  fun x => Fj j.1 ((Equiv.piSplitAt j₀ Ω).symm (y₀, x)) *
    conj (Fj j.1 ((Equiv.piSplitAt j₀ Ω).symm (y₁, x)))

/-- The inner average after duplicating `j₀`. -/
@[expose] noncomputable def splitPhi (j₀ : ι) (μ : ∀ i, Ω i → ℝ) (F : (∀ i, Ω i) → ℂ)
    (Fj : ι → (∀ i, Ω i) → ℂ) (y₀ y₁ : Ω j₀) : ℂ :=
  wExp (prodWeight fun i : {i // i ≠ j₀} => μ i.1) fun x =>
    splitFun j₀ F y₀ y₁ x * ∏ j : {i // i ≠ j₀}, splitComp j₀ Fj y₀ y₁ j x

lemma splitComp_dep (j₀ : ι) (Fj : ι → (∀ i, Ω i) → ℂ)
    (hdep : ∀ j b b', (∀ i, i ≠ j → b i = b' i) → Fj j b = Fj j b') (y₀ y₁ : Ω j₀)
    (j : {i // i ≠ j₀}) (x x' : ∀ i : {i // i ≠ j₀}, Ω i)
    (h : ∀ i : {i // i ≠ j₀}, i ≠ j → x i = x' i) :
    splitComp j₀ Fj y₀ y₁ j x = splitComp j₀ Fj y₀ y₁ j x' := by
  have key : ∀ y : Ω j₀, Fj j.1 ((Equiv.piSplitAt j₀ Ω).symm (y, x)) =
      Fj j.1 ((Equiv.piSplitAt j₀ Ω).symm (y, x')) := by
    intro y
    refine hdep _ _ _ fun i hi => ?_
    by_cases hi0 : i = j₀
    · subst hi0
      rw [piSplitAt_symm_apply_self, piSplitAt_symm_apply_self]
    · rw [piSplitAt_symm_apply_ne _ _ _ _ hi0, piSplitAt_symm_apply_ne _ _ _ _ hi0]
      exact h ⟨i, hi0⟩ (fun h' => hi (congrArg Subtype.val h'))
  unfold splitComp
  rw [key y₀, key y₁]

lemma splitComp_norm_le (j₀ : ι) (Fj : ι → (∀ i, Ω i) → ℂ) (hbd : ∀ j b, ‖Fj j b‖ ≤ 1)
    (y₀ y₁ : Ω j₀) (j : {i // i ≠ j₀}) (x : ∀ i : {i // i ≠ j₀}, Ω i) :
    ‖splitComp j₀ Fj y₀ y₁ j x‖ ≤ 1 := by
  unfold splitComp
  rw [norm_mul, Complex.norm_conj]
  calc _ ≤ 1 * 1 := mul_le_mul (hbd _ _) (hbd _ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma wExp_wExp_re {Y : Type*} [Fintype Y] (ν : Y → ℝ) (c : Y → Y → ℂ) :
    (wExp ν fun y₀ => wExp ν fun y₁ => c y₀ y₁).re =
      ∑ p : Y × Y, ν p.1 * ν p.2 * (c p.1 p.2).re := by
  rw [Fintype.sum_prod_type]
  simp only [wExp, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum, mul_assoc]

lemma wExp_wExp_im {Y : Type*} [Fintype Y] (ν : Y → ℝ) (c : Y → Y → ℂ) :
    (wExp ν fun y₀ => wExp ν fun y₁ => c y₀ y₁).im =
      ∑ p : Y × Y, ν p.1 * ν p.2 * (c p.1 p.2).im := by
  rw [Fintype.sum_prod_type]
  simp only [wExp, Complex.im_sum, Complex.im_ofReal_mul, Finset.mul_sum, mul_assoc]

/-- One Cauchy-Schwarz step in the coordinate `j₀`. -/
lemma box_step (j₀ : ι) (μ : ∀ i, Ω i → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x)
    (hμ1 : ∀ i, ∑ x, μ i x = 1) (F : (∀ i, Ω i) → ℂ) (Fj : ι → (∀ i, Ω i) → ℂ)
    (hdep : ∀ j b b', (∀ i, i ≠ j → b i = b' i) → Fj j b = Fj j b')
    (hbd : ∀ j b, ‖Fj j b‖ ≤ 1) :
    ‖wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b‖ ^ 2 ≤
        (wExp (μ j₀) fun y₀ => wExp (μ j₀) fun y₁ => splitPhi j₀ μ F Fj y₀ y₁).re ∧
      (wExp (μ j₀) fun y₀ => wExp (μ j₀) fun y₁ => splitPhi j₀ μ F Fj y₀ y₁).im = 0 := by
  obtain ⟨ys⟩ : Nonempty (Ω j₀) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hμ1 j₀
    simp at this
  set e := Equiv.piSplitAt j₀ Ω with he
  set w' := prodWeight fun i : {i // i ≠ j₀} => μ i.1 with hw'
  have hw0 : ∀ x, 0 ≤ w' x := fun x => prodWeight_nonneg _ (fun i => hμ0 _) x
  have hw1 : ∑ x, w' x = 1 := sum_prodWeight _ (fun i => hμ1 _)
  set f : (∀ i : {i // i ≠ j₀}, Ω i) → Ω j₀ → ℂ := fun x y =>
    F (e.symm (y, x)) * ∏ j : {i // i ≠ j₀}, Fj j.1 (e.symm (y, x)) with hf
  set g : (∀ i : {i // i ≠ j₀}, Ω i) → ℂ := fun x => Fj j₀ (e.symm (ys, x)) with hg
  have h1 : (wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b) =
      wExp w' fun x => g x * wExp (μ j₀) fun y => f x y := by
    rw [wExp_prodWeight_split j₀ μ, wExp_comm]
    refine congrArg _ (funext fun x => ?_)
    simp only [wExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hgy : Fj j₀ (e.symm (y, x)) = g x := by
      refine hdep _ _ _ fun i hi => ?_
      rw [piSplitAt_symm_apply_ne _ _ _ _ hi, piSplitAt_symm_apply_ne _ _ _ _ hi]
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => Fj j (e.symm (y, x))) j₀, hgy, hf]
    simp only
    ring
  have h2 := one_step_cs w' (μ j₀) hw0 hw1 f g (fun x => hbd _ _)
  rw [h1]
  have h3 : (wExp w' fun x => wExp (μ j₀) fun y₀ => wExp (μ j₀) fun y₁ =>
        f x y₀ * conj (f x y₁)) =
      wExp (μ j₀) fun y₀ => wExp (μ j₀) fun y₁ => splitPhi j₀ μ F Fj y₀ y₁ := by
    rw [wExp_comm]
    refine congrArg _ (funext fun y₀ => ?_)
    rw [wExp_comm]
    refine congrArg _ (funext fun y₁ => ?_)
    unfold splitPhi
    refine congrArg _ (funext fun x => ?_)
    simp only [hf, splitFun, splitComp, map_mul, map_prod, Finset.prod_mul_distrib]
    ring
  rw [h3] at h2
  exact h2

lemma wExp_of_isEmpty [IsEmpty ι] (μ : ∀ i, Ω i → ℝ) (G : (∀ i, Ω i) → ℂ) (b : ∀ i, Ω i) :
    wExp (prodWeight μ) G = G b := by
  unfold wExp
  rw [Fintype.sum_eq_single b (fun c hc => absurd (Subsingleton.elim c b) hc)]
  simp [prodWeight]

lemma cubeAvg_of_isEmpty [IsEmpty ι] (μ : ∀ i, Ω i → ℝ) (F : (∀ i, Ω i) → ℂ)
    (b : ∀ i, Ω i) : cubeAvg μ F = F b := by
  unfold cubeAvg
  simp only [wExp_of_isEmpty μ _ b]
  rw [Fintype.prod_unique]
  have hv : ∀ ω : ι → Fin 2, cubeVertex b b ω = b := fun ω => Subsingleton.elim _ _
  simp [hv]

lemma splitPhi_of_isEmpty (j₀ : ι) (hι : IsEmpty {i // i ≠ j₀}) (μ : ∀ i, Ω i → ℝ)
    (F : (∀ i, Ω i) → ℂ) (Fj : ι → (∀ i, Ω i) → ℂ) (y₀ y₁ : Ω j₀) :
    splitPhi j₀ μ F Fj y₀ y₁ =
      cubeAvg (Ω := fun i : {i // i ≠ j₀} => Ω i.1) (fun i : {i // i ≠ j₀} => μ i.1)
        (splitFun j₀ F y₀ y₁) := by
  unfold splitPhi
  rw [wExp_of_isEmpty _ _ (fun i => isEmptyElim i), cubeAvg_of_isEmpty _ _ (fun i => isEmptyElim i)]
  simp

end Split

universe u v

/-- Induction statement `Q` of Lemma 2.5 (source `Q_r` after the last step), for a cube of
dimension `n + 1`. -/
theorem box_cs_aux (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], Fintype.card ι = n + 1 →
    ∀ {Ω : ι → Type v} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ), (∀ i x, 0 ≤ μ i x) →
    (∀ i, ∑ x, μ i x = 1) → ∀ (F : (∀ i, Ω i) → ℂ) (Fj : ι → (∀ i, Ω i) → ℂ),
    (∀ j b b', (∀ i, i ≠ j → b i = b' i) → Fj j b = Fj j b') → (∀ j b, ‖Fj j b‖ ≤ 1) →
    (cubeAvg μ F).im = 0 ∧
      ‖wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b‖ ^ 2 ^ (n + 1) ≤ (cubeAvg μ F).re := by
  induction n with
  | zero =>
    intro ι _ _ hcard Ω _ μ hμ0 hμ1 F Fj hdep hbd
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, ∀ i, i = j₀ := by
      obtain ⟨j₀, hj⟩ := Fintype.card_eq_one_iff.mp hcard
      exact ⟨j₀, hj⟩
    have hemp : IsEmpty {i // i ≠ j₀} := ⟨fun i => i.2 (hj₀ i.1)⟩
    obtain ⟨h1, h2⟩ := box_step j₀ μ hμ0 hμ1 F Fj hdep hbd
    have hc : cubeAvg μ F = wExp (μ j₀) fun y₀ => wExp (μ j₀) fun y₁ => splitPhi j₀ μ F Fj y₀ y₁ := by
      rw [cubeAvg_split j₀]
      simp only [splitPhi_of_isEmpty j₀ hemp]
    rw [hc]
    exact ⟨h2, by simpa using h1⟩
  | succ n ih =>
    intro ι _ _ hcard Ω _ μ hμ0 hμ1 F Fj hdep hbd
    obtain ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hcard' : Fintype.card {i // i ≠ j₀} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    -- induction hypothesis for every pair `(y₀, y₁)`
    have hIH : ∀ y₀ y₁ : Ω j₀, (cubeAvg (Ω := fun i : {i // i ≠ j₀} => Ω i.1)
          (fun i : {i // i ≠ j₀} => μ i.1) (splitFun j₀ F y₀ y₁)).im = 0 ∧
        ‖splitPhi j₀ μ F Fj y₀ y₁‖ ^ 2 ^ (n + 1) ≤
          (cubeAvg (Ω := fun i : {i // i ≠ j₀} => Ω i.1)
            (fun i : {i // i ≠ j₀} => μ i.1) (splitFun j₀ F y₀ y₁)).re := by
      intro y₀ y₁
      exact ih hcard' (fun i : {i // i ≠ j₀} => μ i.1) (fun i => hμ0 _) (fun i => hμ1 _)
        (splitFun j₀ F y₀ y₁) (fun j => splitComp j₀ Fj y₀ y₁ j)
        (fun j x x' h => splitComp_dep j₀ Fj hdep y₀ y₁ j x x' h)
        (fun j x => splitComp_norm_le j₀ Fj hbd y₀ y₁ j x)
    obtain ⟨h1, h2⟩ := box_step j₀ μ hμ0 hμ1 F Fj hdep hbd
    set ν := μ j₀ with hν
    set R : Ω j₀ → Ω j₀ → ℂ := fun y₀ y₁ => cubeAvg (Ω := fun i : {i // i ≠ j₀} => Ω i.1)
      (fun i : {i // i ≠ j₀} => μ i.1) (splitFun j₀ F y₀ y₁) with hR
    set Φ : Ω j₀ → Ω j₀ → ℂ := fun y₀ y₁ => splitPhi j₀ μ F Fj y₀ y₁ with hΦ
    have hc : cubeAvg μ F = wExp ν fun y₀ => wExp ν fun y₁ => R y₀ y₁ := cubeAvg_split j₀ μ F
    have hν0 : ∀ y, 0 ≤ ν y := fun y => hμ0 _ _
    have hν1 : ∑ y, ν y = 1 := hμ1 _
    have hW0 : ∀ p : Ω j₀ × Ω j₀, 0 ≤ ν p.1 * ν p.2 := fun p => mul_nonneg (hν0 _) (hν0 _)
    have hW1 : ∑ p : Ω j₀ × Ω j₀, ν p.1 * ν p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hν1, one_mul]
    have him : (cubeAvg μ F).im = 0 := by
      rw [hc, wExp_wExp_im]
      exact Finset.sum_eq_zero fun p _ => by rw [(hIH p.1 p.2).1, mul_zero]
    refine ⟨him, ?_⟩
    have hre : (cubeAvg μ F).re = ∑ p : Ω j₀ × Ω j₀, ν p.1 * ν p.2 * (R p.1 p.2).re := by
      rw [hc, wExp_wExp_re]
    have hT : (wExp ν fun y₀ => wExp ν fun y₁ => Φ y₀ y₁).re =
        ∑ p : Ω j₀ × Ω j₀, ν p.1 * ν p.2 * (Φ p.1 p.2).re := wExp_wExp_re _ _
    have hTnn : 0 ≤ (wExp ν fun y₀ => wExp ν fun y₁ => Φ y₀ y₁).re :=
      (sq_nonneg _).trans h1
    calc ‖wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b‖ ^ 2 ^ (n + 1 + 1)
        = (‖wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b‖ ^ 2) ^ 2 ^ (n + 1) := by
          rw [← pow_mul, pow_succ' 2 (n + 1)]
      _ ≤ ((wExp ν fun y₀ => wExp ν fun y₁ => Φ y₀ y₁).re) ^ 2 ^ (n + 1) :=
          pow_le_pow_left₀ (sq_nonneg _) h1 _
      _ ≤ (∑ p : Ω j₀ × Ω j₀, ν p.1 * ν p.2 * ‖Φ p.1 p.2‖) ^ 2 ^ (n + 1) := by
          refine pow_le_pow_left₀ hTnn ?_ _
          rw [hT]
          exact Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hW0 p)
      _ ≤ ∑ p : Ω j₀ × Ω j₀, ν p.1 * ν p.2 * ‖Φ p.1 p.2‖ ^ 2 ^ (n + 1) :=
          pow_wsum_le (fun p : Ω j₀ × Ω j₀ => ν p.1 * ν p.2) hW0 hW1 _ (fun p => norm_nonneg _) _
      _ ≤ ∑ p : Ω j₀ × Ω j₀, ν p.1 * ν p.2 * (R p.1 p.2).re :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hIH p.1 p.2).2 (hW0 p)
      _ = (cubeAvg μ F).re := hre.symm

/-- **Lemma 2.5 (Cauchy-Schwarz for cubes).** Let `ι` be a nonempty finite index type (`ι = Fin s`,
`s ≥ 1`, in the source), `(Ω i, μ i)` finite probability spaces, `b = (b i)` with independent
`b i ∼ μ i`, `F : ∏ Ω i → ℂ`, and `F_j` functions of `b` not depending on the coordinate `b j`
(i.e. functions of `b_{-j}`) with `|F_j| ≤ 1`. Then
`|𝔼_b F(b) ∏_j F_j(b_{-j})|^{2^{|ι|}} ≤ 𝔼_{b⁰,b¹} ∏_{ω ∈ {0,1}^ι} 𝒞^{|ω|} F(b^ω)`, and the
right side `cubeAvg μ F` is a real number (its imaginary part vanishes; it is nonnegative by
the inequality). -/
theorem box_cs {ι : Type u} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι)
    {Ω : ι → Type v} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x)
    (hμ1 : ∀ i, ∑ x, μ i x = 1) (F : (∀ i, Ω i) → ℂ) (Fj : ι → (∀ i, Ω i) → ℂ)
    (hdep : ∀ j b b', (∀ i, i ≠ j → b i = b' i) → Fj j b = Fj j b')
    (hbd : ∀ j b, ‖Fj j b‖ ≤ 1) :
    (cubeAvg μ F).im = 0 ∧
      ‖wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b‖ ^ 2 ^ Fintype.card ι ≤
        (cubeAvg μ F).re := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by omega⟩
  rw [hn]
  exact box_cs_aux n hn μ hμ0 hμ1 F Fj hdep hbd

/-- Nonnegativity of the right-hand side of Lemma 2.5. -/
theorem cubeAvg_re_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι)
    {Ω : ι → Type v} [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x)
    (hμ1 : ∀ i, ∑ x, μ i x = 1) (F : (∀ i, Ω i) → ℂ) : 0 ≤ (cubeAvg μ F).re := by
  have := (box_cs hι μ hμ0 hμ1 F (fun _ _ => 1) (fun _ _ _ _ => rfl) (fun _ _ => by simp)).2
  exact (pow_nonneg (norm_nonneg _) _).trans this

/-- **Lemma 2.5 for `ι = Fin s`**, `s ≥ 1`: the exponent is `2 ^ s`. -/
theorem box_cs_fin (s : ℕ) (hs : 1 ≤ s) {Ω : Fin s → Type v} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x) (hμ1 : ∀ i, ∑ x, μ i x = 1)
    (F : (∀ i, Ω i) → ℂ) (Fj : Fin s → (∀ i, Ω i) → ℂ)
    (hdep : ∀ j b b', (∀ i, i ≠ j → b i = b' i) → Fj j b = Fj j b')
    (hbd : ∀ j b, ‖Fj j b‖ ≤ 1) :
    (cubeAvg μ F).im = 0 ∧
      ‖wExp (prodWeight μ) fun b => F b * ∏ j, Fj j b‖ ^ 2 ^ s ≤ (cubeAvg μ F).re := by
  have := box_cs (by rw [Fintype.card_fin]; omega) μ hμ0 hμ1 F Fj hdep hbd
  simpa using this

end RestrictedAP
