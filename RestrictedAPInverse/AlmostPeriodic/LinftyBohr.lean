module

public import RestrictedAPInverse.AlmostPeriodic.Chang
public import RestrictedAPInverse.AlmostPeriodic.LinftyAP

/-!
# [SchSis] `thm:Linfty-ap_Bohr` at `B = G` (rank 0)

The display `eqn:FourierBound` (`arXiv:1408.2568v1/main.tex` L572-L575), the spectrum case split, the Parseval and Cauchy-Schwarz
conclusion, the application of `thm:Linfty-ap`, the reduction to a smoothed function, the application of the local Chang lemma with
regularisation, and `SchSis.thm:Linfty-ap_Bohr` itself
(`arXiv:1408.2568v1/main.tex` L564-L583), in a repaired form (`log(2/η₊)` with `η₊ := |M|/|A+L|`), **instance**: the regular Bohr set `B` is the whole group `G = F_p^n` (an abstract finite
`F_p`-vector space, `p` prime), of rank `0`; `S ⊆ G` with `μ_G(S) ≥ σ`; the Bohr set `B'` of the conclusion is a subspace
`V ≤ G` (the annihilator of the large spectrum), so its rank is its codimension.  Regularity (`def-regular-bohr-set`,
`lemma:BohrReg`) and growth (`lemma:BohrGrowth`) of the Bohr set are trivial for `B = G` and are not used;
`prop:localChang` is `chang_rank0` (`Chang.lean`), which annihilates the large spectrum exactly, so the approximation
parameter `ν` plays no role and the radius statement is vacuous.

The proof follows [SchSis] L564-L583: apply `linfty_ap` with `k = ⌈2 log(2/(ε₀η))⌉` (here the source's `ε` is replaced by
`ε₀ = ε/3`, "after replacing `ε`", and the closing triangle inequality costs the factor 3), set `X = T - z`, replace
`1_A*1_M*1_L` by `1_A*1_M*1_L*μ_X^{(k)}`, apply Chang's lemma to `X` with `δ = 1/2`, split the Fourier sum on whether
`ξ ∈ Spec_{1/2}(μ_X)`, finish with the trivial bound on `1̂_A`, Cauchy-Schwarz and Parseval.
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise ComplexConjugate

namespace RestrictedAPInverse.AlmostPeriodic

universe u

section bohr

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]

lemma ep_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod p) :
    ep p (∑ i ∈ s, a i) = ∏ i ∈ s, ep p (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ep_add, ih]

/-- `(1_A*1_M*1_L)^ = 1̂_A 1̂_M 1̂_L` (convolution identity applied twice). -/
lemma fourierR_convThree (A M L : Finset G) (ξ : Module.Dual (ZMod p) G) :
    fourierR (convThree A M L) ξ =
      fourierR (indicatorFn A) ξ * fourierR (indicatorFn M) ξ * fourierR (indicatorFn L) ξ := by
  unfold convThree convInd
  rw [fourierR_convFn, fourierR_convFn]

/-- (Local definition; [SchSis] proof of `thm:Linfty-ap_Bohr`, L568.) The smoothed function
`f * μ_X^{(k)} (x) = |X|^{-k} ∑_{s ∈ X^k} f(x - s_1 - ⋯ - s_k)`. -/
def smoothFn (X : Finset G) (k : ℕ) (f : G → ℝ) (x : G) : ℝ :=
  (∑ s ∈ Fintype.piFinset (fun _ : Fin k => X), f (x - ∑ i, s i)) / (X.card : ℝ) ^ k

/-- Fourier expansion of the smoothed function: `(f*μ_X^{(k)})(x) = 𝔼_ξ f̂(ξ) μ̂_X(ξ)^k e_p(ξ x)`
(Fourier inversion and the convolution identity for `μ_X^{(k)}`). -/
lemma smoothFn_fourier (X : Finset G) (k : ℕ) (f : G → ℝ) (x : G) (hX : X.Nonempty) :
    (smoothFn X k f x : ℂ) =
      (∑ ξ : Module.Dual (ZMod p) G, fourierR f ξ * muHat X ξ ^ k * ep p (ξ x)) /
        (Fintype.card G : ℂ) := by
  have hXc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold smoothFn
  push_cast
  rw [div_eq_div_iff (pow_ne_zero _ hXc) hG]
  have h1 : ∀ s : Fin k → G, ((f (x - ∑ i, s i) : ℝ) : ℂ) * (Fintype.card G : ℂ) =
      ∑ ξ : Module.Dual (ZMod p) G, fourierR f ξ * ep p (ξ x) * ∏ i, conj (ep p (ξ (s i))) := fun s => by
    have := fourierR_inversion (p := p) f (x - ∑ i, s i)
    rw [eq_div_iff hG] at this
    rw [this]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [map_sub, map_sum, ← ep_mul_conj_ep, ep_sum, map_prod]
    ring
  rw [Finset.sum_mul]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ s ∈ Fintype.piFinset (fun _ : Fin k => X), ∏ i, conj (ep p (ξ (s i))) =
      (∑ y ∈ X, conj (ep p (ξ y))) ^ k := by
    rw [← Finset.prod_univ_sum (fun _ : Fin k => X) (fun _ y => conj (ep p (ξ y)))]
    simp
  rw [h2]
  unfold muHat
  rw [div_pow]
  field_simp

/-- **The display `eqn:FourierBound`**, the spectrum case split and the Parseval and Cauchy-Schwarz conclusion
(`arXiv:1408.2568v1/main.tex` L572-L583), instance `B = G` (rank 0), `q = p`.  Let `X ⊆ G` be non-empty and let a subspace
`V` annihilate the `1/2`-large spectrum of `μ_X`.  For `A, M, L ⊆ G` with `|M| ≤ |L|`, every `t ∈ V`, `x ∈ G` and
`k ∈ ℕ`:
`|f*μ_X^{(k)}(x+t) - f*μ_X^{(k)}(x)| ≤ 2·2^{-k}|A||L|` for `f = 1_A*1_M*1_L`.
(The source obtains `2·2^{-k}|A|√(|M||L|)` and uses `2^{-k} ≤ εη^{1/2}`; we use `√(|M||L|) ≤ |L|` and
`2^{-k} ≤ εη`, which is stronger and avoids square roots.) -/
lemma smoothFn_diff_le (A M L X : Finset G) (hX : X.Nonempty) (hML : M.card ≤ L.card) (k : ℕ)
    (V : Submodule (ZMod p) G)
    (hV : ∀ ξ : Module.Dual (ZMod p) G, ξ ∈ largeSpec (p := p) (1 / 2 : ℝ) X → ∀ v ∈ V, ξ v = 0)
    {t : G} (ht : t ∈ V) (x : G) :
    |smoothFn X k (convThree A M L) (t + x) - smoothFn X k (convThree A M L) x| ≤
      2 * (1 / 2 : ℝ) ^ k * A.card * L.card := by
  set f := convThree A M L with hf
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hGc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set a : Module.Dual (ZMod p) G → ℝ := fun ξ => ‖fourierR (indicatorFn M) ξ‖ with ha
  set b : Module.Dual (ZMod p) G → ℝ := fun ξ => ‖fourierR (indicatorFn L) ξ‖ with hb
  have hc : ((smoothFn X k f (t + x) - smoothFn X k f x : ℝ) : ℂ) =
      (∑ ξ : Module.Dual (ZMod p) G,
        fourierR f ξ * muHat X ξ ^ k * ep p (ξ x) * (ep p (ξ t) - 1)) / (Fintype.card G : ℂ) := by
    push_cast
    rw [smoothFn_fourier (p := p) X k f (t + x) hX, smoothFn_fourier (p := p) X k f x hX, ← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [map_add, ep_add]
    ring
  have hterm : ∀ ξ : Module.Dual (ZMod p) G,
      ‖fourierR f ξ * muHat X ξ ^ k * ep p (ξ x) * (ep p (ξ t) - 1)‖ ≤
        2 * (1 / 2 : ℝ) ^ k * A.card * (a ξ * b ξ) := fun ξ => by
    have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k * A.card * (a ξ * b ξ) := by positivity
    by_cases hξ : ξ ∈ largeSpec (1 / 2 : ℝ) X
    · have : ξ t = 0 := hV ξ hξ t ht
      rw [this, ep_zero, sub_self, mul_zero, norm_zero]
      exact hnn
    · have hμ : ‖muHat X ξ‖ ≤ 1 / 2 := by
        simp only [largeSpec, Set.mem_setOf_eq, not_le] at hξ
        exact hξ.le
      have h1 : ‖fourierR f ξ‖ ≤ A.card * (a ξ * b ξ) := by
        rw [hf, fourierR_convThree, norm_mul, norm_mul]
        calc ‖fourierR (indicatorFn A) ξ‖ * ‖fourierR (indicatorFn M) ξ‖ * ‖fourierR (indicatorFn L) ξ‖
            = ‖fourierR (indicatorFn A) ξ‖ * (a ξ * b ξ) := by simp only [ha, hb]; ring
          _ ≤ A.card * (a ξ * b ξ) :=
              mul_le_mul_of_nonneg_right (norm_fourierR_indicatorFn_le A ξ) (by positivity)
      have h2 : ‖muHat X ξ ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hμ k
      have h3 : ‖ep p (ξ t) - 1‖ ≤ 2 := by
        calc ‖ep p (ξ t) - 1‖ ≤ ‖ep p (ξ t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_ep]; simp; norm_num
      rw [norm_mul, norm_mul, norm_mul, norm_ep, mul_one]
      calc ‖fourierR f ξ‖ * ‖muHat X ξ ^ k‖ * ‖ep p (ξ t) - 1‖
          ≤ (A.card * (a ξ * b ξ)) * (1 / 2 : ℝ) ^ k * 2 := by gcongr
        _ = _ := by ring
  have hCS : ∑ ξ : Module.Dual (ZMod p) G, a ξ * b ξ ≤ Fintype.card G * L.card := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Module.Dual (ZMod p) G)) a b
    have hsa : ∑ ξ : Module.Dual (ZMod p) G, a ξ ^ 2 = Fintype.card G * M.card :=
      sum_norm_sq_fourierR_indicatorFn M
    have hsb : ∑ ξ : Module.Dual (ZMod p) G, b ξ ^ 2 = Fintype.card G * L.card :=
      sum_norm_sq_fourierR_indicatorFn L
    rw [hsa, hsb] at h
    have hML' : (M.card : ℝ) ≤ L.card := by exact_mod_cast hML
    have hLn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    have hT : (0 : ℝ) ≤ Fintype.card G * L.card := by positivity
    have : (∑ ξ : Module.Dual (ZMod p) G, a ξ * b ξ) ^ 2 ≤ ((Fintype.card G : ℝ) * L.card) ^ 2 := by
      refine h.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hML' (mul_nonneg hG.le (mul_nonneg hG.le hLn))]
    nlinarith [Finset.sum_nonneg (fun ξ (_ : ξ ∈ (Finset.univ : Finset (Module.Dual (ZMod p) G))) =>
      mul_nonneg (norm_nonneg (fourierR (indicatorFn M) ξ)) (norm_nonneg (fourierR (indicatorFn L) ξ)))]
  have hnorm : |smoothFn X k f (t + x) - smoothFn X k f x| =
      ‖(∑ ξ : Module.Dual (ZMod p) G,
        fourierR f ξ * muHat X ξ ^ k * ep p (ξ x) * (ep p (ξ t) - 1)) / (Fintype.card G : ℂ)‖ := by
    rw [← hc, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, norm_div, Complex.norm_natCast, div_le_iff₀ hG]
  calc ‖∑ ξ : Module.Dual (ZMod p) G,
        fourierR f ξ * muHat X ξ ^ k * ep p (ξ x) * (ep p (ξ t) - 1)‖
      ≤ ∑ ξ : Module.Dual (ZMod p) G,
        ‖fourierR f ξ * muHat X ξ ^ k * ep p (ξ x) * (ep p (ξ t) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ ξ : Module.Dual (ZMod p) G, 2 * (1 / 2 : ℝ) ^ k * A.card * (a ξ * b ξ) :=
        Finset.sum_le_sum fun ξ _ => hterm ξ
    _ = 2 * (1 / 2 : ℝ) ^ k * A.card * ∑ ξ : Module.Dual (ZMod p) G, a ξ * b ξ := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (1 / 2 : ℝ) ^ k * A.card * (Fintype.card G * L.card) := by gcongr
    _ = _ := by ring

/-- (Reduction step, `SchSis.thm:Linfty-ap_Bohr#reduction-to-smoothed-function`, L568-L570.) If
`|f(y - ∑ s) - f(y)| ≤ ε'` for every `s ∈ X^k` and every `y`, then `|f*μ_X^{(k)}(y) - f(y)| ≤ ε'`
(triangle inequality). -/
lemma smoothFn_sub_le (X : Finset G) (hX : X.Nonempty) (k : ℕ) (f : G → ℝ) (y : G) {ε' : ℝ}
    (h : ∀ s ∈ Fintype.piFinset (fun _ : Fin k => X), |f (y - ∑ i, s i) - f y| ≤ ε') :
    |smoothFn X k f y - f y| ≤ ε' := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) ^ k := by
    have : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    positivity
  have hcard : ((Fintype.piFinset (fun _ : Fin k => X)).card : ℝ) = (X.card : ℝ) ^ k := by
    rw [Fintype.card_piFinset]; simp
  unfold smoothFn
  have e : (∑ s ∈ Fintype.piFinset (fun _ : Fin k => X), f (y - ∑ i, s i)) / (X.card : ℝ) ^ k - f y =
      (∑ s ∈ Fintype.piFinset (fun _ : Fin k => X), (f (y - ∑ i, s i) - f y)) / (X.card : ℝ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  rw [e, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos]
  calc |∑ s ∈ Fintype.piFinset (fun _ : Fin k => X), (f (y - ∑ i, s i) - f y)|
      ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin k => X), |f (y - ∑ i, s i) - f y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ Fintype.piFinset (fun _ : Fin k => X), ε' := Finset.sum_le_sum h
    _ = ε' * (X.card : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- Sums of `k` elements of `T - z` lie in `kT - kT` for `z ∈ T`
(`X = T - z` gives `kX ⊆ kT - kT`, [SchSis] L568). -/
lemma sum_mem_nsmul_sub (T : Finset G) (z : G) (hz : z ∈ T) (k : ℕ) (s : Fin k → G)
    (hs : ∀ i, s i ∈ T.image (fun y => y - z)) : ∑ i, s i ∈ k • T - k • T := by
  choose t ht hts using fun i => Finset.mem_image.1 (hs i)
  have e : ∑ i, s i = (∑ i, t i) - k • z := by
    simp_rw [← hts]
    rw [Finset.sum_sub_distrib]
    simp
  rw [e]
  refine Finset.sub_mem_sub ?_ (Finset.nsmul_mem_nsmul hz)
  rw [Finset.mem_nsmul]
  refine ⟨fun i => ⟨t i, ht i⟩, ?_⟩
  simp [List.sum_ofFn]

/-- The numerical choice of `k`: `2 log(2/(ε₀η)) ≤ k` gives `2·2^{-k} ≤ ε₀ η` (`0 < ε₀ ≤ 1`, `0 < η ≤ 1`). -/
lemma two_mul_half_pow_le {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) {k : ℕ}
    (hk : 2 * Real.log (2 / (ε₀ * η)) ≤ k) : 2 * (1 / 2 : ℝ) ^ k ≤ ε₀ * η := by
  have hpos : 0 < ε₀ * η := mul_pos hε₀ hη
  have hΛ : 0 ≤ Real.log (2 / (ε₀ * η)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hpos]; nlinarith
  have hlog2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h1 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    simp
  have h2 : Real.log (2 / (ε₀ * η)) ≤ k * Real.log 2 := by nlinarith
  have h3 : Real.exp (-(k * Real.log 2)) ≤ Real.exp (-Real.log (2 / (ε₀ * η))) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-Real.log (2 / (ε₀ * η))) = ε₀ * η / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [h4] at h3
  rw [h1]
  linarith

open Classical in
/-- (`SchSis.thm:Linfty-ap_Bohr`, "in particular", and `SchSis.thm:Linfty-ap_FF`, "in particular".) If every
`t ∈ V` is an `ε'`-almost-period of `f` in sup norm, then `|f(x) - f*μ_V(x)| ≤ ε'` for all `x`, where
`f*μ_V(x) = |V|⁻¹ ∑_{v ∈ V} f(x - v)`. -/
lemma avg_close_of_periods (f : G → ℝ) (V : Submodule (ZMod p) G) {ε' : ℝ}
    (h : ∀ t ∈ V, ∀ x : G, |f (t + x) - f x| ≤ ε') (x : G) :
    |f x - (∑ v : V, f (x - v)) / Fintype.card V| ≤ ε' := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e : f x - (∑ v : V, f (x - v)) / Fintype.card V = (∑ v : V, (f x - f (x - v))) / Fintype.card V := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ v : V, (f x - f (x - v))| ≤ ∑ v : V, |f x - f (x - v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : V, ε' := Finset.sum_le_sum fun v _ => by
        have := h (-(v : G)) (V.neg_mem v.2) x
        rw [abs_sub_comm, show x - (v : G) = -(v : G) + x by abel]
        exact this
    _ = ε' * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end bohr

/-- Final constant bookkeeping for `linfty_ap_bohr_rank0`. -/
lemma final_arith {C₁ E Q l : ℝ} (hC₁ : 0 < C₁) (hQ : 0 ≤ Q) (hl : 0 ≤ l) (hE : E ≤ 1296 * C₁ * Q) :
    8 * (E + l) ≤ 8 * (1296 * C₁ + 1) * (Q + l) := by
  have := mul_nonneg hC₁.le hl
  nlinarith

open Classical in
/-- **SchSis.thm:Linfty-ap_Bohr** (`arXiv:1408.2568v1/main.tex` L555-L583), repaired form,
**instance**: `B = G` the whole group (Bohr set of rank `0`), `G` an abstract finite `F_p`-vector space, `q = p` prime.
There is an absolute constant `C` (depending neither on `p` nor on the data) such that: for `ε ∈ (0,1)`, finite non-empty
`A, M, L ⊆ G`, `S ⊆ G` with `μ_G(S) ≥ σ > 0` (`σ |G| ≤ |S|`), `|A + S| ≤ K|A|` and `η := |M|/|L| ≤ 1`, there is a subspace
`V ≤ G` (the Bohr set `B'` of rank `d + d' = d'`; its rank is its codimension) with
`codim V ≤ C (ε⁻² log²(2/(εη)) log(2/η₊) log(2K) + log(1/σ))`, `η₊ := |M|/|A+L|`, such that
`|1_A*1_M*1_L(t + x) - 1_A*1_M*1_L(x)| ≤ ε|A||M|` for all `t ∈ V` and all `x ∈ G`, and, in particular,
`‖1_A*1_M*1_L*μ_V - 1_A*1_M*1_L‖_∞ ≤ ε|A||M|` (`f*μ_V(x) = |V|⁻¹ ∑_{v∈V} f(x - v)`).
The radius statement `ρ ε η^{1/2}/(d² d')` is vacuous for the rank-0 Bohr set `G` (a subspace has no radius) and
regularity of `B'` is automatic. -/
theorem linfty_ap_bohr_rank0 : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]
      (A M L S : Finset G), A.Nonempty → M.Nonempty → L.Nonempty → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {K σ : ℝ}, 0 < σ → σ * Fintype.card G ≤ S.card → ((S + A).card : ℝ) ≤ K * A.card →
      (M.card : ℝ) / L.card ≤ 1 →
      ∃ V : Submodule (ZMod p) G,
        (Module.finrank (ZMod p) (G ⧸ V) : ℝ) ≤
          C * (1 / ε ^ 2 * Real.log (2 / (ε * ((M.card : ℝ) / L.card))) ^ 2 *
              Real.log (2 / ((M.card : ℝ) / (A + L).card)) * Real.log (2 * K) + Real.log (1 / σ)) ∧
        (∀ t ∈ V, ∀ x : G, |convThree A M L (t + x) - convThree A M L x| ≤ ε * A.card * M.card) ∧
        (∀ x : G, |convThree A M L x - (∑ v : V, convThree A M L (x - v)) / Fintype.card V| ≤
          ε * A.card * M.card) := by
  obtain ⟨C₁, hC₁, hLinfty⟩ := linfty_ap.{u}
  refine ⟨8 * (1296 * C₁ + 1), by positivity, ?_⟩
  intro p _ G _ _ _ _ A M L S hA hM hL ε hε0 hε1 K σ hσ hσS hK hη
  have hMpos : (0 : ℝ) < M.card := by exact_mod_cast hM.card_pos
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hML : (M.card : ℝ) ≤ L.card := by rwa [div_le_one hLpos] at hη
  have hLAL : (L.card : ℝ) ≤ (A + L).card := by exact_mod_cast Finset.card_le_card_add_left hA
  have hALpos : (0 : ℝ) < (A + L).card := lt_of_lt_of_le hLpos hLAL
  set η : ℝ := (M.card : ℝ) / L.card with hηdef
  set ηp : ℝ := (M.card : ℝ) / (A + L).card with hηpdef
  have hη0 : 0 < η := div_pos hMpos hLpos
  have hηp0 : 0 < ηp := div_pos hMpos hALpos
  have hηp1 : ηp ≤ 1 := by rw [hηpdef, div_le_one hALpos]; linarith
  -- the parameters
  set ε₀ : ℝ := ε / 3 with hε₀def
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ < 1 := by rw [hε₀def]; linarith
  set Λ : ℝ := Real.log (2 / (ε₀ * η)) with hΛdef
  have hlog2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hΛ2 : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (mul_pos hε₀0 hη0)]; nlinarith
  set k : ℕ := ⌈2 * Λ⌉₊ with hkdef
  have hk_ge : 2 * Λ ≤ k := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ 2 * Λ + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  -- apply thm:Linfty-ap with parameter ε₀ and k
  obtain ⟨T, hTS, hTcard, hT⟩ := hLinfty G A M L S hA hM hL hε₀0 hε₀1 hk1 hK hηp1
  -- nonemptiness
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hσ hGpos) hσS
  have hSne : S.Nonempty := Finset.card_pos.1 (by exact_mod_cast hSpos)
  have hTpos : (0 : ℝ) < T.card :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hSpos) hTcard
  have hTne : T.Nonempty := Finset.card_pos.1 (by exact_mod_cast hTpos)
  obtain ⟨z, hz⟩ := hTne
  set X : Finset G := T.image (fun y => y - z) with hXdef
  have hXcard : X.card = T.card := Finset.card_image_of_injective _ (sub_left_injective)
  have hXne : X.Nonempty := ⟨z - z, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩
  -- Chang's lemma at B = G
  obtain ⟨V, hVcodim, hVann⟩ := chang_rank0 (p := p) (δ := (1 / 2 : ℝ)) (by norm_num) X hXne
  refine ⟨V, ?_, ?_⟩
  swap
  · -- the almost-periodicity and its averaged form
    have hmain : ∀ t ∈ V, ∀ x : G, |convThree A M L (t + x) - convThree A M L x| ≤
        ε * A.card * M.card := by
      intro t ht x
      set f := convThree A M L with hf
      set g := smoothFn X k f with hg
      have hclose : ∀ y, |g y - f y| ≤ ε₀ * A.card * M.card := fun y => by
        refine smoothFn_sub_le X hXne k f y fun s hs => ?_
        have hmem : ∑ i, s i ∈ k • T - k • T :=
          sum_mem_nsmul_sub T z hz k s (fun i => Fintype.mem_piFinset.1 hs i)
        have := hT _ hmem (y - ∑ i, s i)
        rw [add_sub_cancel] at this
        rwa [abs_sub_comm]
      have hFour : |g (t + x) - g x| ≤ ε₀ * A.card * M.card := by
        have h1 := smoothFn_diff_le (p := p) A M L X hXne (by exact_mod_cast hML) k V
          (fun ξ hξ v hv => hVann ξ hξ v hv) ht x
        refine h1.trans ?_
        have h2 := two_mul_half_pow_le hε₀0 hε₀1.le hη0 (by rw [hηdef, div_le_one hLpos]; exact hML) hk_ge
        have h3 : ε₀ * η * A.card * L.card = ε₀ * A.card * M.card := by
          rw [hηdef]; field_simp
        calc 2 * (1 / 2 : ℝ) ^ k * A.card * L.card ≤ ε₀ * η * A.card * L.card := by gcongr
          _ = _ := h3
      have h1 := hclose (t + x)
      have h2 := hclose x
      calc |f (t + x) - f x| = |(f (t + x) - g (t + x)) + (g (t + x) - g x) + (g x - f x)| := by ring_nf
        _ ≤ |f (t + x) - g (t + x)| + |g (t + x) - g x| + |g x - f x| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ ≤ ε₀ * A.card * M.card + ε₀ * A.card * M.card + ε₀ * A.card * M.card := by
            rw [abs_sub_comm (f (t + x)) (g (t + x))]
            gcongr
        _ = ε * A.card * M.card := by rw [hε₀def]; ring
    exact ⟨hmain, avg_close_of_periods _ V hmain⟩
  · -- the codimension
    have hK1 : 1 ≤ K := by
      have hAS : (A.card : ℝ) ≤ (S + A).card := by exact_mod_cast Finset.card_le_card_add_left hSne
      by_contra hlt
      push Not at hlt
      nlinarith
    have hlogηp : 0 ≤ Real.log (2 / ηp) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hηp0]; linarith
    have hlogK : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    set a : ℝ := Real.log (2 / ηp) with ha
    set b : ℝ := Real.log (2 * K) with hb
    set Λ' : ℝ := Real.log (2 / (ε * η)) with hΛ'
    set E : ℝ := C₁ * (k : ℝ) ^ 2 / ε₀ ^ 2 * a * b with hE
    have hTcard' : Real.exp (-E) * S.card ≤ T.card := hTcard
    have hE0 : 0 ≤ E := by positivity
    -- log |G|/|X| ≤ E + log(1/σ)
    have hlogG : Real.log ((Fintype.card G : ℝ) / X.card) ≤ E + Real.log (1 / σ) := by
      rw [hXcard]
      have hle : (Fintype.card G : ℝ) / T.card ≤ Real.exp E * (1 / σ) := by
        rw [div_le_iff₀ hTpos]
        have h1 : Real.exp (-E) * (σ * Fintype.card G) ≤ T.card :=
          le_trans (mul_le_mul_of_nonneg_left hσS (Real.exp_pos _).le) hTcard'
        have h2 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add]; simp
        calc (Fintype.card G : ℝ) = Real.exp E * (1 / σ) * (Real.exp (-E) * (σ * Fintype.card G)) := by
              have h3 : (1 / σ) * σ = 1 := by field_simp
              calc (Fintype.card G : ℝ) = (Real.exp E * Real.exp (-E)) * ((1 / σ) * σ) * Fintype.card G := by
                    rw [h2, h3]; ring
                _ = _ := by ring
          _ ≤ Real.exp E * (1 / σ) * T.card := by gcongr
      have hpos : 0 < (Fintype.card G : ℝ) / T.card := div_pos hGpos hTpos
      calc Real.log ((Fintype.card G : ℝ) / T.card) ≤ Real.log (Real.exp E * (1 / σ)) :=
            Real.log_le_log hpos hle
        _ = E + Real.log (1 / σ) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have hlogσ : 0 ≤ Real.log (1 / σ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hσ]
      have : σ * Fintype.card G ≤ Fintype.card G := hσS.trans (by exact_mod_cast Finset.card_le_univ S)
      nlinarith
    -- bounding k
    have hΛ'2 : Real.log 2 ≤ Λ' := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ (mul_pos hε0 hη0)]
      have : η ≤ 1 := hη
      nlinarith
    have hΛle : Λ ≤ 3 * Λ' := by
      have e : 2 / (ε₀ * η) = 3 * (2 / (ε * η)) := by rw [hε₀def]; field_simp
      have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [← this]
        exact Real.log_le_log (by norm_num) (by norm_num)
      rw [hΛdef, e, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hk12 : (k : ℝ) ≤ 12 * Λ' := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hk2 : (k : ℝ) ^ 2 ≤ 144 * Λ' ^ 2 := by
      calc (k : ℝ) ^ 2 ≤ (12 * Λ') ^ 2 := pow_le_pow_left₀ hk0 hk12 2
        _ = 144 * Λ' ^ 2 := by ring
    have hQ : 0 ≤ 1 / ε ^ 2 * Λ' ^ 2 * a * b := by positivity
    have hEle : E ≤ 1296 * C₁ * (1 / ε ^ 2 * Λ' ^ 2 * a * b) := by
      have e : E = 9 * C₁ * (k : ℝ) ^ 2 * (1 / ε ^ 2 * a * b) := by
        rw [hE, hε₀def]; field_simp; ring
      rw [e]
      have : 0 ≤ 1 / ε ^ 2 * a * b := by positivity
      calc 9 * C₁ * (k : ℝ) ^ 2 * (1 / ε ^ 2 * a * b) ≤ 9 * C₁ * (144 * Λ' ^ 2) * (1 / ε ^ 2 * a * b) := by
            gcongr
        _ = 1296 * C₁ * (1 / ε ^ 2 * Λ' ^ 2 * a * b) := by ring
    -- conclude
    have hc := hVcodim
    have e8 : 2 / (1 / 2 : ℝ) ^ 2 = 8 := by norm_num
    rw [e8, hXcard] at hc
    have hc2 : (Module.finrank (ZMod p) (G ⧸ V) : ℝ) ≤ 8 * (E + Real.log (1 / σ)) := by
      refine hc.trans ?_
      rw [hXcard] at hlogG
      linarith
    exact hc2.trans (final_arith hC₁ hQ hlogσ hEle)

end RestrictedAPInverse.AlmostPeriodic
