module

public import RestrictedAPInverse.AlmostPeriodic.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Index

/-!
# Chang's lemma for `F_p`-vector spaces
The definition of the large spectrum (`arXiv:1408.2568v1/main.tex` L546-L550) and `SchSis.prop:localChang`
(`arXiv:1408.2568v1/main.tex` L555-L563, after [Chang 2002], [Tao-Vu, Additive Combinatorics, Lemma 4.36] and
[Sanders, *Structure in sumsets*, Prop. 4.2]), in the rank-0 instance `B = G`, `q = p` prime, with `G` an abstract
finite `F_p`-vector space.  In this instance we take, in place of the Bohr set
`Bohr(Γ ∪ Λ, ρ')` with `Γ = ∅`, its subspace of exact annihilators `V = Λ^⊥` (contained in every such Bohr set), so the
approximation `|1 - γ(t)| ≤ ν` is an exact annihilation `γ(t) = 1` and `ν`, `ρ'` play no role.

## Statement

`chang_rank0`: for `X ⊆ G` non-empty and `δ > 0`, there is a subspace `V` of `G` with
`codim V ≤ 2 δ⁻² log(|G|/|X|)` such that `ξ v = 0` for all `ξ ∈ Spec_δ(μ_X)` and `v ∈ V`.
(`Spec_δ(μ_X) = {ξ : |μ̂_X(ξ)| ≥ δ}`, `largeSpec`.)  Since `|G|/|X| = 1/μ_G(X)` this is Chang's bound
`C δ⁻² log(1/μ_G(X))` with `C = 2`.

## Proof (Rudin-type exponential-moment argument)

A maximal `F_p`-linearly independent subfamily `ξ_1, …, ξ_r` of the large spectrum spans it; `V` is the common kernel
of the `ξ_i`, of codimension at most `r`.  Independence makes `x ↦ (ξ_i x)_i` a surjective linear map `G → F_p^r`, so
under the uniform measure on `G` the characters `ξ_i` behave like independent uniform variables.  Choose unimodular
`c_i` with `Re(c_i μ̂_X(ξ_i)) = |μ̂_X(ξ_i)| ≥ δ` and put `F(x) = ∑_i Re(c_i conj e_p(ξ_i x))`.  Then
`𝔼_{x ∈ X} F(x) ≥ r δ`, while by independence and Hoeffding's lemma `𝔼_{x ∈ G} e^{λF(x)} ≤ e^{λ² r/2}`.  Jensen gives
`e^{λ r δ} ≤ 𝔼_{x∈X} e^{λ F} ≤ (|G|/|X|) e^{λ² r/2}`; take `λ = δ`: `r δ²/2 ≤ log(|G|/|X|)`.
-/

@[expose] public noncomputable section

open Finset
open scoped ComplexConjugate

namespace RestrictedAPInverse.AlmostPeriodic

section chang

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]

/-- (Local definition, `SchSis.def-large-spectrum`.) `μ̂_X(ξ) = |X|⁻¹ ∑_{x ∈ X} conj(e_p(ξ x))`, the Fourier transform of
`μ_X = 1_X/|X|`. -/
def muHat (X : Finset G) (ξ : Module.Dual (ZMod p) G) : ℂ :=
  (∑ x ∈ X, conj (ep p (ξ x))) / (X.card : ℂ)

/-- **SchSis.def-large-spectrum** (`arXiv:1408.2568v1/main.tex` L546-L550): the `δ`-large spectrum
`Spec_δ(μ_X) = {γ ∈ Ĝ : |μ̂_X(γ)| ≥ δ}` of `μ_X = 1_X/|X|` (here `Ĝ = Module.Dual (ZMod p) G`). -/
def largeSpec (δ : ℝ) (X : Finset G) : Set (Module.Dual (ZMod p) G) :=
  {ξ | δ ≤ ‖muHat X ξ‖}

lemma muHat_eq_fourierR (X : Finset G) (ξ : Module.Dual (ZMod p) G) :
    muHat X ξ = fourierR (indicatorFn X) ξ / (X.card : ℂ) := by
  unfold muHat fourierR
  congr 1
  simp only [indicatorFn, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

omit [DecidableEq G] in
/-- `∑_t e_p(t) = 0` over `F_p`. -/
lemma sum_ep_zmod : ∑ t : ZMod p, ep p t = 0 := by
  classical
  have h := expect_ep_addMonoidHom (p := p) (AddMonoidHom.id (ZMod p))
  have hne : (AddMonoidHom.id (ZMod p)) ≠ 0 := by
    intro h0
    have := congrArg (fun f : ZMod p →+ ZMod p => f 1) h0
    simp at this
  rw [if_neg hne, Finset.expect_eq_sum_div_card] at h
  have hc : ((Finset.univ : Finset (ZMod p)).card : ℂ) ≠ 0 := by
    simp only [Finset.card_univ, ZMod.card]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h' := (div_eq_zero_iff.1 h).resolve_right hc
  simpa using h'

omit [DecidableEq G] in
/-- Hoeffding's lemma on `F_p`: for unimodular `c`, `∑_t exp(λ Re(c conj e_p(t))) ≤ p exp(λ²/2)`. -/
lemma sum_exp_re_le (c : ℂ) (hc : ‖c‖ = 1) (l : ℝ) :
    ∑ t : ZMod p, Real.exp (l * (c * conj (ep p t)).re) ≤ (p : ℝ) * Real.exp (l ^ 2 / 2) := by
  set w : ZMod p → ℝ := fun t => (c * conj (ep p t)).re with hw
  have hw1 : ∀ t, |w t| ≤ 1 := fun t => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_ep, hc]; norm_num
  have hsum : ∑ t, w t = 0 := by
    have : ∑ t : ZMod p, c * conj (ep p t) = 0 := by
      rw [← Finset.mul_sum, ← map_sum, sum_ep_zmod]; simp
    have h2 := congrArg Complex.re this
    rwa [Complex.re_sum] at h2
  have hconv : ∀ t, Real.exp (l * w t) ≤
      (1 + w t) / 2 * Real.exp l + (1 - w t) / 2 * Real.exp (-l) := fun t => by
    have hh := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l))
      (show 0 ≤ (1 + w t) / 2 by linarith [(abs_le.1 (hw1 t)).1])
      (show 0 ≤ (1 - w t) / 2 by linarith [(abs_le.1 (hw1 t)).2]) (by ring)
    simp only [smul_eq_mul] at hh
    have e : (1 + w t) / 2 * l + (1 - w t) / 2 * (-l) = l * w t := by ring
    rw [e] at hh
    exact hh
  have hs1 : ∑ t, (1 + w t) / 2 = (p : ℝ) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]; simp [ZMod.card]
  have hs2 : ∑ t, (1 - w t) / 2 = (p : ℝ) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]; simp [ZMod.card]
  calc ∑ t, Real.exp (l * w t) ≤ ∑ t, ((1 + w t) / 2 * Real.exp l + (1 - w t) / 2 * Real.exp (-l)) :=
        Finset.sum_le_sum fun t _ => hconv t
    _ = (p : ℝ) * ((Real.exp l + Real.exp (-l)) / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs1, hs2]
        ring
    _ ≤ (p : ℝ) * Real.exp (l ^ 2 / 2) := by
        gcongr
        have := Real.cosh_le_exp_half_sq l
        rwa [Real.cosh_eq] at this

omit [DecidableEq G] in
/-- A linearly independent family of functionals gives a surjective linear map `G → F_p^ι`. -/
lemma pi_surjective {ι : Type*} [Fintype ι] (ξ : ι → Module.Dual (ZMod p) G)
    (hξ : LinearIndependent (ZMod p) ξ) : Function.Surjective (LinearMap.pi ξ) := by
  classical
  rw [← LinearMap.dualMap_injective_iff]
  intro φ ψ hφψ
  rw [← sub_eq_zero] at hφψ ⊢
  set θ : Module.Dual (ZMod p) (ι → ZMod p) := φ - ψ
  have hθ : (LinearMap.pi ξ).dualMap θ = 0 := by rw [← map_sub] at hφψ; exact hφψ
  have key : ∑ i, θ (Pi.single i 1) • ξ i = 0 := by
    ext x
    have := LinearMap.congr_fun hθ x
    simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at this
    have e : LinearMap.pi ξ x = ∑ i, ξ i x • (Pi.single i (1 : ZMod p) : ι → ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hc := (Fintype.linearIndependent_iff.1 hξ) _ key
  refine LinearMap.ext fun y => ?_
  have e : y = ∑ i, y i • (Pi.single i (1 : ZMod p) : ι → ZMod p) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  simp [hc]

omit [DecidableEq G] in
/-- Pushforward of the uniform measure under a surjective linear map `G → F_p^ι` is uniform. -/
lemma sum_comp_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : G →ₗ[ZMod p] (ι → ZMod p)) (hΦ : Function.Surjective Φ)
    (ψ : (ι → ZMod p) → ℝ) :
    (p : ℝ) ^ Fintype.card ι * ∑ x, ψ (Φ x) = (Fintype.card G : ℝ) * ∑ y, ψ y := by
  classical
  have hfib : ∀ y, ((Finset.univ.filter fun x => Φ x = y).card : ℝ) =
      (Finset.univ.filter fun x => Φ x = 0).card := fun y => by
    have := AddMonoidHom.card_fiber_eq_of_mem_range (f := Φ.toAddMonoidHom) (x := y) (y := 0)
      (hΦ y) ⟨0, by simp⟩
    exact_mod_cast this
  set N : ℝ := ((Finset.univ.filter fun x => Φ x = 0).card : ℝ) with hN
  have hcardG : (Fintype.card G : ℝ) = (p : ℝ) ^ Fintype.card ι * N := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset (ι → ZMod p))) (fun _ _ => Finset.mem_univ _)
    have h2 : (Fintype.card G : ℝ) = ∑ y : ι → ZMod p, ((Finset.univ.filter fun x => Φ x = y).card : ℝ) := by
      rw [Finset.card_univ] at h1; exact_mod_cast h1
    rw [h2]
    simp_rw [hfib]
    simp [Fintype.card_fun, ZMod.card]
  have h3 : ∑ x, ψ (Φ x) = ∑ y, ψ y * ((Finset.univ.filter fun x => Φ x = y).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ y) (fun x hx => by rw [(Finset.mem_filter.1 hx).2])]
    simp [mul_comm]
  rw [h3, hcardG]
  simp_rw [hfib]
  rw [← Finset.sum_mul]
  ring

/-- Core of Chang's lemma: a linearly independent family of `δ`-large spectrum elements has at most
`2 δ⁻² log(|G|/|X|)` members. -/
lemma card_le_of_linearIndependent_largeSpec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : ι → Module.Dual (ZMod p) G) (hξ : LinearIndependent (ZMod p) ξ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset G) (hX : X.Nonempty) (hspec : ∀ i, ξ i ∈ largeSpec δ X) :
    (Fintype.card ι : ℝ) * δ ^ 2 / 2 ≤ Real.log (Fintype.card G / X.card) := by
  classical
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- unimodular phases
  have hphase : ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ (c * muHat X (ξ i)).re = ‖muHat X (ξ i)‖ := fun i => by
    have hz : muHat X (ξ i) ≠ 0 := by
      intro h0
      have := hspec i
      simp only [largeSpec, Set.mem_setOf_eq, h0, norm_zero] at this
      linarith
    refine ⟨(‖muHat X (ξ i)‖ : ℂ) / muHat X (ξ i), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
    · rw [div_mul_cancel₀ _ hz]; simp
  choose c hc1 hc2 using hphase
  set F : G → ℝ := fun x => ∑ i, (c i * conj (ep p (ξ i x))).re with hF
  -- the mean of F over X
  have hmean : (Fintype.card ι : ℝ) * δ * X.card ≤ ∑ x ∈ X, F x := by
    have h1 : ∑ x ∈ X, F x = ∑ i, (X.card : ℝ) * ‖muHat X (ξ i)‖ := by
      simp only [hF]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.re_sum, ← Finset.mul_sum, ← hc2 i]
      unfold muHat
      set S := ∑ x ∈ X, conj (ep p (ξ i x)) with hS
      have hXc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hXpos.ne'
      have e : c i * S = ((X.card : ℝ) : ℂ) * (c i * (S / (X.card : ℂ))) := by
        rw [Complex.ofReal_natCast]; field_simp
      rw [e, Complex.re_ofReal_mul]
    rw [h1]
    calc (Fintype.card ι : ℝ) * δ * X.card = ∑ _i : ι, (X.card : ℝ) * δ := by
          simp [Finset.sum_const]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          exact mul_le_mul_of_nonneg_left (hspec i) hXpos.le
  have hcard := fun i => hc1 i
  have hΦ := pi_surjective ξ hξ
  have hpos : ∀ x, 0 < Real.exp (δ * F x) := fun x => Real.exp_pos _
  -- Jensen
  have hjensen : (X.card : ℝ) * Real.exp (δ * (∑ x ∈ X, F x) / X.card) ≤ ∑ x ∈ X, Real.exp (δ * F x) := by
    set m := δ * (∑ x ∈ X, F x) / X.card with hm
    have : ∀ x ∈ X, Real.exp m * (1 + (δ * F x - m)) ≤ Real.exp (δ * F x) := fun x _ => by
      have h := Real.add_one_le_exp (δ * F x - m)
      have h2 : Real.exp (δ * F x) = Real.exp m * Real.exp (δ * F x - m) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum this)
    have hs : ∑ x ∈ X, (δ * F x - m) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hm]
      field_simp; ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hs]
    simp [mul_comm]
  -- the exponential moment over G
  have hG : ∑ x, Real.exp (δ * F x) ≤ Fintype.card G * Real.exp (δ ^ 2 * Fintype.card ι / 2) := by
    set Φ : G →ₗ[ZMod p] (ι → ZMod p) := LinearMap.pi ξ with hΦdef
    set ψ : (ι → ZMod p) → ℝ := fun y => ∏ i, Real.exp (δ * (c i * conj (ep p (y i))).re) with hψ
    have hF' : ∀ x, Real.exp (δ * F x) = ψ (Φ x) := fun x => by
      simp only [hF, hψ, Finset.mul_sum, Real.exp_sum]
      rfl
    have hprod : ∑ y, ψ y = ∏ i : ι, ∑ t : ZMod p, Real.exp (δ * (c i * conj (ep p t)).re) := by
      simp only [hψ]
      rw [Finset.prod_univ_sum]
      rfl
    have h1 := sum_comp_pi Φ hΦ ψ
    have hp : (0 : ℝ) < (p : ℝ) ^ Fintype.card ι := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    have h2 : ∑ y, ψ y ≤ ∏ _i : ι, ((p : ℝ) * Real.exp (δ ^ 2 / 2)) := by
      rw [hprod]
      exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun t _ => (Real.exp_pos _).le)
        (fun i _ => sum_exp_re_le (c i) (hc1 i) δ)
    have h3 : ∏ _i : ι, ((p : ℝ) * Real.exp (δ ^ 2 / 2)) =
        (p : ℝ) ^ Fintype.card ι * Real.exp (δ ^ 2 * Fintype.card ι / 2) := by
      rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [hF']
    have : (p : ℝ) ^ Fintype.card ι * ∑ x, ψ (Φ x) ≤
        (p : ℝ) ^ Fintype.card ι * (Fintype.card G * Real.exp (δ ^ 2 * Fintype.card ι / 2)) := by
      rw [h1]
      calc (Fintype.card G : ℝ) * ∑ y, ψ y ≤ Fintype.card G * ((p : ℝ) ^ Fintype.card ι *
            Real.exp (δ ^ 2 * Fintype.card ι / 2)) := by
            gcongr; exact h2.trans h3.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hp
  have hXG : ∑ x ∈ X, Real.exp (δ * F x) ≤ ∑ x, Real.exp (δ * F x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => (hpos x).le
  -- combine
  have hm : δ ^ 2 * Fintype.card ι ≤ δ * (∑ x ∈ X, F x) / X.card := by
    rw [le_div_iff₀ hXpos]
    nlinarith [mul_le_mul_of_nonneg_left hmean hδ.le]
  have hcomb : (X.card : ℝ) * Real.exp (δ ^ 2 * Fintype.card ι) ≤
      Fintype.card G * Real.exp (δ ^ 2 * Fintype.card ι / 2) := by
    calc (X.card : ℝ) * Real.exp (δ ^ 2 * Fintype.card ι)
        ≤ X.card * Real.exp (δ * (∑ x ∈ X, F x) / X.card) := by gcongr
      _ ≤ _ := hjensen
      _ ≤ _ := hXG.trans hG
  have h4 : Real.exp (δ ^ 2 * Fintype.card ι / 2) ≤ Fintype.card G / X.card := by
    rw [le_div_iff₀ hXpos]
    have e : Real.exp (δ ^ 2 * Fintype.card ι) =
        Real.exp (δ ^ 2 * Fintype.card ι / 2) * Real.exp (δ ^ 2 * Fintype.card ι / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at hcomb
    have hep := Real.exp_pos (δ ^ 2 * Fintype.card ι / 2)
    nlinarith
  have := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_exp] at this
  linarith

/-- **SchSis.prop:localChang** (`arXiv:1408.2568v1/main.tex` L555-L563; Chang's theorem [Tao-Vu, Lemma 4.36]),
instance `B = G` of rank `0`, `q = p` prime (this theorem replaces `prop:localChang` at `B = G`, where the
Bohr set `Bohr(Λ, ρ')` is the annihilator of the characters `Λ`, so the approximate annihilation `|1 - γ(t)| ≤ ν` holds
exactly and `ν`, `ρ'` are irrelevant).

For a non-empty `X ⊆ G` (`G` a finite `F_p`-vector space) and `δ > 0` there is a subspace `V ≤ G` of codimension at most
`2 δ⁻² log(|G|/|X|) = 2 δ⁻² log(1/μ_G(X))` that annihilates the `δ`-large spectrum: `ξ v = 0` for all
`ξ ∈ Spec_δ(μ_X)` and `v ∈ V`.  Regularity and growth of Bohr sets (`SchSis.def-regular-bohr-set`,
`SchSis.lemma:BohrGrowth`, `SchSis.lemma:BohrReg`) are trivial for `B = G` and are not used. -/
theorem chang_rank0 {δ : ℝ} (hδ : 0 < δ) (X : Finset G) (hX : X.Nonempty) :
    ∃ V : Submodule (ZMod p) G,
      (Module.finrank (ZMod p) (G ⧸ V) : ℝ) ≤ 2 / δ ^ 2 * Real.log (Fintype.card G / X.card) ∧
      ∀ ξ : Module.Dual (ZMod p) G, ξ ∈ largeSpec δ X → ∀ v ∈ V, ξ v = 0 := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (ZMod p) (largeSpec (p := p) δ X)
  haveI : Fintype b := Fintype.ofFinite b
  let Φ : G →ₗ[ZMod p] (b → ZMod p) := LinearMap.pi (fun i : b => (i : Module.Dual (ZMod p) G))
  refine ⟨LinearMap.ker Φ, ?_, ?_⟩
  · have h1 : Module.finrank (ZMod p) (G ⧸ LinearMap.ker Φ) =
        Module.finrank (ZMod p) (LinearMap.range Φ) := (LinearMap.quotKerEquivRange Φ).finrank_eq
    have h2 : Module.finrank (ZMod p) (LinearMap.range Φ) ≤ Fintype.card b := by
      refine (Submodule.finrank_le _).trans ?_
      simp
    have h3 := card_le_of_linearIndependent_largeSpec (fun i : b => (i : Module.Dual (ZMod p) G)) hli hδ X
      hX (fun i => hb i.2)
    have h4 : (Module.finrank (ZMod p) (G ⧸ LinearMap.ker Φ) : ℝ) ≤ Fintype.card b := by
      rw [h1]; exact_mod_cast h2
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [h3]
  · intro ξ hξ v hv
    have hmem : ξ ∈ Submodule.span (ZMod p) b := hspan ▸ Submodule.subset_span hξ
    have hsub : Submodule.span (ZMod p) b ≤ LinearMap.ker (Module.Dual.eval (ZMod p) G v) :=
      Submodule.span_le.2 fun i hi => by
        have := congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩
        have h5 : (Φ v) ⟨i, hi⟩ = i v := rfl
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        exact h5 ▸ this
    simpa using hsub hmem

end chang

end RestrictedAPInverse.AlmostPeriodic
