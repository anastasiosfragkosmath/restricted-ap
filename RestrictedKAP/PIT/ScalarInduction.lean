module

public import RestrictedKAP.PIT.External
public import Mathlib.Tactic.NormNum.Prime
public import RestrictedAP.Toolbox.GowersRecursion
public import RestrictedAP.Partition.Degree
public import RestrictedAP.Fourier.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Prime.Factorial
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.Ring.Associator

/-!
# Section 6 of [PIT26]: affine fitting and the scalar inverse induction

This file states, step by step, the proof of [PIT26, Proposition 1.2] given in Section 6
(lines 1202-1400 of `pit26.txt`), and assembles `norm_induction_of_steps`, whose conclusion is
identical to `norm_induction` (Induction.lean), from the stated steps.

Conventions.  `Δ_h f (x) = f(x + h) · conj f(x)` (`mderiv`), `Δ_{z₁} ⋯ Δ_{z_m} f` is `iterMDeriv`,
the additive derivative of a `𝔽_p`-valued function is `diffZ`, and the `m`-th top difference
`D^m Q (z) = Δ_{z₁} ⋯ Δ_{z_m} Q (0)` is `topDiff`. A multilinear form on `(Fin m → G)` is a
function `(Fin m → G) → ZMod p` satisfying `IsFormOn p Finset.univ`.

Everything with `sorry` is a faithful transcription of one step of the paper; the constants
`O_{p,s}(·)` are rendered as `∃ D, ∀ …` with `D` chosen before the finite vector spaces.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedKAP.PIT

open RestrictedAP

/-! ### Derivatives and top differences -/

section Derivatives

variable {G : Type*} [AddCommGroup G]

/-- The multiplicative derivative `Δ_h f (x) = f(x + h) · conj f(x)` ([PIT26, §1], line 46). -/
def mderiv (h : G) (f : G → ℂ) : G → ℂ := fun x => f (x + h) * conj (f x)

/-- The iterated derivative `Δ_{z₁} ⋯ Δ_{z_m} f` (`g_z` in [PIT26, §6.2]). -/
def iterMDeriv : (m : ℕ) → (Fin m → G) → (G → ℂ) → G → ℂ
  | 0, _, f => f
  | m + 1, z, f => iterMDeriv m (Fin.tail z) (mderiv (z 0) f)

/-- The additive derivative `x ↦ Q(x + h) - Q(x)` of a `𝔽_p`-valued function. -/
def diffZ {p : ℕ} (h : G) (Q : G → ZMod p) : G → ZMod p := fun x => Q (x + h) - Q x

/-- The iterated additive derivative `Δ_{z₁} ⋯ Δ_{z_m} Q`. -/
def iterDiffZ {p : ℕ} : (m : ℕ) → (Fin m → G) → (G → ZMod p) → G → ZMod p
  | 0, _, Q => Q
  | m + 1, z, Q => iterDiffZ m (Fin.tail z) (diffZ (z 0) Q)

/-- The `m`-th top difference `D^m Q (z) = Δ_{z₁} ⋯ Δ_{z_m} Q (0)`; for `Q` a polynomial of
degree at most `m` it is a symmetric `m`-linear form ([PIT26, §6.2], "`T_h` is the symmetric
`j`-th difference of `Q_h`"). -/
def topDiff (p : ℕ) {G : Type*} [AddCommGroup G] (m : ℕ) (Q : G → ZMod p) (z : Fin m → G) :
    ZMod p :=
  iterDiffZ m z Q 0

/-- `Q : 𝔽_pⁿ → 𝔽_p` is (the evaluation of) a polynomial of total degree at most `m`. -/
def IsPolyDeg (p : ℕ) [NeZero p] {n : ℕ} (m : ℕ) (Q : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ m ∧ ∀ x, MvPolynomial.eval x q = Q x

/-- Permuting the slots of a form on `Fin m → G`. -/
def permForm {p m : ℕ} (σ : Equiv.Perm (Fin m)) (P : (Fin m → G) → ZMod p) :
    (Fin m → G) → ZMod p := fun z => P (z ∘ σ)

/-- The symmetrization `(1/m!) ∑_σ P ∘ σ` of a form (`m < p`, so `m!` is a unit). -/
def symmForm (p m : ℕ) (P : (Fin m → G) → ZMod p) : (Fin m → G) → ZMod p :=
  fun z => ((m.factorial : ZMod p))⁻¹ * ∑ σ : Equiv.Perm (Fin m), permForm σ P z

/-- The diagonal `x ↦ P(x, …, x) / m!` of a form ("`S_h(x) = P(h)(x, …, x)/j!`", line 1357). -/
def diagForm (p m : ℕ) (P : (Fin m → G) → ZMod p) : G → ZMod p :=
  fun x => ((m.factorial : ZMod p))⁻¹ * P (fun _ => x)

end Derivatives

/-! ### The norm identity and the set of good derivatives -/

section NormIdentity

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma gowersCubeAvg_conj' (t : ℕ) (g : G → ℂ) :
    gowersCubeAvg t (fun x => conj (g x)) = conj (gowersCubeAvg t g) := by
  unfold gowersCubeAvg
  rw [map_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [map_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_conj]

lemma gowersNorm_conj' (t : ℕ) (g : G → ℂ) :
    gowersNorm t (fun x => conj (g x)) = gowersNorm t g := by
  unfold gowersNorm
  rw [gowersCubeAvg_conj', Complex.norm_conj]

/-- **Norm identity** ([PIT26, §1, line 50 and p.2]): for `s ≥ 2`,
`‖f‖_{U^s}^{2^s} = 𝔼_h ‖Δ_h f‖_{U^{s-1}}^{2^{s-1}}`. -/
theorem gowersNorm_pow_eq_expect_mderiv (s : ℕ) (hs : 2 ≤ s) (f : G → ℂ) :
    gowersNorm s f ^ (2 ^ s) = 𝔼 h : G, gowersNorm (s - 1) (mderiv h f) ^ (2 ^ (s - 1)) := by
  rw [gowersNorm_pow_eq_expect s hs f]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [← gowersNorm_conj' (s - 1) (fun x => f x * conj (f (x + h)))]
  congr 2
  funext x
  simp only [mderiv, map_mul, Complex.conj_conj]
  ring

open Classical in
/-- **Many good derivatives** ([PIT26, §6.2], line 1342: "By the norm recursion there is `H` of
density at least `δ^{2^s}/2` on which `‖Δ_h f‖_{U^{s-1}}^{2^{s-1}} ≥ δ^{2^s}/2`"). -/
theorem many_good_derivatives (s : ℕ) (hs : 2 ≤ s) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hfδ : δ ≤ gowersNorm s f) :
    ∃ H : Finset G, δ ^ (2 ^ s) / 2 ≤ (H.card : ℝ) / Fintype.card G ∧
      ∀ h ∈ H, δ ^ (2 ^ s) / 2 ≤ gowersNorm (s - 1) (mderiv h f) ^ (2 ^ (s - 1)) := by
  set D : ℝ := δ ^ (2 ^ s) with hD
  set a : G → ℝ := fun h => gowersNorm (s - 1) (mderiv h f) ^ (2 ^ (s - 1)) with ha
  have hsum : D ≤ 𝔼 h, a h := by
    rw [hD, ← gowersNorm_pow_eq_expect_mderiv s hs f]
    exact pow_le_pow_left₀ hδ.le hfδ _
  have ha1 : ∀ h, a h ≤ 1 := fun h => by
    have : gowersNorm (s - 1) (mderiv h f) ≤ 1 := by
      refine gowersNorm_le_of_norm_le (s - 1) (by omega) _ zero_le_one fun x => ?_
      simp only [mderiv, norm_mul, Complex.norm_conj]
      calc ‖f (x + h)‖ * ‖f x‖ ≤ 1 * 1 :=
            mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    have h0 : 0 ≤ gowersNorm (s - 1) (mderiv h f) := by
      have := (gowersCubeAvg_eq_ofReal (s - 1) (by omega) (mderiv h f)).1
      unfold gowersNorm
      exact Real.rpow_nonneg (norm_nonneg _) _
    exact pow_le_one₀ h0 this
  refine ⟨Finset.univ.filter fun h => D / 2 ≤ a h, ?_, fun h hh => (Finset.mem_filter.1 hh).2⟩
  have hD0 : 0 ≤ D := by positivity
  have hpt : ∀ h, a h ≤ (if D / 2 ≤ a h then (1 : ℝ) else 0) + D / 2 := fun h => by
    by_cases hc : D / 2 ≤ a h
    · simp only [hc, ↓reduceIte]; linarith [ha1 h]
    · simp only [hc, ↓reduceIte]; linarith [not_le.1 hc]
  have h1 : 𝔼 h, a h ≤ 𝔼 h : G, ((if D / 2 ≤ a h then (1 : ℝ) else 0) + D / 2) :=
    Finset.expect_le_expect fun h _ => hpt h
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at h1
  have h2 : 𝔼 h : G, (if D / 2 ≤ a h then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun h => D / 2 ≤ a h).card : ℝ) / Fintype.card G := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]
    simp
  rw [h2] at h1
  linarith

end NormIdentity


/-! ### Forms on `(Fin m → G)` and tables of forms -/

section Forms

variable {G : Type*} [AddCommGroup G]

/-- `P : (Fin m → G) → 𝔽_p` is an `m`-linear form. -/
abbrev IsMForm (p m : ℕ) (P : (Fin m → G) → ZMod p) : Prop :=
  RestrictedAPInverse.IsFormOn (G := fun _ : Fin m => G) p Finset.univ P

/-- The partition rank of a form on `(Fin m → G)`. -/
abbrev mrank (p m : ℕ) (P : (Fin m → G) → ZMod p) : ℕ :=
  prank (G := fun _ : Fin m => G) p P

/-- The defect `D_e T = T_a + T_b - T_c - T_d` of a table at the additive quadruple
`e = (a, b, c, d)`, `d = a + b - c` ([PIT26, Prop. 6.1]). -/
def defectForm {X : Type*} {p : ℕ} (T : G → X → ZMod p) (a b c : G) : X → ZMod p :=
  fun x => T a x + T b x - T c x - T (a + b - c) x

variable [Fintype G]

open Classical in
/-- The `(H^4)`-supported average of the bias of the defects, `𝔼_e 1_{H^4}(e) b(D_e T)` (real
part; the bias of a multilinear form is real and nonnegative), the average over additive
quadruples `e = (a, b, c, a + b - c)` having mass `|G|^{-3}` ([PIT26, §6.2], line 1352). -/
def quadBias (p : ℕ) {j : ℕ} {V : Fin j → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
    (H : Finset G) (T : G → (∀ i, V i) → ZMod p) : ℝ :=
  𝔼 a : G, 𝔼 b : G, 𝔼 c : G,
    if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
      (RestrictedAPInverse.bias p (defectForm T a b c)).re else 0

open Classical in
/-- The ambient density `|E|/|G|³` of the set `E` of additive quadruples in `H` whose defect has
partition rank at most `r` ([PIT26, Prop. 6.1]: "at least `θ|G|³` additive quadruples in `H`
have defect of partition rank at most `r`"). -/
def defectDensity (p : ℕ) {j : ℕ} {V : Fin j → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Fintype (V i)] (H : Finset G) (T : G → (∀ i, V i) → ZMod p) (r : ℕ) : ℝ :=
  𝔼 a : G, 𝔼 b : G, 𝔼 c : G,
    if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H ∧ prank p (defectForm T a b c) ≤ r then 1 else 0

end Forms

/-! ### §6.2, first part: phases `Q_h` for many derivatives -/

section Phases

/-- The exponent `K` of [PIT26, §6.2] (line 1346, "For example, …"):
`K = k + 2^j (log_p(1/c) + (C/2^{s-1}) (log_p 2 + 2^s log_p(1/δ)))`, `k = 1 + log_p(1/δ)`,
`j = s - 2`. -/
def rowExponent (p s : ℕ) (c C δ : ℝ) : ℝ :=
  (1 + Real.logb p (1 / δ)) +
    2 ^ (s - 2) * (Real.logb p (1 / c) +
      C / 2 ^ (s - 1) * (Real.logb p 2 + 2 ^ s * Real.logb p (1 / δ)))

section Mono
variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma sq_expect_le_expect_sq (a : G → ℝ) [Nonempty G] : (𝔼 x, a x) ^ 2 ≤ 𝔼 x, a x ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G)) (f := a)
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ, div_pow,
    div_le_div_iff₀ (by positivity) hN]
  rw [Finset.card_univ] at h
  nlinarith [h]

lemma gowersNorm_one_eq' (f : G → ℂ) : gowersNorm 1 f = ‖𝔼 x, f x‖ := by
  obtain ⟨h0, h1⟩ := gowersCubeAvg_eq_ofReal 1 le_rfl f
  have h2 := gowersCubeAvg_succ 0 f
  rw [h1] at h2
  have hc : ∀ (h : Fin 0 → G) (x : G), cubeProd 0 f h x = f x := fun h x => by
    simp [cubeProd]
  simp only [hc] at h2
  have h3 : gowersNorm 1 f ^ 2 = ‖𝔼 x, f x‖ ^ 2 := by
    have := Complex.ofReal_injective h2
    simpa using this
  exact (pow_left_inj₀ h0 (norm_nonneg _) (by norm_num)).1 h3

end Mono

section Mono2
variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma gowersNorm_nonneg_of_pos (t : ℕ) (ht : 1 ≤ t) (f : G → ℂ) : 0 ≤ gowersNorm t f :=
  (gowersCubeAvg_eq_ofReal t ht f).1

lemma gowersNorm_mono (t : ℕ) (ht : 1 ≤ t) : ∀ f : G → ℂ, gowersNorm t f ≤ gowersNorm (t + 1) f := by
  classical
  induction t, ht using Nat.le_induction with
  | base =>
    intro f
    have h2 := gowersNorm_pow_eq_expect_mderiv 2 le_rfl f
    simp only [show (2 : ℕ) - 1 = 1 from rfl, gowersNorm_one_eq'] at h2
    have hne : Nonempty G := ⟨0⟩
    set a : G → ℂ := fun h => 𝔼 x, mderiv h f x with ha
    have hsum : 𝔼 h, a h = ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [ha, mderiv]
      rw [Finset.expect_comm]
      have : ∀ x : G, 𝔼 h : G, f (x + h) * conj (f x) = (𝔼 y, f y) * conj (f x) := by
        intro x
        rw [← Finset.expect_mul]
        congr 1
        exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      simp only [this]
      rw [← Finset.mul_expect, ← map_expect, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 h, ‖a h‖ := by
      have := RCLike.norm_expect_le (K := ℂ) (f := a) (s := Finset.univ)
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
      exact this
    have h3 : (‖𝔼 x, f x‖ ^ 2) ^ 2 ≤ 𝔼 h, ‖a h‖ ^ 2 :=
      (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (sq_expect_le_expect_sq (fun h => ‖a h‖))
    rw [gowersNorm_one_eq']
    have h4 : (‖𝔼 x, f x‖) ^ 4 ≤ gowersNorm 2 f ^ 4 := by
      have : gowersNorm 2 f ^ (2 ^ 2) = 𝔼 h, ‖a h‖ ^ 2 := h2
      calc ‖𝔼 x, f x‖ ^ 4 = (‖𝔼 x, f x‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := h3
        _ = gowersNorm 2 f ^ 4 := by rw [← this]; norm_num
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (gowersNorm_nonneg_of_pos 2 (by norm_num) f)
      (by norm_num)).1 h4
  | succ t ht ih =>
    intro f
    have R1 := gowersNorm_pow_eq_expect_mderiv (t + 1) (by omega) f
    have R2 := gowersNorm_pow_eq_expect_mderiv (t + 1 + 1) (by omega) f
    simp only [Nat.add_sub_cancel] at R1 R2
    have hne : Nonempty G := ⟨0⟩
    have hmain : gowersNorm (t + 1) f ^ (2 ^ (t + 2)) ≤ gowersNorm (t + 1 + 1) f ^ (2 ^ (t + 2)) := by
      have e1 : gowersNorm (t + 1) f ^ (2 ^ (t + 2)) = (gowersNorm (t + 1) f ^ (2 ^ (t + 1))) ^ 2 := by
        rw [← pow_mul]; rfl
      have e2 : 𝔼 h : G, gowersNorm t (mderiv h f) ^ (2 ^ (t + 1)) =
          𝔼 h : G, (gowersNorm t (mderiv h f) ^ (2 ^ t)) ^ 2 := by
        refine Finset.expect_congr rfl fun h _ => ?_
        rw [← pow_mul]; rfl
      rw [e1, R1]
      calc (𝔼 h : G, gowersNorm t (mderiv h f) ^ 2 ^ t) ^ 2
          ≤ 𝔼 h : G, (gowersNorm t (mderiv h f) ^ (2 ^ t)) ^ 2 :=
            sq_expect_le_expect_sq (fun h => gowersNorm t (mderiv h f) ^ 2 ^ t)
        _ = 𝔼 h : G, gowersNorm t (mderiv h f) ^ (2 ^ (t + 1)) := e2.symm
        _ ≤ 𝔼 h : G, gowersNorm (t + 1) (mderiv h f) ^ (2 ^ (t + 1)) :=
            Finset.expect_le_expect fun h _ => pow_le_pow_left₀
              (gowersNorm_nonneg_of_pos t ht _) (ih _) _
        _ = gowersNorm (t + 1 + 1) f ^ (2 ^ (t + 2)) := by rw [R2]
    exact (pow_le_pow_iff_left₀ (gowersNorm_nonneg_of_pos _ (by omega) f)
      (gowersNorm_nonneg_of_pos _ (by omega) f) (by positivity)).1 hmain

lemma norm_expect_le_gowersNorm (t : ℕ) (ht : 1 ≤ t) (f : G → ℂ) : ‖𝔼 x, f x‖ ≤ gowersNorm t f := by
  rw [← gowersNorm_one_eq']
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih => exact ih.trans (gowersNorm_mono t ht f)

end Mono2

lemma phase_exponent (p : ℕ) [Fact p.Prime] (j : ℕ) {c C δ δ' g : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ' : 0 < δ')
    (hD : δ' ^ (2 ^ (j + 1)) = δ ^ (2 ^ (j + 2)) / 2) (hg : c * δ' ^ C ≤ g) :
    (p : ℝ) ^ (-rowExponent p (j + 2) c C δ) ≤ g ^ (2 ^ j) := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set a := Real.logb p (1 / c) with ha
  set L := Real.logb p (1 / δ) with hL
  set l2 := Real.logb p 2 with hl2
  have hL0 : 0 ≤ L := Real.logb_nonneg hp1 (by rw [le_div_iff₀ hδ]; linarith)
  have hcp : c = (p : ℝ) ^ (-a) := by
    rw [Real.rpow_neg hp0.le, ha, Real.rpow_logb hp0 hp1.ne' (by positivity), one_div, inv_inv]
  have hδp : δ = (p : ℝ) ^ (-L) := by
    rw [Real.rpow_neg hp0.le, hL, Real.rpow_logb hp0 hp1.ne' (by positivity), one_div, inv_inv]
  have h2p : (1 : ℝ) / 2 = (p : ℝ) ^ (-l2) := by
    rw [Real.rpow_neg hp0.le, hl2, Real.rpow_logb hp0 hp1.ne' (by norm_num)]; simp
  have hdelta_pow : δ ^ (2 ^ (j + 2)) / 2 = (p : ℝ) ^ (-((2 : ℝ) ^ (j + 2) * L + l2)) := by
    rw [div_eq_mul_one_div, h2p, hδp, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      ← Real.rpow_add hp0]
    congr 1
    push_cast
    ring
  have hgnn : 0 ≤ c * δ' ^ C := by positivity
  have h1 : (c * δ' ^ C) ^ (2 ^ j) ≤ g ^ (2 ^ j) := pow_le_pow_left₀ hgnn hg _
  refine le_trans ?_ h1
  have h3 : (δ' ^ C) ^ (2 ^ j) = (δ' ^ (2 ^ (j + 1))) ^ (C / 2) := by
    rw [← Real.rpow_natCast (δ' ^ C) (2 ^ j), ← Real.rpow_mul hδ'.le,
      ← Real.rpow_natCast δ' (2 ^ (j + 1)), ← Real.rpow_mul hδ'.le]
    congr 1
    push_cast
    ring
  have hcpow : c ^ (2 ^ j) = (p : ℝ) ^ (-(a * ((2 ^ j : ℕ) : ℝ))) := by
    calc c ^ (2 ^ j) = ((p : ℝ) ^ (-a)) ^ (2 ^ j) := by rw [← hcp]
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        congr 1; ring
  have hDp : (δ ^ (2 ^ (j + 2)) / 2) ^ (C / 2) =
      (p : ℝ) ^ (-((2 ^ (j + 2) * L + l2) * (C / 2))) := by
    rw [hdelta_pow, ← Real.rpow_mul hp0.le]
    congr 1; ring
  rw [mul_pow, h3, hD, hcpow, hDp, ← Real.rpow_add hp0]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  unfold rowExponent
  have e1 : j + 2 - 2 = j := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  rw [e1, e2, ← ha, ← hL, ← hl2]
  have hpow : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hpow2 : (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j := by ring
  rw [hpow, hpow2]
  have hP : (0 : ℝ) < 2 ^ j := by positivity
  have key : (2 : ℝ) ^ j * (C / (2 * 2 ^ j) * (l2 + 4 * 2 ^ j * L)) = C / 2 * (l2 + 4 * 2 ^ j * L) := by
    field_simp
  push_cast
  have : -((1 + L) + 2 ^ j * (a + C / (2 * 2 ^ j) * (l2 + 4 * 2 ^ j * L))) ≤
      -(a * 2 ^ j) + -((4 * 2 ^ j * L + l2) * (C / 2)) := by
    rw [mul_add, key]
    nlinarith
  exact this

/-- **Choice of phases** ([PIT26, §6.2], lines 1341-1352). Let `s ≥ 4`, assume Theorem 1.1 at
order `s - 1` with `0 < c ≤ 1`, `C ≥ 0`, and `‖f‖_{U^s} ≥ δ`. Then there are a set `H` of density
at least `δ^{2^s}/2` and classical polynomials `Q_h` of degree at most `j = s - 2` such that for
every `h ∈ H`, `‖Δ_h f · e_p(-Q_h)‖_{U^j}^{2^j} ≥ p^{-K}`.
(The paper uses `‖Δ_h f‖_{U^{s-1}}^{2^{s-1}} ≥ δ^{2^s}/2`, `InverseHolds` at `s-1` with the
resulting `δ' = (δ^{2^s}/2)^{1/2^{s-1}}`, and `‖u‖_{U^j} ≥ |𝔼 u|`.) -/
theorem phases_for_derivatives (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s)
    {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C) (hprev : InverseHolds p (s - 1) c C)
    {n : ℕ} (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hfδ : δ ≤ gowersNorm s f) :
    ∃ (H : Finset (Fin n → ZMod p)) (Q : (Fin n → ZMod p) → MvPolynomial (Fin n) (ZMod p)),
      δ ^ (2 ^ s) / 2 ≤ (H.card : ℝ) / Fintype.card (Fin n → ZMod p) ∧
      (∀ h, (Q h).totalDegree ≤ s - 2) ∧
      ∀ h ∈ H, (p : ℝ) ^ (-rowExponent p s c C δ) ≤
        gowersNorm (s - 2) (fun x => mderiv h f x * ep p (-MvPolynomial.eval x (Q h))) ^
          (2 ^ (s - 2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
  have e1 : j + 2 - 2 = j := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  have hj : 1 ≤ j := by omega
  obtain ⟨H, hHd, hHg⟩ := many_good_derivatives (j + 2) (by omega) f hf δ hδ hfδ
  simp only [e2] at hHg
  have hprev' : InverseHolds p (j + 1) c C := by rw [e2] at hprev; exact hprev
  have hD0 : 0 < δ ^ (2 ^ (j + 2)) / 2 := by positivity
  have hD1 : δ ^ (2 ^ (j + 2)) / 2 ≤ 1 := by
    have := pow_le_one₀ hδ.le hδ1 (n := 2 ^ (j + 2))
    linarith
  have key : ∀ h : Fin n → ZMod p, ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ j ∧
      (h ∈ H → (p : ℝ) ^ (-rowExponent p (j + 2) c C δ) ≤
        gowersNorm j (fun x => mderiv h f x * ep p (-MvPolynomial.eval x P)) ^ (2 ^ j)) := by
    intro h
    by_cases hh : h ∈ H
    · set D : ℝ := δ ^ (2 ^ (j + 2)) / 2 with hD
      set δ' : ℝ := D ^ ((((2 ^ (j + 1) : ℕ)) : ℝ)⁻¹) with hδ'
      have hN : (2 ^ (j + 1) : ℕ) ≠ 0 := by positivity
      have hδ'pow : δ' ^ (2 ^ (j + 1)) = D := Real.rpow_inv_natCast_pow hD0.le hN
      have hδ'0 : 0 < δ' := Real.rpow_pos_of_pos hD0 _
      have hδ'1 : δ' ≤ 1 := by
        by_contra hcon
        have := one_lt_pow₀ (not_le.1 hcon) hN
        rw [hδ'pow] at this
        linarith
      have hbound : ∀ x, ‖mderiv h f x‖ ≤ 1 := fun x => by
        simp only [mderiv, norm_mul, Complex.norm_conj]
        calc ‖f (x + h)‖ * ‖f x‖ ≤ 1 * 1 :=
              mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
          _ = 1 := by ring
      have hg0 : 0 ≤ gowersNorm (j + 1) (mderiv h f) :=
        gowersNorm_nonneg_of_pos _ (by omega) _
      have hδ'le : δ' ≤ gowersNorm (j + 1) (mderiv h f) := by
        refine (pow_le_pow_iff_left₀ hδ'0.le hg0 hN).1 ?_
        rw [hδ'pow]
        exact hHg h hh
      obtain ⟨P, hPdeg, hPb⟩ := hprev' n (mderiv h f) hbound δ' hδ'0 hδ'1 hδ'le
      refine ⟨P, by simpa using hPdeg, fun _ => ?_⟩
      exact phase_exponent p j hc hC hδ hδ1 hδ'0 (by rw [hδ'pow]) (hPb.trans
        (norm_expect_le_gowersNorm j hj _))
    · exact ⟨0, by simp, fun h' => absurd h' hh⟩
  choose Q hQdeg hQb using key
  exact ⟨H, Q, hHd, fun h => by simpa [e1] using hQdeg h, fun h hh => by simpa [e1] using hQb h hh⟩

open MvPolynomial in
theorem eval_bind₁_aff {n p : ℕ} (a x : Fin n → ZMod p) (q : MvPolynomial (Fin n) (ZMod p)) :
    eval x (aeval (fun i => (C (a i) + X i : MvPolynomial (Fin n) (ZMod p))) q) = eval (fun i => a i + x i) q := by
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  have : ((aeval x : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] ZMod p)).comp
      (aeval (fun i => (C (a i) + X i : MvPolynomial (Fin n) (ZMod p)))) =
      aeval (fun i => a i + x i) := by
    ext i; simp
  exact congrArg (fun φ => φ q) this

open MvPolynomial in
theorem translate_low {n p : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) (m : ℕ) (q : MvPolynomial (Fin n) (ZMod p))
    (hq : q.totalDegree ≤ m + 1) :
    (aeval (fun i => (C (a i) + X i : MvPolynomial (Fin n) (ZMod p))) q - q).totalDegree ≤ m := by
  classical
  set f : Fin n → MvPolynomial (Fin n) (ZMod p) := fun i => C (a i) + X i with hf
  have hclose : ∀ i, RestrictedAP.Partition.Close 1 (f i) (X i) := by
    intro i
    refine ⟨?_, ?_, Or.inr ?_⟩
    · exact le_trans (totalDegree_add _ _) (max_le (by simp) (totalDegree_X _).le)
    · exact (totalDegree_X _).le
    · rw [hf]; simp only [add_sub_cancel_right, totalDegree_C]; exact one_pos
  have hP' : aeval f q = ∑ m ∈ q.support, C (q.coeff m) * ∏ i ∈ m.support, f i ^ m i := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [aeval_monomial]; simp [Finsupp.prod]
  have hP0 : q = ∑ m ∈ q.support, C (q.coeff m) * ∏ i ∈ m.support, (X i : MvPolynomial (Fin n) (ZMod p)) ^ m i := by
    conv_lhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq]; rfl
  have key : aeval f q - q = ∑ m ∈ q.support, (C (q.coeff m) * (∏ i ∈ m.support, f i ^ m i -
      ∏ i ∈ m.support, (X i : MvPolynomial (Fin n) (ZMod p)) ^ m i)) := by
    rw [Finset.sum_congr rfl fun m _ => mul_sub _ _ _, Finset.sum_sub_distrib, ← hP', ← hP0]
  rw [key]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun μ hμ => ?_)
  have hmd : μ.degree ≤ m + 1 := le_trans (le_totalDegree hμ) hq
  have hcl : RestrictedAP.Partition.Close μ.degree (∏ i ∈ μ.support, f i ^ μ i)
      (∏ i ∈ μ.support, (X i : MvPolynomial (Fin n) (ZMod p)) ^ μ i) := by
    have := RestrictedAP.Partition.Close.prod μ.support (fun i => μ i * 1) (fun i => f i ^ μ i)
      (fun i => (X i : MvPolynomial (Fin n) (ZMod p)) ^ μ i)
      (fun i _ => (hclose i).pow (μ i))
    simpa [Finsupp.degree_apply] using this
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  rcases hcl.2.2 with h | h
  · rw [h]; simp
  · omega

section TopDiffAux
variable {G : Type*} [AddCommGroup G] {p : ℕ}

lemma iterDiffZ_add (m : ℕ) (z : Fin m → G) (A B : G → ZMod p) (x : G) :
    iterDiffZ m z (fun y => A y + B y) x = iterDiffZ m z A x + iterDiffZ m z B x := by
  induction m generalizing A B x with
  | zero => rfl
  | succ m ih =>
    simp only [iterDiffZ]
    have : diffZ (z 0) (fun y => A y + B y) = fun y => diffZ (z 0) A y + diffZ (z 0) B y := by
      funext y; simp only [diffZ]; ring
    rw [this]
    exact ih _ _ _ _

lemma iterDiffZ_translate (m : ℕ) (z : Fin m → G) (R : G → ZMod p) (a x : G) :
    iterDiffZ m z (fun y => R (y + a)) x = iterDiffZ m z R (x + a) := by
  induction m generalizing R x with
  | zero => rfl
  | succ m ih =>
    simp only [iterDiffZ]
    have : diffZ (z 0) (fun y => R (y + a)) = fun y => diffZ (z 0) R (y + a) := by
      funext y; simp only [diffZ]; rw [add_right_comm]
    rw [this]
    exact ih _ _ _

lemma diffZ_add_left (a b : G) (Q : G → ZMod p) :
    diffZ (a + b) Q = fun y => diffZ b Q (y + a) + diffZ a Q y := by
  funext y; simp only [diffZ]; rw [show y + (a + b) = y + a + b by ac_rfl]; ring

lemma diffZ_comm (a b : G) (Q : G → ZMod p) : diffZ a (diffZ b Q) = diffZ b (diffZ a Q) := by
  funext y; simp only [diffZ]
  rw [show y + a + b = y + b + a by ac_rfl]; ring

end TopDiffAux

section PolyAux
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma isPolyDeg_diffZ (m : ℕ) (h : Fin n → ZMod p) (Q : (Fin n → ZMod p) → ZMod p)
    (hQ : IsPolyDeg p (m + 1) Q) : IsPolyDeg p m (diffZ h Q) := by
  obtain ⟨q, hq, hqe⟩ := hQ
  refine ⟨MvPolynomial.aeval (fun i => (MvPolynomial.C (h i) + MvPolynomial.X i :
      MvPolynomial (Fin n) (ZMod p))) q - q, translate_low h m q hq, fun x => ?_⟩
  rw [map_sub, eval_bind₁_aff]
  simp only [diffZ, ← hqe]
  rw [show (fun i => h i + x i) = x + h by funext i; simp [add_comm]]

lemma isPolyDeg_zero_const (Q : (Fin n → ZMod p) → ZMod p) (hQ : IsPolyDeg p 0 Q) (x y : Fin n → ZMod p) :
    Q x = Q y := by
  obtain ⟨q, hq, hqe⟩ := hQ
  have h0 : q.totalDegree = 0 := Nat.le_zero.1 hq
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  rw [← hqe, ← hqe, h0]; simp

lemma iterDiffZ_const (m : ℕ) (z : Fin m → (Fin n → ZMod p)) (Q : (Fin n → ZMod p) → ZMod p)
    (hQ : IsPolyDeg p m Q) (x y : Fin n → ZMod p) : iterDiffZ m z Q x = iterDiffZ m z Q y := by
  induction m generalizing Q with
  | zero => exact isPolyDeg_zero_const Q hQ x y
  | succ m ih => exact ih (Fin.tail z) _ (isPolyDeg_diffZ m _ Q hQ)

end PolyAux

section TopDiffMain
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma topDiff_succ (m : ℕ) (Q : (Fin n → ZMod p) → ZMod p) (z : Fin (m + 1) → (Fin n → ZMod p)) :
    topDiff p (m + 1) Q z = topDiff p m (diffZ (z 0) Q) (Fin.tail z) := rfl

lemma topDiff_form (m : ℕ) : ∀ Q : (Fin n → ZMod p) → ZMod p, IsPolyDeg p m Q →
    IsMForm p m (topDiff p m Q) := by
  induction m with
  | zero =>
    intro Q _
    refine ⟨fun x y _ => rfl, fun i => i.elim0⟩
  | succ m ih =>
    intro Q hQ
    refine ⟨fun x y hxy => ?_, fun i _ z a b => ?_⟩
    · have : x = y := funext fun i => hxy i (Finset.mem_univ _)
      rw [this]
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp only [topDiff_succ, Function.update_self, Fin.tail_update_zero]
        rw [diffZ_add_left]
        have hb := isPolyDeg_diffZ m b Q hQ
        simp only [topDiff]
        rw [iterDiffZ_add, iterDiffZ_translate, zero_add,
          iterDiffZ_const m _ _ hb a 0]
        ring
      · simp only [topDiff_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm,
          Fin.tail_update_succ]
        exact (ih _ (isPolyDeg_diffZ m (z 0) Q hQ)).2 k (Finset.mem_univ _) (Fin.tail z) a b

lemma topDiff_adj (m : ℕ) : ∀ Q : (Fin n → ZMod p) → ZMod p, IsPolyDeg p (m + 1) Q →
    ∀ (i : Fin m) (z : Fin (m + 1) → (Fin n → ZMod p)),
      topDiff p (m + 1) Q (z ∘ Equiv.swap i.castSucc i.succ) = topDiff p (m + 1) Q z := by
  induction m with
  | zero => intro Q _ i; exact i.elim0
  | succ m ih =>
    intro Q hQ i z
    refine Fin.cases ?_ (fun k => ?_) i
    · -- swap 0 1
      have h0 : (z ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ 0)) 0 = z 1 := by
        simp [Equiv.swap_apply_left]
      have h1 : (z ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ 0)) 1 = z 0 := by
        simp [Equiv.swap_apply_right]
      have h2 : ∀ j : Fin m, (z ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ 0))
          j.succ.succ = z j.succ.succ := by
        intro j
        simp only [Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]
      have hk : ∀ w : Fin (m + 2) → (Fin n → ZMod p), topDiff p (m + 2) Q w =
          topDiff p m (diffZ (w 1) (diffZ (w 0) Q)) (fun j => w j.succ.succ) := by
        intro w; rfl
      rw [hk, hk, h0, h1, diffZ_comm]
      congr 1
    · simp only [topDiff_succ]
      have h0 : (z ∘ Equiv.swap (Fin.castSucc k.succ) (Fin.succ k.succ)) 0 = z 0 := by
        simp only [Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]
      have h1 : Fin.tail (z ∘ Equiv.swap (Fin.castSucc k.succ) (Fin.succ k.succ)) =
          Fin.tail z ∘ Equiv.swap (Fin.castSucc k) (Fin.succ k) := by
        funext j
        simp only [Fin.tail, Function.comp]
        congr 1
        by_cases hj : j = k.castSucc
        · subst hj; simp [Equiv.swap_apply_left]
        · by_cases hj' : j = k.succ
          · subst hj'; simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hj hj']
            rw [Equiv.swap_apply_of_ne_of_ne]
            · intro h
              apply hj
              apply Fin.succ_injective
              simpa using h
            · intro h
              apply hj'
              apply Fin.succ_injective
              simpa using h
      rw [h0, h1]
      exact ih (diffZ (z 0) Q) (isPolyDeg_diffZ (m + 1) (z 0) Q hQ) k (Fin.tail z)

end TopDiffMain

/-- **Top differences of polynomial phases** ([PIT26, §6.2], line 1347: "Let `T_h` be the
symmetric `j`-th difference of `Q_h`"). For a polynomial `Q` of degree at most `m`, `D^m Q` is a
symmetric `m`-linear form (and `Δ_{z₁}⋯Δ_{z_m} Q (x)` does not depend on `x`). -/
theorem topDiff_isForm_symm (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (Q : (Fin n → ZMod p) → ZMod p) (hQ : IsPolyDeg p m Q) :
    IsMForm p m (topDiff p m Q) ∧ ∀ (σ : Equiv.Perm (Fin m)) z,
      topDiff p m Q (z ∘ σ) = topDiff p m Q z := by
  refine ⟨topDiff_form m Q hQ, ?_⟩
  cases m with
  | zero => intro σ z; rfl
  | succ m =>
    have hmem : ∀ σ : Equiv.Perm (Fin (m + 1)), σ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      intro σ
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    intro σ
    have hσ := hmem σ
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro z
      exact topDiff_adj m Q hQ i z
    | one => intro z; rfl
    | mul x y _ _ hx hy =>
      intro z
      have : z ∘ ⇑(x * y) = (z ∘ x) ∘ y := rfl
      rw [this, hy, hx]

section RowNorm
variable {G : Type*} [AddCommGroup G]

lemma conj_iterate_involutive (k : ℕ) (a : ℂ) :
    (starRingEnd ℂ)^[k] ((starRingEnd ℂ)^[k] a) = a := by
  rw [← Function.iterate_add_apply, ← two_mul, Function.iterate_mul]
  have : (starRingEnd ℂ)^[2] = id := by funext b; simp
  rw [this, Function.iterate_id]; rfl

lemma conj_iterate_ofReal (k : ℕ) (r : ℝ) : (starRingEnd ℂ)^[k] (r : ℂ) = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Complex.conj_ofReal]

lemma conj_iterate_expect [Fintype G] (k : ℕ) (f : G → ℂ) :
    (starRingEnd ℂ)^[k] (𝔼 x, f x) = 𝔼 x, (starRingEnd ℂ)^[k] (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_expect]
    exact Finset.expect_congr rfl fun x _ => (Function.iterate_succ_apply' _ _ _).symm

lemma cubeProd_conj (t : ℕ) (g : G → ℂ) (h : Fin t → G) (x : G) :
    cubeProd t (fun y => conj (g y)) h x = conj (cubeProd t g h x) := by
  unfold cubeProd
  rw [map_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_conj]

lemma cubeProd_eq_iterMDeriv (m : ℕ) : ∀ (z : Fin m → G) (f : G → ℂ) (x : G),
    cubeProd m f z x = (starRingEnd ℂ)^[m] (iterMDeriv m z f x) := by
  induction m with
  | zero => intro z f x; simp [cubeProd, iterMDeriv]
  | succ m ih =>
    intro z f x
    have hz : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    conv_lhs => rw [hz]
    rw [← cubeProd_mul_conj_shift]
    have e : (fun y => f y * conj (f (y + z 0))) = fun y => conj (mderiv (z 0) f y) := by
      funext y
      simp [mderiv, mul_comm]
    rw [e, cubeProd_conj, ih, Function.iterate_succ_apply']
    rfl

lemma iterMDeriv_mul_ep {p : ℕ} [Fact p.Prime] (m : ℕ) : ∀ (z : Fin m → G) (g : G → ℂ)
    (Q : G → ZMod p) (x : G),
    iterMDeriv m z (fun y => g y * ep p (-Q y)) x =
      iterMDeriv m z g x * ep p (-(iterDiffZ m z Q x)) := by
  induction m with
  | zero => intro z g Q x; rfl
  | succ m ih =>
    intro z g Q x
    have : mderiv (z 0) (fun y => g y * ep p (-Q y)) =
        fun y => mderiv (z 0) g y * ep p (-(diffZ (z 0) Q y)) := by
      funext y
      simp only [mderiv, diffZ, map_mul, conj_ep, neg_neg]
      have : ep p (-(Q (y + z 0) - Q y)) = ep p (-Q (y + z 0)) * ep p (Q y) := by
        rw [← ep_add]; congr 1; ring
      rw [this]; ring
    show iterMDeriv m (Fin.tail z) (mderiv (z 0) (fun y => g y * ep p (-Q y))) x = _
    rw [this, ih]
    rfl

end RowNorm

/-- **Expanding the row norm** ([PIT26, §6.2], line 1348: "Expanding the indicated row norm
gives …"). For `Q` of degree at most `m ≥ 1`,
`‖g · e_p(-Q)‖_{U^m}^{2^m} = 𝔼_{z,x} Δ_{z₁}⋯Δ_{z_m} g (x) · e_p(-D^m Q(z))`
(with `g = Δ_h f` this is `𝔼_{z,x} Δ_h g_z(x) e_p(-T_h(z))`). -/
theorem rowNorm_pow_eq_expect_topDiff (p : ℕ) [Fact p.Prime] {n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (g : (Fin n → ZMod p) → ℂ) (Q : (Fin n → ZMod p) → ZMod p) (hQ : IsPolyDeg p m Q) :
    ((gowersNorm m (fun x => g x * ep p (-Q x)) ^ (2 ^ m) : ℝ) : ℂ) =
      𝔼 z : Fin m → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        iterMDeriv m z g x * ep p (-topDiff p m Q z) := by
  have h1 := (gowersCubeAvg_eq_ofReal m hm (fun x => g x * ep p (-Q x))).2
  have h2 : (𝔼 z : Fin m → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        iterMDeriv m z g x * ep p (-topDiff p m Q z)) =
      𝔼 z : Fin m → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        iterMDeriv m z (fun x => g x * ep p (-Q x)) x := by
    refine Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun x _ => ?_
    rw [iterMDeriv_mul_ep, iterDiffZ_const m z Q hQ x 0]
    rfl
  have h3 : gowersCubeAvg m (fun x => g x * ep p (-Q x)) = (starRingEnd ℂ)^[m]
      (𝔼 z : Fin m → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        iterMDeriv m z (fun x => g x * ep p (-Q x)) x) := by
    rw [gowersCubeAvg_eq_expect_cubeProd, Finset.expect_comm, conj_iterate_expect]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [conj_iterate_expect]
    exact Finset.expect_congr rfl fun x _ => cubeProd_eq_iterMDeriv m z _ x
  rw [h2]
  rw [h1] at h3
  have := congrArg (starRingEnd ℂ)^[m] h3
  rw [conj_iterate_involutive, conj_iterate_ofReal] at this
  exact this

end Phases

/-! ### §6.2, second part: Cauchy–Schwarz and many additive quadruples -/

section Quadruples





end Quadruples

/-! ### §6.1: Proposition 6.1, fitting an affine tensor field -/

section AffineFit

/- **[PIT26, Proposition 6.1] (Fitting an affine tensor field)** (lines 1204-1211).
Let `2 ≤ j < p`, `p ≥ 5`, `V₁, …, V_j, G` finite `𝔽_p`-spaces, `H ⊆ G`, and `(T_h)_{h∈H}` an
arbitrary table of `j`-linear forms. Let `0 < θ ≤ 1`, `r ≥ 0`, and suppose at least `θ|G|³`
additive quadruples in `H` have defect of partition rank at most `r`. Put
`B = 1 + r + log_p(1/θ)`. There are an affine map `P : G → ⨂ᵢ Vᵢ*` (here: a family of
`j`-linear forms with `P(a+b) + P(0) = P(a) + P(b)`) and `H' ⊆ H` such that
`|H'|/|G| ≥ p^{-C_{p,j} B}` and `pr(T_h - P(h)) ≤ C_{p,j} B` for `h ∈ H'`.
(The constant `C_{p,j}` is independent of the spaces. The proof, lines 1212-1303, uses Chen–Ye,
graph PFR, matrix stability, and Propositions 5.1 and Theorem 1.3 of Sections 3-5.)
Stated and proved as `AffineSteps.affine_fit_final` in `AffineFitFinal.lean`. -/

end AffineFit

section DiagAux
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- The Mathlib multilinear map underlying an `m`-linear form over `𝔽_p`. -/
def mlinOf [DecidableEq (Fin m)] {G : Type*} [AddCommGroup G] [Module (ZMod p) G] (P : (Fin m → G) → ZMod p)
    (hP : IsMForm p m P) : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin m => G) (ZMod p) where
  toFun := P
  map_update_add' := fun z i a b => by
    have := hP.2 i (Finset.mem_univ _) z a b
    convert this
  map_update_smul' := fun z i c a => by
    let f : G →+ ZMod p := AddMonoidHom.mk' (fun a => P (Function.update z i a)) (fun a b => by
      have := hP.2 i (Finset.mem_univ _) z a b
      convert this)
    have := (f.toZModLinearMap p).map_smul c a
    exact this

lemma mlinOf_apply [DecidableEq (Fin m)] {G : Type*} [AddCommGroup G] [Module (ZMod p) G] (P : (Fin m → G) → ZMod p)
    (hP : IsMForm p m P) (z : Fin m → G) : mlinOf P hP z = P z := rfl

theorem diagForm_isPolyDeg' {n : ℕ}     (P : (Fin m → (Fin n → ZMod p)) → ZMod p) (hP : IsMForm p m P) :
    IsPolyDeg p m (diagForm p m P) := by
  refine ⟨MvPolynomial.C ((m.factorial : ZMod p)⁻¹) *
    ∑ r : Fin m → Fin n, MvPolynomial.C (P (fun k => Pi.single (r k) 1)) *
      ∏ k, MvPolynomial.X (r k), ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ k, (MvPolynomial.X (r k) : MvPolynomial (Fin n) (ZMod p)).totalDegree
        ≤ ∑ _k : Fin m, 1 := Finset.sum_le_sum fun k _ => (MvPolynomial.totalDegree_X _).le
      _ = m := by simp
  · simp only [diagForm, map_mul, map_sum, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    congr 1
    have hx : (fun _ : Fin m => x) = fun _ => ∑ j, x j • (Pi.single j (1 : ZMod p) : Fin n → ZMod p) := by
      funext _
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← mlinOf_apply P hP, hx]
    rw [MultilinearMap.map_sum (f := mlinOf P hP) (g := fun (_ : Fin m) j => x j • (Pi.single j (1 : ZMod p) : Fin n → ZMod p))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp [mlinOf_apply, mul_comm]
end DiagAux

section Cube
variable {G : Type*} [AddCommGroup G] {p : ℕ}

/-- sign of a vertex of the cube -/
def cubeSign {m : ℕ} (ε : Fin m → Bool) : ZMod p := ∏ i, (if ε i then (1 : ZMod p) else -1)

lemma iterDiffZ_cube (m : ℕ) : ∀ (z : Fin m → G) (Q : G → ZMod p) (x : G),
    iterDiffZ m z Q x = ∑ ε : Fin m → Bool, cubeSign ε * Q (x + ∑ i, if ε i then z i else 0) := by
  induction m with
  | zero =>
    intro z Q x
    simp [iterDiffZ, cubeSign]
  | succ m ih =>
    intro z Q x
    simp only [iterDiffZ]
    rw [ih]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [Fin.consEquiv_apply, cubeSign, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, diffZ, ite_true, Bool.false_eq_true, ite_false, zero_add, Fin.tail]
    rw [show x + (z 0 + ∑ i : Fin m, if ε i = true then z i.succ else 0) =
      (x + ∑ i : Fin m, if ε i = true then z i.succ else 0) + z 0 by abel]
    ring

end Cube

section Polar
variable {p : ℕ} [Fact p.Prime]

lemma cube_indicator_sum (m : ℕ) (r : Fin m → Fin m) :
    ∑ ε : Fin m → Bool, cubeSign (p := p) ε * (if ∀ k, ε (r k) = true then 1 else 0) =
      if Function.Surjective r then 1 else 0 := by
  classical
  have h1 : ∀ ε : Fin m → Bool, cubeSign (p := p) ε * (if ∀ k, ε (r k) = true then 1 else 0) =
      ∏ i, ((if ε i then (1 : ZMod p) else -1) *
        (if i ∈ Set.range r then (if ε i then 1 else 0) else 1)) := by
    intro ε
    rw [Finset.prod_mul_distrib]
    unfold cubeSign
    congr 1
    have : ∀ i, (if i ∈ Set.range r then (if ε i = true then (1 : ZMod p) else 0) else 1) =
        if (i ∈ Set.range r → ε i = true) then 1 else 0 := by
      intro i
      by_cases hi : i ∈ Set.range r <;> by_cases he : ε i = true <;> simp [hi, he]
    simp only [this]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    by_cases h : ∀ k, ε (r k) = true
    · rw [if_pos h, if_pos]
      rintro i ⟨k, rfl⟩; exact h k
    · rw [if_neg h, if_neg]
      intro h'
      exact h fun k => h' _ ⟨k, rfl⟩
  simp only [h1]
  have key := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun i b => (if b then (1 : ZMod p) else -1) *
        (if i ∈ Set.range r then (if b then 1 else 0) else 1))
  rw [Fintype.piFinset_univ] at key
  rw [← key]
  have h2 : ∀ i : Fin m, ∑ b : Bool, (if b then (1 : ZMod p) else -1) *
        (if i ∈ Set.range r then (if b then 1 else 0) else 1) = if i ∈ Set.range r then 1 else 0 := by
    intro i
    by_cases hi : i ∈ Set.range r <;> simp [hi, Fintype.sum_bool]
  simp only [h2]
  rw [Finset.prod_boole]
  by_cases hs : Function.Surjective r
  · rw [if_pos hs, if_pos]; intro i _; exact hs i
  · rw [if_neg hs, if_neg]; intro h; exact hs fun i => h i (Finset.mem_univ _)

end Polar

section Polar2
variable {p : ℕ} [Fact p.Prime]

lemma sum_surj_eq_sum_perm {M : Type*} [AddCommMonoid M] (m : ℕ) (g : (Fin m → Fin m) → M) :
    ∑ r : Fin m → Fin m, (if Function.Surjective r then g r else 0) =
      ∑ σ : Equiv.Perm (Fin m), g σ := by
  classical
  rw [← Finset.sum_filter]
  rw [← Finset.sum_image (f := g) (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
    (g := fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)) (fun a _ b _ h => DFunLike.coe_injective h)]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hr
    exact ⟨Equiv.ofBijective r ⟨Finite.injective_iff_surjective.2 hr, hr⟩, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact σ.surjective

theorem topDiff_diagForm_gen {G : Type*} [AddCommGroup G] [Module (ZMod p) G] (m : ℕ) (hmp : m < p)
    (P : (Fin m → G) → ZMod p) (hP : IsMForm p m P)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) z, P (z ∘ σ) = P z) (z : Fin m → G) :
    topDiff p m (diagForm p m P) z = P z := by
  have hfac : ((m.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial Fact.out]
    omega
  let L := mlinOf P hP
  unfold topDiff
  rw [iterDiffZ_cube]
  simp only [diagForm, zero_add]
  have h1 : ∀ ε : Fin m → Bool, P (fun _ => ∑ i, if ε i then z i else 0) =
      ∑ r : Fin m → Fin m, (if ∀ k, ε (r k) = true then 1 else 0) * P (z ∘ r) := by
    intro ε
    have := MultilinearMap.map_sum L (g := fun (_ : Fin m) (i : Fin m) => if ε i then z i else 0)
    simp only [mlinOf_apply, L] at this
    rw [show (fun _ : Fin m => ∑ i, if ε i = true then z i else 0) =
      fun (_ : Fin m) => ∑ i, if ε i = true then z i else 0 from rfl, this]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : ∀ k, ε (r k) = true
    · rw [if_pos h, one_mul]
      congr 1
      funext k
      simp [h k]
    · rw [if_neg h, zero_mul]
      simp only [not_forall] at h
      obtain ⟨k, hk⟩ := h
      have hk' : ε (r k) = false := by simpa using hk
      have := MultilinearMap.map_coord_zero L k (m := fun k => if ε (r k) = true then z (r k) else 0)
        (by simp [hk'])
      simpa [L, mlinOf_apply] using this
  simp only [mul_comm (cubeSign _), ← mul_assoc, h1]
  have e : ∀ ε : Fin m → Bool, ((m.factorial : ZMod p)⁻¹ * ∑ r : Fin m → Fin m,
      (if ∀ k, ε (r k) = true then (1 : ZMod p) else 0) * P (z ∘ r)) * cubeSign ε =
      (m.factorial : ZMod p)⁻¹ * ∑ r : Fin m → Fin m,
        (cubeSign ε * (if ∀ k, ε (r k) = true then (1 : ZMod p) else 0)) * P (z ∘ r) := by
    intro ε
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  simp only [cube_indicator_sum, ite_mul, one_mul, zero_mul]
  rw [sum_surj_eq_sum_perm m (fun r => P (z ∘ r))]
  have hs : ∀ σ : Equiv.Perm (Fin m), P (z ∘ σ) = P z := fun σ => hsym σ z
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

end Polar2

/-! ### §6.2, third part: symmetrization and integration -/

section Integration

variable {G : Type*} [AddCommGroup G]

/-- **Symmetrization of the fitted family** ([PIT26, §6.2], line 1356: "Average `P` over the
`j!` permutations of its physical slots"). The symmetrization of a form is a symmetric form
and symmetrization preserves affineness of a family. -/
theorem symmForm_isForm_symm (p m : ℕ) (P : (Fin m → G) → ZMod p) (hP : IsMForm p m P) :
    IsMForm p m (symmForm p m P) ∧ ∀ (σ : Equiv.Perm (Fin m)) z,
      symmForm p m P (z ∘ σ) = symmForm p m P z := by
  refine ⟨⟨fun x y hxy => ?_, fun i _ x a b => ?_⟩, fun σ z => ?_⟩
  · have : x = y := funext fun i => hxy i (Finset.mem_univ _)
    rw [this]
  · simp only [symmForm, permForm]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 : ∀ c : G, (Function.update x i c) ∘ τ = Function.update (x ∘ τ) (τ.symm i) c := by
      intro c
      funext k
      by_cases hk : τ k = i
      · have : k = τ.symm i := by rw [← hk]; simp
        subst this
        simp
      · have : k ≠ τ.symm i := fun h => hk (by rw [h]; simp)
        simp [Function.update_of_ne hk, Function.update_of_ne this]
    rw [h1, h1, h1]
    exact hP.2 (τ.symm i) (Finset.mem_univ _) (x ∘ τ) a b
  · simp only [symmForm, permForm]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
    simp [Function.comp_assoc]

theorem symmForm_affine (p m : ℕ) (P : G → (Fin m → G) → ZMod p)
    (haff : ∀ a b x, P (a + b) x + P 0 x = P a x + P b x) :
    ∀ a b x, symmForm p m (P (a + b)) x + symmForm p m (P 0) x =
      symmForm p m (P a) x + symmForm p m (P b) x := by
  intro a b x
  simp only [symmForm, permForm]
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => haff a b _



/-- **The diagonal of a symmetric form** ([PIT26, §6.2], lines 1357 and 1380: "Write
`S_h(x) = P(h)(x, …, x)/j!`", "`Q(x) = M_*(x, …, x)/(j+1)!`"). For an `m`-linear form `P` with
`m < p`, `x ↦ P(x, …, x)/m!` is a polynomial of degree at most `m`, and when `P` is symmetric its
`m`-th top difference is `P` itself. -/
theorem diagForm_isPolyDeg (p : ℕ) [Fact p.Prime] {n : ℕ} (m : ℕ) (hmp : m < p)
    (P : (Fin m → (Fin n → ZMod p)) → ZMod p) (hP : IsMForm p m P) :
    IsPolyDeg p m (diagForm p m P) := by
  exact diagForm_isPolyDeg' P hP

theorem topDiff_diagForm (p : ℕ) [Fact p.Prime] {n : ℕ} (m : ℕ) (hmp : m < p)
    (P : (Fin m → (Fin n → ZMod p)) → ZMod p) (hP : IsMForm p m P)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) z, P (z ∘ σ) = P z) :
    topDiff p m (diagForm p m P) = P := by
  funext z
  exact topDiff_diagForm_gen m hmp P hP hsym z

section SplitAux
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma iterDiffZ_succ_eq_zero (m : ℕ) : ∀ (R : (Fin n → ZMod p) → ZMod p), IsPolyDeg p m R →
    ∀ (z : Fin (m + 1) → (Fin n → ZMod p)) (x : Fin n → ZMod p), iterDiffZ (m + 1) z R x = 0 := by
  induction m with
  | zero =>
    intro R hR z x
    show diffZ (z 0) R x = 0
    simp only [diffZ]
    rw [isPolyDeg_zero_const R hR (x + z 0) x, sub_self]
  | succ m ih =>
    intro R hR z x
    exact ih _ (isPolyDeg_diffZ m (z 0) R hR) _ x

lemma topDiff_sub (m : ℕ) (A B : (Fin n → ZMod p) → ZMod p) (z : Fin m → (Fin n → ZMod p)) :
    topDiff p m (fun y => A y - B y) z = topDiff p m A z - topDiff p m B z := by
  unfold topDiff
  rw [iterDiffZ_cube, iterDiffZ_cube, iterDiffZ_cube, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ε _ => by ring

lemma topDiff_eq_zero_of_deg (m : ℕ) (R : (Fin n → ZMod p) → ZMod p) (hR : IsPolyDeg p m R)
    (z : Fin (m + 1) → (Fin n → ZMod p)) : topDiff p (m + 1) R z = 0 :=
  iterDiffZ_succ_eq_zero m R hR z 0

lemma sum_cubeSign_pow (j : ℕ) (hjp : j < p) :
    ∑ ε : Fin j → Bool, cubeSign (p := p) ε * (∑ i, if ε i then (1 : ZMod p) else 0) ^ j =
      (j.factorial : ZMod p) := by
  have hfac : ((j.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial Fact.out]
    omega
  let P : (Fin j → ZMod p) → ZMod p := fun z => ∏ i, z i
  have hP : IsMForm p j P := by
    refine ⟨fun x y hxy => ?_, fun i _ z a b => ?_⟩
    · have : x = y := funext fun i => hxy i (Finset.mem_univ _)
      rw [this]
    · simp only [P]
      rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_update_of_mem (Finset.mem_univ i),
        Finset.prod_update_of_mem (Finset.mem_univ i)]
      ring
  have hsym : ∀ (σ : Equiv.Perm (Fin j)) z, P (z ∘ σ) = P z := by
    intro σ z
    simp only [P, Function.comp]
    exact Equiv.prod_comp σ z
  have := topDiff_diagForm_gen (p := p) j hjp P hP hsym (fun _ => 1)
  unfold topDiff at this
  rw [iterDiffZ_cube] at this
  simp only [diagForm, zero_add] at this
  have h1 : P (fun _ => (1 : ZMod p)) = 1 := by simp [P]
  rw [h1] at this
  have h2 : ∀ ε : Fin j → Bool, cubeSign (p := p) ε * (((j.factorial : ℕ) : ZMod p)⁻¹ *
      P (fun _ => ∑ i, if ε i = true then (1 : ZMod p) else 0)) =
      ((j.factorial : ℕ) : ZMod p)⁻¹ * (cubeSign (p := p) ε * (∑ i, if ε i then (1 : ZMod p) else 0) ^ j) := by
    intro ε
    simp only [P, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp only [h2, ← Finset.mul_sum] at this
  calc _ = ((j.factorial : ℕ) : ZMod p) * (((j.factorial : ℕ) : ZMod p)⁻¹ *
        ∑ ε : Fin j → Bool, cubeSign (p := p) ε * (∑ i, if ε i then (1 : ZMod p) else 0) ^ j) := by
        rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    _ = _ := by rw [this, mul_one]

end SplitAux

section SplitAux2
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma totalDegree_sub_homogeneousComponent (q : MvPolynomial (Fin n) (ZMod p)) (m : ℕ)
    (hq : q.totalDegree ≤ m + 1) :
    (q - MvPolynomial.homogeneousComponent (m + 1) q).totalDegree ≤ m := by
  classical
  refine Finset.sup_le fun d hd => ?_
  have hd' : (q - MvPolynomial.homogeneousComponent (m + 1) q).coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.1 hd
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent] at hd'
  by_cases h : d.degree = m + 1
  · rw [if_pos h, sub_self] at hd'; exact absurd rfl hd'
  · rw [if_neg h, sub_zero] at hd'
    have hdq : d ∈ q.support := MvPolynomial.mem_support_iff.2 hd'
    have := MvPolynomial.le_totalDegree hdq
    have hdeg : (d.sum fun _ e => e) = d.degree := by simp [Finsupp.degree_apply, Finsupp.sum]
    rw [hdeg]
    omega

lemma split_top (m : ℕ) (hjp : m + 1 < p) (Q : (Fin n → ZMod p) → ZMod p)
    (hQ : IsPolyDeg p (m + 1) Q) :
    ∃ R : MvPolynomial (Fin n) (ZMod p), R.totalDegree ≤ m ∧
      ∀ x, Q x - diagForm p (m + 1) (topDiff p (m + 1) Q) x = MvPolynomial.eval x R := by
  obtain ⟨q, hq, hqe⟩ := hQ
  set qj := MvPolynomial.homogeneousComponent (m + 1) q with hqj
  refine ⟨q - qj, totalDegree_sub_homogeneousComponent q m hq, fun x => ?_⟩
  have hfac : ((m + 1).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial Fact.out]
    omega
  have hR : IsPolyDeg p m (fun y => MvPolynomial.eval y (q - qj)) :=
    ⟨q - qj, totalDegree_sub_homogeneousComponent q m hq, fun y => rfl⟩
  have hsub : (fun y => Q y - MvPolynomial.eval y (q - qj)) = fun y => MvPolynomial.eval y qj := by
    funext y
    rw [← hqe y, map_sub]; ring
  have h1 : topDiff p (m + 1) Q (fun _ => x) = topDiff p (m + 1) (fun y => MvPolynomial.eval y qj)
      (fun _ => x) := by
    have := topDiff_sub (p := p) (m + 1) Q (fun y => MvPolynomial.eval y (q - qj)) (fun _ => x)
    rw [hsub, topDiff_eq_zero_of_deg m _ hR, sub_zero] at this
    exact this.symm
  have hhom : qj.IsHomogeneous (m + 1) := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have h2 : topDiff p (m + 1) (fun y => MvPolynomial.eval y qj) (fun _ => x) =
      ((m + 1).factorial : ZMod p) * MvPolynomial.eval x qj := by
    unfold topDiff
    rw [iterDiffZ_cube]
    have h3 : ∀ ε : Fin (m + 1) → Bool, (∑ i, if ε i = true then x else 0) =
        (∑ i, if ε i = true then (1 : ZMod p) else 0) • x := by
      intro ε
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : ε i = true <;> simp [h]
    simp only [zero_add, h3, hhom.eval_smul]
    rw [← sum_cubeSign_pow (p := p) (m + 1) hjp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ε _ => by ring
  simp only [diagForm, h1, h2]
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul, ← hqe x, map_sub]

end SplitAux2

section SplitAux3
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem multilinear_diag_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : MultilinearMap (RingHom.id (ZMod p)) (fun _ : ι => Fin n → ZMod p) (ZMod p)) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ Fintype.card ι ∧
      ∀ x, MvPolynomial.eval x q = L (fun _ => x) := by
  refine ⟨∑ r : ι → Fin n, MvPolynomial.C (L (fun k => Pi.single (r k) 1)) *
      ∏ k, MvPolynomial.X (r k), ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ k, (MvPolynomial.X (r k) : MvPolynomial (Fin n) (ZMod p)).totalDegree
        ≤ ∑ _k : ι, 1 := Finset.sum_le_sum fun k _ => (MvPolynomial.totalDegree_X _).le
      _ = Fintype.card ι := by simp
  · simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have hx : (fun _ : ι => x) = fun _ => ∑ j, x j • (Pi.single j (1 : ZMod p) : Fin n → ZMod p) := by
      funext _
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    rw [MultilinearMap.map_sum (f := L) (g := fun (_ : ι) j => x j • (Pi.single j (1 : ZMod p) : Fin n → ZMod p))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp [mul_comm]

theorem partialForm_diag_poly {j : ℕ} (I : Finset (Fin j)) (β : (Fin j → (Fin n → ZMod p)) → ZMod p)
    (hβ : RestrictedAPInverse.IsFormOn (G := fun _ : Fin j => Fin n → ZMod p) p I β) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ I.card ∧
      ∀ x, MvPolynomial.eval x q = β (fun _ => x) := by
  obtain ⟨q, hq, hqe⟩ := multilinear_diag_poly (p := p) (n := n) (ι := I) hβ.toMultilinearMap
  refine ⟨q, by simpa using hq, fun x => ?_⟩
  rw [hqe]
  exact hβ.toMultilinearMap_restrict (fun _ => x)

end SplitAux3

section SplitAux4
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_partitionRank (j : ℕ) (hj : 2 ≤ j)
    (α : (Fin j → (Fin n → ZMod p)) → ZMod p) (hα : IsMForm p j α) :
    RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin j => Fin n → ZMod p) p α n := by
  set i0 : Fin j := ⟨0, by omega⟩ with hi0
  set i1 : Fin j := ⟨1, by omega⟩ with hi1
  have h10 : i1 ≠ i0 := by simp [hi0, hi1, Fin.ext_iff]
  refine ⟨n, le_rfl, fun _ => {i0}, fun k z => z i0 k,
    fun k z => α (Function.update z i0 (Pi.single k 1)), fun k => ⟨⟨i0, Finset.mem_singleton_self _⟩,
    ⟨i1, by simpa using h10⟩, ?_, ?_⟩, fun z => ?_⟩
  · refine ⟨fun x y hxy => ?_, fun i hi x a b => ?_⟩
    · simp [hxy i0 (Finset.mem_singleton_self _)]
    · obtain rfl : i = i0 := Finset.mem_singleton.1 hi
      simp
  · refine ⟨fun x y hxy => ?_, fun i hi x a b => ?_⟩
    · have : Function.update x i0 (Pi.single k 1) = Function.update y i0 (Pi.single k 1) := by
        funext i
        by_cases h : i = i0
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
          exact hxy i (by simpa using h)
      show α _ = α _
      rw [this]
    · have hne : i ≠ i0 := by simpa using hi
      have e : ∀ c, Function.update (Function.update x i0 (Pi.single k 1)) i c =
          Function.update (Function.update x i c) i0 (Pi.single k 1) := fun c =>
        Function.update_comm hne.symm _ _ _
      show α _ = α _ + α _
      rw [← e, ← e, ← e]
      exact hα.2 i (Finset.mem_univ _) _ a b
  · -- the identity
    let L := mlinOf α hα
    have hz : z i0 = ∑ k, z i0 k • (Pi.single k (1 : ZMod p) : Fin n → ZMod p) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : α z = L (Function.update z i0 (z i0)) := by
      rw [Function.update_eq_self]; rfl
    rw [h1]
    conv_lhs => rw [hz]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_update_smul]
    simp [L, mlinOf_apply]

end SplitAux4

/-- **Diagonalizing a partition decomposition** ([PIT26, §6.2], lines 1356-1359: "On `H'`,
diagonalizing a partition decomposition shows that `Q_h - S_h` is a lower-degree polynomial plus
`O(K')` products of two degree-`< j` polynomials"). If `Q` is a polynomial of degree at most
`j` (`2 ≤ j < p`), `P` a `j`-linear form and `pr(D^j Q - P) ≤ r`, then
`Q - P(x,…,x)/j! = R + ∑_{i<r} u_i v_i` with `R, u_i, v_i` of degree `< j`. -/
theorem polynomial_split (p : ℕ) [Fact p.Prime] {n : ℕ} (j : ℕ) (hj : 2 ≤ j) (hjp : j < p)
    (Q : (Fin n → ZMod p) → ZMod p) (hQ : IsPolyDeg p j Q)
    (P : (Fin j → (Fin n → ZMod p)) → ZMod p) (hP : IsMForm p j P) (r : ℕ)
    (hr : mrank p j (fun z => topDiff p j Q z - P z) ≤ r) :
    ∃ (R : MvPolynomial (Fin n) (ZMod p)) (u v : Fin r → MvPolynomial (Fin n) (ZMod p)),
      R.totalDegree ≤ j - 1 ∧ (∀ i, (u i).totalDegree ≤ j - 1 ∧ (v i).totalDegree ≤ j - 1) ∧
        ∀ x, Q x - diagForm p j P x = MvPolynomial.eval x R +
          ∑ i, MvPolynomial.eval x (u i) * MvPolynomial.eval x (v i) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  obtain ⟨R, hRdeg, hRe⟩ := split_top m hjp Q hQ
  set D : (Fin (m + 1) → (Fin n → ZMod p)) → ZMod p := fun z => topDiff p (m + 1) Q z - P z with hD
  have hTform := (topDiff_isForm_symm p Q hQ).1
  have hDform : IsMForm p (m + 1) D := by
    refine ⟨fun x y hxy => ?_, fun i _ x a b => ?_⟩
    · have : x = y := funext fun i => hxy i (Finset.mem_univ _)
      rw [this]
    · simp only [hD]
      rw [hTform.2 i (Finset.mem_univ _) x a b, hP.2 i (Finset.mem_univ _) x a b]
      ring
  have hex : ∃ r, RestrictedAPInverse.PartitionRankLE (G := fun _ : Fin (m + 1) => Fin n → ZMod p) p D r :=
    ⟨n, exists_partitionRank (m + 1) hj D hDform⟩
  have hspec := Nat.find_spec hex
  have hrk : Nat.find hex ≤ r := by
    unfold mrank prank at hr
    rw [dif_pos hex] at hr
    exact hr
  obtain ⟨r', hr', I, β, γ, hIβγ, hsum⟩ := hspec
  have hr'r : r' ≤ r := hr'.trans hrk
  have key : ∀ i : Fin r', ∃ qb qc : MvPolynomial (Fin n) (ZMod p), qb.totalDegree ≤ m ∧
      qc.totalDegree ≤ m ∧ ∀ x, MvPolynomial.eval x qb = β i (fun _ => x) ∧
        MvPolynomial.eval x qc = γ i (fun _ => x) := by
    intro i
    obtain ⟨hI1, hI2, hβ, hγ⟩ := hIβγ i
    obtain ⟨qb, hqb, hqbe⟩ := partialForm_diag_poly (p := p) (I i) (β i) hβ
    obtain ⟨qc, hqc, hqce⟩ := partialForm_diag_poly (p := p) (I i)ᶜ (γ i) hγ
    have hcard := Finset.card_add_card_compl (I i)
    have h1 : 0 < (I i).card := Finset.card_pos.2 hI1
    have h2 : 0 < ((I i)ᶜ).card := Finset.card_pos.2 hI2
    simp only [Fintype.card_fin] at hcard
    exact ⟨qb, qc, by omega, by omega, fun x => ⟨hqbe x, hqce x⟩⟩
  choose qb qc hqb hqc hqe using key
  have hfac : ((m + 1).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial Fact.out]
    omega
  set c : ZMod p := (((m + 1).factorial : ℕ) : ZMod p)⁻¹ with hc
  let uF : ℕ → MvPolynomial (Fin n) (ZMod p) := fun t =>
    if h : t < r' then MvPolynomial.C c * qb ⟨t, h⟩ else 0
  let vF : ℕ → MvPolynomial (Fin n) (ZMod p) := fun t => if h : t < r' then qc ⟨t, h⟩ else 0
  refine ⟨R, fun i => uF i, fun i => vF i, by rw [hm]; exact hRdeg, fun i => ?_, fun x => ?_⟩
  · rw [hm]
    constructor
    · simp only [uF]
      split_ifs with h
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hqb _)
      · simp
    · simp only [vF]
      split_ifs with h
      · exact hqc _
      · simp
  · have h1 : Q x - diagForm p (m + 1) P x = MvPolynomial.eval x R + c * D (fun _ => x) := by
      have := hRe x
      simp only [diagForm, hD, hc] at this ⊢
      rw [mul_sub] at *
      linear_combination this
    rw [h1, hsum]
    congr 1
    rw [Finset.mul_sum]
    have e1 : ∀ i : Fin r', c * (β i (fun _ => x) * γ i (fun _ => x)) =
        MvPolynomial.eval x (uF i) * MvPolynomial.eval x (vF i) := by
      intro i
      simp only [uF, vF, dif_pos i.2, map_mul, MvPolynomial.eval_C, Fin.eta]
      rw [(hqe i x).1, (hqe i x).2]
      ring
    simp only [e1]
    rw [Fin.sum_univ_eq_sum_range (fun t => MvPolynomial.eval x (uF t) * MvPolynomial.eval x (vF t)) r',
      Fin.sum_univ_eq_sum_range (fun t => MvPolynomial.eval x (uF t) * MvPolynomial.eval x (vF t)) r]
    refine Finset.sum_subset (Finset.range_mono hr'r) fun t _ ht => ?_
    have : ¬ t < r' := by simpa using ht
    simp [uF, vF, this]



/-- The `(j+1)`-linear form `M(h, z) = P(h)(z) - P(0)(z)` obtained from an affine family `P`
([PIT26, §6.2], line 1366: "Write `P(h)(z) = P(0)(z) + M(h, z)` with `M` `(j+1)`-linear"). -/
def affinePart (p j : ℕ) (P : G → (Fin j → G) → ZMod p) : (Fin (j + 1) → G) → ZMod p :=
  fun w => P (w 0) (Fin.tail w) - P 0 (Fin.tail w)

theorem affinePart_isForm (p j : ℕ) (P : G → (Fin j → G) → ZMod p)
    (hP : ∀ h, IsMForm p j (P h)) (haff : ∀ a b x, P (a + b) x + P 0 x = P a x + P b x) :
    IsMForm p (j + 1) (affinePart p j P) := by
  refine ⟨fun x y hxy => ?_, fun i _ x a b => ?_⟩
  · have : x = y := funext fun i => hxy i (Finset.mem_univ _)
    rw [this]
  · simp only [affinePart]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Function.update_self, Fin.tail_update_zero]
      have := haff a b (Fin.tail x)
      linear_combination this
    · have h1 : ∀ c : G, Fin.tail (Function.update x k.succ c) = Function.update (Fin.tail x) k c :=
        fun c => Fin.tail_update_succ x k c
      simp only [h1, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      have e1 := (hP (x 0)).2 k (Finset.mem_univ _) (Fin.tail x) a b
      have e2 := (hP 0).2 k (Finset.mem_univ _) (Fin.tail x) a b
      linear_combination e1 - e2

variable [Fintype G]









end Integration


/-! ### Assembly: arithmetic helpers -/

section Arithmetic

variable {p : ℕ}

lemma one_lt_real (hp : p.Prime) : (1 : ℝ) < p := by exact_mod_cast hp.one_lt

lemma rpow_neg_le_rpow_neg (hp : (1 : ℝ) ≤ p) {a b : ℝ} (h : a ≤ b) :
    (p : ℝ) ^ (-b) ≤ (p : ℝ) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg h)

lemma rpow_neg_mul_rpow_neg (hp : 0 < (p : ℝ)) (a b : ℝ) :
    (p : ℝ) ^ (-a) * (p : ℝ) ^ (-b) = (p : ℝ) ^ (-(a + b)) := by
  rw [← Real.rpow_add hp, neg_add]

/-- Bounds on the exponent `K = rowExponent`: `k ≤ K ≤ 2^s A₀ k`, where `k = 1 + log_p(1/δ)` and
`A₀ = 1 + C + log_p(1/c)`. -/
lemma rowExponent_bounds (hp : p.Prime) (s : ℕ) (hs : 2 ≤ s) {c C δ : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 + Real.logb p (1 / δ)) ≤ rowExponent p s c C δ ∧
      rowExponent p s c C δ ≤
        2 ^ s * (1 + C + Real.logb p (1 / c)) * (1 + Real.logb p (1 / δ)) := by
  have hp1 := one_lt_real hp
  have ha : 0 ≤ Real.logb p (1 / c) :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hc]; linarith)
  have hl : 0 ≤ Real.logb p (1 / δ) :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hδ]; linarith)
  have hl2 : Real.logb p 2 ≤ 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Real.logb_le_iff_le_rpow hp1 (by norm_num)]
    simpa using this
  have hl20 : 0 ≤ Real.logb p 2 := Real.logb_nonneg hp1 (by norm_num)
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
  have e1 : j + 2 - 2 = j := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  unfold rowExponent
  rw [e1, e2]
  set a := Real.logb p (1 / c)
  set l := Real.logb p (1 / δ)
  set l2 := Real.logb p 2
  have hP : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hP2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hP3 : (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j := by ring
  rw [hP2, hP3]
  set P : ℝ := 2 ^ j
  have hPpos : 0 < P := by linarith
  have key : P * (C / (2 * P) * (l2 + 4 * P * l)) = C / 2 * (l2 + 4 * P * l) := by
    field_simp
  constructor
  · have : 0 ≤ P * (a + C / (2 * P) * (l2 + 4 * P * l)) := by positivity
    linarith
  · rw [mul_add, key]
    have h1 : C / 2 * (l2 + 4 * P * l) ≤ C / 2 * (4 * P * (1 + l)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h2 : P * a ≤ P * a * (1 + l) := by nlinarith [mul_nonneg hPpos.le ha]
    have h3 : (1 + l) + P * a * (1 + l) + C / 2 * (4 * P * (1 + l)) ≤
        4 * P * (1 + C + a) * (1 + l) := by
      nlinarith [mul_nonneg hPpos.le ha, mul_nonneg hPpos.le hC, mul_nonneg (mul_nonneg hPpos.le hC) hl,
        mul_nonneg (mul_nonneg hPpos.le ha) hl, hl]
    nlinarith

/-- `δ^{2^s}/2 ≥ p^{-2^s k}`. -/
lemma delta_pow_ge (hp : p.Prime) (s : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (p : ℝ) ^ (-((2 : ℝ) ^ s * (1 + Real.logb p (1 / δ)))) ≤ δ ^ (2 ^ s) / 2 := by
  have hp1 := one_lt_real hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hl : 0 ≤ Real.logb p (1 / δ) :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hδ]; linarith)
  set l := Real.logb p (1 / δ)
  have hδL : δ = (p : ℝ) ^ (-l) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_logb hp0 hp1.ne' (by positivity), one_div, inv_inv]
  have h2s : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hpow : δ ^ (2 ^ s) = (p : ℝ) ^ (-((2 : ℝ) ^ s * l)) := by
    rw [hδL, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  rw [hpow]
  have h1 : (p : ℝ) ^ (-((2 : ℝ) ^ s * (1 + l))) ≤ (p : ℝ) ^ (-((2 : ℝ) ^ s * l + 1)) :=
    rpow_neg_le_rpow_neg hp1.le (by nlinarith)
  have h2 : (p : ℝ) ^ (-((2 : ℝ) ^ s * l + 1)) =
      (p : ℝ) ^ (-((2 : ℝ) ^ s * l)) * (p : ℝ) ^ (-(1 : ℝ)) := by
    rw [rpow_neg_mul_rpow_neg hp0]
  have h3 : (p : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hp0.le, Real.rpow_one]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact inv_anti₀ (by norm_num) this |>.trans_eq (by norm_num)
  have h4 : 0 < (p : ℝ) ^ (-((2 : ℝ) ^ s * l)) := Real.rpow_pos_of_pos hp0 _
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ (p : ℝ) ^ (-((2 : ℝ) ^ s * l)) * (1 / 2) := mul_le_mul_of_nonneg_left h3 h4.le
    _ = _ := by ring

open Classical in
/-- A lower bound for an average from a lower bound on a subset. -/
lemma expect_ge_of_subset {G : Type*} [Fintype G] [Nonempty G] (w : G → ℝ) (H : Finset G) (b : ℝ)
    (hw0 : ∀ h, 0 ≤ w h) (hb : ∀ h ∈ H, b ≤ w h) :
    b * ((H.card : ℝ) / Fintype.card G) ≤ 𝔼 h, w h := by
  have h1 : 𝔼 h : G, (if h ∈ H then b else 0) = b * ((H.card : ℝ) / Fintype.card G) := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    simp only [Finset.card_univ]
    ring
  rw [← h1]
  refine Finset.expect_le_expect fun h _ => ?_
  by_cases hh : h ∈ H
  · simp only [hh, ↓reduceIte]; exact hb h hh
  · simp only [hh, ↓reduceIte]; exact hw0 h

lemma gowersNorm_nonneg' {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) :
    0 ≤ gowersNorm s f := by
  unfold gowersNorm
  exact Real.rpow_nonneg (norm_nonneg _) _

lemma rpow_neg_pow (hp : 0 < (p : ℝ)) (a : ℝ) (n : ℕ) :
    ((p : ℝ) ^ (-a)) ^ n = (p : ℝ) ^ (-((n : ℝ) * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  congr 1
  ring

lemma logb_one_div_rpow_neg (hp : 1 < (p : ℝ)) (a : ℝ) :
    Real.logb p (1 / ((p : ℝ) ^ (-a))) = a := by
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Real.rpow_neg hp0.le, one_div, inv_inv, Real.logb_rpow hp0 hp.ne']

/-- Exponent bookkeeping for `norm_induction_of_steps`. -/
lemma exponent_bookkeeping (j : ℕ) (C61 C6 C14 B K Λ X2 r2 R3 : ℝ) (hC61 : 0 < C61) (hC6 : 0 < C6)
    (hC14 : 0 < C14) (hB0 : 0 ≤ B) (hB : B ≤ (6 + 5 * C6) * (2 ^ (j + 3) * Λ))
    (hK : K ≤ 2 ^ (j + 2) * Λ) (hΛ : 0 ≤ Λ) (hr2 : r2 ≤ j.factorial * (C61 * B))
    (hX2 : X2 = C61 * B + (2 ^ j * r2 + K)) (hR3 : R3 ≤ C14 * (2 * X2)) (hX20 : 0 ≤ X2) :
    X2 + R3 ≤ (1 + 2 * C14) *
      (C61 * (1 + 2 ^ j * (j.factorial : ℝ)) * (6 + 5 * C6) * 2 ^ (j + 3) + 2 ^ (j + 2)) * Λ := by
  have hCB : C61 * B ≤ C61 * ((6 + 5 * C6) * (2 ^ (j + 3) * Λ)) :=
    mul_le_mul_of_nonneg_left hB hC61.le
  have h1 : (2 : ℝ) ^ j * r2 ≤ 2 ^ j * (j.factorial * (C61 * B)) :=
    mul_le_mul_of_nonneg_left hr2 (by positivity)
  have h2 : (1 + (2 : ℝ) ^ j * j.factorial) * (C61 * B) ≤
      (1 + (2 : ℝ) ^ j * j.factorial) * (C61 * ((6 + 5 * C6) * (2 ^ (j + 3) * Λ))) :=
    mul_le_mul_of_nonneg_left hCB (by positivity)
  have h3 : X2 ≤ (1 + (2 : ℝ) ^ j * j.factorial) * (C61 * B) + K := by
    have : (1 + (2 : ℝ) ^ j * j.factorial) * (C61 * B) =
        C61 * B + 2 ^ j * (j.factorial * (C61 * B)) := by ring
    rw [this, hX2]; linarith
  have h4 : (C61 * (1 + 2 ^ j * (j.factorial : ℝ)) * (6 + 5 * C6) * 2 ^ (j + 3) + 2 ^ (j + 2)) * Λ =
      (1 + (2 : ℝ) ^ j * j.factorial) * (C61 * ((6 + 5 * C6) * (2 ^ (j + 3) * Λ))) +
        2 ^ (j + 2) * Λ := by ring
  have h5 : X2 ≤ (C61 * (1 + 2 ^ j * (j.factorial : ℝ)) * (6 + 5 * C6) * 2 ^ (j + 3) +
      2 ^ (j + 2)) * Λ := by rw [h4]; linarith
  set E := (C61 * (1 + 2 ^ j * (j.factorial : ℝ)) * (6 + 5 * C6) * 2 ^ (j + 3) + 2 ^ (j + 2)) * Λ
  have h6 : X2 + R3 ≤ (1 + 2 * C14) * X2 := by nlinarith
  calc X2 + R3 ≤ (1 + 2 * C14) * X2 := h6
    _ ≤ (1 + 2 * C14) * E := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

end Arithmetic

/-! ### Assembly: the proof of Proposition 1.2 from the steps of §6 -/



end RestrictedKAP.PIT
