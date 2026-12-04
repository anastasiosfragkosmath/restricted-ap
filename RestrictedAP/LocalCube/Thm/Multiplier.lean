module

public import RestrictedAP.LocalCube.Thm.Reduction
public import RestrictedAP.LocalCube.Subgroup
public import RestrictedAP.Prob.Parameters

/-!
# Step 5 of Theorem 3.1: multipliers of the bit-difference laws

The Fourier multiplier of the bit-difference law `η_{ℓ,χ}` is `∏_{r ∈ S_0} cos²(π a ξ_r / p)`
and is bounded by `(1 - q_p)^{#{r ∈ S_0 : ξ_r ≠ 0}}`, the multiplier of the refresh law.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP
namespace LocalCubeThm

/-- `cos²(π t / p)` for `t ∈ 𝔽_p`, computed with the lift `t.val`. -/
def cosfac (p : ℕ) (t : ZMod p) : ℝ := Real.cos (Real.pi * (t.val : ℝ) / p) ^ 2

lemma cosfac_nonneg (p : ℕ) (t : ZMod p) : 0 ≤ cosfac p t := sq_nonneg _

lemma cosfac_zero (p : ℕ) : cosfac p 0 = 1 := by simp [cosfac]

lemma sin_le_aux {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) (h2 : 2 * m ≤ p) :
    Real.sin (Real.pi / p) ≤ Real.sin (Real.pi * m / p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2' : 2 * (m : ℝ) ≤ p := by exact_mod_cast h2
  refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
  · have : 0 ≤ Real.pi / p := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_iff₀ hp']
    nlinarith [Real.pi_pos]
  · rw [div_le_div_iff_of_pos_right hp']
    nlinarith [Real.pi_pos]

lemma sin_sq_le_aux {p m : ℕ} (hm : 1 ≤ m) (hmp : m < p) :
    Real.sin (Real.pi / p) ^ 2 ≤ Real.sin (Real.pi * m / p) ^ 2 := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hmp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h0 : 0 ≤ Real.sin (Real.pi / p) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hp']
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [Real.pi_pos]
  have hle : Real.sin (Real.pi / p) ≤ |Real.sin (Real.pi * m / p)| := by
    by_cases h2 : 2 * m ≤ p
    · exact (sin_le_aux hp hm h2).trans (le_abs_self _)
    · have h3 : 1 ≤ p - m := by omega
      have h4 : 2 * (p - m) ≤ p := by omega
      have := sin_le_aux hp h3 h4
      have e : Real.sin (Real.pi * m / p) = Real.sin (Real.pi * ((p - m : ℕ) : ℝ) / p) := by
        rw [Nat.cast_sub hmp.le]
        rw [show Real.pi * ((p : ℝ) - m) / p = Real.pi - Real.pi * m / p by field_simp]
        rw [Real.sin_pi_sub]
      rw [e]
      exact this.trans (le_abs_self _)
  calc Real.sin (Real.pi / p) ^ 2 ≤ |Real.sin (Real.pi * m / p)| ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ = _ := sq_abs _

lemma cosfac_le {p : ℕ} [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) : cosfac p t ≤ 1 - qP p := by
  unfold cosfac qP
  rw [Real.cos_sq']
  have h1 : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero t).mpr ht)
  have h2 : t.val < p := ZMod.val_lt t
  have := sin_sq_le_aux h1 h2
  linarith

lemma ep_add_ep_neg (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    ep p c + ep p (-c) = ((2 * Real.cos (2 * Real.pi * (c.val : ℝ) / p) : ℝ) : ℂ) := by
  have h1 : ep p c = Complex.exp (((2 * Real.pi * (c.val : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
    unfold ep
    congr 1
    push_cast
    ring
  have h2 : ep p (-c) = Complex.exp (-((2 * Real.pi * (c.val : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
    rw [← conj_ep, h1, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1, h2, ← Complex.two_cos, Complex.ofReal_mul, Complex.ofReal_cos]
  norm_num

lemma factor_eq (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (1 / 4 : ℂ) * (2 + ep p c + ep p (-c)) = ((cosfac p c : ℝ) : ℂ) := by
  rw [add_assoc, ep_add_ep_neg]
  unfold cosfac
  have : Real.cos (2 * Real.pi * (c.val : ℝ) / p) =
      Real.cos (2 * (Real.pi * (c.val : ℝ) / p)) := by
    congr 1; ring
  rw [Real.cos_sq, this]
  push_cast
  ring

/-- Summing over the fibres of a map. -/
lemma sum_fiber_mul {U H : Type*} [Fintype U] [Fintype H] [DecidableEq H] (g : U → H)
    (W : U → ℂ) (φ : H → ℂ) :
    ∑ h, (∑ u ∈ Finset.univ.filter (fun u => g u = h), W u) * φ h = ∑ u, W u * φ (g u) := by
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

lemma ep_sum (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] (f : ι → ZMod p) :
    ep p (∑ r, f r) = ∏ r, ep p (f r) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ep_add, ih]

/-- The multiplier of the bit-difference law. -/
theorem dirFourier_bitDiffLaw (p : ℕ) [Fact p.Prime] {n : ℕ} (χ : Fin n → Bool) (a : ZMod p)
    (ξ : Fin n → ZMod p) :
    dirFourier p (bitDiffLaw p χ a) ξ =
      ((∏ r, (if χ r = true then cosfac p (ξ r * a) else 1) : ℝ) : ℂ) := by
  classical
  unfold dirFourier bitDiffLaw
  simp only [Complex.ofReal_sum]
  rw [sum_fiber_mul (fun u : (Fin n → Bool) × (Fin n → Bool) =>
      a • (maskBits p χ u.2 - maskBits p χ u.1))
    (fun _ => (((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ)) (fun h => ep p (-(ξ ⬝ᵥ h)))]
  set ψ : Fin n → Bool × Bool → ℂ := fun r b =>
    (1 / 4 : ℂ) * ep p (-(ξ r * a * ((if χ r = true then ((b.2.toNat : ℕ) : ZMod p) else 0) -
      (if χ r = true then ((b.1.toNat : ℕ) : ZMod p) else 0)))) with hψ
  have hu : ∀ u : (Fin n → Bool) × (Fin n → Bool),
      (((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
        ep p (-(ξ ⬝ᵥ (a • (maskBits p χ u.2 - maskBits p χ u.1)))) =
      ∏ r, ψ r (u.1 r, u.2 r) := by
    intro u
    simp only [hψ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have h1 : ep p (-(ξ ⬝ᵥ (a • (maskBits p χ u.2 - maskBits p χ u.1)))) =
        ∏ r, ep p (-(ξ r * a * ((if χ r = true then ((u.2 r).toNat : ZMod p) else 0) -
          (if χ r = true then ((u.1 r).toNat : ZMod p) else 0)))) := by
      rw [dotProduct, ← Finset.sum_neg_distrib, ep_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, maskBits]
      ring_nf
    rw [h1]
    push_cast
    rw [← mul_pow]
    norm_num
  simp_rw [hu]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).sum_comp
    (fun u : (Fin n → Bool) × (Fin n → Bool) => ∏ r, ψ r (u.1 r, u.2 r))]
  simp only [Equiv.arrowProdEquivProdArrow_apply]
  rw [sum_pi_prod_eq (fun r (b : Bool × Bool) => ψ r b)]
  push_cast
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [hψ, Fintype.sum_prod_type, Fintype.sum_bool]
  cases hχ : χ r
  · simp [ep_zero]
    norm_num
  · simp only [ite_true, Bool.toNat_true, Bool.toNat_false]
    rw [← factor_eq]
    simp [ep_zero]
    ring

/-- The mask `{r : χ r ∧ m r}`. -/
def maskSet {n : ℕ} (χ m : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun r => χ r = true ∧ m r = true

/-- The refresh law `ν_χ`: a mixture of the uniform laws on the coordinate subgroups
`𝔽_p^{χ ∩ M}`, with `M` a Bernoulli(`q`) mask. -/
def refreshLaw (p : ℕ) [Fact p.Prime] {n : ℕ} (q : ℝ) (χ : Fin n → Bool)
    (h : Fin n → ZMod p) : ℝ :=
  ∑ m : Fin n → Bool, (∏ r, bern q (m r)) * unifSub p (maskSet χ m) h

/-- The coordinate factor of the refresh multiplier. -/
def rfac (p : ℕ) (q : ℝ) (c : Bool) (x : ZMod p) : ℝ :=
  if c = true ∧ x ≠ 0 then 1 - q else 1

theorem dirFourier_refreshLaw (p : ℕ) [Fact p.Prime] {n : ℕ} (q : ℝ) (χ : Fin n → Bool)
    (ξ : Fin n → ZMod p) :
    dirFourier p (refreshLaw p q χ) ξ = ((∏ r, rfac p q (χ r) (ξ r) : ℝ) : ℂ) := by
  classical
  unfold dirFourier refreshLaw
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ m : Fin n → Bool,
      ∑ h : Fin n → ZMod p, ((((∏ r, bern q (m r)) * unifSub p (maskSet χ m) h : ℝ)) : ℂ) *
        ep p (-(ξ ⬝ᵥ h)) =
      ((∏ r, bern q (m r) : ℝ) : ℂ) * (if ∀ r, (χ r = true ∧ m r = true) → ξ r = 0
        then 1 else 0) := by
    intro m
    have := dirFourier_unifSub p (maskSet χ m) ξ
    unfold dirFourier at this
    simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, this]
    congr 1
    simp [maskSet]
  simp_rw [h1]
  have h2 : ∀ m : Fin n → Bool, (if ∀ r, (χ r = true ∧ m r = true) → ξ r = 0 then (1 : ℂ) else 0) =
      ∏ r, (if (χ r = true ∧ m r = true) → ξ r = 0 then (1 : ℂ) else 0) := by
    intro m
    rw [Fintype.prod_boole]
    congr
  simp_rw [h2, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [sum_pi_prod_eq (fun r (b : Bool) => ((bern q b : ℝ) : ℂ) *
    (if (χ r = true ∧ b = true) → ξ r = 0 then (1 : ℂ) else 0))]
  refine Finset.prod_congr rfl fun r _ => ?_
  unfold rfac
  simp only [Fintype.sum_bool, bern]
  by_cases h : χ r = true <;> by_cases hx : ξ r = 0 <;> simp [h, hx]

lemma aSc_ne_zero (p : ℕ) [Fact p.Prime] {s : ℕ} (hkp : s + 1 ≤ p) (i : Fin (s + 1)) (ℓ : Fin s) :
    aSc p i ℓ ≠ 0 := by
  unfold aSc compScalar
  rw [sub_ne_zero]
  intro h
  exact Fin.succAbove_ne i ℓ (natCast_fin_injective p s hkp h).symm

lemma bitDiffLaw_nonneg (p : ℕ) [Fact p.Prime] {n : ℕ} (χ : Fin n → Bool) (a : ZMod p) (h : Fin n → ZMod p) :
    0 ≤ bitDiffLaw p χ a h := by
  unfold bitDiffLaw
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma refreshLaw_nonneg (p : ℕ) [Fact p.Prime] {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (χ : Fin n → Bool) (h : Fin n → ZMod p) : 0 ≤ refreshLaw p q χ h := by
  unfold refreshLaw
  refine Finset.sum_nonneg fun m _ => mul_nonneg
    (Finset.prod_nonneg fun r _ => bern_nonneg hq0 hq1 _) ?_
  unfold unifSub
  split_ifs
  · positivity
  · exact le_rfl

/-- **Step 5.** The first comparison: replacing the bit-difference laws by the refresh law. -/
theorem bitDiff_le_refresh (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : 0 < s) (hkp : s + 1 ≤ p)
    (i : Fin (s + 1)) (f : (Fin n → ZMod p) → ℂ) (χ : Fin n → Bool) :
    (localCubeForm p s f (fun ℓ => bitDiffLaw p χ (aSc p i ℓ))).re ≤
      (localCubeForm p s f (fun _ => refreshLaw p (qP p) χ)).re := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq0 : 0 ≤ qP p := (qP_pos hp2).le
  have hq1 : qP p ≤ 1 := qP_le_one p
  refine (localCubeForm_le_of_forall p s hs f _ _ (fun ℓ h => bitDiffLaw_nonneg p χ _ h)
    (fun ℓ h => refreshLaw_nonneg p hq0 hq1 χ h) ?_ ?_ ?_).2.2
  · intro ℓ ξ
    rw [dirFourier_bitDiffLaw]; exact Complex.ofReal_im _
  · intro ℓ ξ
    rw [dirFourier_refreshLaw]; exact Complex.ofReal_im _
  · intro ℓ ξ
    rw [dirFourier_bitDiffLaw, dirFourier_refreshLaw, Complex.ofReal_re, Complex.ofReal_re]
    refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
    · split_ifs
      · exact cosfac_nonneg _ _
      · exact zero_le_one
    · unfold rfac
      by_cases hχ : χ r = true
      · by_cases hx : ξ r = 0
        · simp [hχ, hx, cosfac_zero]
        · have hne : ξ r * aSc p i ℓ ≠ 0 := mul_ne_zero hx (aSc_ne_zero p hkp i ℓ)
          simp only [hχ, ite_true, true_and, hx, ne_eq, not_false_eq_true]
          exact cosfac_le hne
      · simp [hχ]

end LocalCubeThm
end RestrictedAP
