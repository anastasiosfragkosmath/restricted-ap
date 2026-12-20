module

public import RestrictedKAP.PIT.ScalarAssembly
public import RestrictedAP.Unconditional.Glue
public import RestrictedAP.Fourier.Basic
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Int.Range
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import RestrictedAPInverse.AlmostPeriodic.Rbr
public import RestrictedAPInverse.Combinatorics.Absg
public import RestrictedAPInverse.Extension.MainThm
public import RestrictedAPInverse.Mil26F.Phase3HoldsMain
public import RestrictedAPInverse.Mil26F.Phase4MainStmt
public import RestrictedAPInverse.Proof.MLExt.MainThm
public import RestrictedAPInverse.Proof.MLExt.QrExtension
public import RestrictedAPInverse.Proof.Mil26.Absg
public import RestrictedAPInverse.Proof.Mil26.Invhomm
public import RestrictedAPInverse.Proof.Mil26.Rbrlemma
public import RestrictedAPInverse.Proof.UkInverseQuasipoly

/-!
# The induction on the norm ([PIT26, Proposition 1.2]) and the passage from `s - 1` to `s`

* `inverseHolds_three` : the case `s = 3` of Theorem 1.1, from
  `RestrictedAPInverse.u3_inverse_odd` (GGMT, proved in the base formalization) by replacing
  `η ≤ 1/2` with `min η (1/2)`.
* `norm_induction` : **Proposition 1.2**, proved from the Section 6 steps in
  `RestrictedKAP.PIT.ScalarInduction` (`norm_induction_of_steps`).
* `inverseHolds_of_norm_induction` : composing Proposition 1.2 with Theorem 1.1 at order `s - 1`
  ("In particular one can take `c_{p,s} = c_{p,s-1} p^{-A C_{p,s-1}}`, `C_{p,s} = A C_{p,s-1}`").
* `inverseHolds_succ` : the inductive step, proved from the two previous items.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT

open RestrictedAP

/-- **[PIT26, Theorem 1.1] at `s = 3`**, for odd `p`, with `0 < c ≤ 1`. -/
theorem inverseHolds_three (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p 3 c C := by
  obtain ⟨c, C, hc, hC, H⟩ := RestrictedAPInverse.u3_inverse_odd
  set C₀ : ℝ := C * (p : ℝ) ^ 3 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hh : (0 : ℝ) < (1 / 2) ^ C₀ := by positivity
  have hh1 : ((1 : ℝ) / 2) ^ C₀ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hC₀0
  refine ⟨min c 1 * (1 / 2) ^ C₀, C₀, mul_pos (lt_min hc one_pos) hh, ?_, hC₀0, ?_⟩
  · calc min c 1 * (1 / 2) ^ C₀ ≤ 1 * 1 :=
          mul_le_mul (min_le_right _ _) hh1 hh.le zero_le_one
      _ = 1 := by ring
  intro n f hf δ hδ hδ1 hfδ
  have hη : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨φ, hφ, hcorr⟩ := H p hp n f hf (min δ (1 / 2)) hη (min_le_right _ _)
    (by rw [← RestrictedAP.gowersNorm_eq_inverse]; exact (min_le_left _ _).trans hfδ)
  refine ⟨φ, by simpa using hφ, le_trans ?_ (by simp only [RestrictedAP.ep_eq_inverse]; exact hcorr)⟩
  -- `min c 1 · (1/2)^C₀ · δ^C₀ ≤ c · (min δ (1/2))^C₀`
  have h2 : δ * (1 / 2) ≤ min δ (1 / 2) := le_min (by linarith) (by nlinarith)
  have h3 : (δ * (1 / 2)) ^ C₀ ≤ (min δ (1 / 2)) ^ C₀ :=
    Real.rpow_le_rpow (by positivity) h2 hC₀0
  rw [Real.mul_rpow hδ.le (by norm_num)] at h3
  calc min c 1 * (1 / 2) ^ C₀ * δ ^ C₀ = min c 1 * (δ ^ C₀ * (1 / 2) ^ C₀) := by ring
    _ ≤ c * (min δ (1 / 2)) ^ C₀ :=
        mul_le_mul (min_le_left _ _) h3 (by positivity) hc.le

-- `norm_induction` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

/-- Composing Proposition 1.2 with Theorem 1.1 at order `s - 1`: with `A ≥ 1` as in
Proposition 1.2, `c_{p,s} = c' p^{-A C'}` and `C_{p,s} = A C'` work at order `s`. -/
theorem inverseHolds_of_norm_induction (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s)
    {c' C' A : ℝ} (hc' : 0 < c') (hc'1 : c' ≤ 1) (hC' : 0 ≤ C') (hA : 1 ≤ A)
    (hprev : InverseHolds p (s - 1) c' C')
    (hnorm : ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
            ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ s - 1 ∧
              (p : ℝ) ^ (-(A * (1 + Real.logb p (1 / δ)))) ≤
                gowersNorm (s - 1) fun x => f x * ep p (-MvPolynomial.eval x Q)) :
    InverseHolds p s (c' * (p : ℝ) ^ (-(A * C'))) (A * C') := by
  intro n f hf δ hδ hδ1 hfδ
  obtain ⟨Q, hQ, hQn⟩ := hnorm n f hf δ hδ hδ1 hfδ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set L := Real.logb p (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg hp1 (by rw [le_div_iff₀ hδ]; linarith)
  set η : ℝ := (p : ℝ) ^ (-(A * (1 + L))) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hp0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by nlinarith)
  set g : (Fin n → ZMod p) → ℂ := fun x => f x * ep p (-MvPolynomial.eval x Q) with hg
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    simp only [hg, norm_mul, RestrictedAP.norm_ep, mul_one]; exact hf x
  obtain ⟨P, hP, hcorr⟩ := hprev n g hg1 η hη0 hη1 hQn
  refine ⟨Q + P, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add Q P).trans (max_le hQ ?_)
    exact hP.trans (by omega)
  · have hint : (fun x => f x * ep p (-MvPolynomial.eval x (Q + P))) =
        fun x => g x * ep p (-MvPolynomial.eval x P) := by
      funext x
      simp only [hg, map_add, neg_add, RestrictedAP.ep_add, mul_assoc]
    rw [hint]
    refine le_trans (le_of_eq ?_) hcorr
    -- `c' p^{-AC'} δ^{AC'} = c' η^{C'}`, since `δ = p^{-L}`
    have hδL : δ = (p : ℝ) ^ (-L) := by
      rw [hL, Real.rpow_neg hp0.le, Real.rpow_logb hp0 hp1.ne' (by positivity), one_div, inv_inv]
    rw [hδL, hη, mul_assoc, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0, ← Real.rpow_mul hp0.le]
    congr 2
    ring

-- `inverseHolds_succ` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end RestrictedKAP.PIT
