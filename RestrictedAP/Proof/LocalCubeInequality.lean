module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.StepAlphabet
public import RestrictedAP.Frozen.FaceGowersMass
public import RestrictedAP.Frozen.ProgressionAvg
public import RestrictedAP.Frozen.ThetaPK
import Mathlib
import RestrictedAP.LocalCube.Thm.Refresh

/-!
# Proof of `RestrictedAP.local_cube_inequality`

The proof of Theorem 3.1 (`thm:general-local-cube`, source lines 605-615 and 727-919). The helper
modules `RestrictedAP.LocalCube.Thm.*` carry the steps:

* `Pushforward`, `Sampling`: Step 1 (binomial mixture and the sampling representation of `(x, d)`);
* `BitCube`, `Reduction`: Steps 2-4 (box Cauchy-Schwarz, the bit cube, `eq:kap-bit-cube`);
* `Multiplier`: Step 5 (multipliers of the bit-difference laws, first comparison);
* `Refresh`: Steps 6-7 (direction masks, common face, retention).

This module assembles them.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

open RestrictedAP RestrictedAP.LocalCubeThm

/-- **Theorem 3.1** (the statement of `RestrictedAP.local_cube_inequality`). -/
theorem local_cube_inequality_explicit (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p)
    (n : ℕ) (i : Fin k) (f : Fin k → (Fin n → ZMod p) → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1) :
    ‖progressionAvg p k n (stepAlphabet p k) f‖ ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (f i) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  obtain ⟨ρ, hρ0, hρ1, hmix⟩ := exists_mixture hk
  simp only [Nat.add_sub_cancel] at hρ0 hρ1 hmix ⊢
  obtain ⟨hτ0, hτ1⟩ := tauK_mem_Ioo hk
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq0 : 0 ≤ qP p := (qP_pos hp2).le
  have hq1 : qP p ≤ 1 := qP_le_one p
  have hWχ : ∀ χ : Fin n → Bool, 0 ≤ ∏ r, bern (tauK (s + 1)) (χ r) := fun χ =>
    Finset.prod_nonneg fun r _ => bern_nonneg hτ0.le hτ1.le _
  have h1 := norm_progressionAvg_pow_le p hs hkp (tauK (s + 1)) hτ0.le hτ1.le ρ hρ0 hρ1 hmix i f hf
  calc ‖progressionAvg p (s + 1) n (stepAlphabet p (s + 1)) f‖ ^ 2 ^ s
      ≤ ∑ χ : Fin n → Bool, (∏ r, bern (tauK (s + 1)) (χ r)) *
        (localCubeForm p s (f i) (fun ℓ => bitDiffLaw p χ (aSc p i ℓ))).re := h1
    _ ≤ ∑ χ : Fin n → Bool, (∏ r, bern (tauK (s + 1)) (χ r)) *
        (localCubeForm p s (f i) (fun _ => refreshLaw p (qP p) χ)).re :=
        Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
          (bitDiff_le_refresh p (by omega) hkp i (f i) χ) (hWχ χ)
    _ ≤ ∑ χ : Fin n → Bool, (∏ r, bern (tauK (s + 1)) (χ r)) *
        ∑ m : Fin s → Fin n → Bool, (∏ ℓ, ∏ r, bern (qP p) (m ℓ r)) *
          faceVal p s (f i) (interSet χ m) :=
        Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
          (refresh_le_face p (by omega) (f i) χ hq0 hq1) (hWχ χ)
    _ = bernoulliMaskExpect n (tauK (s + 1) * qP p ^ s) (faceVal p s (f i)) := by
        rw [← retention n s (tauK (s + 1)) (qP p) (faceVal p s (f i))]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = faceGowersMass p n s (thetaPK p (s + 1)) (f i) := by
        unfold faceGowersMass thetaPK faceVal
        simp only [Nat.add_sub_cancel]

/-- **Theorem 3.1** (form used by the frozen theorem): the data are implicit and the hypotheses are found by
`assumption`, so that the frozen body `by exact RestrictedAP.Proof.local_cube_inequality`
elaborates against the frozen binders. -/
theorem local_cube_inequality {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k := by assumption)
    (hkp : k ≤ p := by assumption) {n : ℕ} {i : Fin k}
    {f : Fin k → (Fin n → ZMod p) → ℂ} (hf : ∀ j x, ‖f j x‖ ≤ 1 := by assumption) :
    ‖progressionAvg p k n (stepAlphabet p k) f‖ ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (f i) :=
  local_cube_inequality_explicit p k hk hkp n i f hf

end RestrictedAP.Proof
