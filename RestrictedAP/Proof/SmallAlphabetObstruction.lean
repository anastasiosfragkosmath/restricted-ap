module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import RestrictedAP.Obstruction.Embedding
import RestrictedAP.Obstruction.Deficit
import RestrictedAP.Obstruction.Mass

/-!
# Proof of `RestrictedAP.small_alphabet_obstruction`

The proof of Proposition 8.2 (`prop:small-alphabet-obstruction`).  Step 1 is
`Obstruction.exists_int_embedding`, Step 3 is `Obstruction.gowersNorm_twist_pow_lt_one`, Step 4
is `Obstruction.faceGowersMass_tensorInput`; this file assembles Steps 2 and 5.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- **Proposition 8.2** (the statement of `RestrictedAP.small_alphabet_obstruction`). -/
theorem small_alphabet_obstruction_explicit (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p)
    (D : Finset (ZMod p)) (hD : D.Nonempty) (hDk : D.card < k) :
    (∃ a : Fin k → ZMod p → ℤ,
        (∀ x : ZMod p, ∀ d ∈ D, ∑ i : Fin k, a i (x + ((i : ℕ) : ZMod p) * d) = 0) ∧
          ∃ i : Fin k, ∃ u v : ZMod p, a i u ≠ a i v) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        ∃ f : (n : ℕ) → Fin k → (Fin n → ZMod p) → ℂ, ∃ i : Fin k,
          (∀ n j x, ‖f n j x‖ = 1) ∧
          (∀ n, progressionAvg p k n D (f n) = 1) ∧
          Tendsto (fun n => faceGowersMass p n r θ (f n i)) atTop (𝓝 0)) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ e : ℝ, 0 < e →
        ¬ ∀ (n : ℕ) (f : Fin k → (Fin n → ZMod p) → ℂ), (∀ j x, ‖f j x‖ ≤ 1) →
          ∀ i : Fin k, ‖progressionAvg p k n D f‖ ^ e ≤ faceGowersMass p n r θ (f i)) := by
  obtain ⟨a, ha, i₀, u₀, v₀, huv⟩ := Obstruction.exists_int_embedding k hk hkp D hD hDk
  have hirr : Irrational (√2) := irrational_sqrt_two
  generalize hs : √2 = s at hirr
  have part2 : ∀ r : ℕ, 2 ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∃ f : (n : ℕ) → Fin k → (Fin n → ZMod p) → ℂ, ∃ i : Fin k,
        (∀ n j x, ‖f n j x‖ = 1) ∧
        (∀ n, progressionAvg p k n D (f n) = 1) ∧
        Tendsto (fun n => faceGowersMass p n r θ (f n i)) atTop (𝓝 0) := by
    intro r hr θ hθ hθ1
    refine ⟨fun n j => Obstruction.tensorInput n (Obstruction.twist s (a j)), i₀, ?_, ?_, ?_⟩
    · intro n j x
      unfold Obstruction.tensorInput
      rw [norm_prod]
      exact Finset.prod_eq_one fun ℓ _ => Obstruction.norm_twist s (a j) (x ℓ)
    · intro n
      obtain ⟨d₀, hd₀⟩ := hD
      have hne : (Fintype.piFinset (fun _ : Fin n => D)).Nonempty :=
        ⟨fun _ => d₀, Fintype.mem_piFinset.mpr fun _ => hd₀⟩
      unfold progressionAvg
      have h1 : ∀ (x : Fin n → ZMod p), ∀ d ∈ Fintype.piFinset (fun _ : Fin n => D),
          ∏ j : Fin k, Obstruction.tensorInput n (Obstruction.twist s (a j))
            (x + ((j : ℕ) : ZMod p) • d) = 1 := by
        intro x d hd
        have hd' : ∀ ℓ, d ℓ ∈ D := Fintype.mem_piFinset.mp hd
        unfold Obstruction.tensorInput
        rw [Finset.prod_comm]
        refine Finset.prod_eq_one fun ℓ _ => ?_
        unfold Obstruction.twist
        rw [Obstruction.prod_phase]
        have h2 : ∑ j : Fin k, 2 * Real.pi * s *
            ((a j ((x + ((j : ℕ) : ZMod p) • d) ℓ) : ℤ) : ℝ) = 0 := by
          rw [← Finset.mul_sum]
          have := ha (x ℓ) (d ℓ) (hd' ℓ)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h3 : (∑ j : Fin k, ((a j (x ℓ + ((j : ℕ) : ZMod p) * d ℓ) : ℤ) : ℝ)) = 0 := by
            exact_mod_cast this
          rw [h3, mul_zero]
        rw [h2, Obstruction.phase_zero]
      rw [Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl (h1 x)]
      simp only [Finset.expect_const hne]
      exact Finset.expect_const Finset.univ_nonempty _
    · have hb := Obstruction.gowersNorm_twist_pow_lt_one (p := p) r (by omega) hirr (a i₀)
        ⟨u₀, v₀, huv⟩
      have hb0 : 0 ≤ gowersNorm r (Obstruction.twist s (a i₀)) ^ (2 ^ r) :=
        pow_nonneg (gowersCubeAvg_eq_ofReal r (by omega) _).1 _
      have hm : ∀ n, faceGowersMass p n r θ (Obstruction.tensorInput n (Obstruction.twist s (a i₀)))
          = (1 - θ + θ * gowersNorm r (Obstruction.twist s (a i₀)) ^ (2 ^ r)) ^ n := fun n =>
        Obstruction.faceGowersMass_tensorInput n r (by omega) θ _ (Obstruction.norm_twist s (a i₀))
      refine (tendsto_congr hm).mpr ?_
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)
  refine ⟨⟨a, ha, i₀, u₀, v₀, huv⟩, part2, ?_⟩
  intro r hr θ hθ hθ1 e he hall
  obtain ⟨f, i, hf1, hfp, hft⟩ := part2 r hr θ hθ hθ1
  have hge : ∀ n, 1 ≤ faceGowersMass p n r θ (f n i) := fun n => by
    have := hall n (f n) (fun j x => (hf1 n j x).le) i
    rwa [hfp n, norm_one, Real.one_rpow] at this
  obtain ⟨n, hn⟩ := (hft.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  exact absurd (hge n) (not_le.mpr hn)

/-- Proposition 8.2 in the form used by the frozen theorem `RestrictedAP.small_alphabet_obstruction`:
the same statement as `small_alphabet_obstruction_explicit`, with the data implicit and the hypotheses
as `by assumption` auto-parameters, so that the frozen body `by exact RestrictedAP.Proof.small_alphabet_obstruction`
elaborates against the frozen binders. -/
theorem small_alphabet_obstruction {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k := by assumption)
    (hkp : k ≤ p := by assumption) {D : Finset (ZMod p)} (hD : D.Nonempty := by assumption)
    (hDk : D.card < k := by assumption) :
    (∃ a : Fin k → ZMod p → ℤ,
        (∀ x : ZMod p, ∀ d ∈ D, ∑ i : Fin k, a i (x + ((i : ℕ) : ZMod p) * d) = 0) ∧
          ∃ i : Fin k, ∃ u v : ZMod p, a i u ≠ a i v) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        ∃ f : (n : ℕ) → Fin k → (Fin n → ZMod p) → ℂ, ∃ i : Fin k,
          (∀ n j x, ‖f n j x‖ = 1) ∧
          (∀ n, progressionAvg p k n D (f n) = 1) ∧
          Tendsto (fun n => faceGowersMass p n r θ (f n i)) atTop (𝓝 0)) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ e : ℝ, 0 < e →
        ¬ ∀ (n : ℕ) (f : Fin k → (Fin n → ZMod p) → ℂ), (∀ j x, ‖f j x‖ ≤ 1) →
          ∀ i : Fin k, ‖progressionAvg p k n D f‖ ^ e ≤ faceGowersMass p n r θ (f i)) :=
  small_alphabet_obstruction_explicit p k hk hkp D hD hDk

end RestrictedAP.Proof
