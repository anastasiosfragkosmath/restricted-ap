module

public import RestrictedAP.Frozen.Definitions
public import RestrictedKAP.PIT.DetProved1

/-!
# Proof of `RestrictedAP.common_physical_factors_det`

Theorem 1.3 of hexagon 2612.01742, part `Det_d`: `RestrictedKAP.PIT.common_physical_factors_det`
(`RestrictedKAP/PIT/DetProved1.lean`). Its vocabulary (`RestrictedAPInverse.IsFormOn`,
`RestrictedKAP.PIT.prank`, `RestrictedKAP.PIT.InIdealOf`) has the same definitions as the frozen
`IsCoordForm`, `partitionRank` and `InFormIdeal`, so the statements agree by unfolding.
The data are implicit and the hypotheses `by assumption` auto-parameters, so that the frozen body is
`by exact RestrictedAP.Proof.common_physical_factors_det`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP.Proof

/-- The frozen statement, with explicit binders. -/
theorem common_physical_factors_det_explicit (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, IsCoordForm p Finset.univ (T a)) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * 𝔼 a : Λ, (partitionRank p (T a) : ℝ) ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ IsCoordForm p (J j) (φ j)) ∧
          ∀ a, InFormIdeal p J φ (T a) := by
  obtain ⟨C, hC, h⟩ := RestrictedKAP.PIT.common_physical_factors_det p hp d hd hdp
  exact ⟨C, hC, fun G _ _ _ Λ _ _ _ T hT hf => h G Λ T hT hf⟩

/-- The form used by the frozen theorem `RestrictedAP.common_physical_factors_det`. -/
theorem common_physical_factors_det {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p := by assumption) {d : ℕ} (hd : 2 ≤ d := by assumption)
    (hdp : d < p := by assumption) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, IsCoordForm p Finset.univ (T a)) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * 𝔼 a : Λ, (partitionRank p (T a) : ℝ) ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ IsCoordForm p (J j) (φ j)) ∧
          ∀ a, InFormIdeal p J φ (T a) :=
  common_physical_factors_det_explicit p hp d hd hdp

end RestrictedAP.Proof
