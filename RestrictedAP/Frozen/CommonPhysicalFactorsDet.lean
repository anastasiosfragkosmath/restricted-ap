module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.Definitions
import RestrictedAP.Proof.CommonPhysicalFactorsDet

/-!
# Frozen: `RestrictedAP.common_physical_factors_det`

The statement as proposed for the revision of December 17, 2026, for the author's approval; it is
the only declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Common physical factors, part `Det_d`** (hexagon 2612.01742, Theorem 1.3, lines 130-139 of
its source). Let `p ≥ 5` be prime and `2 ≤ d < p`. There is `C > 0` such that for every additive
map `T : Λ → W_{[d]}` into the `d`-linear forms on `∏ᵢ Gᵢ` (finite `𝔽_p`-spaces) there are at most
`C 𝔼_a pr(T_a)` forms `φ_j`, each on a nonempty proper subset `J_j ⊊ [d]`, whose ideal contains
every `T_a`. -/
theorem common_physical_factors_det (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d)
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
          ∀ a, InFormIdeal p J φ (T a) :=
  by exact RestrictedAP.Proof.common_physical_factors_det

end RestrictedAP
