module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.IsCombDirections
public import RestrictedAP.Frozen.AffineCombMap
public import RestrictedAP.Frozen.PartitionConst
public import RestrictedAP.Frozen.PartitionThreshold
import RestrictedAP.Proof.PolynomialConstantPartition

/-!
# Frozen: `RestrictedAP.polynomial_constant_partition`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Theorem 4.5 (simultaneous polynomial-constant partition, `thm:partition`,
lines 1224-1248).** Fix a prime `p` and `R, d ≥ 1`. The constant
`c_{p,R,d} = 2^{-∑_{j ≤ d} 1/(j-1)!} (pR)^{-∑_{j ≤ d} 1/j!}` exceeds `1/(8(pR)²)`, and for every
`n ≥ N_{p,R,d}` and all formal polynomials `P_1, …, P_R` over `𝔽_p` in `n` variables of degree at
most `d`, the space `𝔽_p^n` is partitioned into affine combinatorial subspaces, each of
dimension at least `c_{p,R,d} n^{1/d!}`, on each of which every `P_ℓ` is constant. The parts
are the images of the maps `affineCombMap (a c) (v c)` with `IsCombDirections (v c)`
(Definition 4.1); `∃! c` says that every point lies in exactly one part. -/
theorem polynomial_constant_partition (p : ℕ) [Fact p.Prime] (R d : ℕ) (hR : 1 ≤ R)
    (hd : 1 ≤ d) :
    1 / (8 * ((p : ℝ) * R) ^ 2) < partitionConst p R d ∧
      ∀ n : ℕ, partitionThreshold p R d ≤ n →
        ∀ P : Fin R → MvPolynomial (Fin n) (ZMod p), (∀ ℓ, (P ℓ).totalDegree ≤ d) →
          ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin n → ZMod p)
              (v : ∀ c, Fin (dim c) → Fin n → ZMod p),
            (∀ c, IsCombDirections (v c)) ∧
            (∀ x : Fin n → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c))) ∧
            (∀ c, partitionConst p R d * (n : ℝ) ^ ((1 : ℝ) / d.factorial) ≤ dim c) ∧
            ∀ c ℓ t t', MvPolynomial.eval (affineCombMap (a c) (v c) t) (P ℓ) =
              MvPolynomial.eval (affineCombMap (a c) (v c) t') (P ℓ) :=
  by exact RestrictedAP.Proof.polynomial_constant_partition

end RestrictedAP
