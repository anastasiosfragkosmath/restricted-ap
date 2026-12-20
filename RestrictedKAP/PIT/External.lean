module

public import RestrictedKAP.PIT.Defs
public import RestrictedAPInverse.Frozen.U3InverseOdd
public import RestrictedAPInverse.Marton.ApproxHom
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import AddCombi.Convolution.Finite.Order
public import AddCombi.Mathlib.Algebra.GroupWithZero.Indicator
public import AddCombi.Mathlib.Algebra.Order.GroupWithZero.Indicator
public import AddCombi.Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.Group.Pointwise.Finset.Density
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Group.DenselyOrdered
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Star.Conjneg
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.CastCard
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.NNRat.BigOperators
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Units
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Probability.Independence.Integration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Semicontinuity.Lindelof
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import PFR.Mathlib.Data.ZMod.Basic
public import RestrictedAPInverse.Additive.AddQuad2
public import RestrictedAPInverse.Assembly.AfterNearlyLinear
public import RestrictedAPInverse.Assembly.Constants
public import RestrictedAPInverse.Proof.U3InverseOdd

/-!
# External inputs of [PIT26]

[PIT26, §1.2 "Other inputs"] uses, besides the polynomial `U³` inverse theorem:

1. **Gowers–Green–Manners–Tao, Corollary 1.2** — the base case `s = 3`. It is *proved* in the base
   formalization as `RestrictedAPInverse.u3_inverse_odd`; nothing to do here.
2. **Chen–Ye, Theorem 1.1** — `ar(T) ≤ pr(T) ≤ C_a ar(T)` for `a`-linear forms, `a ≥ 2`.
   (The base proves Milićević's weaker `pr ≤ C (1 + ar)^D` as
   `RestrictedAPInverse.LukaRank.strongInvThm`; [PIT26] needs the linear bound.)
3. **Milićević, Theorem 9** — the graph form of polynomial Freiman–Ruzsa over `𝔽_p`.
4. **Matrix stability** (proved in [PIT26, Appendices A–B], adapted from [2]).

Items 2 and 4 are proved in `ChenYeFinal.lean` and `MatrixStabilityFinal.lean`; item 3 is proved here.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT

open RestrictedAP

/- **Chen–Ye, Theorem 1.1** (`chen_ye`) is proved in `ChenYeFinal.lean`
(`RestrictedKAP.PIT.chen_ye`, from `ChenYe.Final.chen_ye_final`). -/

/-- **Milićević, Theorem 9** (graph form of polynomial Freiman–Ruzsa, cited by [PIT26]). If
`φ : H → W`, `H ⊆ G`, respects at least `η |G|³` additive quadruples of `H`, then `φ` agrees with a
global affine map on at least `c_p η^{C_p} |G|` points of `H`. -/
theorem graph_pfr (p : ℕ) [Fact p.Prime] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G W : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]
        [AddCommGroup W] [Module (ZMod p) W] [Fintype W] [DecidableEq W]
        (H : Finset G) (φ : G → W) (η : ℝ), 0 < η →
        η * (Fintype.card G : ℝ) ^ 3 ≤
            ((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun q =>
                q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
                  φ q.1.1 + φ q.1.2 = φ q.2.1 + φ q.2.2).card : ℝ) →
          ∃ A : G →ᵃ[ZMod p] W,
            c * η ^ C * Fintype.card G ≤ ((H.filter fun h => φ h = A h).card : ℝ) := by
  classical
  obtain ⟨C, hC, hmain⟩ := RestrictedAPInverse.Marton.approxHom_structure p
  refine ⟨1, C, one_pos, hC, ?_⟩
  intro G W _ _ _ _ _ _ _ _ H φ η hη hcount
  have hinj : ((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun q =>
                q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
                  φ q.1.1 + φ q.1.2 = φ q.2.1 + φ q.2.2).card) ≤
      (Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ H ∧ t.2.1 ∈ H ∧ t.1 + t.2.2 ∈ H ∧ t.2.1 + t.2.2 ∈ H ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card := by
    apply Finset.card_le_card_of_injOn (fun q => (q.1.1, q.2.2, q.2.1 - q.1.1))
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, e1, e2⟩ := hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have e3 : q.2.2 + (q.2.1 - q.1.1) = q.1.2 := by
        have : q.1.2 = q.2.1 + q.2.2 - q.1.1 := by
          rw [eq_sub_iff_add_eq, add_comm]; exact e1
        rw [this]; abel
      have e4 : q.1.1 + (q.2.1 - q.1.1) = q.2.1 := by abel
      rw [e3, e4]
      refine ⟨h1, h4, h3, h2, ?_⟩
      rw [sub_eq_sub_iff_add_eq_add, add_comm (φ q.1.2)]; exact e2.symm
    · intro q hq q' hq' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨a1, a2, a3⟩ := h
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hq hq'
      have b1 : q.1.2 = q'.1.2 := by
        have := hq.2.1; have := hq'.2.1
        have e : q.1.2 = q.2.1 + q.2.2 - q.1.1 := by rw [← sub_eq_zero, ← hq.2.1]; abel
        have e' : q'.1.2 = q'.2.1 + q'.2.2 - q'.1.1 := by rw [← sub_eq_zero, ← hq'.2.1]; abel
        rw [e, e', a1, a2]
        have : q.2.1 = q'.2.1 := by
          have := a3; rw [a1] at this; exact sub_left_injective this
        rw [this]
      have b3 : q.2.1 = q'.2.1 := by
        rw [a1] at a3; exact sub_left_injective a3
      exact Prod.ext (Prod.ext a1 b1) (Prod.ext b3 a2)
  have hT : η * (Fintype.card G : ℝ) ^ 3 ≤ ((Finset.univ.filter fun t : G × G × G =>
              t.1 ∈ H ∧ t.2.1 ∈ H ∧ t.1 + t.2.2 ∈ H ∧ t.2.1 + t.2.2 ∈ H ∧
                φ (t.1 + t.2.2) - φ t.1 = φ (t.2.1 + t.2.2) - φ t.2.1).card : ℝ) :=
    hcount.trans (by exact_mod_cast hinj)
  obtain ⟨Φ, hΦ, hagree⟩ := hmain G W H φ η hη (by convert hT)
  let L : G →+ W := AddMonoidHom.mk' (fun x => Φ x - Φ 0) (by
    intro x y
    have := hΦ x y 0
    simp only [sub_zero] at this
    rw [this]; abel)
  let Lℓ : G →ₗ[ZMod p] W := AddMonoidHom.toZModLinearMap p L
  refine ⟨⟨Φ, Lℓ, ?_⟩, ?_⟩
  · intro p' v
    have := hΦ v p' 0
    simp only [sub_zero] at this
    show Φ (v + p') = (Φ v - Φ 0) + Φ p'
    rw [add_comm v p'] at this ⊢
    rw [this]; abel
  · rw [one_mul]; convert hagree using 4

/- **Matrix stability** (`matrix_stability`) is proved in `MatrixStabilityFinal.lean`. -/

end RestrictedKAP.PIT
