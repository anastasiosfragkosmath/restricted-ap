module

public import RestrictedAP.Assembly.Final
public import RestrictedAP.Proof.LocalCubeInequality
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Forward.State.Initial
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.PersistentHashSet
public import ImportGraph.Lean.Environment
public import ImportGraph.Lean.List
public import ImportGraph.Lean.PHashSet
public import ImportGraph.Lean.Syntax
public import ImportGraph.Util.Modules
public import ImportGraph.WorkspaceModel.Summary.Cache
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.HierarchyDesign
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Units
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.NumberTheory.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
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
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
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
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology
public import Plausible.ArbitraryFueled
public import RestrictedAP.Comb.Annihilation
public import RestrictedAP.Conversion.Iterates
public import RestrictedAP.LocalCube.Thm.Refresh
public import RestrictedAP.Partition.Compose
public import RestrictedAP.Partition.Params
public import RestrictedAP.Partition.Restrict

/-!
# The polynomial-shape bound for every `4 ≤ k ≤ p` (revision of December 17, 2026)

Theorem 1.2 of the revised paper gives, for `4 ≤ k ≤ p`,
`r_{p,k}(n) ≤ C (log log n)^{-1/(K_{p,k}-1)}` with `K_{p,k} = k (2^{k-1} + C_{p,k-1})`, where
`C_{p,k-1}` is the exponent of a polynomial `U^{k-1}` inverse bound. Corollary 6.5(a) of the
revision proves this from any polynomial inverse bound, via the dyadic iteration
(Proposition 6.3 of the revision).

The base formalization (`RestrictedAP`, PALOMAR-2026-12-08-000035 v1) already contains the dyadic
iteration (its `Iteration/Refined.lean`, `Conversion/Polynomial.lean`) and the general regime
lemma `restrictedAPDensity_le_loglog_pow_of_kappa_lt_one`; it states the polynomial row only for
`k = 4`. This file states and proves it for every `4 ≤ k ≤ p`, conditional on the inverse bound,
exactly as `restricted_four_ap_bound_polynomial` does for `k = 4`.
-/

@[expose] public section

open Filter Topology

namespace RestrictedKAP

open RestrictedAP

/-- `K_{p,k} = k (2^{k-1} + B)` for an inverse exponent `B`. -/
noncomputable def polyExponentK (k : ℕ) (B : ℝ) : ℝ := (k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B)

theorem one_lt_polyExponentK {k : ℕ} (hk : 4 ≤ k) {B : ℝ} (hB : 0 ≤ B) :
    1 < polyExponentK k B := by
  unfold polyExponentK
  have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

/-- **Corollary 6.5(a) for `4 ≤ k ≤ p`**, conditional on the local cube conclusion. -/
theorem restricted_kap_bound_polynomial_of_localCube (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 4 ≤ k) (hkp : k ≤ p) (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hinv : HasInverseBound p (k - 1) fun t => c * min t (1 / 2) ^ B)
    (hLC : LocalCubeConclusion p k) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  have hB1 : 1 ≤ B := one_le_of_hasInverseBound_powMin (by omega) hc hinv
  obtain ⟨h1, h2, h3, h4⟩ := hinv.normalize (powMin_monotoneOn hc hB) (powMin_pos hc B)
  obtain ⟨c', hc', hΔ⟩ := incrDelta_powMin_lower (k := k) (by omega) hc hB1
  exact restrictedAPDensity_le_loglog_pow_of_kappa_lt_one (by omega) hkp hLC h1 h2 h3 h4
    (partitionExponent_pos_le_one k).1 (kappa_lt_one hk)
    (partitionConst_pos p _ (by omega)) (partitionHyp_of_partition p k (by omega)) hc'
    (one_lt_polyExponentK hk hB) hΔ

/-- **Theorem 1.2, rows `4 ≤ k ≤ p`, conditional form.** If `c · min(t, 1/2)^B` is a polynomial
inverse bound for `U^{k-1}` over `𝔽_p`, then
`r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}` with `K = k (2^{k-1} + B)`, for all large `n`. -/
theorem restricted_kap_bound_polynomial (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (c B : ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hinv : HasInverseBound p (k - 1) fun t => c * min t (1 / 2) ^ B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  restricted_kap_bound_polynomial_of_localCube p k hk hkp c B hc hB hinv
    (fun n i f hf => RestrictedAP.Proof.local_cube_inequality_explicit p k (by omega) hkp n i f hf)

end RestrictedKAP
