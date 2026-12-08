module

public import RestrictedAP.Frozen.Definitions
public import RestrictedAP.Basic.GowersNorm
public import RestrictedAP.Fourier.Basic
public import RestrictedAP.Fourier.U2
public import RestrictedAP.Comb.Toolbox
public import RestrictedAP.Comb.Embedding
public import RestrictedAP.Comb.Boolean
public import RestrictedAP.Comb.Annihilation
public import RestrictedAP.Prob.Bernoulli
public import RestrictedAP.Prob.Chernoff
public import RestrictedAP.Prob.Mixture
public import RestrictedAP.Prob.Parameters
public import RestrictedAP.Toolbox.BoxCS
public import RestrictedAP.Toolbox.GowersRecursion
public import RestrictedAP.Toolbox.LogIneq
public import RestrictedAP.Toolbox.Telescope
public import RestrictedAP.Unconditional.Glue
public import RestrictedAP.Unconditional.TowerCompare
public import RestrictedAP.LocalCube.Directional
public import RestrictedAP.LocalCube.FaceIdentity
public import RestrictedAP.LocalCube.Subgroup
public import RestrictedAP.Transfer.Defs
public import RestrictedAP.Transfer.Step1
public import RestrictedAP.Transfer.Carrier
public import RestrictedAP.Transfer.Face
public import RestrictedAP.Transfer.Local
public import RestrictedAP.Transfer.Increment
public import RestrictedAP.Transfer.Threshold
public import RestrictedAP.Iteration.Basic
public import RestrictedAP.Iteration.Count
public import RestrictedAP.Iteration.Refined
public import RestrictedAP.Conversion.Common
public import RestrictedAP.Conversion.Iterates
public import RestrictedAP.Conversion.Polynomial
public import RestrictedAP.Conversion.Quasipolynomial
public import RestrictedAP.Conversion.Tower
public import RestrictedAP.Density.Basic
public import RestrictedAP.InverseGlue.Basic
public import RestrictedAP.InverseGlue.Concrete
public import RestrictedAP.InverseGlue.Increment
public import RestrictedAP.InverseGlue.IncrementQuasi
public import RestrictedAP.InverseGlue.IncrementTower
public import RestrictedAP.Assembly.PartitionGlue
public import RestrictedAP.Assembly.Bridge
public import RestrictedAP.Assembly.Regimes
public import RestrictedAP.Assembly.Final

/-!
# Restricted `k`-term progressions in `𝔽_p^n`

Root module: the frozen source-facing definitions and the proved library. The seven frozen main
theorems (`RestrictedAP/Frozen/*`, one declaration per file) and their proofs
(`RestrictedAP/Proof/*`) are built by `lake build` through the library glob; `Solution.lean`
states them for Comparator.
-/
