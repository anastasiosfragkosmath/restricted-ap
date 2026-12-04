module

public import RestrictedAP.Frozen.ProgressionAvg
public import RestrictedAP.Frozen.StepAlphabet
public import RestrictedAP.Frozen.FaceGowersMass
public import RestrictedAP.Frozen.ThetaPK
public import RestrictedAP.Frozen.IsCombDirections
public import RestrictedAP.Frozen.AffineCombMap

/-!
# Definitions for the density-increment transfer (Proposition 5.1)

`LocalCubeConclusion` packages the conclusion of Theorem 3.1 (lines 605-615) for fixed `p`, `k`;
`PartitionHyp` is the partition hypothesis of Proposition 5.1 (lines 1395-1398); the remaining
definitions are the parameters `ε(α)`, `b(α)`, `Δ(α)`, `B(α)` and `σ` of lines 1399-1416 and
equation `eq:explicit-density-threshold` (lines 1405-1411).
-/

@[expose] public noncomputable section

namespace RestrictedAP

/-- Conclusion of Theorem 3.1 for fixed `p`, `k` (lines 605-615): for every specified index `i`
and every `1`-bounded tuple `f`, `|Λ_{k,n}(f)|^M ≤ 𝔼_{S ∼ Bern(θ)} 𝔼_z ‖(f_i)_{S,z}‖_{U^s}^M`
with `s = k - 1`, `M = 2^s`. -/
def LocalCubeConclusion (p k : ℕ) [NeZero p] : Prop :=
  ∀ (n : ℕ) (i : Fin k) (f : Fin k → (Fin n → ZMod p) → ℂ), (∀ j x, ‖f j x‖ ≤ 1) →
    ‖progressionAvg p k n (stepAlphabet p k) f‖ ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (f i)

/-- The partition hypothesis of Proposition 5.1 (lines 1395-1398): for every `m ≥ m₀`, every
polynomial of degree at most `k - 2` on `𝔽_p^m` has a partition of `𝔽_p^m` into affine
combinatorial subspaces, each of dimension at least `c₀ m^κ`, on each of which it is constant. -/
def PartitionHyp (p k : ℕ) (κ c₀ : ℝ) (m₀ : ℕ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → ∀ P : MvPolynomial (Fin m) (ZMod p), P.totalDegree ≤ k - 2 →
    ∃ (ι : Type) (dim : ι → ℕ) (a : ι → Fin m → ZMod p)
      (v : ∀ c, Fin (dim c) → Fin m → ZMod p),
      (∀ c, IsCombDirections (v c)) ∧
      (∀ x : Fin m → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c))) ∧
      (∀ c, c₀ * (m : ℝ) ^ κ ≤ dim c) ∧
      ∀ c t t', MvPolynomial.eval (affineCombMap (a c) (v c) t) P =
        MvPolynomial.eval (affineCombMap (a c) (v c) t') P

/-- `ε(α) = α^k / (2k)` (line 1401). -/
def incrEps (k : ℕ) (α : ℝ) : ℝ := α ^ k / (2 * k)

/-- `b(α) = I(ε(α)/2)` (line 1402). -/
def incrB (I : ℝ → ℝ) (k : ℕ) (α : ℝ) : ℝ := I (incrEps k α / 2)

/-- `Δ(α) = ε(α)^M b(α) / 8` with `M = 2^{k-1}` (line 1403). -/
def incrDelta (I : ℝ → ℝ) (k : ℕ) (α : ℝ) : ℝ :=
  incrEps k α ^ (2 ^ (k - 1)) * incrB I k α / 8

/-- The dimension threshold `B(α)` of `eq:explicit-density-threshold` (lines 1405-1411). -/
def incrThreshold (p k m₀ : ℕ) (α : ℝ) : ℕ :=
  ⌈max (max 1 (2 * m₀ / thetaPK p k))
    (max ((Real.log 2 + (k - 1) * Real.log (1 / α)) / Real.log k)
      (8 / thetaPK p k * Real.log (4 / incrEps k α ^ (2 ^ (k - 1)))))⌉₊

/-- The constant `σ = c₀ (θ/2)^κ` of the conclusion (line 1416). -/
def incrSigma (p k : ℕ) (c₀ κ : ℝ) : ℝ := c₀ * (thetaPK p k / 2) ^ κ

end RestrictedAP
