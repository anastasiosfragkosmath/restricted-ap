module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAP.Frozen.FaceGowersMass
public import RestrictedAP.Frozen.ProgressionAvg
import RestrictedAP.Proof.SmallAlphabetObstruction

/-!
# Frozen: `RestrictedAP.small_alphabet_obstruction`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- **Proposition 8.2 (a sharp necessary alphabet-size condition,
`prop:small-alphabet-obstruction`, lines 2280-2303).** Let `p ≥ k` be prime (`k ≥ 3`) and let
`D ⊆ 𝔽_p` be nonempty with `|D| < k`.
1. The one-coordinate support `{(x, x+d, …, x+(k-1)d) : x ∈ 𝔽_p, d ∈ D}` admits a nontrivial
   integer embedding: `a_i : 𝔽_p → ℤ` with `∑_i a_i(x + i d) = 0` for all `x`, `d ∈ D`, and some
   `a_i` nonconstant.
2. For every fixed `r ≥ 2` and `θ ∈ (0, 1]` there are unit-modulus `f_{0,n}, …, f_{k-1,n}` with
   restricted correlation `𝔼_{x, d ∈ D^n} ∏_i f_{i,n}(x + i d) = 1` for every `n`, while for one
   index `i` the face mass `𝔼_S 𝔼_z ‖(f_{i,n})_{S,z}‖_{U^r}^{2^r}` tends to `0`.
3. Consequently no analogue of the local cube inequality, with any fixed retention `θ ∈ (0, 1]`,
   Gowers order `r ≥ 2` and positive power `e` of the correlation, holds for all `1`-bounded
   inputs over `D`. -/
theorem small_alphabet_obstruction (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p)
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
          ∀ i : Fin k, ‖progressionAvg p k n D f‖ ^ e ≤ faceGowersMass p n r θ (f i)) :=
  by exact RestrictedAP.Proof.small_alphabet_obstruction

end RestrictedAP
