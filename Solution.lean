module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import RestrictedAP.Proof.ThreeAPBound
public import RestrictedAP.Proof.KAPBoundQuasipoly
public import RestrictedAP.Proof.FourAPBoundPolynomial
public import RestrictedAP.Proof.KAPBoundTower
public import RestrictedAP.Proof.LocalCubeInequality
public import RestrictedAP.Proof.PolynomialConstantPartition
public import RestrictedAP.Proof.SmallAlphabetObstruction
public import RestrictedAP.Proof.KAPBoundQuasipolyUnconditional
public import RestrictedAP.Proof.FourAPBoundPolynomialUnconditional
public import RestrictedAP.Proof.KAPBoundTowerUnconditional
public import RestrictedAP.Proof.KAPBoundPolynomialUnconditional
public import RestrictedAP.Proof.PolynomialInverseTheorem
public import RestrictedAP.Proof.CommonPhysicalFactorsDet

/-!
# Solution: the main results of *Quantitative bounds for restricted `k`-term progressions*

The thirteen theorems of `Challenge.lean`, with the same names and statements (character for character the statements in
`RestrictedAP/Frozen/*.lean`, checked by `scripts/check_proof_policy.py`), each proved by its proof in
`RestrictedAP/Proof/`. All definitions are the frozen definitions of the same names.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

-- The imports of `RestrictedAP/Proof/` bring Mathlib's `Field (ZMod p)` instance into scope;
-- `Challenge.lean` is elaborated without it (via `ZMod.commRing`). Erasing it here makes every
-- statement below elaborate to exactly the same term as in `Challenge.lean`.
attribute [-instance] ZMod.instField

/-- **Theorem 1.1 (three-term bound, `thm:main-k3`, lines 104-110).** For every prime `p ≥ 3`
there is a constant `C_p` such that `r_{p,3}(n) ≤ C_p (log n)^{-1/17}` for all `n ≥ 2`. -/
theorem restricted_three_ap_bound (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) :=
  by exact RestrictedAP.Proof.restricted_three_ap_bound

/-- **Theorem 1.2 (all lengths, `thm:main-general`, lines 112-123).** Let `p` be prime,
`4 ≤ k ≤ p`, and suppose the quasipolynomial `U^{k-1}` inverse theorem
(`eq:external-quasipolynomial-inverse`, lines 1968-1975; Milićević 2026, Theorem 2) holds with
exponent `A ≥ 1` and constant `C₀`: correlation at least `exp[-C₀ (log(2/t))^A]` with a classical
polynomial phase of degree at most `k - 2`, in every dimension. Then there are `C, c > 0` with
`r_{p,k}(n) ≤ C exp[-c (log log log n)^{1/A}]` for all sufficiently large `n`.

The external theorem enters only through the hypothesis `hinv`, as in the source (lines 125-129,
2462-2466). -/
theorem restricted_kap_bound_quasipoly (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (A C₀ : ℝ) (hA : 1 ≤ A)
    (hinv : HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_quasipoly

/-- **Sharper four-term bound (table row 3; Remark 7.2 `rem:other-rows`, lines 2203-2205;
Corollary 6.4).** Let `p ≥ 5` be prime and suppose a polynomial `U^3` inverse theorem
(Gowers–Green–Manners–Tao, Corollary 1.2, lines 1951-1962) holds in the form
`I_{p,3}(t) = c min{t, 1/2}^B` with `c > 0`, `B ≥ 0`. Then there is `C` (depending on `p`, `c`
and `B`) with `r_{p,4}(n) ≤ C (log log n)^{-1/(31 + 4B)}` for all sufficiently large `n`. -/
theorem restricted_four_ap_bound_polynomial (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p) (c B : ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hinv : HasInverseBound p 3 fun t => c * min t (1 / 2) ^ B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) :=
  by exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial

/-- **Fixed-height fallback (table row 4; Remark 7.2 `rem:other-rows`, lines 2206-2210;
Proposition 6.6).** Let `p` be prime, `4 ≤ k ≤ p`, and suppose a fixed-height tower inverse
theorem for `U^{k-1}` (`eq:external-tower-inverse`, lines 2130-2138; Gowers–Milićević, Theorem 8)
holds: `I(t)^{-1} ≤ exp^{(h)}(C₀ t^{-C₀})` with a fixed `h ≥ 1`. Then there are `C` and `c > 0`
with `r_{p,k}(n) ≤ C (log^{(h+2)} n)^{-c}` for all sufficiently large `n`. -/
theorem restricted_kap_bound_tower (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k) (hkp : k ≤ p)
    (h : ℕ) (hh : 1 ≤ h) (C₀ : ℝ)
    (hinv : HasInverseBound p (k - 1) fun t => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_tower

/-- **Theorem 3.1 (general local cube inequality, `thm:general-local-cube`, lines 605-615).**
Let `p` be prime and `3 ≤ k ≤ p`, `s = k - 1`, `M = 2^s`. For every specified index
`i ∈ {0, …, s}` and all `1`-bounded `f_0, …, f_s : 𝔽_p^n → ℂ`,
`|Λ_{k,n}(f_0, …, f_s)|^M ≤ 𝔼_{S ∼ Bern(θ_{p,k})} 𝔼_{z ∈ 𝔽_p^{S̄}} ‖(f_i)_{S,z}‖_{U^s(𝔽_p^S)}^M`.
-/
theorem local_cube_inequality (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p)
    (n : ℕ) (i : Fin k) (f : Fin k → (Fin n → ZMod p) → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1) :
    ‖progressionAvg p k n (stepAlphabet p k) f‖ ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (f i) :=
  by exact RestrictedAP.Proof.local_cube_inequality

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

/-- **Theorem 1.2, unconditional** (`thm:main-general`, lines 112-123). Let `p` be prime and
`4 ≤ k ≤ p`. There are an exponent `A ≥ 1` (that of Milićević's quasipolynomial `U^{k-1}` inverse
theorem, now proved) and `C, c > 0` with `r_{p,k}(n) ≤ C exp[-c (log log log n)^{1/A}]` for all
sufficiently large `n`. -/
theorem restricted_kap_bound_quasipoly_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_quasipoly_unconditional

/-- **Sharper four-term bound, unconditional** (table row 3; Remark 7.2, lines 2203-2205). There
is an absolute `B₀ > 0` (from the polynomial `U^3` inverse theorem of Gowers–Green–Manners–Tao,
now proved, with exponent `B = B₀ p³`) such that for every prime `p ≥ 5`,
`r_{p,4}(n) ≤ C_p (log log n)^{-1/(31 + 4 B₀ p³)}` for all sufficiently large `n`. -/
theorem restricted_four_ap_bound_polynomial_unconditional :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p 4 n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * (B₀ * (p : ℝ) ^ 3))) :=
  by exact RestrictedAP.Proof.restricted_four_ap_bound_polynomial_unconditional

/-- **Fixed-height bound, unconditional** (table row 4; Remark 7.2, lines 2206-2210). Let `p` be
prime, `4 ≤ k ≤ p` and `h ≥ 1`. There are `C` and `c > 0` with `r_{p,k}(n) ≤ C (log^{(h+2)} n)^{-c}`
for all sufficiently large `n`. (It follows from the unconditional Theorem 1.2; the tower inverse
theorem of Gowers–Milićević is not needed.) -/
theorem restricted_kap_bound_tower_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_tower_unconditional

/-- **Theorem 1.2 of the revision of December 17, 2026, rows `4 ≤ k ≤ p`** (`thm:main`, lines
111-131 of the revision). Let `p` be prime and `4 ≤ k ≤ p`. There are `B ≥ 0` (the exponent
`C_{p,k-1}` of the polynomial `U^{k-1}` inverse theorem of hexagon 2612.01742, proved in this
repository) and `C` with `r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}` for all sufficiently large `n`,
where `K = k (2^{k-1} + B)`. -/
theorem restricted_kap_bound_polynomial_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / ((k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B) - 1))) :=
  by exact RestrictedAP.Proof.restricted_kap_bound_polynomial_unconditional

/-- **Polynomial inverse theorem** (hexagon 2612.01742, Theorem 1.1, lines 57-67 of its source).
Let `s ≥ 3` and let `p > s - 1` be prime. There are `0 < c ≤ 1` and `C ≥ 0` such that, for every
`n`, every `1`-bounded `f : 𝔽_pⁿ → ℂ` and every `0 < δ ≤ 1` with `‖f‖_{U^s} ≥ δ`, some classical
polynomial `P` of total degree at most `s - 1` has `|𝔼ₓ f(x) e_p(-P(x))| ≥ c δ^C`. -/
theorem polynomial_inverse_theorem (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
          ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ s - 1 ∧
            c * δ ^ C ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x P)‖ :=
  by exact RestrictedAP.Proof.polynomial_inverse_theorem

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
