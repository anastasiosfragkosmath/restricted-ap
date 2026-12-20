module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Challenge: *Quantitative bounds for restricted `k`-term progressions*

Statements of the main results of the paper (manuscript of December 3, 2026; line numbers refer to
its LaTeX source, SHA-256 `567eda51ec60a06aa6e36e464204bfa9df055414f91417ebc43dc4e644300810`), with Mathlib imports only. Let `r_{p,k}(n)` be the largest density of a subset of
`𝔽_p^n` (`p` prime, `3 ≤ k ≤ p`) with no progression `x, x+d, …, x+(k-1)d` whose direction `d` is
a nonzero vector with every coordinate in `{0, 1, …, k-1}`.

* `restricted_three_ap_bound` (Theorem 1.1): `r_{p,3}(n) ≤ C_p (log n)^{-1/17}` for `n ≥ 2`.
* `restricted_kap_bound_quasipoly` (Theorem 1.2): for `4 ≤ k ≤ p`, assuming a quasipolynomial
  `U^{k-1}` inverse theorem with exponent `A ≥ 1` (Milićević 2026, an external input stated as the
  hypothesis `hinv`), `r_{p,k}(n) ≤ C exp[-c (log log log n)^{1/A}]` for large `n`.
* `restricted_four_ap_bound_polynomial`, `restricted_kap_bound_tower`: the two further rows of the
  results table, conditional (as `hinv`) on the polynomial `U^3` inverse theorem
  (Gowers–Green–Manners–Tao) and on the fixed-height tower inverse estimate (Gowers–Milićević).
* `local_cube_inequality` (Theorem 3.1), `polynomial_constant_partition` (Theorem 4.5) and
  `small_alphabet_obstruction` (Proposition 8.2): the internal components and the obstruction.
* `restricted_kap_bound_quasipoly_unconditional`, `restricted_four_ap_bound_polynomial_unconditional`:
  Theorem 1.2 and the four-term bound without `hinv`, by inverse theorems proved in this repository.
* `restricted_kap_bound_tower_unconditional`: the fixed-height bound without `hinv`, derived from the
  stronger unconditional quasipolynomial bound; the tower inverse estimate is not proved or used.
* `restricted_kap_bound_polynomial_unconditional` (Theorem 1.2 of the revision of December 17, 2026,
  rows `4 ≤ k ≤ p`): `r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}`, `K = k (2^{k-1} + B)`, from the
  polynomial `U^{k-1}` inverse theorem of hexagon 2612.01742, proved in this repository.
* `polynomial_inverse_theorem` (hexagon 2612.01742, Theorem 1.1): the polynomial `U^s` inverse
  theorem over `𝔽_p` for `s ≥ 3` and `p > s - 1`.
* `common_physical_factors_det` (hexagon 2612.01742, Theorem 1.3, part `Det_d`): the tensor estimate
  behind it.

The constants called "effective" in the paper are asserted to exist only; effectivity is not
formalized. Every definition is the frozen, author-approved definition of the same name.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace RestrictedAP

/-- The step alphabet `D_k = {0, 1, …, k-1} ⊆ 𝔽_p` (line 88), as the image of the natural
numbers `0, …, k-1` in `ZMod p`. -/
def stepAlphabet (p k : ℕ) : Finset (ZMod p) :=
  (Finset.range k).image fun a : ℕ => (a : ZMod p)

/-- A set `A ⊆ 𝔽_p^n` is *restricted-`k`-AP-free* (lines 100-101) if it contains no nontrivial
restricted progression `x, x + d, …, x + (k-1)d` with `x ∈ 𝔽_p^n`, `d ∈ D_k^n` (every coordinate
of `d` in `D_k`) and `d ≠ 0`. -/
def IsRestrictedAPFree (p k n : ℕ) (A : Finset (Fin n → ZMod p)) : Prop :=
  ∀ x d : Fin n → ZMod p, (∀ i, d i ∈ stepAlphabet p k) → d ≠ 0 →
    ¬ ∀ j : Fin k, x + ((j : ℕ) : ZMod p) • d ∈ A

open Classical in
/-- `r_{p,k}(n)` (line 102): the largest density `|A| / p^n` of a restricted-`k`-AP-free set
`A ⊆ 𝔽_p^n`. The maximum of `|A|` over the (finite, nonempty: `∅` is free) family of free sets
is taken with `Finset.sup`. -/
def restrictedAPDensity (p k n : ℕ) [NeZero p] : ℝ :=
  ((((Finset.univ : Finset (Finset (Fin n → ZMod p))).filter
      (IsRestrictedAPFree p k n)).sup Finset.card : ℕ) : ℝ) / (p : ℝ) ^ n

/-- `e_p(t) = exp(2πi t / p)` for `t ∈ 𝔽_p` (line 208), computed with the lift
`t.val ∈ {0, …, p-1}`. -/
def ep (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℂ) / (p : ℂ)))

/-- The defining average of `‖f‖_{U^s}^{2^s}` on a finite abelian group `G` (lines 194-201):
`𝔼_{x, h_1, …, h_s ∈ G} ∏_{ω ∈ {0,1}^s} 𝒞^{|ω|} f(x + ω·h)`, with `ω·h = ∑_j ω_j h_j`,
`|ω| = ∑_j ω_j` and `𝒞` complex conjugation. -/
def gowersCubeAvg {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Fin 2,
    (starRingEnd ℂ)^[∑ j, (ω j : ℕ)] (f (x + ∑ j, (ω j : ℕ) • h j))

/-- The Gowers norm `‖f‖_{U^s} = (‖f‖_{U^s}^{2^s})^{1/2^s}` (lines 194-204). The source notes
that the defining average `gowersCubeAvg s f` is a nonnegative real number for `s ≥ 1`
(Lemma 2.1), so it equals its complex modulus, which is used here; this is proved in
`RestrictedAP.gowersCubeAvg_eq_ofReal`. On the trivial group (an empty face) this is `|f(0)|`,
the source's convention (lines 205-207). The value at `s = 0` (`|𝔼 f|`) is outside the source,
which defines the norm for `s ≥ 2` (and `s = 1`); no statement uses `s ≤ 1`. -/
def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖gowersCubeAvg s f‖ ^ ((1 : ℝ) / 2 ^ s)

/-- The coordinate restriction `f_{S,z} : 𝔽_p^S → ℂ`, `f_{S,z}(u) = f(u, z)` (lines 186-192),
for `S ⊆ [n]` and `z ∈ 𝔽_p^{[n] ∖ S}`. -/
def faceRestrict {p n : ℕ} (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (f : (Fin n → ZMod p) → ℂ) : (S → ZMod p) → ℂ :=
  fun u => f fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩

/-- The expectation `𝔼_{S ∼ Bern(θ)} F(S)` over a Bernoulli mask of retention `θ` on `[n]`
(lines 214-216): each element is included independently with probability `θ`, so `S` has
probability `θ^{|S|} (1-θ)^{n-|S|}`. -/
def bernoulliMaskExpect (n : ℕ) (θ : ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), θ ^ S.card * (1 - θ) ^ (n - S.card) * F S

/-- The local face mass `𝔼_{S ∼ Bern(θ)} 𝔼_{z ∈ 𝔽_p^{S̄}} ‖f_{S,z}‖_{U^s(𝔽_p^S)}^{2^s}`, the
right side of the local cube inequality (line 610) and of the obstruction (lines 2295-2296). -/
def faceGowersMass (p n s : ℕ) [NeZero p] (θ : ℝ) (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  bernoulliMaskExpect n θ fun S =>
    𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gowersNorm s (faceRestrict S z f) ^ (2 ^ s)

/-- The multilinear progression average with step alphabet `D`,
`𝔼_{x ∈ 𝔽_p^n} 𝔼_{d ∈ D^n} ∏_{j=0}^{k-1} f_j(x + j d)`, with `x` and `d` independent and uniform
(line 598; lines 2291 and 2399 for a general alphabet). -/
def progressionAvg (p k n : ℕ) [NeZero p] (D : Finset (ZMod p))
    (f : Fin k → (Fin n → ZMod p) → ℂ) : ℂ :=
  𝔼 x : Fin n → ZMod p, 𝔼 d ∈ Fintype.piFinset (fun _ : Fin n => D),
    ∏ j : Fin k, f j (x + ((j : ℕ) : ZMod p) • d)

/-- `τ_k = 2^s / (k · binom(s, ⌊s/2⌋))` with `s = k - 1` (line 221). -/
def tauK (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k - 1) / ((k : ℝ) * ((k - 1).choose ((k - 1) / 2) : ℝ))

/-- `q_p = sin²(π/p)` (line 222). -/
def qP (p : ℕ) : ℝ :=
  Real.sin (Real.pi / p) ^ 2

/-- The retention `θ_{p,k} = τ_k q_p^s` with `s = k - 1` (line 223). -/
def thetaPK (p k : ℕ) : ℝ :=
  tauK k * qP p ^ (k - 1)

/-- `I` is a *dimension-independent inverse bound* for the `U^s` norm over `𝔽_p`
(lines 1380-1384, and Corollary 3.5): every `1`-bounded `h` on every `𝔽_p^m` with `m ≥ 1` and
`‖h‖_{U^s} > t`, where `0 < t ≤ 1`, has correlation at least `I(t)` with a classical polynomial
phase of degree at most `s - 1`, that is
`|𝔼_{u ∈ 𝔽_p^m} h(u) e_p(-P(u))| ≥ I(t)` for some polynomial `P` over `𝔽_p` of total degree
at most `s - 1`. -/
def HasInverseBound (p s : ℕ) [NeZero p] (I : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ h : (Fin m → ZMod p) → ℂ, (∀ u, ‖h u‖ ≤ 1) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → t < gowersNorm s h →
      ∃ P : MvPolynomial (Fin m) (ZMod p), P.totalDegree ≤ s - 1 ∧
        I t ≤ ‖𝔼 u, h u * ep p (-MvPolynomial.eval u P)‖

/-- The directions `v_1, …, v_h ∈ 𝔽_p^n` of an *affine combinatorial embedding*
(Definition 4.1, lines 995-1003): each `v_j` lies in `{0,1}^n` and is nonzero, and the supports of
distinct `v_j` are disjoint. -/
def IsCombDirections {p n h : ℕ} (v : Fin h → Fin n → ZMod p) : Prop :=
  (∀ j i, v j i = 0 ∨ v j i = 1) ∧ (∀ j, v j ≠ 0) ∧
    ∀ j j', j ≠ j' → ∀ i, v j i = 0 ∨ v j' i = 0

/-- The map `φ(t) = a + ∑_j t_j v_j` of Definition 4.1 (lines 995-1003). When
`IsCombDirections v` holds it is an *affine combinatorial embedding* `𝔽_p^h → 𝔽_p^n`, and its
image is an *affine combinatorial subspace* of dimension `h`. -/
def affineCombMap {p n h : ℕ} (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (t : Fin h → ZMod p) : Fin n → ZMod p :=
  a + ∑ j, t j • v j

/-- The constant `c_{p,R,d} = 2^{-∑_{j=1}^d 1/(j-1)!} (pR)^{-∑_{j=1}^d 1/j!}` of Theorem 4.5
(lines 1236-1239). -/
def partitionConst (p R d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / ((j - 1).factorial : ℝ)) *
    ((p : ℝ) * R) ^ (-∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j.factorial : ℝ))

/-- The threshold `N_{p,R,d}` of Theorem 4.5 (lines 1240-1244): `N_{p,R,0} = 1` and
`N_{p,R,d} = pR · (max {2(d+1), N_{p,R,d-1} + d + 1})^d` for `d ≥ 1`. -/
def partitionThreshold (p R : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => p * R * (max (2 * (d + 2)) (partitionThreshold p R d + (d + 2))) ^ (d + 1)

/-- `f : ∏ᵢ Gᵢ → 𝔽_p` is a *form on the coordinates `I`* (hexagon 2612.01742, §1.1): it depends only
on the coordinates in `I` and is additive in each of them. -/
def IsCoordForm {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] (p : ℕ)
    (I : Finset ι) (f : (∀ i, G i) → ZMod p) : Prop :=
  (∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → f x = f y) ∧
    ∀ i ∈ I, ∀ (x : ∀ j, G j) (a b : G i),
      f (Function.update x i (a + b)) = f (Function.update x i a) + f (Function.update x i b)

/-- `α` has *partition rank at most `r`* (hexagon 2612.01742, §1.1): it is a sum of at most `r`
products `β_j(x_{I_j}) γ_j(x_{ι ∖ I_j})` of forms with `∅ ≠ I_j ≠ ι`. -/
def PartitionRankAtMost {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (p : ℕ) (α : (∀ i, G i) → ZMod p) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (I : Fin r' → Finset ι) (β γ : Fin r' → (∀ i, G i) → ZMod p),
    (∀ j, (I j).Nonempty ∧ (I j)ᶜ.Nonempty ∧ IsCoordForm p (I j) (β j) ∧
      IsCoordForm p (I j)ᶜ (γ j)) ∧
      ∀ x, α x = ∑ j, β j x * γ j x

open Classical in
/-- The *partition rank* `pr(α)` as a natural number: the least `r` with
`PartitionRankAtMost p α r` (and `0` if there is none, which happens only when `|ι| ≤ 1` and
`α ≠ 0`). -/
def partitionRank {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (p : ℕ) (α : (∀ i, G i) → ZMod p) : ℕ :=
  if h : ∃ r, PartitionRankAtMost p α r then Nat.find h else 0

/-- `α` lies in the ideal generated by the forms `φ j`, each a form on its support `J j`, in the
square-free degree `ι` (hexagon 2612.01742, §1.1, `(B)_I`): `α = ∑ⱼ φⱼ ψⱼ` with `ψⱼ` a form on the
complementary coordinates. -/
def InFormIdeal {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (p : ℕ) {m : ℕ} (J : Fin m → Finset ι)
    (φ : Fin m → (∀ i, G i) → ZMod p) (α : (∀ i, G i) → ZMod p) : Prop :=
  ∃ ψ : Fin m → (∀ i, G i) → ZMod p,
    (∀ j, IsCoordForm p (J j)ᶜ (ψ j)) ∧ ∀ x, α x = ∑ j, φ j x * ψ j x

/-- **Theorem 1.1 (three-term bound, `thm:main-k3`, lines 104-110).** For every prime `p ≥ 3`
there is a constant `C_p` such that `r_{p,3}(n) ≤ C_p (log n)^{-1/17}` for all `n ≥ 2`. -/
theorem restricted_three_ap_bound (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17) := by
  sorry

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
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) := by
  sorry

/-- **Sharper four-term bound (table row 3; Remark 7.2 `rem:other-rows`, lines 2203-2205;
Corollary 6.4).** Let `p ≥ 5` be prime and suppose a polynomial `U^3` inverse theorem
(Gowers–Green–Manners–Tao, Corollary 1.2, lines 1951-1962) holds in the form
`I_{p,3}(t) = c min{t, 1/2}^B` with `c > 0`, `B ≥ 0`. Then there is `C` (depending on `p`, `c`
and `B`) with `r_{p,4}(n) ≤ C (log log n)^{-1/(31 + 4B)}` for all sufficiently large `n`. -/
theorem restricted_four_ap_bound_polynomial (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p) (c B : ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hinv : HasInverseBound p 3 fun t => c * min t (1 / 2) ^ B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p 4 n ≤ C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * B)) := by
  sorry

/-- **Fixed-height fallback (table row 4; Remark 7.2 `rem:other-rows`, lines 2206-2210;
Proposition 6.6).** Let `p` be prime, `4 ≤ k ≤ p`, and suppose a fixed-height tower inverse
theorem for `U^{k-1}` (`eq:external-tower-inverse`, lines 2130-2138; Gowers–Milićević, Theorem 8)
holds: `I(t)^{-1} ≤ exp^{(h)}(C₀ t^{-C₀})` with a fixed `h ≥ 1`. Then there are `C` and `c > 0`
with `r_{p,k}(n) ≤ C (log^{(h+2)} n)^{-c}` for all sufficiently large `n`. -/
theorem restricted_kap_bound_tower (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k) (hkp : k ≤ p)
    (h : ℕ) (hh : 1 ≤ h) (C₀ : ℝ)
    (hinv : HasInverseBound p (k - 1) fun t => (Real.exp^[h] (C₀ * t ^ (-C₀)))⁻¹) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) := by
  sorry

/-- **Theorem 3.1 (general local cube inequality, `thm:general-local-cube`, lines 605-615).**
Let `p` be prime and `3 ≤ k ≤ p`, `s = k - 1`, `M = 2^s`. For every specified index
`i ∈ {0, …, s}` and all `1`-bounded `f_0, …, f_s : 𝔽_p^n → ℂ`,
`|Λ_{k,n}(f_0, …, f_s)|^M ≤ 𝔼_{S ∼ Bern(θ_{p,k})} 𝔼_{z ∈ 𝔽_p^{S̄}} ‖(f_i)_{S,z}‖_{U^s(𝔽_p^S)}^M`.
-/
theorem local_cube_inequality (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p)
    (n : ℕ) (i : Fin k) (f : Fin k → (Fin n → ZMod p) → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1) :
    ‖progressionAvg p k n (stepAlphabet p k) f‖ ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (f i) := by
  sorry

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
              MvPolynomial.eval (affineCombMap (a c) (v c) t') (P ℓ) := by
  sorry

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
          ∀ i : Fin k, ‖progressionAvg p k n D f‖ ^ e ≤ faceGowersMass p n r θ (f i)) := by
  sorry

/-- **Theorem 1.2, unconditional** (`thm:main-general`, lines 112-123). Let `p` be prime and
`4 ≤ k ≤ p`. There are an exponent `A ≥ 1` (that of Milićević's quasipolynomial `U^{k-1}` inverse
theorem, now proved) and `C, c > 0` with `r_{p,k}(n) ≤ C exp[-c (log log log n)^{1/A}]` for all
sufficiently large `n`. -/
theorem restricted_kap_bound_quasipoly_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A))) := by
  sorry

/-- **Sharper four-term bound, unconditional** (table row 3; Remark 7.2, lines 2203-2205). There
is an absolute `B₀ > 0` (from the polynomial `U^3` inverse theorem of Gowers–Green–Manners–Tao,
now proved, with exponent `B = B₀ p³`) such that for every prime `p ≥ 5`,
`r_{p,4}(n) ≤ C_p (log log n)^{-1/(31 + 4 B₀ p³)}` for all sufficiently large `n`. -/
theorem restricted_four_ap_bound_polynomial_unconditional :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p 4 n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * (B₀ * (p : ℝ) ^ 3))) := by
  sorry

/-- **Fixed-height bound, unconditional** (table row 4; Remark 7.2, lines 2206-2210). Let `p` be
prime, `4 ≤ k ≤ p` and `h ≥ 1`. There are `C` and `c > 0` with `r_{p,k}(n) ≤ C (log^{(h+2)} n)^{-c}`
for all sufficiently large `n`. (It follows from the unconditional Theorem 1.2; the tower inverse
theorem of Gowers–Milićević is not needed.) -/
theorem restricted_kap_bound_tower_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c) := by
  sorry

/-- **Theorem 1.2 of the revision of December 17, 2026, rows `4 ≤ k ≤ p`** (`thm:main`, lines
111-131 of the revision). Let `p` be prime and `4 ≤ k ≤ p`. There are `B ≥ 0` (the exponent
`C_{p,k-1}` of the polynomial `U^{k-1}` inverse theorem of hexagon 2612.01742, proved in this
repository) and `C` with `r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}` for all sufficiently large `n`,
where `K = k (2^{k-1} + B)`. -/
theorem restricted_kap_bound_polynomial_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / ((k : ℝ) * (((2 ^ (k - 1) : ℕ) : ℝ) + B) - 1))) := by
  sorry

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
            c * δ ^ C ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x P)‖ := by
  sorry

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
          ∀ a, InFormIdeal p J φ (T a) := by
  sorry

end RestrictedAP
