module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen definitions of the main results

The twenty-two definitions used by the compared theorems. The first eighteen, through
`partitionThreshold`, are those of the seven main theorems of the December 3, 2026 version, exactly
as the author approved them before any proof used them; the last four (`IsCoordForm`,
`PartitionRankAtMost`, `partitionRank`, `InFormIdeal`), used by Theorem 1.3 of hexagon 2612.01742,
were appended for the revision of December 17, 2026 and leave the first eighteen unchanged. The
imports and the text from `@[expose] public noncomputable section` to the end of `InFormIdeal` are
byte-identical to `Challenge.lean`, so that each definition
elaborates to the same term as in the Challenge; `scripts/check_proof_policy.py` checks this.
They are kept in one module because Lean shares auxiliary proofs between the declarations of one
file (for example the proof `Nat.AtLeastTwo 2` behind the numeral `(2 : ℝ)`), and Comparator
compares the terms exactly. Definitions are only ever appended to this file.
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

end RestrictedAP
