module

public import RestrictedKAP.PIT.ChenYeSteps
public import RestrictedAPInverse.LowCodim.WeakInverse
public import Mathlib.RingTheory.MvPowerSeries.Inverse
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.RingTheory.MvPowerSeries.LexOrder

/-!
# `partial_approx` reduced to the lemmas of Chen–Ye (arXiv 2611.30721), Sections 2–4

`partial_approx_proof` (statement of `RestrictedKAP.PIT.ChenYe.partial_approx`, Theorem
`thm:partial`, `docs/chenye.tex` L220-L228, proof L737-L790) is derived from `prop_fibers`
(Prop `prop:fibers`), `prop_relativeschur` (Prop `prop:relativeschur`) and `prop_all`
(Prop `prop:all`), together with `arank_ge_half` and `partitionRankLE_add` of `ChenYeSteps`
(Lemma `lem:bias` (iv), (i)).  The lower-level lemmas of the paper (`lem:line`, `lem:boolean`,
`lem:schur-coefficient`, `lem:refine`, `lem:coefficient rule`, `lem:kernel-interpolation`,
`lem:analytic quotient`, `lem:kernel`) are stated as well; they are the inputs of the proofs of
`prop:relativeschur` and `prop:all` (not carried out here).  Milićević's `thm:weak` is
`RestrictedAPInverse.LowCodim.weakinverse` of the base library (input of `prop:fibers`).

Conventions.  Everything is over `F_p = ZMod p`.  A form on `V_1 × ⋯ × V_a` is a function on
`∀ i : Fin a, G i` with `IsFormOn p univ`.  The set `X = V_1 × ⋯ × V_{d-2}` of the paper is the
coordinate set `baseSet a` (the first `a - 2` coordinates); a system `Γ` of multilinear
equations on `X` is a `MixedLinearMap p G s` all of whose supports lie in `baseSet a`, and
`Z(Γ)` is `Γ.zeroSet` (the points are full points of `∀ i, G i`; the last two coordinates are
ignored).  The matrix fiber `M_T(x) : V_{d-1} → V_d^*` has rank `fiberRank`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.Partial

open RestrictedAPInverse
open RestrictedKAP.PIT.ChenYe

/-! ## Vocabulary -/

/-- The coordinate set of `X = V_1 × ⋯ × V_{d-2}`: the first `a - 2` coordinates. -/
def baseSet (a : ℕ) : Finset (Fin a) := Finset.univ.filter fun i => i.val + 2 < a

/-- The coordinate `d - 1` (0-indexed `a - 2`). -/
def yIdx {a : ℕ} (ha : 2 ≤ a) : Fin a := ⟨a - 2, by omega⟩

/-- The coordinate `d` (0-indexed `a - 1`). -/
def zIdx {a : ℕ} (ha : 2 ≤ a) : Fin a := ⟨a - 1, by omega⟩

/-- `rk_F M_T(x)` (chenye.tex L242-L247, L267): the rank of the matrix fiber
`M_T(x) : V_{d-1} → V_d^*`, i.e. the dimension of the span of the functionals
`z ↦ T(x, y, z)`, `y ∈ V_{d-1}`.  Only the first `a - 2` coordinates of `x` are used. -/
def fiberRank {a : ℕ} (p : ℕ) (ha : 2 ≤ a) {G : Fin a → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p)
    (Set.range fun y : G (yIdx ha) => fun z : G (zIdx ha) =>
      T (Function.update (Function.update x (yIdx ha) y) (zIdx ha) z)))

/-- Theorem `thm:weak` (chenye.tex L316-L320; Milićević, Thm 2), over `F_p`: *proved* in the base
library as `RestrictedAPInverse.LowCodim.weakinverse`.  A multilinear variety `Z = {β = 0}` of
density `≥ c = p^{-ρ}` contains a (homogeneous) multilinear variety defined by at most
`K (ρ + 1)` equations (`ρ = log_p c⁻¹`).  Not restated: this is the library theorem itself. -/
theorem thm_weak (n : ℕ) : ∃ K : ℕ, 0 < K ∧
    ∀ (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = n →
    ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] {r : ℕ} (β : MixedLinearMap p G r) (c : ℝ), 0 < c →
      c * (Fintype.card (∀ i, G i) : ℝ) ≤
        ((open Classical in Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) →
      ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧
        (R : ℝ) ≤ K * (Real.logb p c⁻¹ + 1) ∧ γ.zeroSet ⊆ β.zeroSet :=
  LowCodim.weakinverse.{0, 0} n

/-! ## Section 2: basic properties (`lem:bias`) -/

-- `arank_add_le` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `arank_comp_le` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-! ## Section 3: multilinear subvarieties with low rank matrix fibers -/

-- `prop_fibers` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-! ## Section 4: relative differential Schur complement -/

-- `prop_relativeschur` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-! ## Section 5: elimination of multilinear equations, `prop:all` -/

-- `prop_all_three` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `prop_all_ge_four` moved to `RestrictedKAP.PIT.ChenYePartialProved`.


/-! ## Lower-level lemmas of Section 4 and 5 (inputs of `prop:relativeschur`, `prop:all`)

Rational matrix functions regular at the origin are represented entrywise as `g / h` with
`g, h` multivariate polynomials, `h(0) ≠ 0`; their multilinear approximation `[R]_0(𝟙)` is the
coefficient of `u_1 ⋯ u_k` in the formal expansion (chenye.tex L277-L282; "in any characteristic"). -/

section Rational

variable {F : Type*} [Field F] {k m n : ℕ}

/-- Substitution `u_i ↦ t` for `i ∈ I`, `u_i ↦ 0` for `i ∉ I` (the point `t 𝟙_I`), landing in `F(t)`. -/
def lineEval (I : Finset (Fin k)) : MvPolynomial (Fin k) F →ₐ[F] RatFunc F :=
  MvPolynomial.aeval fun i => if i ∈ I then RatFunc.X else 0

/-- The coefficient of the squarefree monomial `∏_{i ∈ I} u_i` of a formal power series. -/
def sqfreeCoeff (I : Finset (Fin k)) : MvPowerSeries (Fin k) F →ₗ[F] F :=
  MvPowerSeries.coeff (I.sum fun i => Finsupp.single i 1)

/-- A matrix-valued rational function `R = g / h` (entrywise) on `F^k`, regular at `0`. -/
structure RatMat (F : Type*) [Field F] (k m n : ℕ) where
  /-- numerators -/
  g : Matrix (Fin m) (Fin n) (MvPolynomial (Fin k) F)
  /-- denominators -/
  h : Matrix (Fin m) (Fin n) (MvPolynomial (Fin k) F)
  /-- regularity at the origin -/
  h0 : ∀ i j, MvPolynomial.constantCoeff (h i j) ≠ 0

namespace RatMat

/-- The matrix `R(t 𝟙_I)` over `F(t)`. -/
def onLine (R : RatMat F k m n) (I : Finset (Fin k)) : Matrix (Fin m) (Fin n) (RatFunc F) :=
  fun i j => lineEval I (R.g i j) / lineEval I (R.h i j)

/-- Formal power series expansion of `R` at the origin. -/
def series (R : RatMat F k m n) : Matrix (Fin m) (Fin n) (MvPowerSeries (Fin k) F) :=
  fun i j => (R.g i j : MvPowerSeries (Fin k) F) * (R.h i j : MvPowerSeries (Fin k) F)⁻¹

/-- `[R]_{0, I}(𝟙)`: the coefficient of `∏_{i ∈ I} u_i` in `R` (the partial multilinear
approximation `R_I(𝟙)` of chenye.tex L480; `[R]_0(𝟙) = R.coeffMat univ`). -/
def coeffMat (R : RatMat F k m n) (I : Finset (Fin k)) : Matrix (Fin m) (Fin n) F :=
  R.series.map (sqfreeCoeff I)

end RatMat

-- `lem_line` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `lem_boolean` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-- The Schur complement `R = D - C A⁻¹ B` of `A` in `[[A, B], [C, D]]` as a rational matrix
function: numerator `det A · D - C adj(A) B`, denominator `det A` (chenye.tex L401-L405). -/
def schurRat {ℓ m' n' : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (C : Matrix (Fin m') (Fin ℓ) (MvPolynomial (Fin k) F))
    (D : Matrix (Fin m') (Fin n') (MvPolynomial (Fin k) F))
    (hA : MvPolynomial.constantCoeff A.det ≠ 0) : RatMat F k m' n' where
  g := A.det • D - C * A.adjugate * B
  h := fun _ _ => A.det
  h0 := fun _ _ => hA

-- `lem_schur_coefficient` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `lem_coefficient_rule` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-- The kernel projector `P = [[0, -A⁻¹B], [0, I]]` of chenye.tex (eq:kernel-projector, L506-L508),
as a matrix of formal power series. -/
def kernelProjector {ℓ n' : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F)) :
    Matrix (Fin ℓ ⊕ Fin n') (Fin ℓ ⊕ Fin n') (MvPowerSeries (Fin k) F) :=
  Matrix.fromBlocks 0
    (-(((A.map fun x => (x : MvPowerSeries (Fin k) F)).det)⁻¹ •
      (A.map fun x => (x : MvPowerSeries (Fin k) F)).adjugate *
      B.map fun x => (x : MvPowerSeries (Fin k) F))) 0 1

/-- The set `Ω_Δ = {a 𝟙_I : a ∈ Δ, I ⊆ [k]}` (chenye.tex L516). -/
def omegaSet (Δ : Finset F) (k : ℕ) : Finset (Fin k → F) := by
  classical
  exact (Δ ×ˢ (Finset.univ : Finset (Finset (Fin k)))).image fun q i => if i ∈ q.2 then q.1 else 0

-- `lem_kernel_interpolation` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

end Rational

section Spaces

-- `lem_analytic_quotient` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

end Spaces

section Kernel

variable {p : ℕ} {k l : ℕ} {G : Fin (k + 1 + l) → Type}

/-- Coordinate sets for `lem:kernel`: `X = V_1 × ⋯ × V_k` (first `k`), `Y` the coordinate `k`
(the factor `F^n`), and `W = W_1 × ⋯ × W_l` (the last `l`). -/
def kX (k l : ℕ) : Finset (Fin (k + 1 + l)) := Finset.univ.filter fun i => i.val < k
/-- the coordinate `k` -/
def kY (k l : ℕ) : Fin (k + 1 + l) := ⟨k, by omega⟩
/-- the coordinates `> k` -/
def kW (k l : ℕ) : Finset (Fin (k + 1 + l)) := Finset.univ.filter fun i => k < i.val

/-- `ar` of the form on the sub-product over `J` obtained from `T` by fixing the other
coordinates at those of `x`; e.g. `ar(T(x, y, ·))`, `ar(T'(x, ·, ·))`. -/
def subARank {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (p : ℕ) (J : Finset ι) (T : (∀ i, G i) → ZMod p) (x : ∀ i, G i) : ℝ :=
  arank p (fun y : (∀ i : J, G i) => T fun i => if h : i ∈ J then y ⟨i, h⟩ else x i)

/-- `f` depends only on the coordinates in `J` and is affine in each of them. -/
def IsAffineOn {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    (J : Finset ι) (f : (∀ i, G i) → ZMod p) : Prop :=
  (∀ x y : ∀ i, G i, (∀ i ∈ J, x i = y i) → f x = f y) ∧
    ∀ i ∈ J, ∀ (x : ∀ j, G j) (a b c : G i),
      f (Function.update x i (a + b - c)) =
        f (Function.update x i a) + f (Function.update x i b) - f (Function.update x i c)

/-- `rk_F L(x)` for `L(x) : Y → F^m`, `y ↦ (L_c(x, y))_c`. -/
def matRank [Fact p.Prime] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {m : ℕ}
    (Lc : Fin m → (∀ i, G i) → ZMod p) (x : ∀ i, G i) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p)
    (Set.range fun y : G (kY k l) => fun c => Lc c (Function.update x (kY k l) y)))

-- `lem_kernel` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

end Kernel

-- `lem_refine` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

/-! ## Assembly: proof of Theorem `thm:partial` (chenye.tex L737-L790) -/

-- `step` moved to `RestrictedKAP.PIT.ChenYePartialProved`.


-- `core_three` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `core_ge_four` moved to `RestrictedKAP.PIT.ChenYePartialProved`.


-- `core` moved to `RestrictedKAP.PIT.ChenYePartialProved`.

-- `partial_approx_proof` moved to `RestrictedKAP.PIT.ChenYePartialProved`.


end RestrictedKAP.PIT.ChenYe.Partial
