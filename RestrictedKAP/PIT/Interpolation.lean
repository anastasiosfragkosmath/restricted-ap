module

public import RestrictedKAP.PIT.Coordinates
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.MeasureTheory.Measure.Interval

/-!
# Simultaneous interpolation ([PIT26, §5])

Line numbers refer to `/home/user/pit26.txt`.

* `RAssertion p q` : the assertion `R_q` (L1065-1071).
* `simultaneous_interpolation` : **Proposition 5.1** (L1085-1105).

## Interpretive choices

* **Standing assumptions.**  `2 ≤ l ≤ d < p` (L1062); we also keep the global standing assumption
  `p ≥ 5` of §1.1 (the paper does not repeat it in §5).
* **Constants.**  All `O_{p,q}(·)` / `C_{p,d}` constants are natural numbers `C` produced by an
  `∃` that precedes the quantification over the spaces, so they depend on `p, q` (resp. `p, d`,
  and `m` for the joint domination) only.
* **Random objects.**  A "random subspace" is a `PMF (Submodule (ZMod p) Λ)`; the "event" is its
  `toOuterMeasure`.  The distribution of the charts `ψₑ` is a family of `PMF`s of linear maps,
  indexed by the index `e`.  The index set `ε` is arbitrary; since property 3 is required "for
  any law of the index", we state it in its conditional form (for each `e`), with a reference
  law `σ` independent of `e` (and hence of the law of `e`, which is the reading consistent
  with the reference sampler of L1139-1156).
* **Properties 1 and 2 hold surely** (for every `ψ` in the support of the distribution): the paper
  states them without a probability qualifier.
* **Tensor products.**  `U = ⨂ᵢ Vᵢ` is `PiTensorProduct`.  "`(E ⊗ 1_{I^c}) ψ = 0`" is expressed
  without constructing the partial contraction: every scalar multilinear form
  `x ↦ E(x_I) ∏_{i∉I} ℓᵢ(xᵢ)` (`ℓᵢ` linear functionals) kills the image of `ψ`; this is
  equivalent to the vanishing of the partial contraction.
* **The `(d+1)`-linear form `T`.**  `T` is given curried as a `d`-linear map into `W →ₗ 𝔽_p`;
  `T ∘ (ψ, 1_W)` is `(u, w) ↦ (lift T (ψ u)) w` evaluated at pure tensors.  `pr` of a
  `(d+1)`-linear form on `V₁, …, V_d, W` is `ExtraPartitionRankLE` (the extra slot `W` always
  lies on one side of a partition product; WLOG the side of `β`).
-/

@[expose] public noncomputable section

open scoped BigOperators TensorProduct ENNReal

namespace RestrictedKAP.PIT

/-- **The assertion `R_q`** (L1065-1071).  There is a constant `C = C(p, q)` such that: whenever `μ`
is a random subspace of a `b`-dimensional label space `Λ`, `T : Λ → (q-linear forms)` is a fixed
linear map, and every `T a` (`a` in every realized subspace) has partition rank at most `r`,
then there is one fixed list of at most `C (1 + b + r)` forms on nonempty proper subsets of `[q]`
such that, with probability at least `p^{-C (1+b+r)}` over `μ`, the whole image `T(K)` lies in the
ideal of the list. -/
def RAssertion (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℕ, ∀ (G : Fin q → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
    (T : Λ →ₗ[ZMod p] ((∀ i, G i) → ZMod p))
    (μ : PMF (Submodule (ZMod p) Λ)) (r : ℕ),
    (∀ a, RestrictedAPInverse.IsFormOn p Finset.univ (T a)) →
    (∀ K ∈ μ.support, ∀ a ∈ K, RestrictedAPInverse.PartitionRankLE p (T a) r) →
    ∃ (m : ℕ) (J : Fin m → Finset (Fin q)) (φ : Fin m → (∀ i, G i) → ZMod p),
      m ≤ C * (1 + Module.finrank (ZMod p) Λ + r) ∧
      (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (J j) (φ j)) ∧
      ((p : ℝ≥0∞) ^ (C * (1 + Module.finrank (ZMod p) Λ + r)) )⁻¹ ≤
        μ.toOuterMeasure {K | ∀ a ∈ K, InIdealOf p J φ (T a)}

/-- The space `U = ⨂ᵢ Vᵢ` (L1085). -/
abbrev TensorU (p : ℕ) {d : ℕ} (V : Fin d → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] : Type := ⨂[ZMod p] i, V i

/-- Partition rank (`≤ r`) of a `(d+1)`-linear form `T(x, w)` on the slots `ι` and one extra
slot `W` (L1096-1097): a sum of at most `r` products `β_s(x_{A_s}, w) γ_s(x_{A_sᶜ})`, with
`β_s` multilinear on `A_s` and linear in `w`, `γ_s` multilinear on `A_sᶜ ≠ ∅`.  (A partition
product of the `(d+1)` slots splits them into two nonempty parts; WLOG `w` is in the first.) -/
def ExtraPartitionRankLE (p : ℕ) {ι : Type*} [DecidableEq ι] [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] {W : Type*} [AddCommGroup W]
    (T : (∀ i, V i) → W → ZMod p) (r : ℕ) : Prop :=
  ∃ (r' : ℕ) (_ : r' ≤ r) (A : Fin r' → Finset ι) (β : Fin r' → (∀ i, V i) → W → ZMod p)
    (γ : Fin r' → (∀ i, V i) → ZMod p),
    (∀ s, (A s)ᶜ.Nonempty ∧ (∀ w, RestrictedAPInverse.IsFormOn p (A s) (fun x => β s x w)) ∧
      (∀ x w w', β s x (w + w') = β s x w + β s x w') ∧
      RestrictedAPInverse.IsFormOn p (A s)ᶜ (γ s)) ∧
    ∀ x w, T x w = ∑ s, β s x w * γ s x

section Prop51

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)]

/-- Property 1, first half (L1088): `(E ⊗ 1_{I^c}) ψ = 0` for the equation `E = L.form k` on
`I = L.supp k`: every scalar multilinear form `E(x_I) ∏_{i ∉ I} ℓᵢ(xᵢ)` vanishes on `ψ u`. -/
def KillsEquations (L : FormList p V) (ψ : TensorU p V →ₗ[ZMod p] TensorU p V) : Prop :=
  ∀ (k : Fin L.m) (ℓ : ∀ i, V i →ₗ[ZMod p] ZMod p) (M : MultilinearMap (RingHom.id (ZMod p)) V (ZMod p)),
    (∀ x, M x = L.form k x * ∏ i ∈ (L.supp k)ᶜ, ℓ i (x i)) →
      ∀ u, PiTensorProduct.lift M (ψ u) = 0

/-- Property 1, second half (L1088-1089): on every pure input the output is a sum of at most `N`
pure tensors. -/
def PureSumBound (N : ℕ) (ψ : TensorU p V →ₗ[ZMod p] TensorU p V) : Prop :=
  ∀ x : ∀ i, V i, ∃ n ≤ N, ∃ z : Fin n → ∀ i, V i,
    ψ (PiTensorProduct.tprod (ZMod p) x) = ∑ s, PiTensorProduct.tprod (ZMod p) (z s)

/-- The `(d+1)`-linear form `T ∘ (ψ, 1_W)` of Property 2 (L1090-1091): `T` is a `d`-linear map
into `W →ₗ 𝔽_p`, extended linearly to `U`. -/
def composeChart {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (T : MultilinearMap (RingHom.id (ZMod p)) V (W →ₗ[ZMod p] ZMod p))
    (ψ : TensorU p V →ₗ[ZMod p] TensorU p V) : (∀ i, V i) → W → ZMod p :=
  fun x w => (PiTensorProduct.lift T (ψ (PiTensorProduct.tprod (ZMod p) x))) w

/- **[PIT26, Proposition 5.1] (Simultaneous interpolation)**, `simultaneous_interpolation`: the
statement is in `InterpSteps.lean` (`RestrictedKAP.PIT.simultaneous_interpolation`), proved there. -/

end Prop51

end RestrictedKAP.PIT
