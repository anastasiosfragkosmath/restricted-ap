module

public import RestrictedAPInverse.Frozen.Definitions
public import Mathlib.Data.Finset.Piecewise

/-!
# Box norms and directional convolutions
* `boxNormPow f` — [GM] L4134-L4136 (Definition B.1 of Green–Tao): `‖f‖_{□^k}^{2^k} = 𝔼_{x,y} ∏_{I ⊆ ι} Conj^{|I|}
  f(x_I, y_{ι∖I})`, with `(x_I, y_{ι∖I}) = I.piecewise x y`; `boxNorm f` is its `2^{-|ι|}`-th power.
* `dirConv i f` — [LukaRank] L258-L260: the convolution in direction `i`,
  `𝔼_{y_i} f(…, y_i + x_i, …) conj f(…, y_i, …)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- [GM] L4134-L4136: `‖f‖_{□^k}^{2^k} = 𝔼_{x,y} ∏_{I ⊆ ι} Conj^{|I|} f(x_I, y_{ι∖I})`. -/
def boxNormPow (f : (∀ i, X i) → ℂ) : ℂ :=
  𝔼 x, 𝔼 y, ∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (f (I.piecewise x y))

/-- The box norm `‖f‖_{□^k}`, `k = |ι|`. -/
def boxNorm (f : (∀ i, X i) → ℂ) : ℝ := ‖boxNormPow f‖ ^ ((1 : ℝ) / 2 ^ Fintype.card ι)

/-- [LukaRank] L258-L260: the convolution of `f` in direction `i`. -/
def dirConv [∀ i, AddCommGroup (X i)] (i : ι) (f : (∀ i, X i) → ℂ) : (∀ i, X i) → ℂ :=
  fun x => 𝔼 y : X i, f (Function.update x i (y + x i)) * (starRingEnd ℂ) (f (Function.update x i y))

end RestrictedAPInverse
