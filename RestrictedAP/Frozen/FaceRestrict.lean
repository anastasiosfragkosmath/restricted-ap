module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Frozen: `RestrictedAP.faceRestrict`

The definition as the author approved it before any proof used it; it is the only
declaration in this file.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP

/-- The coordinate restriction `f_{S,z} : 𝔽_p^S → ℂ`, `f_{S,z}(u) = f(u, z)` (lines 186-192),
for `S ⊆ [n]` and `z ∈ 𝔽_p^{[n] ∖ S}`. -/
def faceRestrict {p n : ℕ} (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p)
    (f : (Fin n → ZMod p) → ℂ) : (S → ZMod p) → ℂ :=
  fun u => f fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩

end RestrictedAP
