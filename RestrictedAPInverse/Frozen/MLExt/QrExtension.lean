module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Proof.MLExt.QrExtension

/-!
# Frozen: `RestrictedAPInverse.MLExt.qrExtension`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: [MultilinearExtensions] `arXiv:1906.04807v1/main.tex` L330-334 (Theorem `qrExtension`), restated in [Mil26]
`arXiv:2609.33733v2/multihom2.tex` L656-661.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.MLExt

/-- **[MultilinearExtensions] Theorem 3.1** (`qrExtension`, `arXiv:1906.04807v1/main.tex` L330-L334), for `F = F_p`
(`f = p`): if `ρ` is quasirandom with respect to the top-arity forms, a multilinear map on `B⁰ = B ∩ {ρ = 0}` extends
uniquely to `B` with a prescribed value at a point of `B ∖ B⁰`. `λ ∈ F^𝓘` is a coefficient vector supported on
`𝓘 = {i : I_i = [k]}`; the printed condition is on the value of the average, a nonnegative real for these multilinear
forms, written here with `‖·‖`. Uniqueness is on `B` (values off `B` carry no meaning). -/
theorem qrExtension (k : ℕ) (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
    (ρ : (∀ i, G i) → ZMod p) (hρ : IsFormOn p Finset.univ ρ) (m : ℕ) (β : MixedLinearMap p G m)
    (φ : (∀ i, G i) → H) (hφ : IsMultilinearOn {x | x ∈ β.zeroSet ∧ ρ x = 0} φ)
    (hqr : ∀ μ : Fin m → ZMod p, (∀ i, β.supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 x, ep p (ρ x + ∑ i, μ i * β.comp i x)‖ <
        1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹)
    (z : ∀ i, G i) (hz : z ∈ β.zeroSet) (hz0 : ρ z ≠ 0) (h₀ : H) :
    (∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧
        (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀) ∧
      ∀ ψ ψ' : (∀ i, G i) → H,
        IsMultilinearOn β.zeroSet ψ → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) → ψ z = h₀ →
        IsMultilinearOn β.zeroSet ψ' → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ' x = φ x) → ψ' z = h₀ →
        ∀ x ∈ β.zeroSet, ψ x = ψ' x :=
  by exact RestrictedAPInverse.Proof.MLExt.qrExtension

end RestrictedAPInverse.MLExt
