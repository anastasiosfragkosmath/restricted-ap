module

public import RestrictedAPInverse.Frozen.Definitions
public import RestrictedAPInverse.Multilinear.Rank
public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
import RestrictedAPInverse.Extension.QrExtension

/-!
# Proof of `RestrictedAPInverse.MLExt.qrExtension`

The proof of the frozen statement `RestrictedAPInverse.Frozen.MLExt.QrExtension` is the theorem
`RestrictedAPInverse.Proof.MLExt.qrExtension` of this module: `RestrictedAPInverse.Extension.qr_extension`
([MultilinearExtensions] Theorem 3.1, with a repaired proof). Its binders are those of the frozen
statement, with the data implicit and the hypotheses as `autoParam`s (`by assumption`), so that the frozen body is the
bare assembly `by exact RestrictedAPInverse.Proof.MLExt.qrExtension`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Proof.MLExt

open RestrictedAPInverse

/-- **[MultilinearExtensions] Theorem 3.1** (`qrExtension`), with the frozen statement. -/
theorem qrExtension {k : ℕ} {p : ℕ} [Fact p.Prime] {G : Fin k → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    {ρ : (∀ i, G i) → ZMod p} (hρ : IsFormOn p Finset.univ ρ := by assumption) {m : ℕ} {β : MixedLinearMap p G m}
    {φ : (∀ i, G i) → H} (hφ : IsMultilinearOn {x | x ∈ β.zeroSet ∧ ρ x = 0} φ := by assumption)
    (hqr : ∀ μ : Fin m → ZMod p, (∀ i, β.supp i ≠ Finset.univ → μ i = 0) →
      ‖𝔼 x, ep p (ρ x + ∑ i, μ i * β.comp i x)‖ <
        1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (m + 1) * 2 ^ (2 * k + 3)))⁻¹ := by assumption)
    {z : ∀ i, G i} (hz : z ∈ β.zeroSet := by assumption) (hz0 : ρ z ≠ 0 := by assumption) {h₀ : H} :
    (∃ ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet ψ ∧
        (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) ∧ ψ z = h₀) ∧
      ∀ ψ ψ' : (∀ i, G i) → H,
        IsMultilinearOn β.zeroSet ψ → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ x = φ x) → ψ z = h₀ →
        IsMultilinearOn β.zeroSet ψ' → (∀ x, x ∈ β.zeroSet → ρ x = 0 → ψ' x = φ x) → ψ' z = h₀ →
        ∀ x ∈ β.zeroSet, ψ x = ψ' x :=
  RestrictedAPInverse.Extension.qr_extension k p G H ρ hρ m β φ hφ hqr z hz hz0 h₀

end RestrictedAPInverse.Proof.MLExt
