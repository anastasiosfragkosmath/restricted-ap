module

public import RestrictedAPInverse.Extension.WellDef

/-!
# [MultilinearExtensions] Theorem 3.1
`qr_extension` has exactly the binder list and the conclusion of the frozen `RestrictedAPInverse.MLExt.qrExtension` (with the
index type `Fin k`); it is proved from the existence part `exists_extension_of_pathIndep`, the uniqueness part
`qrExtension_unique` and the path independence `pathIndep`. For `k = 0` the quasirandomness
hypothesis is contradictory (its bound is `1 / 0 = 0`).
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

/-- **`MLExt.qrExtension`** ([MultilinearExtensions] Theorem 3.1, `arXiv:1906.04807v1/main.tex` L330-L334): the statement of the
frozen `RestrictedAPInverse.MLExt.qrExtension`. -/
theorem qr_extension (k : ℕ) (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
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
        ∀ x ∈ β.zeroSet, ψ x = ψ' x := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exfalso
    have h := hqr 0 (fun _ _ => rfl)
    have h0 : (1 / (2 * ((0 : ℕ) : ℝ) ^ 2) *
        ((p : ℝ) ^ ((2 * 0 ^ 2 + 0 + 1) * (m + 1) * 2 ^ (2 * 0 + 3)))⁻¹) = 0 := by simp
    rw [h0] at h
    exact absurd h (not_lt.2 (norm_nonneg _))
  · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hqr' : QrCondition ρ β := fun μ hμ => by
      have h := hqr μ hμ
      show ‖bias p _‖ < _
      simpa [bias, Fintype.card_fin] using h
    exact qr_extension_of_pathIndep hρ hqr' hφ hz hz0 (pathIndep hρ hqr' hφ hz hz0) h₀

end RestrictedAPInverse.Extension
