module

public import RestrictedAPInverse.Quadruples.AbsgZ
import RestrictedAPInverse.Proof.Mil26.Absg

/-!
# Frozen: `RestrictedAPInverse.Mil26.absg`

The statement as the author approved it before any proof was written; it is the only
declaration in this file.

Source: Milićević, arXiv 2609.33733v2, `arXiv:2609.33733v2/multihom2.tex` L678-699 (Theorem `absg`), the specialisation of
[QPU4genab] Theorem 4.1 to `X = G`, `K = 1`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26

/-- **[Mil26] Theorem `absg`** (abstract Balog–Szemerédi–Gowers theorem, `arXiv:2609.33733v2/multihom2.tex` L678-L699), the
specialisation of [QPU4genab] Theorem 4.1 to `X = G`, `K = 1`. The collections `𝒬_i`, `i ∈ [36]`, are `Q i` for
`1 ≤ i ≤ 36` (values of `Q` at other indices are not used); each consists of signed additive quadruples
`(ȧ₁, a₂, a₃, ȧ₄)` in `A`, i.e. `a₁ + a₄ = a₂ + a₃` (L674). `\blc` and the `O(1)`, `O_ℓ(1)` exponents become `C`, `D`
and `E ℓ`; they depend only on the fixed integer `k` (and `ℓ`), not on `G`, `A`, `c`, `c'` or the collections
(graph record `Mil26.absg`). `|𝒵_ℓ|` is the cardinality of a set of functions `Fin (3ℓ) → G`. -/
theorem absg (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ E : ℕ → ℝ, (∀ ℓ, 0 < E ℓ) ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G) (Q : ℕ → Set (G × G × G × G))
        (c c' : ℝ),
        (∀ i, 1 ≤ i → i ≤ 36 → ∀ q ∈ Q i,
          q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1) →
        c * (Fintype.card G : ℝ) ^ 3 ≤ (Q 1).ncard →
        (∀ i, 1 ≤ i → i ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G, (a₁, a₂, a₃, a₄) ∈ Q i →
          (a₃, a₄, a₁, a₂) ∈ Q i ∧ (a₂, a₁, a₄, a₃) ∈ Q i ∧ (a₁, a₃, a₂, a₄) ∈ Q i) →
        (∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G,
          a₁ ∈ A → a₂ ∈ A → a₃ ∈ A → a₄ ∈ A → a₁ + a₄ = a₂ + a₃ →
          c' * Fintype.card G ≤ {b : G × G | b.1 ∈ A ∧ b.2 ∈ A ∧
            (a₁, a₂, b.1, b.2) ∈ Q i ∧ (b.1, b.2, a₃, a₄) ∈ Q j}.ncard →
          (a₁, a₂, a₃, a₄) ∈ Q (i + j)) →
        0 < c → c' ≤ (c / 2) ^ C → 8 / c ≤ Fintype.card G →
          ∃ A' ⊆ A, (c / 2) ^ D * Fintype.card G ≤ A'.card ∧
            ∀ ℓ : ℕ, ℓ + 1 ≤ k → ∀ a : Fin (ℓ + 1) → G, (∀ j, a j ∈ A') →
              (c / 2) ^ E (ℓ + 1) * (Fintype.card G : ℝ) ^ (3 * (ℓ + 1) - 1) ≤
                (absgZ (A : Set G) (Q 36) ℓ a).ncard :=
  by exact RestrictedAPInverse.Proof.Mil26.absg

end RestrictedAPInverse.Mil26
