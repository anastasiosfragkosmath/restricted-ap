module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The collections `𝒵_ℓ` of the abstract Balog–Szemerédi–Gowers theorem

The definition `absgZ` is used by the frozen statement `RestrictedAPInverse.Mil26.absg` ([Mil26] Theorem `absg`).
Changing it changes that statement.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAPInverse

variable {G : Type*} [AddCommGroup G]

/-- **[Mil26] L683-L697**: the collections `𝒵_ℓ^{(a_{[ℓ]})}` of `3ℓ`-tuples in `A` defined recursively in the abstract
Balog–Szemerédi–Gowers theorem (`absg`), for the collection `Q = 𝒬_{36}`. Lean's index is shifted by one:
`absgZ A Q ℓ a` is `𝒵_{ℓ+1}^{(a)}` for `a : Fin (ℓ + 1) → G`, and tuples are indexed from `0`, so the source's `y_i`
is `y (i - 1)`. A quadruple `(a₁, a₂, a₃, a₄)` stands for the source's signed quadruple `(ȧ₁, a₂, a₃, ȧ₄)`
(L674: `a₁ + a₄ = a₂ + a₃`).

* `ℓ = 1`: the triples `(y₁, y₂, y₃) ∈ A³` with `(ȧ₁, y₁, y₃, ẏ₂) ∈ 𝒬₃₆`.
* `ℓ ≥ 2`: the `3ℓ`-tuples `y ∈ A^{3ℓ}` with `∑_{i ∈ [ℓ]} (-1)^i a_i = ∑_{i ∈ [3ℓ]} (-1)^i y_i`,
  `(ȧ_ℓ, a_ℓ + y_{3ℓ-1} - y_{3ℓ}, y_{3ℓ}, ẏ_{3ℓ-1}) ∈ 𝒬₃₆`,
  `((y_{3ℓ-3})˙, y_{3ℓ-3} - y_{3ℓ-2} + y_{3ℓ-1} - y_{3ℓ} + a_ℓ, y_{3ℓ-2}, (y_{3ℓ-1} - y_{3ℓ} + a_ℓ)˙) ∈ 𝒬₃₆`, and
  `(y₁, …, y_{3ℓ-4}, a_ℓ + y_{3ℓ-3} - y_{3ℓ-2} + y_{3ℓ-1} - y_{3ℓ}) ∈ 𝒵_{ℓ-1}^{(a_{[ℓ-1]})}`. -/
def absgZ (A : Set G) (Q : Set (G × G × G × G)) : (ℓ : ℕ) → (Fin (ℓ + 1) → G) → Set (Fin (3 * (ℓ + 1)) → G)
  | 0, a => {y | (∀ j, y j ∈ A) ∧ (a 0, y 0, y 2, y 1) ∈ Q}
  | ℓ + 1, a =>
    {y | (∀ j, y j ∈ A) ∧
      ∑ i : Fin (ℓ + 2), (-1 : ℤ) ^ (i.val + 1) • a i = ∑ i : Fin (3 * (ℓ + 2)), (-1 : ℤ) ^ (i.val + 1) • y i ∧
      (a (Fin.last _), a (Fin.last _) + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩, y ⟨3 * ℓ + 5, by omega⟩,
        y ⟨3 * ℓ + 4, by omega⟩) ∈ Q ∧
      (y ⟨3 * ℓ + 2, by omega⟩,
        y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩
          + a (Fin.last _),
        y ⟨3 * ℓ + 3, by omega⟩, y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩ + a (Fin.last _)) ∈ Q ∧
      (Fin.snoc (α := fun _ => G) (fun j : Fin (3 * ℓ + 2) => y (Fin.castLE (by omega) j))
          (a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
            - y ⟨3 * ℓ + 5, by omega⟩) : Fin (3 * (ℓ + 1)) → G) ∈ absgZ A Q ℓ (Fin.init a)}

end RestrictedAPInverse
