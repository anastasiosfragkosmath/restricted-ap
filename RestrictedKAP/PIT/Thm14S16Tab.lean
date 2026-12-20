module

public import RestrictedKAP.PIT.Thm14S16SlopeT

/-!
# Arity four, stage (S1): the initial table in the tensor language

`TabRow hP Th R₀`: the decomposition, on the box `yBox` of the unary factors, of a form `Th` of
relative rank `≤ R₀` modulo the list:
`Th = (six tensors `τ^{st}` valued in `𝒬^{st}`) + (four `θ_v` valued in `𝒯_v`) + (slices, grouped
by the slot of their unary factor, vanishing on the kernels `K s`) + (binary-binary error
products on the three cuts)`, with `∑_s codim K_s + #errors ≤ R₀`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14S16
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (slotLin slotLin_eq slotLin_apply lin_of_form isFormOn_slot
  isFormOn_fix decomp exists_cutmap prOn_of_fintype inIdealOf_indexed cdim)
open RestrictedKAP.PIT.Thm14 (Bil Ten Tri van SlopeS SlopeT Low3)
open RestrictedKAP.PIT.RanSteps.Ledger (isFormOn_sum isFormOn_zero isFormOn_add isFormOn_smul
  isFormOn_mul)

section Row

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- **The initial table of one form** (the arity-four analogue of one row of `Tab1`). -/
structure TabRow (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (Th : (∀ i, G i) → ZMod p) (R₀ : ℕ) where
  τ2 : Ten (ZMod p) (G 2) (G 3) (G 0) (G 1)
  τ3 : Ten (ZMod p) (G 1) (G 3) (G 0) (G 2)
  τ4 : Ten (ZMod p) (G 1) (G 2) (G 0) (G 3)
  σ23 : Ten (ZMod p) (G 0) (G 3) (G 1) (G 2)
  σ24 : Ten (ZMod p) (G 0) (G 2) (G 1) (G 3)
  σ34 : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)
  θ1 : G 0 →ₗ[ZMod p] Tri (ZMod p) (G 1) (G 2) (G 3)
  θ2 : G 1 →ₗ[ZMod p] Tri (ZMod p) (G 0) (G 2) (G 3)
  θ3 : G 2 →ₗ[ZMod p] Tri (ZMod p) (G 0) (G 1) (G 3)
  θ4 : G 3 →ₗ[ZMod p] Tri (ZMod p) (G 0) (G 1) (G 2)
  /-- the slices, grouped by the slot of their unary factor -/
  A : Fin 4 → (∀ i, G i) → ZMod p
  K : ∀ i, Submodule (ZMod p) (G i)
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  A2 : Fin e2 → Bil (ZMod p) (G 0) (G 1)
  B2 : Fin e2 → Bil (ZMod p) (G 2) (G 3)
  A3 : Fin e3 → Bil (ZMod p) (G 0) (G 2)
  B3 : Fin e3 → Bil (ZMod p) (G 1) (G 3)
  A4 : Fin e4 → Bil (ZMod p) (G 0) (G 3)
  B4 : Fin e4 → Bil (ZMod p) (G 1) (G 2)
  hτ2 : ∀ c q, τ2 c q ∈ qS J₀ φ₀ 0 1
  hτ3 : ∀ c q, τ3 c q ∈ qS J₀ φ₀ 0 2
  hτ4 : ∀ c q, τ4 c q ∈ qS J₀ φ₀ 0 3
  hσ23 : ∀ c q, σ23 c q ∈ qS J₀ φ₀ 1 2
  hσ24 : ∀ c q, σ24 c q ∈ qS J₀ φ₀ 1 3
  hσ34 : ∀ c q, σ34 c q ∈ qS J₀ φ₀ 2 3
  hθ1 : ∀ z, θ1 z ∈ tS J₀ φ₀ 1 2 3
  hθ2 : ∀ z, θ2 z ∈ tS J₀ φ₀ 0 2 3
  hθ3 : ∀ z, θ3 z ∈ tS J₀ φ₀ 0 1 3
  hθ4 : ∀ z, θ4 z ∈ tS J₀ φ₀ 0 1 2
  hA : ∀ s, IsFormOn p Finset.univ (A s)
  hvan : ∀ s x, x s ∈ K s → A s x = 0
  hcount : (∑ s, finrank (ZMod p) (G s ⧸ K s)) + e2 + e3 + e4 ≤ R₀
  hsum : ∀ x : ∀ i, G i, (∀ i, x i ∈ yBox J₀ φ₀ i) →
    Th x = ((τ2 (x 2) (x 3) (x 0) (x 1) + σ34 (x 0) (x 1) (x 2) (x 3)) +
        (τ3 (x 1) (x 3) (x 0) (x 2) + σ24 (x 0) (x 2) (x 1) (x 3)) +
        (τ4 (x 1) (x 2) (x 0) (x 3) + σ23 (x 0) (x 3) (x 1) (x 2))) +
      (θ1 (x 0) (x 1) (x 2) (x 3) + θ2 (x 1) (x 0) (x 2) (x 3) + θ3 (x 2) (x 0) (x 1) (x 3) +
        θ4 (x 3) (x 0) (x 1) (x 2)) +
      ∑ s, A s x +
      (∑ e, A2 e (x 0) (x 1) * B2 e (x 2) (x 3) + ∑ e, A3 e (x 0) (x 2) * B3 e (x 1) (x 3) +
        ∑ e, A4 e (x 0) (x 3) * B4 e (x 1) (x 2))

variable {Λ : Type} [AddCommGroup Λ]

/-- **The initial table** (`Tab1` at arity four): the labels `h` with `has h` have a row. -/
structure Tab4 (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (T : Λ → (∀ i, G i) → ZMod p) (R₀ : ℕ) where
  has : Λ → Prop
  row : ∀ h, has h → TabRow J₀ φ₀ (T h) R₀

end Row

end RestrictedKAP.PIT.Thm14S16
