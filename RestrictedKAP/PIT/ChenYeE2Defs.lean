module

public import RestrictedKAP.PIT.ChenYeSmall
public import RestrictedKAP.PIT.ChenYePartial

/-!
# E-versions of the vocabulary of `ChenYePartial` (parallel to the `ZMod p` originals)

Systems of multilinear equations over an arbitrary field `E`, matrix-fiber rank, etc.
Forms are `Small.IsFormOnE` (additive and `E`-homogeneous in each coordinate of the support).
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small
open RestrictedKAP.PIT.ChenYe.Partial (baseSet yIdx zIdx)

section Sys

variable (E : Type*) [Field E] {ι : Type*} [DecidableEq ι] (G : ι → Type*)
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

/-- A system of `r` multilinear equations over `E`. -/
structure MixedLinearMapE (r : ℕ) where
  /-- coordinate sets -/
  supp : Fin r → Finset ι
  /-- components -/
  comp : Fin r → (∀ i, G i) → E
  /-- each component is a form on its support -/
  isFormOn : ∀ j, IsFormOnE E (supp j) (comp j)

variable {E G}

namespace MixedLinearMapE

/-- the variety `{Γ = 0}` -/
def zeroSet {r : ℕ} (β : MixedLinearMapE E G r) : Set (∀ i, G i) := {x | ∀ j, β.comp j x = 0}

/-- all supports nonempty -/
def IsHomogeneous {r : ℕ} (β : MixedLinearMapE E G r) : Prop := ∀ j, (β.supp j).Nonempty

end MixedLinearMapE

end Sys

/-- `rk_E M_T(x)`, the rank of the matrix fiber. -/
def fiberRank (E : Type*) [Field E] {a : ℕ} (ha : 2 ≤ a) {G : Fin a → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] (T : (∀ i, G i) → E) (x : ∀ i, G i) : ℕ :=
  Module.finrank E (Submodule.span E
    (Set.range fun y : G (yIdx ha) => fun z : G (zIdx ha) =>
      T (Function.update (Function.update x (yIdx ha) y) (zIdx ha) z)))

section PR

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] [Fintype ι] {H : ι → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]

lemma PRLE.mono {T : (∀ i, H i) → E} {r r' : ℕ} (h : PRLE E T r) (hr : r ≤ r') : PRLE E T r' := by
  obtain ⟨q, hq, I, β, γ, h1, h2⟩ := h
  exact ⟨q, hq.trans hr, I, β, γ, h1, h2⟩

lemma PRLE_zero {T : (∀ i, H i) → E} (h : ∀ x, T x = 0) : PRLE E T 0 :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simp [h x]⟩

lemma PRLE_of_sum {κ : Type*} [Fintype κ] (I : κ → Finset ι)
    (β γ : κ → (∀ i, H i) → E)
    (h : ∀ j, (I j).Nonempty ∧ (I j)ᶜ.Nonempty ∧ IsFormOnE E (I j) (β j) ∧
      IsFormOnE E (I j)ᶜ (γ j)) (α : (∀ i, H i) → E)
    (hα : ∀ x, α x = ∑ j, β j x * γ j x) : PRLE E α (Fintype.card κ) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  refine ⟨Fintype.card κ, le_rfl, fun j => I (e.symm j), fun j => β (e.symm j),
    fun j => γ (e.symm j), fun j => h _, fun x => ?_⟩
  rw [hα x]
  exact (Fintype.sum_equiv e.symm _ _ (fun j => rfl)).symm

end PR

end RestrictedKAP.PIT.ChenYe.E
