module

public import RestrictedKAP.PIT.Thm14S16Out

/-!
# Arity four, stage (S1): the ideal part of the initial table

The coefficient tensors `τ^{ab}` (`tenP`) and `θ_v` (`thetaP`) of the binary and ternary terms
`∑ φ_j ψ_j` of an ideal element, with their values in `𝒬^{ab}`, `𝒯^{abc}`.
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

section TabA

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- The coefficient tensor of the binary terms with support `{a, b}`, coefficients on `{c, e}`. -/
def tenP (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ ψ : Fin m₀ → (∀ i, G i) → ZMod p) (a b c e : Fin 4) :
    Ten (ZMod p) (G c) (G e) (G a) (G b) :=
  ∑ j : Fin m₀, if J₀ j = {a, b} then
    (bilOf (ψ j) c e).compr₂ (LinearMap.toSpanSingleton (ZMod p) (Bil (ZMod p) (G a) (G b))
      (bilOf (φ₀ j) a b)) else 0

theorem tenP_apply (ψ : Fin m₀ → (∀ i, G i) → ZMod p) (a b c e : Fin 4) (c' : G c) (e' : G e)
    (a' : G a) (b' : G b) :
    tenP J₀ φ₀ ψ a b c e c' e' a' b' = ∑ j, if J₀ j = {a, b} then
      bilOf (ψ j) c e c' e' * bilOf (φ₀ j) a b a' b' else 0 := by
  unfold tenP
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp [LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]
  · simp

theorem tenP_eval (hP : ProperFactors p J₀ φ₀) (ψ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hψ : ∀ j, IsFormOn p (J₀ j)ᶜ (ψ j)) {a b c e : Fin 4} (hab : a ≠ b) (hce : c ≠ e)
    (hcomp : ({a, b} : Finset (Fin 4))ᶜ = {c, e}) (x : ∀ i, G i) :
    tenP J₀ φ₀ ψ a b c e (x c) (x e) (x a) (x b) =
      ∑ j, if J₀ j = {a, b} then φ₀ j x * ψ j x else 0 := by
  rw [tenP_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · rw [bilOf_apply hce (by rw [← hcomp, ← h]; exact hψ j) x, bilOf_apply hab (h ▸ (hP j).2.2) x]
    ring
  · rfl

theorem bilOf_mem_qS (hP : ProperFactors p J₀ φ₀) {a b : Fin 4} {j : Fin m₀}
    (h : J₀ j = {a, b}) : bilOf (φ₀ j) a b ∈ qS J₀ φ₀ a b := by
  refine ⟨Pi.single j 1, ?_⟩
  unfold evB
  rw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [h]
  · intro i _ hij
    split_ifs
    · simp [Pi.single_apply, hij]
    · rfl
  · simp

theorem tenP_mem (hP : ProperFactors p J₀ φ₀) (ψ : Fin m₀ → (∀ i, G i) → ZMod p) (a b c e : Fin 4)
    (c' : G c) (e' : G e) : tenP J₀ φ₀ ψ a b c e c' e' ∈ qS J₀ φ₀ a b := by
  have : tenP J₀ φ₀ ψ a b c e c' e' = ∑ j, if J₀ j = {a, b} then
      bilOf (ψ j) c e c' e' • bilOf (φ₀ j) a b else 0 := by
    unfold tenP
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · simp [LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]
    · simp
  rw [this]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  split_ifs with h
  · exact Submodule.smul_mem _ _ (bilOf_mem_qS hP h)
  · exact Submodule.zero_mem _

/-- The coefficient map of the ternary terms with support `{a, b, c}`, coefficient slot `v`. -/
def thetaP (J₀ : Fin m₀ → Finset (Fin 4)) (φ₀ ψ : Fin m₀ → (∀ i, G i) → ZMod p)
    (v a b c : Fin 4) : G v →ₗ[ZMod p] Tri (ZMod p) (G a) (G b) (G c) :=
  ∑ j : Fin m₀, if J₀ j = {a, b, c} then (slotLin (ψ j) v).smulRight (triOf (φ₀ j) a b c) else 0

theorem thetaP_eval (hP : ProperFactors p J₀ φ₀) (ψ : Fin m₀ → (∀ i, G i) → ZMod p)
    (hψ : ∀ j, IsFormOn p (J₀ j)ᶜ (ψ j)) {v a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hcomp : ({a, b, c} : Finset (Fin 4))ᶜ = {v}) (x : ∀ i, G i) :
    thetaP J₀ φ₀ ψ v a b c (x v) (x a) (x b) (x c) =
      ∑ j, if J₀ j = {a, b, c} then φ₀ j x * ψ j x else 0 := by
  unfold thetaP
  rw [LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [triOf_apply hab hac hbc (h ▸ (hP j).2.2) x,
      slotLin_eq (by rw [← hcomp, ← h]; exact hψ j) x]
    ring
  · simp

theorem triOf_mem_tS (hP : ProperFactors p J₀ φ₀) {a b c : Fin 4} {j : Fin m₀}
    (h : J₀ j = {a, b, c}) : triOf (φ₀ j) a b c ∈ tS J₀ φ₀ a b c := by
  refine ⟨Pi.single j 1, ?_⟩
  unfold evT
  rw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [h]
  · intro i _ hij
    split_ifs
    · simp [Pi.single_apply, hij]
    · rfl
  · simp

theorem thetaP_mem (hP : ProperFactors p J₀ φ₀) (ψ : Fin m₀ → (∀ i, G i) → ZMod p)
    (v a b c : Fin 4) (z : G v) : thetaP J₀ φ₀ ψ v a b c z ∈ tS J₀ φ₀ a b c := by
  have : thetaP J₀ φ₀ ψ v a b c z = ∑ j, if J₀ j = {a, b, c} then
      slotLin (ψ j) v z • triOf (φ₀ j) a b c else 0 := by
    unfold thetaP
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · simp
    · simp
  rw [this]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  split_ifs with h
  · exact Submodule.smul_mem _ _ (triOf_mem_tS hP h)
  · exact Submodule.zero_mem _

end TabA

end RestrictedKAP.PIT.Thm14S16
