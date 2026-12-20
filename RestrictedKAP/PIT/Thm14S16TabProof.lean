module

public import RestrictedKAP.PIT.Thm14S16TabB

/-!
# Arity four, stage (S1): the initial table from a relative rank bound

`exists_tab4`: the form of every label of relative rank `≤ R₀` modulo the list has a `TabRow`.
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

theorem classify4 : ∀ J : Finset (Fin 4), J.Nonempty → Jᶜ.Nonempty →
    (∃ u, J = {u}) ∨ J = {0, 1} ∨ J = {2, 3} ∨ J = {0, 2} ∨ J = {1, 3} ∨ J = {0, 3} ∨
    J = {1, 2} ∨ J = {1, 2, 3} ∨ J = {0, 2, 3} ∨ J = {0, 1, 3} ∨ J = {0, 1, 2} := by decide

theorem single_ne : ∀ u : Fin 4, ({u} : Finset (Fin 4)) ≠ {0, 1} ∧ ({u} : Finset (Fin 4)) ≠ {2, 3} ∧
    ({u} : Finset (Fin 4)) ≠ {0, 2} ∧ ({u} : Finset (Fin 4)) ≠ {1, 3} ∧
    ({u} : Finset (Fin 4)) ≠ {0, 3} ∧ ({u} : Finset (Fin 4)) ≠ {1, 2} ∧
    ({u} : Finset (Fin 4)) ≠ {1, 2, 3} ∧ ({u} : Finset (Fin 4)) ≠ {0, 2, 3} ∧
    ({u} : Finset (Fin 4)) ≠ {0, 1, 3} ∧ ({u} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide

section TabProof

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {Λ : Type} [AddCommGroup Λ]

/-- The ideal part, split by the support. -/
theorem ideal_split (hP : ProperFactors p J₀ φ₀) (ψ : Fin m₀ → (∀ i, G i) → ZMod p)
    (x : ∀ i, G i) (hx : ∀ i, x i ∈ yBox J₀ φ₀ i) :
    ∑ j, φ₀ j x * ψ j x =
      (∑ j, if J₀ j = {0, 1} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {2, 3} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {0, 2} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {1, 3} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {0, 3} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {1, 2} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {1, 2, 3} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {0, 2, 3} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {0, 1, 3} then φ₀ j x * ψ j x else 0) +
      (∑ j, if J₀ j = {0, 1, 2} then φ₀ j x * ψ j x else 0) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hne := (hP j).1
  have hcne := (hP j).2.1
  rcases classify4 (J₀ j) hne hcne with ⟨u, hu⟩ | h | h | h | h | h | h | h | h | h | h
  · have h0 : φ₀ j x = 0 := yBox_spec hP hu (hx u)
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := single_ne u
    simp [h0, hu, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]
  all_goals simp (config := {decide := true}) [h]

theorem tab4_row (hP : ProperFactors p J₀ φ₀) {Th : (∀ i, G i) → ZMod p} {R₀ : ℕ}
    (h : RelRankLE p J₀ φ₀ Th R₀) : Nonempty (TabRow J₀ φ₀ Th R₀) := by
  obtain ⟨E, ⟨r', hr', S, β, γ, hS, hE⟩, ψ, hψ, hid⟩ := h
  obtain ⟨A, K, e2, e3, e4, A2, B2, A3, B3, A4, B4, hA, hvan, hcount, hEsum⟩ := tab_E hS
  have hψ' : ∀ j, IsFormOn p (J₀ j)ᶜ (ψ j) := fun j => by
    have := hψ j (Finset.mem_univ j)
    rwa [← Finset.compl_eq_univ_sdiff] at this
  have c01 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have c23 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
  have c02 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  have c13 : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
  have c03 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  have c12 : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
  have d123 : ({1, 2, 3} : Finset (Fin 4))ᶜ = {0} := by decide
  have d023 : ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} := by decide
  have d013 : ({0, 1, 3} : Finset (Fin 4))ᶜ = {2} := by decide
  have d012 : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
  refine ⟨{ τ2 := tenP J₀ φ₀ ψ 0 1 2 3, τ3 := tenP J₀ φ₀ ψ 0 2 1 3, τ4 := tenP J₀ φ₀ ψ 0 3 1 2,
            σ23 := tenP J₀ φ₀ ψ 1 2 0 3, σ24 := tenP J₀ φ₀ ψ 1 3 0 2,
            σ34 := tenP J₀ φ₀ ψ 2 3 0 1,
            θ1 := thetaP J₀ φ₀ ψ 0 1 2 3, θ2 := thetaP J₀ φ₀ ψ 1 0 2 3,
            θ3 := thetaP J₀ φ₀ ψ 2 0 1 3, θ4 := thetaP J₀ φ₀ ψ 3 0 1 2,
            A := A, K := K, e2 := e2, e3 := e3, e4 := e4, A2 := A2, B2 := B2, A3 := A3, B3 := B3,
            A4 := A4, B4 := B4,
            hτ2 := fun c q => tenP_mem hP ψ 0 1 2 3 c q,
            hτ3 := fun c q => tenP_mem hP ψ 0 2 1 3 c q,
            hτ4 := fun c q => tenP_mem hP ψ 0 3 1 2 c q,
            hσ23 := fun c q => tenP_mem hP ψ 1 2 0 3 c q,
            hσ24 := fun c q => tenP_mem hP ψ 1 3 0 2 c q,
            hσ34 := fun c q => tenP_mem hP ψ 2 3 0 1 c q,
            hθ1 := fun z => thetaP_mem hP ψ 0 1 2 3 z,
            hθ2 := fun z => thetaP_mem hP ψ 1 0 2 3 z,
            hθ3 := fun z => thetaP_mem hP ψ 2 0 1 3 z,
            hθ4 := fun z => thetaP_mem hP ψ 3 0 1 2 z,
            hA := hA, hvan := hvan, hcount := by omega, hsum := ?_ }⟩
  intro x hx
  have h1 := hid x
  have hsplit := ideal_split hP ψ x hx
  have hE1 := hE x
  have hE2 := hEsum x
  have t01 := tenP_eval hP ψ hψ' (a := 0) (b := 1) (c := 2) (e := 3) (by decide) (by decide) c01 x
  have t23 := tenP_eval hP ψ hψ' (a := 2) (b := 3) (c := 0) (e := 1) (by decide) (by decide) c23 x
  have t02 := tenP_eval hP ψ hψ' (a := 0) (b := 2) (c := 1) (e := 3) (by decide) (by decide) c02 x
  have t13 := tenP_eval hP ψ hψ' (a := 1) (b := 3) (c := 0) (e := 2) (by decide) (by decide) c13 x
  have t03 := tenP_eval hP ψ hψ' (a := 0) (b := 3) (c := 1) (e := 2) (by decide) (by decide) c03 x
  have t12 := tenP_eval hP ψ hψ' (a := 1) (b := 2) (c := 0) (e := 3) (by decide) (by decide) c12 x
  have q123 := thetaP_eval hP ψ hψ' (v := 0) (a := 1) (b := 2) (c := 3) (by decide) (by decide)
    (by decide) d123 x
  have q023 := thetaP_eval hP ψ hψ' (v := 1) (a := 0) (b := 2) (c := 3) (by decide) (by decide)
    (by decide) d023 x
  have q013 := thetaP_eval hP ψ hψ' (v := 2) (a := 0) (b := 1) (c := 3) (by decide) (by decide)
    (by decide) d013 x
  have q012 := thetaP_eval hP ψ hψ' (v := 3) (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) d012 x
  rw [t01, t23, t02, t13, t03, t12, q123, q023, q013, q012]
  linear_combination h1 + hsplit + hE1 + hE2

theorem exists_tab4 (hP : ProperFactors p J₀ φ₀) (T : Λ → (∀ i, G i) → ZMod p) (R₀ : ℕ) :
    ∃ 𝔗 : Tab4 J₀ φ₀ T R₀, ∀ h, 𝔗.has h ↔ RelRankLE p J₀ φ₀ (T h) R₀ :=
  ⟨{ has := fun h => RelRankLE p J₀ φ₀ (T h) R₀
     row := fun h hh => Classical.choice (tab4_row hP hh) }, fun h => Iff.rfl⟩

end TabProof

end RestrictedKAP.PIT.Thm14S16
