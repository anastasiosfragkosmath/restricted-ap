module

public import RestrictedKAP.PIT.Thm14S16Box

/-!
# Arity four, stage (S1): forms as bilinear and trilinear maps, the label spaces `𝒬`, `𝒯`

`bilOf`, `triOf`: a form on two (three) slots as an element of `Bil` (`Tri`) of `Thm14BDefs`;
`qS`, `tS`: the spaces of binary (ternary) forms spanned by the factors of a list with support
exactly the given pair (triple).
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
open RestrictedKAP.PIT.Thm14 (Bil Ten Tri van)

section Forms

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem upd_comm2 {a b : Fin d} (h : a ≠ b) (u : G a) (v : G b) (x : ∀ i, G i) :
    Function.update (Function.update x a u) b v = Function.update (Function.update x b v) a u :=
  Function.update_comm h _ _ _

open Classical in
/-- A form on the slots `{a, b}` as a bilinear form on `G a × G b`. -/
def bilOf (f : (∀ i, G i) → ZMod p) (a b : Fin d) : Bil (ZMod p) (G a) (G b) :=
  if h : a ≠ b ∧ IsFormOn p {a, b} f then
    LinearMap.mk₂ (ZMod p) (fun u v => f (Function.update (Function.update 0 a u) b v))
      (fun u u' v => by
        simp only [upd_comm2 h.1 _ _]
        exact h.2.2 a (by simp) _ u u')
      (fun c u v => by
        simp only [upd_comm2 h.1 _ _]
        exact h.2.map_update_smul (by simp) _ c u)
      (fun u v v' => h.2.2 b (by simp) _ v v')
      (fun c u v => h.2.map_update_smul (by simp) _ c v)
  else 0

theorem bilOf_apply {f : (∀ i, G i) → ZMod p} {a b : Fin d} (hab : a ≠ b)
    (hf : IsFormOn p {a, b} f) (x : ∀ i, G i) : bilOf f a b (x a) (x b) = f x := by
  unfold bilOf
  rw [dif_pos ⟨hab, hf⟩]
  show f _ = f x
  refine hf.1 _ _ (fun i hi => ?_)
  rcases Finset.mem_insert.1 hi with rfl | hi
  · rw [Function.update_of_ne hab, Function.update_self]
  · obtain rfl := Finset.mem_singleton.1 hi
    simp

theorem upd3a {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (u : G a) (v : G b) (w : G c)
    (x : ∀ i, G i) :
    Function.update (Function.update (Function.update x a u) b v) c w =
      Function.update (Function.update (Function.update x b v) c w) a u := by
  rw [upd_comm2 hab, Function.update_comm hac]

theorem upd3b {a b c : Fin d} (hbc : b ≠ c) (u : G a) (v : G b) (w : G c)
    (x : ∀ i, G i) :
    Function.update (Function.update (Function.update x a u) b v) c w =
      Function.update (Function.update (Function.update x a u) c w) b v := by
  rw [Function.update_comm hbc]

open Classical in
/-- A form on the slots `{a, b, c}` as a trilinear form. -/
def triOf (f : (∀ i, G i) → ZMod p) (a b c : Fin d) : Tri (ZMod p) (G a) (G b) (G c) :=
  if h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ IsFormOn p {a, b, c} f then
    LinearMap.mk₂ (ZMod p) (fun u v =>
      ({ toFun := fun w => f (Function.update (Function.update (Function.update 0 a u) b v) c w)
         map_add' := fun w w' => h.2.2.2.2 c (by simp) _ w w'
         map_smul' := fun r w => by
           simpa using h.2.2.2.map_update_smul (by simp) _ r w } : G c →ₗ[ZMod p] ZMod p))
      (fun u u' v => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp only [upd3a h.1 h.2.1]
        exact h.2.2.2.2 a (by simp) _ u u')
      (fun r u v => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        simp only [upd3a h.1 h.2.1]
        exact h.2.2.2.map_update_smul (by simp) _ r u)
      (fun u v v' => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp only [upd3b h.2.2.1]
        exact h.2.2.2.2 b (by simp) _ v v')
      (fun r u v => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        simp only [upd3b h.2.2.1]
        exact h.2.2.2.map_update_smul (by simp) _ r v)
  else 0

theorem triOf_apply {f : (∀ i, G i) → ZMod p} {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hf : IsFormOn p {a, b, c} f) (x : ∀ i, G i) :
    triOf f a b c (x a) (x b) (x c) = f x := by
  unfold triOf
  rw [dif_pos ⟨hab, hac, hbc, hf⟩]
  show f _ = f x
  refine hf.1 _ _ (fun i hi => ?_)
  rcases Finset.mem_insert.1 hi with rfl | hi
  · rw [Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Function.update_of_ne hbc, Function.update_self]
    · obtain rfl := Finset.mem_singleton.1 hi
      simp

end Forms

end RestrictedKAP.PIT.Thm14S16
