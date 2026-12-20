module

public import RestrictedKAP.PIT.Thm14S16TabA

/-!
# Arity four, stage (S1): the error part of the initial table

A sum of `r'` products `β_j γ_j` (`β_j` a form on `S_j`, `γ_j` on its complement) is a sum of
slices (`S_j` or its complement a singleton, grouped by the slot, with kernels `K s`) and of
binary-binary products on the three balanced cuts.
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

/-- The type of a product: the slot of a slice, or the balanced cut. -/
def clsOf (S : Finset (Fin 4)) : Fin 4 ⊕ Fin 3 :=
  if S = {0} ∨ S = {1, 2, 3} then Sum.inl 0 else
  if S = {1} ∨ S = {0, 2, 3} then Sum.inl 1 else
  if S = {2} ∨ S = {0, 1, 3} then Sum.inl 2 else
  if S = {3} ∨ S = {0, 1, 2} then Sum.inl 3 else
  if S = {0, 1} ∨ S = {2, 3} then Sum.inr 0 else
  if S = {0, 2} ∨ S = {1, 3} then Sum.inr 1 else Sum.inr 2

theorem clsOf_inl : ∀ (s : Fin 4) (S : Finset (Fin 4)), S.Nonempty → Sᶜ.Nonempty →
    clsOf S = Sum.inl s → S = {s} ∨ S = {s}ᶜ := by decide

theorem clsOf_inr0 : ∀ S : Finset (Fin 4), S.Nonempty → Sᶜ.Nonempty →
    clsOf S = Sum.inr 0 → S = {0, 1} ∨ S = {2, 3} := by decide

theorem clsOf_inr1 : ∀ S : Finset (Fin 4), S.Nonempty → Sᶜ.Nonempty →
    clsOf S = Sum.inr 1 → S = {0, 2} ∨ S = {1, 3} := by decide

theorem clsOf_inr2 : ∀ S : Finset (Fin 4), S.Nonempty → Sᶜ.Nonempty →
    clsOf S = Sum.inr 2 → S = {0, 3} ∨ S = {1, 2} := by decide

section TabB

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem isFormOn_prod_sdiff {S : Finset (Fin 4)} {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (hg : IsFormOn p (Finset.univ \ S) g) :
    IsFormOn p Finset.univ (fun x => f x * g x) := by
  have e : (S ∪ (Finset.univ \ S) : Finset (Fin 4)) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  exact e ▸ isFormOn_mul Finset.disjoint_sdiff hf hg

theorem univ_sdiff_compl (s : Fin 4) : (Finset.univ : Finset (Fin 4)) \ {s}ᶜ = {s} := by
  rw [← Finset.compl_eq_univ_sdiff, compl_compl]

/-- The product of the two pieces of a product on a cut. -/
theorem cut_prod {r : ℕ} {S : Fin r → Finset (Fin 4)} {β γ : Fin r → (∀ i, G i) → ZMod p}
    (hS : ∀ j, (S j).Nonempty ∧ S j ⊂ Finset.univ ∧ IsFormOn p (S j) (β j) ∧
      IsFormOn p (Finset.univ \ S j) (γ j)) {a b c e : Fin 4} (hab : a ≠ b) (hce : c ≠ e)
    (hcomp : (Finset.univ : Finset (Fin 4)) \ {a, b} = {c, e})
    (hcomp' : (Finset.univ : Finset (Fin 4)) \ {c, e} = {a, b}) {j : Fin r}
    (hj : S j = {a, b} ∨ S j = {c, e}) (x : ∀ i, G i) :
    (if S j = {a, b} then bilOf (β j) a b else bilOf (γ j) a b) (x a) (x b) *
      (if S j = {a, b} then bilOf (γ j) c e else bilOf (β j) c e) (x c) (x e) = β j x * γ j x := by
  by_cases h : S j = {a, b}
  · simp only [h, if_true]
    rw [bilOf_apply hab (h ▸ (hS j).2.2.1) x, bilOf_apply hce (by rw [← hcomp, ← h]; exact (hS j).2.2.2) x]
  · have h2 : S j = {c, e} := hj.resolve_left h
    simp only [h, if_false]
    rw [bilOf_apply hab (by rw [← hcomp', ← h2]; exact (hS j).2.2.2) x,
      bilOf_apply hce (h2 ▸ (hS j).2.2.1) x]
    ring

/-- The two sides of a product on the cut `{a, b} | {c, e}`. -/
def cutA {r : ℕ} (S : Fin r → Finset (Fin 4)) (β γ : Fin r → (∀ i, G i) → ZMod p) (a b : Fin 4)
    (F : Finset (Fin r)) (k : Fin F.card) : Bil (ZMod p) (G a) (G b) :=
  if S (F.equivFin.symm k).1 = {a, b} then bilOf (β (F.equivFin.symm k).1) a b
  else bilOf (γ (F.equivFin.symm k).1) a b

def cutB {r : ℕ} (S : Fin r → Finset (Fin 4)) (β γ : Fin r → (∀ i, G i) → ZMod p) (a b c e : Fin 4)
    (F : Finset (Fin r)) (k : Fin F.card) : Bil (ZMod p) (G c) (G e) :=
  if S (F.equivFin.symm k).1 = {a, b} then bilOf (γ (F.equivFin.symm k).1) c e
  else bilOf (β (F.equivFin.symm k).1) c e

theorem cut_sum {r : ℕ} {S : Fin r → Finset (Fin 4)} {β γ : Fin r → (∀ i, G i) → ZMod p}
    (hS : ∀ j, (S j).Nonempty ∧ S j ⊂ Finset.univ ∧ IsFormOn p (S j) (β j) ∧
      IsFormOn p (Finset.univ \ S j) (γ j)) {a b c e : Fin 4} (hab : a ≠ b) (hce : c ≠ e)
    (hcomp : (Finset.univ : Finset (Fin 4)) \ {a, b} = {c, e})
    (hcomp' : (Finset.univ : Finset (Fin 4)) \ {c, e} = {a, b}) (F : Finset (Fin r))
    (hF : ∀ j ∈ F, S j = {a, b} ∨ S j = {c, e}) (x : ∀ i, G i) :
    ∑ k : Fin F.card, cutA S β γ a b F k (x a) (x b) * cutB S β γ a b c e F k (x c) (x e) =
      ∑ j ∈ F, β j x * γ j x := by
  have h1 : ∀ k : Fin F.card, cutA S β γ a b F k (x a) (x b) * cutB S β γ a b c e F k (x c) (x e) =
      (fun j : ↥F => β j.1 x * γ j.1 x) (F.equivFin.symm k) := fun k =>
    cut_prod hS hab hce hcomp hcomp' (hF _ (F.equivFin.symm k).2) x
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Equiv.sum_comp F.equivFin.symm (fun j : ↥F => β j.1 x * γ j.1 x)]
  exact Finset.sum_coe_sort F (fun j => β j x * γ j x)

/-- **The error part of the table.** -/
theorem tab_E {r : ℕ} {S : Fin r → Finset (Fin 4)} {β γ : Fin r → (∀ i, G i) → ZMod p}
    (hS : ∀ j, (S j).Nonempty ∧ S j ⊂ Finset.univ ∧ IsFormOn p (S j) (β j) ∧
      IsFormOn p (Finset.univ \ S j) (γ j)) :
    ∃ (A : Fin 4 → (∀ i, G i) → ZMod p) (K : ∀ i, Submodule (ZMod p) (G i)) (e2 e3 e4 : ℕ)
      (A2 : Fin e2 → Bil (ZMod p) (G 0) (G 1)) (B2 : Fin e2 → Bil (ZMod p) (G 2) (G 3))
      (A3 : Fin e3 → Bil (ZMod p) (G 0) (G 2)) (B3 : Fin e3 → Bil (ZMod p) (G 1) (G 3))
      (A4 : Fin e4 → Bil (ZMod p) (G 0) (G 3)) (B4 : Fin e4 → Bil (ZMod p) (G 1) (G 2)),
      (∀ s, IsFormOn p Finset.univ (A s)) ∧ (∀ s x, x s ∈ K s → A s x = 0) ∧
      (∑ s, finrank (ZMod p) (G s ⧸ K s)) + e2 + e3 + e4 ≤ r ∧
      ∀ x : ∀ i, G i, ∑ j, β j x * γ j x = ∑ s, A s x +
        (∑ e, A2 e (x 0) (x 1) * B2 e (x 2) (x 3) + ∑ e, A3 e (x 0) (x 2) * B3 e (x 1) (x 3) +
          ∑ e, A4 e (x 0) (x 3) * B4 e (x 1) (x 2)) := by
  classical
  have hne : ∀ j, (S j).Nonempty := fun j => (hS j).1
  have hcne : ∀ j, (S j)ᶜ.Nonempty := fun j => by
    refine (Finset.compl_ne_univ_iff_nonempty (S j)ᶜ).1 ?_
    rw [compl_compl]
    exact Finset.ssubset_univ_iff.1 (hS j).2.1
  have hprod : ∀ j, IsFormOn p Finset.univ (fun x => β j x * γ j x) := fun j =>
    isFormOn_prod_sdiff (hS j).2.2.1 (hS j).2.2.2
  -- slices
  set sl : Fin 4 → Finset (Fin r) := fun s => Finset.univ.filter (fun j => clsOf (S j) = Sum.inl s)
    with hsl
  set u : Fin r → Fin 4 → (∀ i, G i) → ZMod p := fun j s => if S j = {s} then β j else γ j with hu
  have hu1 : ∀ s, ∀ j ∈ sl s, IsFormOn p {s} (u j s) := by
    intro s j hj
    have hj' := clsOf_inl s (S j) (hne j) (hcne j) (Finset.mem_filter.1 hj).2
    rcases hj' with h | h
    · simp only [hu, h, if_true]
      exact h ▸ (hS j).2.2.1
    · by_cases h' : S j = {s}
      · simp only [hu, h', if_true]
        exact h' ▸ (hS j).2.2.1
      · simp only [hu, h', if_false]
        have := (hS j).2.2.2
        rwa [h, univ_sdiff_compl] at this
  have hu2 : ∀ s, ∀ j ∈ sl s, ∀ x : ∀ i, G i, u j s x = 0 → β j x * γ j x = 0 := by
    intro s j hj x hx0
    have hj' := clsOf_inl s (S j) (hne j) (hcne j) (Finset.mem_filter.1 hj).2
    by_cases h' : S j = {s}
    · simp only [hu, h', if_true] at hx0
      simp [hx0]
    · simp only [hu, h', if_false] at hx0
      simp [hx0]
  set M : ∀ s, G s →ₗ[ZMod p] (↥(sl s) → ZMod p) := fun s =>
    LinearMap.pi fun j => slotLin (u j.1 s) s with hM
  set ec : Fin 3 → Finset (Fin r) := fun c =>
    Finset.univ.filter (fun j => clsOf (S j) = Sum.inr c) with hec
  have hd2 : (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} := by decide
  have hd2' : (Finset.univ : Finset (Fin 4)) \ {2, 3} = {0, 1} := by decide
  have hd3 : (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} := by decide
  have hd3' : (Finset.univ : Finset (Fin 4)) \ {1, 3} = {0, 2} := by decide
  have hd4 : (Finset.univ : Finset (Fin 4)) \ {0, 3} = {1, 2} := by decide
  have hd4' : (Finset.univ : Finset (Fin 4)) \ {1, 2} = {0, 3} := by decide
  refine ⟨fun s x => ∑ j ∈ sl s, β j x * γ j x, fun s => LinearMap.ker (M s), (ec 0).card,
    (ec 1).card, (ec 2).card, cutA S β γ 0 1 (ec 0), cutB S β γ 0 1 2 3 (ec 0),
    cutA S β γ 0 2 (ec 1), cutB S β γ 0 2 1 3 (ec 1), cutA S β γ 0 3 (ec 2),
    cutB S β γ 0 3 1 2 (ec 2), ?_, ?_, ?_, ?_⟩
  · intro s
    exact isFormOn_sum _ (fun j x => β j x * γ j x) (fun j _ => hprod j)
  · intro s x hx
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h0 := congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩
    simp only [hM, LinearMap.pi_apply, Pi.zero_apply] at h0
    rw [slotLin_eq (hu1 s j hj) x] at h0
    exact hu2 s j hj x h0
  · -- the count
    beta_reduce
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin r => clsOf (S j))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_sum_type, Fin.sum_univ_three] at hfib
    have hK : ∀ s, finrank (ZMod p) (G s ⧸ LinearMap.ker (M s)) ≤ (sl s).card := fun s => by
      have h4 := (LinearMap.quotKerEquivRange (M s)).finrank_eq
      have h5 := Submodule.finrank_le (LinearMap.range (M s))
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h5
      omega
    have hsum4 : ∑ s, finrank (ZMod p) (G s ⧸ LinearMap.ker (M s)) ≤ ∑ s : Fin 4, (sl s).card :=
      Finset.sum_le_sum (fun s _ => hK s)
    have e1 : ∑ s : Fin 4, (sl s).card = ∑ s : Fin 4,
        (Finset.univ.filter (fun a : Fin r => clsOf (S a) = Sum.inl s)).card := rfl
    have e2 : (ec 0).card = (Finset.univ.filter (fun a : Fin r => clsOf (S a) = Sum.inr 0)).card := rfl
    have e3 : (ec 1).card = (Finset.univ.filter (fun a : Fin r => clsOf (S a) = Sum.inr 1)).card := rfl
    have e4 : (ec 2).card = (Finset.univ.filter (fun a : Fin r => clsOf (S a) = Sum.inr 2)).card := rfl
    omega
  · intro x
    have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin r)))
      (g := fun j => clsOf (S j)) (f := fun j => β j x * γ j x)
    rw [Fintype.sum_sum_type, Fin.sum_univ_three] at hfib
    rw [← hfib]
    have c0 := cut_sum hS (a := 0) (b := 1) (c := 2) (e := 3) (by decide) (by decide) hd2 hd2'
      (ec 0) (fun j hj => clsOf_inr0 (S j) (hne j) (hcne j) (Finset.mem_filter.1 hj).2) x
    have c1 := cut_sum hS (a := 0) (b := 2) (c := 1) (e := 3) (by decide) (by decide) hd3 hd3'
      (ec 1) (fun j hj => clsOf_inr1 (S j) (hne j) (hcne j) (Finset.mem_filter.1 hj).2) x
    have c2 := cut_sum hS (a := 0) (b := 3) (c := 1) (e := 2) (by decide) (by decide) hd4 hd4'
      (ec 2) (fun j hj => clsOf_inr2 (S j) (hne j) (hcne j) (Finset.mem_filter.1 hj).2) x
    rw [c0, c1, c2]

end TabB

end RestrictedKAP.PIT.Thm14S16
