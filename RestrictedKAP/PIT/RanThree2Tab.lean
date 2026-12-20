module

public import RestrictedKAP.PIT.RanThree2Slope

/-!
# Arity three: the initial table from relative rank bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse

section Tab

variable {p : ℕ} [Fact p.Prime] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 3)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

theorem fin3_card_cases {S : Finset (Fin 3)} (hne : S.Nonempty) (hc : Sᶜ.Nonempty) :
    S.card = 1 ∨ S.card = 2 := by
  have h1 := Finset.card_pos.2 hne
  have h2 := Finset.card_pos.2 hc
  rw [Finset.card_compl] at h2
  simp only [Fintype.card_fin] at h2
  omega

theorem slice_normal {S : Finset (Fin 3)} (hne : S.Nonempty) (hss : S ⊂ Finset.univ)
    {β γ : (∀ i, G i) → ZMod p} (hβ : IsFormOn p S β) (hγ : IsFormOn p (Finset.univ \ S) γ) :
    ∃ (s : Fin 3) (u o : (∀ i, G i) → ZMod p), IsFormOn p {s} u ∧ IsFormOn p {s}ᶜ o ∧
      ∀ x, β x * γ x = u x * o x := by
  have hc : Sᶜ.Nonempty := by
    refine Finset.nonempty_of_ne_empty (fun h => ?_)
    rw [Finset.compl_eq_empty_iff] at h
    exact (Finset.ssubset_univ_iff.1 hss) h
  rw [← Finset.compl_eq_univ_sdiff] at hγ
  rcases fin3_card_cases hne hc with h1 | h2
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 h1
    exact ⟨s, β, γ, hβ, hγ, fun x => rfl⟩
  · have h3 : Sᶜ.card = 1 := by
      rw [Finset.card_compl, h2]
      simp
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h3
    have hS : S = {s}ᶜ := by rw [← hs, compl_compl]
    rw [hs] at hγ
    rw [hS] at hβ
    exact ⟨s, γ, β, hγ, hβ, fun x => mul_comm _ _⟩

theorem unary_of_not_bin (hP : ProperFactors p J₀ φ₀) (j : Fin m₀) (h : ¬ (J₀ j).card = 2) :
    ∃ i, J₀ j = {i} := by
  rcases fin3_card_cases (hP j).1 (hP j).2.1 with h1 | h2
  · exact Finset.card_eq_one.1 h1
  · exact absurd h2 h

theorem sdiff_J (hP : ProperFactors p J₀ φ₀) (j : BIdx J₀) :
    Finset.univ \ J₀ j.1 = {bv hP j.1} := by
  rw [J_eq hP j, ← Finset.compl_eq_univ_sdiff, compl_compl]

theorem tab1_data (hP : ProperFactors p J₀ φ₀) {R₀ : ℕ} {Th : (∀ i, G i) → ZMod p}
    (h : RelRankLE p J₀ φ₀ Th R₀) :
    ∃ (τ : ∀ u, G u →ₗ[ZMod p] (BIdx J₀ → ZMod p)) (A : Fin 3 → (∀ i, G i) → ZMod p)
      (K : Box (ZMod p) G),
      (∀ s, IsFormOn p Finset.univ (A s)) ∧ (∀ u y, τ u y ∈ (sysOf hP).supp u) ∧
      (∀ s x, x s ∈ K s → A s x = 0) ∧
      (∀ x, InBox (Y0 J₀ φ₀) x → Th x - (sysOf hP).Phi τ x = ∑ s, A s x) ∧
      (∀ s, finrank (ZMod p) (G s ⧸ K s) ≤ R₀) := by
  classical
  obtain ⟨E, ⟨r', hr', Sx, β, γ, hS, hE⟩, ψ, hψ, hid⟩ := h
  choose sl uf of h1 h2 h3 using fun j =>
    slice_normal (hS j).1 (hS j).2.1 (hS j).2.2.1 (hS j).2.2.2
  refine ⟨fun u => LinearMap.pi fun j : BIdx J₀ => if bv hP j.1 = u then slotLin (ψ j.1) u else 0,
    fun s x => ∑ j, if sl j = s then uf j x * of j x else 0,
    fun s => LinearMap.ker (LinearMap.pi fun j : Fin r' =>
      if sl j = s then slotLin (uf j) s else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine Ledger.isFormOn_sum _ (fun j x => if sl j = s then uf j x * of j x else 0)
      (fun j _ => ?_)
    by_cases hj : sl j = s
    · simp only [hj, if_true]
      have e : ({sl j} ∪ {sl j}ᶜ : Finset (Fin 3)) = Finset.univ := Finset.union_compl _
      exact e ▸ Ledger.isFormOn_mul disjoint_compl_right (h1 j) (h2 j)
    · simp only [hj, if_false]
      exact Ledger.isFormOn_zero _
  · intro u y j hj
    have hj' : bv hP j.1 ≠ u := hj
    simp [LinearMap.pi_apply, hj']
  · intro s x hx
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : sl j = s
    · subst hj
      have h4 := congrFun (LinearMap.mem_ker.1 hx) j
      simp only [LinearMap.pi_apply, if_true, Pi.zero_apply] at h4
      rw [slotLin_eq (h1 j) x] at h4
      simp [h4]
    · simp [hj]
  · intro x hx
    have e1 : (sysOf hP).Phi (fun u => LinearMap.pi fun j : BIdx J₀ =>
        if bv hP j.1 = u then slotLin (ψ j.1) u else 0) x = ∑ j, φ₀ j x * ψ j x := by
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j hj => ?_)
        (fun j => ?_)
      · have : ¬ (J₀ j).card = 2 := fun h => hj ⟨⟨j, h⟩, rfl⟩
        obtain ⟨i, hi⟩ := unary_of_not_bin hP j this
        rw [Y0_spec hP hi (hx i), zero_mul]
      · show (LinearMap.pi fun j' : BIdx J₀ =>
          if bv hP j'.1 = bv hP j.1 then slotLin (ψ j'.1) (bv hP j.1) else 0)
            (x (bv hP j.1)) j * φ₀ j.1 x = _
        rw [LinearMap.pi_apply, if_pos rfl]
        have hf : IsFormOn p {bv hP j.1} (ψ j.1) := sdiff_J hP j ▸ hψ j.1 (Finset.mem_univ _)
        rw [slotLin_eq hf x, mul_comm]
    have e2 : E x = ∑ s, ∑ j, if sl j = s then uf j x * of j x else 0 := by
      rw [Finset.sum_comm, hE x]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_ite_eq]
      simp [h3]
    have e3 := hid x
    simp only [Finset.sum_const] at e3
    rw [e1, ← e2, ← e3]
    ring
  · intro s
    set M : G s →ₗ[ZMod p] (Fin r' → ZMod p) :=
      LinearMap.pi fun j : Fin r' => if sl j = s then slotLin (uf j) s else 0
    have h4 := (LinearMap.quotKerEquivRange M).finrank_eq
    show finrank (ZMod p) (G s ⧸ LinearMap.ker M) ≤ R₀
    have h5 := Submodule.finrank_le (LinearMap.range M)
    rw [Module.finrank_fin_fun] at h5
    omega

variable {Λ : Type} [AddCommGroup Λ]

theorem exists_tab1 (hP : ProperFactors p J₀ φ₀) (T : Λ → (∀ i, G i) → ZMod p) (R₀ : ℕ) :
    ∃ 𝔗 : Tab1 (sysOf hP) T (Y0 J₀ φ₀) R₀, ∀ h, 𝔗.has h ↔ RelRankLE p J₀ φ₀ (T h) R₀ := by
  classical
  have key : ∀ h, ∃ (τ : ∀ u, G u →ₗ[ZMod p] (BIdx J₀ → ZMod p))
      (A : Fin 3 → (∀ i, G i) → ZMod p) (K : Box (ZMod p) G),
      (∀ s, IsFormOn p Finset.univ (A s)) ∧ (RelRankLE p J₀ φ₀ (T h) R₀ →
        (∀ u y, τ u y ∈ (sysOf hP).supp u) ∧
        (∀ s x, x s ∈ K s → A s x = 0) ∧
        (∀ x, InBox (Y0 J₀ φ₀) x → T h x - (sysOf hP).Phi τ x = ∑ s, A s x) ∧
        (∀ s, finrank (ZMod p) (G s ⧸ K s) ≤ R₀)) := by
    intro h
    by_cases hh : RelRankLE p J₀ φ₀ (T h) R₀
    · obtain ⟨τ, A, K, hA, hr⟩ := tab1_data hP hh
      exact ⟨τ, A, K, hA, fun _ => hr⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun _ => ⊤, fun s => Ledger.isFormOn_zero _,
        fun h' => absurd h' hh⟩
  choose τ A K hA hrest using key
  exact ⟨{ has := fun h => RelRankLE p J₀ φ₀ (T h) R₀
           τ := τ
           A := A
           K := K
           hτ := fun h hh => (hrest h hh).1
           hlin := fun h s i x => lin_of_form (hA h s) (Finset.mem_univ i) x
           hvan := fun h hh => (hrest h hh).2.1
           hsum := fun h hh => (hrest h hh).2.2.1
           hK := fun h hh => (hrest h hh).2.2.2 }, fun h => Iff.rfl⟩

end Tab

end RestrictedKAP.PIT.RanSteps.Three
