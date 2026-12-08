module

public import RestrictedAPInverse.Rank.LayersConn

/-!
# Splitting the `S`-forms and choosing the points ([LukaRank] L403-L439)

`exists_split` is the linear algebra of L404-L409: in `F^T` let `Good` be the set of coefficient vectors whose form has
bias at least `η`. A basis of `F^T` is chosen that starts with a basis of `span Good` consisting of good vectors
(`γ_1, …, γ_d`) and continues with a basis of a complement (`ρ_1, …`); then every vector in `Good` has zero `ρ`-part
(property **(ii)**), and the `β`'s are combinations of the `γ`'s and `ρ`'s (property **(iii)**).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Split

variable {p : ℕ} [Fact p.Prime]

theorem exists_split {T : Type} [Fintype T] (Good : Set (T → ZMod p)) :
    ∃ (κγ : Type) (_ : Fintype κγ) (d : ℕ) (vγ : κγ → (T → ZMod p)) (vρ : Fin d → (T → ZMod p)),
      (∀ l, vγ l ∈ Good) ∧ Fintype.card κγ + d = Fintype.card T ∧
      (∀ (c : κγ → ZMod p) (e : Fin d → ZMod p),
        ∑ l, c l • vγ l + ∑ j, e j • vρ j ∈ Good → e = 0) ∧
      (∀ w, ∃ (c : κγ → ZMod p) (e : Fin d → ZMod p), w = ∑ l, c l • vγ l + ∑ j, e j • vρ j) := by
  obtain ⟨b, hbG, hspan, hli⟩ := exists_linearIndependent (ZMod p) Good
  haveI : Fintype b := Fintype.ofFinite b
  let U : Submodule (ZMod p) (T → ZMod p) := Submodule.span (ZMod p) Good
  have hU : Submodule.span (ZMod p) (Set.range ((↑) : b → (T → ZMod p))) = U := by
    rw [Subtype.range_coe]; exact hspan
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let B' := Module.finBasis (ZMod p) U'
  have hGU : ∀ w ∈ Good, w ∈ U := fun w hw => Submodule.subset_span hw
  have hbU : ∀ l : b, (l : T → ZMod p) ∈ U := fun l => hGU _ (hbG l.2)
  refine ⟨b, inferInstance, Module.finrank (ZMod p) U', fun l => (l : T → ZMod p),
    fun j => (B' j : T → ZMod p), fun l => hbG l.2, ?_, ?_, ?_⟩
  · have h1 : Module.finrank (ZMod p) U = Fintype.card b := by
      rw [← hU]; convert finrank_span_eq_card hli
    have h2 := Submodule.finrank_add_eq_of_isCompl hU'
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  · intro c e hmem
    have hc : ∑ l, c l • (l : T → ZMod p) ∈ U :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hbU l)
    have hw : ∑ l, c l • (l : T → ZMod p) + ∑ j, e j • (B' j : T → ZMod p) ∈ U := hGU _ hmem
    have he : ∑ j, e j • (B' j : T → ZMod p) ∈ U := by
      have := U.sub_mem hw hc
      simpa using this
    have he' : ∑ j, e j • (B' j : T → ZMod p) ∈ U' :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (B' j).2
    have h0 : ∑ j, e j • (B' j : T → ZMod p) = 0 := by
      have := hU'.disjoint
      exact (Submodule.disjoint_def.1 this) _ he he'
    have h0' : ∑ j, e j • B' j = 0 := by
      apply Subtype.ext
      simpa using h0
    exact funext fun j => (Fintype.linearIndependent_iff.1 B'.linearIndependent e h0') j
  · intro w
    have hw : w ∈ U ⊔ U' := by rw [hU'.sup_eq_top]; trivial
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hw
    rw [← hU] at hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hu
    refine ⟨c, fun j => B'.repr ⟨u', hu'⟩ j, ?_⟩
    rw [hc]
    congr 1
    have h : ((∑ j, B'.repr ⟨u', hu'⟩ j • B' j : U') : T → ZMod p) = u' := by rw [B'.sum_repr]
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm

end Split

end RestrictedAPInverse.Rank
