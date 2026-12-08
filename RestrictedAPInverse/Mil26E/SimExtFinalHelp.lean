module

public import RestrictedAPInverse.Mil26E.SimExtFinalIter
public import RestrictedAPInverse.Mil26E.VanishGlobal
public import RestrictedAPInverse.Mil26E.VanishSlices

/-!
# [Mil26] §4: helpers for `sim-ext-final-ver`

* `global_qr_tuple`: the pair hypothesis of the theorem gives global `2η`-quasirandomness of the tuple `(α, β)` with
  respect to `V ∩ U` (`qr_of_pair` for every nonzero combination); this is the input of `vanishingmmmaps` in the last clause;
* `nonempty_of_tuple`: if the tuple is nonempty and the pair hypothesis holds in some direction `d ∉ I`, then `I ≠ ∅` (for
  `I = ∅` the forms are constants and no combination has small bias).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section FinalHelpers

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical

/-- A linear combination of forms on `I` is a form on `I`. -/
lemma isFormOn_lincomb_final {I : Finset ι} {n : ℕ} {F : Fin n → (∀ i, G i) → ZMod p}
    (hF : ∀ l, IsFormOn p I (F l)) (μ : Fin n → ZMod p) : IsFormOn p I (fun x => ∑ l, μ l * F l x) := by
  refine ⟨fun x y h => Finset.sum_congr rfl fun l _ => by rw [(hF l).1 x y h], fun i hi x a b => ?_⟩
  simp only [(hF _).2 i hi x a b, mul_add, Finset.sum_add_distrib]

/-- Global quasirandomness of a tuple of forms from the pair hypothesis (`qr_of_pair` for each nonzero combination). -/
lemma global_qr_tuple {I : Finset ι} {n s : ℕ} {F : Fin n → (∀ i, G i) → ZMod p}
    (hF : ∀ l, IsFormOn p I (F l)) (B : MixedLinearMap p G s) {d : ι} (hd : d ∉ I) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1)
    (hbad : ((univ.filter fun ab : G d × G d => ¬ IsQuasirandomMapWrt p η F (pairMap B d ab.1 ab.2)).card : ℝ) ≤
      η * (Fintype.card (G d) : ℝ) ^ 2) : IsQuasirandomMapWrt p (2 * η) F B := by
  intro μ hμ
  refine qr_of_pair (isFormOn_lincomb_final hF μ) B hd hη0 hη1 (le_trans ?_ hbad)
  refine Nat.cast_le.2 (Finset.card_le_card ?_)
  intro ab hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
  exact fun hQ => hab (hQ μ hμ)

/-- If the tuple has a component and the pair hypothesis holds in a direction `d ∉ I`, then `I` is nonempty. -/
lemma nonempty_of_tuple {I : Finset ι} {n s : ℕ} {F : Fin n → (∀ i, G i) → ZMod p}
    (hF : ∀ l, IsFormOn p I (F l)) (hn : n ≠ 0) (B : MixedLinearMap p G s) {d : ι} {η : ℝ} (hη1 : η < 1)
    (hbad : ((univ.filter fun ab : G d × G d => ¬ IsQuasirandomMapWrt p η F (pairMap B d ab.1 ab.2)).card : ℝ) ≤
      η * (Fintype.card (G d) : ℝ) ^ 2) : I.Nonempty := by
  by_contra hI
  rw [Finset.not_nonempty_iff_eq_empty] at hI
  subst hI
  have hg : (0 : ℝ) < (Fintype.card (G d) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hgood : ∃ ab : G d × G d, IsQuasirandomMapWrt p η F (pairMap B d ab.1 ab.2) := by
    by_contra hno
    push_neg at hno
    have : (univ.filter fun ab : G d × G d => ¬ IsQuasirandomMapWrt p η F (pairMap B d ab.1 ab.2)) = univ := by
      ext ab; simp [hno ab]
    rw [this, Finset.card_univ, Fintype.card_prod] at hbad
    push_cast at hbad
    nlinarith [mul_pos hg hg]
  obtain ⟨ab, hab⟩ := hgood
  set i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have h1 := hab (Pi.single i₀ 1) (by
    intro h; have := congrFun h i₀; simp at this) 0
  have h2 : ∀ x : ∀ i, G i, (∑ l, (Pi.single i₀ (1 : ZMod p) : Fin n → ZMod p) l * F l x) +
      ∑ j, (0 : ZMod p) * (pairMap B d ab.1 ab.2).comp j x = F i₀ 0 := by
    intro x
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same, one_mul]
      exact (hF i₀).1 x 0 fun i hi => absurd hi (Finset.notMem_empty _)
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Pi.zero_apply, h2] at h1
  haveI : Nonempty (∀ i, G i) := ⟨0⟩
  rw [Finset.expect_const Finset.univ_nonempty, norm_ep] at h1
  linarith

end FinalHelpers

end RestrictedAPInverse.Mil26E
