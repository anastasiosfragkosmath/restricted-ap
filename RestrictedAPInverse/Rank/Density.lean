module

public import RestrictedAPInverse.Rank.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Module.ZMod

/-!
# Low-codimension varieties are dense (`basicDensityL`; [LukaRank] L291-L293)

A variety `B = {β = 0}` of codimension `r` (`β : G_{[k]} → H` multiaffine, `dim H = r`) has, around each of its points
`x`, at least `p^{-kr}|G_{[k]}|` points at distance at most `k` from `x` in the graph induced on `B`; in particular
`|B| ≥ p^{-kr}|G_{[k]}|` when `B ≠ ∅`.

The proof is the printed coordinate-by-coordinate induction. It is carried out on a slab `slab J x₀` (the sub-product
`G_J` through `x₀`), for a finset `J` of coordinates (`basicDensity_slab`), because [LukaRank] uses it for sub-products
(for `S_0` in `nonzeroConn`); `basicDensityL` is the case `J = univ`. `affine_fibre_card` is the fact that a nonempty
fibre of an affine map into `H` has at least `|G_j|/|H|` points.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

variable {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H] [Finite H]

/-- A nonempty fibre `{t | A t = 0}` of an affine map `A : V → H` has at least `|V|/|H|` points. -/
lemma affine_fibre_card {V : Type*} [AddCommGroup V] [Fintype V] (A : V → H)
    (hA : ∀ a b c, A (a + b - c) = A a + A b - A c) {t₀ : V} (ht₀ : A t₀ = 0) :
    Fintype.card V ≤ Nat.card H * (univ.filter fun t => A t = 0).card := by
  haveI : Fintype H := Fintype.ofFinite H
  let L : V →+ H := AddMonoidHom.mk' (fun u => A (t₀ + u)) (fun u v => by
    have := hA (t₀ + u) (t₀ + v) t₀
    rw [show t₀ + u + (t₀ + v) - t₀ = t₀ + (u + v) by abel, ht₀] at this
    rw [this]; simp)
  have hZ : (univ.filter fun t => A t = 0).card = (univ.filter fun u => L u = 0).card := by
    refine Finset.card_nbij' (fun t => t - t₀) (fun u => t₀ + u) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
      simp [L, ht]
    · intro u hu
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu ⊢
      simpa [L] using hu
    · intro t _; simp
    · intro u _; simp
  have h1 : Fintype.card V = ∑ h : H, (univ.filter fun u => L u = h).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ) (fun _ _ => mem_univ _)]
  have h0 : (0 : H) ∈ Set.range L := ⟨0, map_zero L⟩
  have h2 : ∀ h : H, (univ.filter fun u => L u = h).card ≤ (univ.filter fun u => L u = 0).card := by
    intro h
    by_cases hh : h ∈ Set.range L
    · exact (AddMonoidHom.card_fiber_eq_of_mem_range L hh h0).le
    · have : (univ.filter fun u => L u = h) = ∅ := by
        ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hu => hh ⟨u, hu⟩
      rw [this]; simp
  rw [h1, hZ]
  calc ∑ h : H, (univ.filter fun u => L u = h).card ≤ ∑ _h : H, (univ.filter fun u => L u = 0).card :=
        Finset.sum_le_sum fun h _ => h2 h
    _ = Nat.card H * (univ.filter fun u => L u = 0).card := by
        simp [Nat.card_eq_fintype_card]

lemma slab_mono_insert {J : Finset ι} {x₀ : ∀ i, G i} {Y : Finset (∀ i, G i)} {j : ι} (hYs : Y ⊆ slab J x₀)
    {y : ∀ i, G i} (hy : y ∈ Y) : y ∈ slab (insert j J) x₀ := by
  have h := mem_slab.1 (hYs hy)
  rw [mem_slab]
  intro i hi
  exact h i (fun h' => hi (mem_insert_of_mem h'))

/-- The fibre map of a multiaffine map in one coordinate is affine. -/
lemma affine_in_coord {β : (∀ i, G i) → H} (hβ : IsMultiaffine β) (j : ι) (y : ∀ i, G i) :
    ∀ a b c : G j, β (Function.update y j (a + b - c)) =
      β (Function.update y j a) + β (Function.update y j b) - β (Function.update y j c) :=
  fun a b c => hβ j y a b c

/-- **`basicDensityL` on a slab.** For `x₀ ∈ B = {β = 0}` and a finset `J` of coordinates there is a set `Y` of points
of `B` that agree with `x₀` outside `J`, are joined to `x₀` by at most `|J|` single-coordinate moves inside `B`, and
satisfy `|slab J x₀| ≤ |H|^{|J|} |Y|`. -/
theorem basicDensity_slab (β : (∀ i, G i) → H) (hβ : IsMultiaffine β) {x₀ : ∀ i, G i} (hx₀ : β x₀ = 0)
    (J : Finset ι) :
    ∃ Y : Finset (∀ i, G i), Y ⊆ slab J x₀ ∧
      (∀ y ∈ Y, β y = 0 ∧ NearIn {x | β x = 0 ∧ x ∈ slab J x₀} J.card x₀ y) ∧
      (slab J x₀).card ≤ Nat.card H ^ J.card * Y.card := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨{x₀}, ?_, ?_, ?_⟩
    · intro y hy
      rw [mem_singleton] at hy
      subst hy; exact self_mem_slab _ _
    · intro y hy
      rw [mem_singleton] at hy
      subst hy
      exact ⟨hx₀, rfl, hx₀, self_mem_slab _ _⟩
    · have : slab (∅ : Finset ι) x₀ = {x₀} := by
        ext y
        simp only [mem_slab, notMem_empty, not_false_eq_true, forall_const, mem_singleton]
        exact ⟨fun h => funext h, fun h i => by rw [h]⟩
      simp [this]
  | insert j J hj ih =>
    obtain ⟨Y, hYs, hYB, hYc⟩ := ih
    set Y' : Finset (∀ i, G i) :=
      (slab (insert j J) x₀).filter (fun z => β z = 0 ∧ Function.update z j (x₀ j) ∈ Y) with hY'
    have hjJ' : j ∈ insert j J := mem_insert_self j J
    have hy_j : ∀ y ∈ Y, y j = x₀ j := fun y hy => mem_slab.1 (hYs hy) j hj
    refine ⟨Y', filter_subset _ _, ?_, ?_⟩
    · intro z hz
      simp only [hY', mem_filter] at hz
      obtain ⟨hzs, hz0, hzY⟩ := hz
      refine ⟨hz0, ?_⟩
      rw [card_insert_of_notMem hj]
      have hyJ : Function.update z j (x₀ j) ∈ slab (insert j J) x₀ := slab_mono_insert hYs hzY
      refine ⟨_, NearIn.mono_set (hYB _ hzY).2 ?_, ⟨(hYB _ hzY).1, hyJ⟩, ⟨hz0, hzs⟩,
        Or.inr ⟨j, fun i hi => ?_⟩⟩
      · intro x hx
        exact ⟨hx.1, slab_mono_insert (J := J) (j := j) (Y := {x}) (by simpa using hx.2) (Finset.mem_singleton_self x)⟩
      · simp [Function.update_of_ne hi]
    · -- counting
      have hfib : ∀ y ∈ Y, (Y'.filter fun z => Function.update z j (x₀ j) = y).card =
          (univ.filter fun t : G j => β (Function.update y j t) = 0).card := by
        intro y hy
        refine Finset.card_nbij' (fun z => z j) (fun t => Function.update y j t) ?_ ?_ ?_ ?_
        · intro z hz
          simp only [hY', coe_filter, mem_filter, Set.mem_setOf_eq, mem_univ, true_and] at hz ⊢
          obtain ⟨⟨hzs, hz0, hzY⟩, rfl⟩ := hz
          simpa using hz0
        · intro t ht
          simp only [hY', coe_filter, mem_filter, Set.mem_setOf_eq, mem_univ, true_and] at ht ⊢
          refine ⟨⟨update_mem_slab (slab_mono_insert hYs hy) hjJ' t, ht, ?_⟩, ?_⟩
          · rw [Function.update_idem, show Function.update y j (x₀ j) = y by
              rw [← hy_j y hy]; simp]
            exact hy
          · rw [Function.update_idem, ← hy_j y hy]; simp
        · intro z hz
          simp only [hY', coe_filter, mem_filter, Set.mem_setOf_eq, mem_univ, true_and] at hz
          obtain ⟨_, rfl⟩ := hz
          simp
        · intro t _
          simp
      have hYcard : Y'.card = ∑ y ∈ Y, (univ.filter fun t : G j => β (Function.update y j t) = 0).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun z => Function.update z j (x₀ j)) (t := Y) ?_]
        · exact Finset.sum_congr rfl hfib
        · intro z hz
          simp only [hY', coe_filter, mem_filter, Set.mem_setOf_eq] at hz
          exact hz.2.2
      have hZ : ∀ y ∈ Y, Fintype.card (G j) ≤ Nat.card H *
          (univ.filter fun t : G j => β (Function.update y j t) = 0).card := by
        intro y hy
        refine affine_fibre_card (fun t => β (Function.update y j t)) (affine_in_coord hβ j y)
          (t₀ := x₀ j) ?_
        show β (Function.update y j (x₀ j)) = 0
        rw [show Function.update y j (x₀ j) = y by rw [← hy_j y hy]; simp]
        exact (hYB y hy).1
      rw [card_insert_of_notMem hj, card_slab_split x₀ hjJ', Finset.erase_insert hj, hYcard]
      calc (slab J x₀).card * Fintype.card (G j) ≤ (Nat.card H ^ J.card * Y.card) * Fintype.card (G j) :=
            Nat.mul_le_mul_right _ hYc
        _ = Nat.card H ^ J.card * (Y.card * Fintype.card (G j)) := by ring
        _ = Nat.card H ^ J.card * ∑ y ∈ Y, Fintype.card (G j) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Nat.card H ^ J.card * ∑ y ∈ Y, Nat.card H *
              (univ.filter fun t : G j => β (Function.update y j t) = 0).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum hZ)
        _ = Nat.card H ^ (J.card + 1) * ∑ y ∈ Y,
              (univ.filter fun t : G j => β (Function.update y j t) = 0).card := by
            rw [← Finset.mul_sum, pow_succ]; ring

section Real

variable [Fact p.Prime] [Module (ZMod p) H]

lemma natCard_le_of_finrank {r : ℕ} (hH : Module.finrank (ZMod p) H ≤ r) : Nat.card H ≤ p ^ r := by
  haveI : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hH

/-- `basicDensityL` on a slab, in the form with real densities: at least `p^{-|J| r}|slab J x₀|` points of the slab
lie in `B` at distance at most `|J|` from `x₀` in `𝒢[B]`. -/
theorem basicDensity_slab_real {r : ℕ} (β : (∀ i, G i) → H) (hβ : IsMultiaffine β)
    (hH : Module.finrank (ZMod p) H ≤ r) {x₀ : ∀ i, G i} (hx₀ : β x₀ = 0) (J : Finset ι) :
    ((p : ℝ) ^ (J.card * r))⁻¹ * (slab J x₀).card ≤
      (((slab J x₀).filter fun y => β y = 0 ∧
        NearIn {x | β x = 0 ∧ x ∈ slab J x₀} J.card x₀ y).card : ℝ) := by
  obtain ⟨Y, hYs, hYB, hYc⟩ := basicDensity_slab β hβ hx₀ J
  have hsub : Y ⊆ (slab J x₀).filter fun y => β y = 0 ∧
      NearIn {x | β x = 0 ∧ x ∈ slab J x₀} J.card x₀ y := by
    intro y hy
    exact mem_filter.2 ⟨hYs hy, hYB y hy⟩
  have h1 : (Y.card : ℝ) ≤ (((slab J x₀).filter fun y => β y = 0 ∧
      NearIn {x | β x = 0 ∧ x ∈ slab J x₀} J.card x₀ y).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  refine le_trans ?_ h1
  have hpos : (0 : ℝ) < (p : ℝ) ^ (J.card * r) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [inv_mul_le_iff₀ hpos]
  have h2 : (slab J x₀).card ≤ (p ^ r) ^ J.card * Y.card :=
    hYc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (natCard_le_of_finrank hH) _))
  calc ((slab J x₀).card : ℝ) ≤ (((p ^ r) ^ J.card * Y.card : ℕ) : ℝ) := Nat.cast_le.2 h2
    _ = (p : ℝ) ^ (J.card * r) * Y.card := by
        push_cast; rw [← pow_mul, mul_comm r]

/-- **LukaRank.basicDensityL** (arXiv:1902.09830v2/main.tex L291, proof L293): let `B = {β = 0}` be a variety of
codimension `r` in `G_{[k]}` (`β : G_{[k]} → H` multiaffine, `dim H ≤ r`; the source's `B = {β = λ}` is the zero set of
the multiaffine map `β - λ`) and `x₀ ∈ B`. Then at least `p^{-kr}|G_{[k]}|` points of `B` are at distance at most `k`
from `x₀` in the induced graph `𝒢[B]` (`NearIn B k x₀ y`), `k = |ι|`. -/
theorem basicDensityL {r : ℕ} (β : (∀ i, G i) → H) (hβ : IsMultiaffine β)
    (hH : Module.finrank (ZMod p) H ≤ r) {x₀ : ∀ i, G i} (hx₀ : β x₀ = 0) :
    ((p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun y => β y = 0 ∧ NearIn {x | β x = 0} (Fintype.card ι) x₀ y).card : ℝ) := by
  have := basicDensity_slab_real β hβ hH hx₀ Finset.univ
  simpa [slab_univ] using this

/-- The second statement of `basicDensityL`: a nonempty variety `B` of codimension `r` has
`|B| ≥ p^{-kr}|G_{[k]}|`. -/
theorem basicDensityL_card {r : ℕ} (β : (∀ i, G i) → H) (hβ : IsMultiaffine β)
    (hH : Module.finrank (ZMod p) H ≤ r) (hne : ∃ x, β x = 0) :
    ((p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i) ≤
      ((Finset.univ.filter fun y => β y = 0).card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine (basicDensityL β hβ hH hx₀).trans ?_
  exact Nat.cast_le.2 (Finset.card_le_card (fun y hy => by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.1))

end Real

end RestrictedAPInverse.Rank
