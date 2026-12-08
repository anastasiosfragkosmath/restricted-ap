module

public import RestrictedAPInverse.Mil26F.StrFmultFinalCombineVar
public import RestrictedAPInverse.Mil26F.ApplyPass
public import RestrictedAPInverse.Mil26F.DisplaysPET
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [Mil26] §8: auxiliary counts for `combine-equalities`
Part of combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019-L2021).

* `submodule_card_ge`: a subspace `U₁ ≤ G_0` of codimension at most `r` has at least `p^{-r}|G_0|` elements;
* `combGoodSet`: the set of `a ∈ G_0` lying in the projection of the variety `{β = 0} ∩ {γ = 0} ⊆ G_{[0,k]}`; it has at least
  `exp(-(k+1)(s + s') log p) |G_0|` elements (`Mil26.lowcodsize` and the projection count), and for `a` in it the point
  `(a, 0)` lies in `(U⁽⁴⁾)^{({0})}` (`cons_zero_mem_subZeroSet`), so that (eqn4) applies at `a`;
* `prod_identity`: the arithmetic of the product of the counts of the three levels (the total power of `|G_0|` is `128 d`);
* `eqn4Rep`, `eqn3Rep`, `eqn2Rep`: the representation sets of (eqn4), (eqn3), (eqn2), with their counting bounds.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

namespace CombineAux

section U1

variable {p : ℕ} [Fact p.Prime] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] [Module (ZMod p) G₀]

lemma submodule_card_ge (U : Submodule (ZMod p) G₀) (r : ℝ)
    (hr : (Module.finrank (ZMod p) (G₀ ⧸ U) : ℝ) ≤ r) :
    Real.exp (-(r * Real.log p)) * (Fintype.card G₀ : ℝ) ≤ (Nat.card U : ℝ) := by
  have : Fintype (G₀ ⧸ U) := Fintype.ofFinite _
  have : Fintype U := Fintype.ofFinite _
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hfr := Submodule.finrank_quotient_add_finrank U
  have h1 : Fintype.card G₀ = p ^ (Module.finrank (ZMod p) (G₀ ⧸ U)) * Fintype.card U := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := G₀), Module.card_eq_pow_finrank (K := ZMod p) (V := U),
      ZMod.card, ← pow_add, hfr]
  rw [Nat.card_eq_fintype_card, h1]
  push_cast
  set fq := Module.finrank (ZMod p) (G₀ ⧸ U)
  have hpow : ((p : ℝ) ^ fq) = Real.exp (fq * Real.log p) := by
    rw [Real.exp_natCast_mul, Real.exp_log hp]
  rw [hpow]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hU : (0 : ℝ) ≤ (Fintype.card U : ℝ) := Nat.cast_nonneg _
  have : Real.exp (-(r * Real.log p)) * Real.exp (fq * Real.log p) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_right hr hlog]
  nlinarith [mul_le_mul_of_nonneg_right this hU]

end U1

section Good

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The points `a ∈ G_0` in the projection of the variety `{β = 0} ∩ {γ = 0}`. -/
def combGoodSet {r s : ℕ} (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) : Finset (G 0) :=
  Finset.univ.filter fun a => ∃ x ∈ (β.append γ).zeroSet, x 0 = a

lemma cons_zero_mem_subZeroSet {r : ℕ} (β : MixedLinearMap p G r) {x : ∀ i, G i} (hx : x ∈ β.zeroSet) :
    (Fin.cons (x 0) 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1))) := by
  intro j hj
  rw [← hx j]
  refine (β.isFormOn j).1 _ _ fun i hi => ?_
  have : i = 0 := by simpa using hj hi
  subst this
  simp

lemma mem_combGoodSet {r s : ℕ} {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} {a : G 0}
    (ha : a ∈ combGoodSet β γ) :
    (Fin.cons a 0 : ∀ i, G i) ∈ β.subZeroSet ({0} : Finset (Fin (k + 1))) ∧
      (Fin.cons a 0 : ∀ i, G i) ∈ γ.subZeroSet ({0} : Finset (Fin (k + 1))) := by
  simp only [combGoodSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  rw [MixedLinearMap.zeroSet_append] at hx
  exact ⟨cons_zero_mem_subZeroSet β hx.1, cons_zero_mem_subZeroSet γ hx.2⟩

open Classical in
lemma combGoodSet_card {r s : ℕ} (β : MixedLinearMap p G r) (γ : MixedLinearMap p G s) (hβ : β.IsHomogeneous)
    (hγ : γ.IsHomogeneous) :
    Real.exp (-(((k : ℝ) + 1) * ((r : ℝ) + s) * Real.log p)) * (Fintype.card (G 0) : ℝ) ≤
      ((combGoodSet β γ).card : ℝ) := by
  have hv : CombineVar.VarIn p (β.append γ).zeroSet ((r + s : ℕ) : ℝ) :=
    CombineVar.VarIn.of_homog (CombineVar.homog_append' hβ hγ)
  have hlow := hv.card_le
  rw [Fintype.card_fin] at hlow
  push_cast at hlow
  set Nk : ℕ := Fintype.card (∀ i : Fin k, G i.succ) with hNk
  have hcard : Fintype.card (∀ i, G i) = Fintype.card (G 0) * Nk := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr (Fin.consEquiv G)).symm
  have hNk0 : (0 : ℝ) < Nk := by exact_mod_cast Fintype.card_pos
  set Z : Finset (∀ i, G i) := Finset.univ.filter fun x => x ∈ (β.append γ).zeroSet with hZ
  have hZcard : (Z.card : ℝ) ≤ Nk * ((combGoodSet β γ).card : ℝ) := by
    have h1 : Z.card ≤ Nk * (Z.image fun x => x 0).card := by
      refine Finset.card_le_mul_card_image Z Nk fun a ha => ?_
      refine Finset.card_le_card_of_injOn (fun x => Fin.tail x) (fun x hx => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro x hx x' hx' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hx'
      have h0 : x 0 = x' 0 := hx.2.trans hx'.2.symm
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', h0]
      exact congrArg _ h
    have h2 : (Z.image fun x => x 0).card ≤ (combGoodSet β γ).card := by
      refine Finset.card_le_card fun a ha => ?_
      simp only [Finset.mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      simp only [combGoodSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, by simpa [hZ] using hx, rfl⟩
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
  rw [hcard] at hlow
  push_cast at hlow
  have : Real.exp (-(((k : ℝ) + 1) * ((r : ℝ) + s) * Real.log p)) * (Fintype.card (G 0) : ℝ) * Nk ≤
      Nk * ((combGoodSet β γ).card : ℝ) := by
    refine le_trans ?_ hZcard
    simpa [hZ, mul_assoc] using hlow
  have := le_of_mul_le_mul_left (by linarith : Nk * (Real.exp (-(((k : ℝ) + 1) * ((r : ℝ) + s) * Real.log p)) *
    (Fintype.card (G 0) : ℝ)) ≤ Nk * ((combGoodSet β γ).card : ℝ)) hNk0
  exact this

end Good

section Arith

lemma prod_identity (k dd : ℕ) (hdd : 1 ≤ dd) (n : ℕ) (hn : n = 16 * (2 * dd) * 4) (N P s4 r' s r1 : ℝ) :
    Real.exp (-(((k : ℝ) + 1) * (s4 + r') * P)) * N * (Real.exp (-s4) * N ^ 15) *
      ((Real.exp (-s) * (Real.exp (-(r1 * P)) * N) ^ (2 * dd - 1)) * (Real.exp (-r1) * N ^ 3) ^ (2 * dd)) ^ 16 =
    Real.exp (-(((k : ℝ) + 1) * (s4 + r') * P + s4 +
      16 * (s + ((2 * dd - 1 : ℕ) : ℝ) * r1 * P + ((2 * dd : ℕ) : ℝ) * r1))) * N ^ n := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * dd = m + 1 := ⟨2 * dd - 1, by omega⟩
  have hm' : 2 * dd - 1 = m := by omega
  rw [hn, hm', hm]
  have hn' : 16 * (m + 1) * 4 = 1 + 15 + 16 * (m + 3 * (m + 1)) := by ring
  rw [hn']
  have e : Real.exp (-(((k : ℝ) + 1) * (s4 + r') * P + s4 +
      16 * (s + (m : ℝ) * r1 * P + (((m + 1 : ℕ)) : ℝ) * r1))) =
      Real.exp (-(((k : ℝ) + 1) * (s4 + r') * P)) * Real.exp (-s4) *
        (Real.exp (-s) * Real.exp (-(r1 * P)) ^ m * Real.exp (-r1) ^ (m + 1)) ^ 16 := by
    have h1 : Real.exp (-(r1 * P)) ^ m = Real.exp (-(m * (r1 * P))) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h2 : Real.exp (-r1) ^ (m + 1) = Real.exp (-(((m + 1 : ℕ) : ℝ) * r1)) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h3 : (Real.exp (-s) * Real.exp (-(r1 * P)) ^ m * Real.exp (-r1) ^ (m + 1)) ^ 16 =
        Real.exp (-(16 * (s + (m : ℝ) * r1 * P + (((m + 1 : ℕ)) : ℝ) * r1))) := by
      rw [h1, h2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    rw [h3, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e]
  ring

end Arith

section Rep

variable {p : ℕ} {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type}
  [AddCommGroup H]

open Classical in
/-- The representation set of (eqn4): the `16`-tuples `y` in `X₃` with `∑ (-1)^i y_i = a` and `Ψ_a = ∑ (-1)^i φ⁽³⁾_{y_i}`
on the variety. -/
def eqn4Rep {r s : ℕ} (β : MixedLinearMap p G r) (Ψ : (∀ i, G i) → H) (X3 : Finset (G 0))
    (φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s) (a : G 0) : Finset (Fin 16 → G 0) :=
  Finset.univ.filter fun y : Fin 16 → G 0 => (∀ j, y j ∈ X3) ∧ altSum y = a ∧
    ∀ w : ∀ i : Fin k, G i.succ, w ∈ (tailSlice β a).zeroSet →
      (∀ j, w ∈ (tailSlice β (y j)).zeroSet ∧ w ∈ (φ3 (y j)).dom.zeroSet) →
        Ψ (Fin.cons a w) = altMap (fun z w => (φ3 z).toFun w) y w

lemma eqn4Rep_card {r s : ℕ} {β : MixedLinearMap p G r} {Ψ : (∀ i, G i) → H} {X3 : Finset (G 0)}
    {φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s} {a : G 0} {s4 : ℝ} (h : PetEqn4 s4 β Ψ X3 φ3 a) :
    Real.exp (-s4) * (Fintype.card (G 0) : ℝ) ^ 15 ≤ ((eqn4Rep β Ψ X3 φ3 a).card : ℝ) := h

lemma mem_eqn4Rep {r s : ℕ} {β : MixedLinearMap p G r} {Ψ : (∀ i, G i) → H} {X3 : Finset (G 0)}
    {φ3 : G 0 → MMMap p (fun i : Fin k => G i.succ) H s} {a : G 0} {y : Fin 16 → G 0}
    (h : y ∈ eqn4Rep β Ψ X3 φ3 a) : (∀ j, y j ∈ X3) ∧ altSum y = a ∧
    ∀ w : ∀ i : Fin k, G i.succ, w ∈ (tailSlice β a).zeroSet →
      (∀ j, w ∈ (tailSlice β (y j)).zeroSet ∧ w ∈ (φ3 (y j)).dom.zeroSet) →
        Ψ (Fin.cons a w) = altMap (fun z w => (φ3 z).toFun w) y w := by
  simpa [eqn4Rep] using h

end Rep

section Rep3

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]
  [Module (ZMod p) G₀] {s : ℕ}

open Classical in
/-- The representation set of (eqn3). -/
def eqn3Rep (dd : ℕ) (c3 : ℝ) (U1 : Submodule (ZMod p) G₀) (φ1 : G₀ → (∀ i, G i) → H) (φ3 : G₀ → MMMap p G H s)
    (x : G₀) : Finset (Fin (2 * dd) → G₀) :=
  Finset.univ.filter fun y : Fin (2 * dd) → G₀ => (∀ i, y i ∈ U1) ∧ altSum y = x ∧
    c3 * Fintype.card (∀ i, G i) ≤ ((Finset.univ.filter fun w : ∀ i, G i =>
      w ∈ (φ3 x).dom.zeroSet ∧ (φ3 x).toFun w - altMap φ1 y w = 0).card : ℝ)

lemma eqn3Rep_card {dd : ℕ} {c3 s3 : ℝ} {U1 : Submodule (ZMod p) G₀} {φ1 : G₀ → (∀ i, G i) → H}
    {φ3 : G₀ → MMMap p G H s} {x : G₀} (h : PetEqn3 dd c3 s3 U1 φ1 φ3 x) :
    Real.exp (-s3) * (Nat.card U1 : ℝ) ^ (2 * dd - 1) ≤ ((eqn3Rep dd c3 U1 φ1 φ3 x).card : ℝ) := h

end Rep3

section Rep2

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

open Classical in
/-- The representation set of (eqn2), with the quadruples as functions `Fin 4 → G₀`. -/
def eqn2Rep (X : Finset G₀) (r : ℝ) (φ1 φ0 : G₀ → (∀ i, G i) → H) (z : G₀) : Finset (Fin 4 → G₀) :=
  Finset.univ.filter fun w : Fin 4 → G₀ => IsRep X z (w 0, w 1, w 2, w 3) ∧ PetEqn2 r φ1 φ0 z (w 0, w 1, w 2, w 3)

open Classical in
lemma eqn2Rep_card {X : Finset G₀} {r : ℝ} {φ1 φ0 : G₀ → (∀ i, G i) → H} {z : G₀}
    (h : Real.exp (-r) * (Fintype.card G₀ : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun q : G₀ × G₀ × G₀ × G₀ => IsRep X z q ∧ PetEqn2 r φ1 φ0 z q).card : ℝ)) :
    Real.exp (-r) * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((eqn2Rep X r φ1 φ0 z).card : ℝ) := by
  refine le_trans h (Nat.cast_le.2 ?_)
  refine Finset.card_le_card_of_injOn (fun q : G₀ × G₀ × G₀ × G₀ => (![q.1, q.2.1, q.2.2.1, q.2.2.2] : Fin 4 → G₀))
    ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    simp only [eqn2Rep, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    simpa using hq
  · intro q _ q' _ h
    have := congrFun h
    exact Prod.ext (this 0) (Prod.ext (this 1) (Prod.ext (this 2) (this 3)))

lemma mem_eqn2Rep {X : Finset G₀} {r : ℝ} {φ1 φ0 : G₀ → (∀ i, G i) → H} {z : G₀} {w : Fin 4 → G₀}
    (h : w ∈ eqn2Rep X r φ1 φ0 z) : IsRep X z (w 0, w 1, w 2, w 3) ∧ PetEqn2 r φ1 φ0 z (w 0, w 1, w 2, w 3) := by
  simpa [eqn2Rep] using h

end Rep2

end CombineAux

end RestrictedAPInverse.Mil26F
