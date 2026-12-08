module

public import RestrictedAPInverse.Mil26E.QuasiRest
public import RestrictedAPInverse.Mil26E.AlmostMultilinear
public import RestrictedAPInverse.Multilinear.Character

/-!
# [Mil26] §3: connected layers (part A: the two claims of `connectedlayerslemma`)

Source passages (arXiv:2609.33733v2/multihom2.tex L598-L630), claims of `connectedlayerslemma`:

* independence criterion (L474-L479 of the proof): `independence_criterion`;
* bad pair count (L481-L496): `bad_pair_count`.

Representation. Forms are functions of the full point (`IsFormOn p I`); `R_i(x)`, `B_j(x)` of the source are the
functionals `t ↦ ρ_i(x[d := t])`, `t ↦ β_j(x[d := t])` on `G_d` (`d` is the coordinate `k` removed in the source's
induction), `lineComp` (zero for components independent of `d`). The independence hypothesis of the source ("`R_i(x)`,
`R_i(y)` independent and their span meets that of `B_j(x), B_j(y)` trivially") is `NoRel`, the equivalent statement
"every relation `∑ a_l R_l(x) + ∑ b_l R_l(y) + ∑ c_j B_j(x) + ∑ e_j B_j(y) = 0` has `a = b = 0`".
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Independence

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

/-- The `β`-component evaluated on the line through `x` in direction `d`, as a function of the coordinate `t`; zero for
the components that do not depend on `d` (those are constants on the line). -/
def lineComp (β : MixedLinearMap p G s) (d : ι) (x : ∀ i, G i) (j : Fin s) (t : G d) : ZMod p :=
  if d ∈ β.supp j then β.comp j (Function.update x d t) else 0

lemma lineComp_zero (β : MixedLinearMap p G s) (d : ι) (x : ∀ i, G i) (j : Fin s) :
    lineComp β d x j 0 = 0 := by
  unfold lineComp
  split_ifs with h
  · exact (β.isFormOn j).map_update_zero h x
  · rfl

lemma lineComp_add (β : MixedLinearMap p G s) (d : ι) (x : ∀ i, G i) (j : Fin s) (a b : G d) :
    lineComp β d x j (a + b) = lineComp β d x j a + lineComp β d x j b := by
  unfold lineComp
  split_ifs with h
  · exact (β.isFormOn j).2 d h x a b
  · simp

/-- The additive map `t ↦ (ρ_l(x[d:=t]), ρ_l(y[d:=t]), β_j-line(x), β_j-line(y))` of the pair `(x, y)` in direction
`d`, into the space indexed by `Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s` (the `2r + 2s` linear conditions on `z_d` of
the independence criterion). -/
def pairHom {I : Finset ι} {d : ι} (hd : d ∈ I) {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p I (ρ l)) (β : MixedLinearMap p G s) (x y : ∀ i, G i) :
    G d →+ (Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s → ZMod p) where
  toFun t := Sum.elim (fun l => ρ l (Function.update x d t))
    (Sum.elim (fun l => ρ l (Function.update y d t))
      (Sum.elim (fun j => lineComp β d x j t) (fun j => lineComp β d y j t)))
  map_zero' := by
    funext k
    rcases k with l | l | j | j
    · exact (hρ l).map_update_zero hd x
    · exact (hρ l).map_update_zero hd y
    · exact lineComp_zero β d x j
    · exact lineComp_zero β d y j
  map_add' a b := by
    funext k
    rcases k with l | l | j | j
    · exact (hρ l).2 d hd x a b
    · exact (hρ l).2 d hd y a b
    · exact lineComp_add β d x j a b
    · exact lineComp_add β d y j a b

/-- The target `(μ, μ, 0, 0)` of the linear system. -/
def pairTarget (μ : Fin r → ZMod p) : Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s → ZMod p :=
  Sum.elim μ (Sum.elim μ (Sum.elim 0 0))

/-- No nontrivial relation among the functionals of the pair `(x, y)`: the hypothesis "the forms `R_i(x), R_i(y)` are
independent and their span meets that of `B_j(x), B_j(y)` trivially" of the source, in the equivalent form "every linear
relation has zero coefficients on the `R`'s". -/
def NoRel (ρ : Fin r → (∀ i, G i) → ZMod p) (β : MixedLinearMap p G s) (d : ι) (x y : ∀ i, G i) : Prop :=
  ∀ (a b : Fin r → ZMod p) (c e : Fin s → ZMod p), (a ≠ 0 ∨ b ≠ 0) →
    ¬ ∀ t : G d, ∑ l, a l * ρ l (Function.update x d t) + ∑ l, b l * ρ l (Function.update y d t) +
      ∑ j, c j * lineComp β d x j t + ∑ j, e j * lineComp β d y j t = 0

open Classical in
/-- **`connectedlayerslemma`, independence criterion** ([Mil26] L474-L479): if the functionals of `x` and
`y` have no relation with a nonzero `R`-part (`NoRel`), then for every `μ` the `2r + 2s` linear conditions
`ρ(x, z) = ρ(y, z) = μ`, `β(x, z) = β(y, z) = 0` (the conditions of the components of `β` that involve `d`) have a
solution `z ∈ G_d`; the solutions form a coset of a subgroup of index at most `p^{2r+2s}` (so at least
`p^{-2r-2s}|G_d|` solutions). -/
theorem independence_criterion {I : Finset ι} {d : ι} (hd : d ∈ I) {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p I (ρ l)) (β : MixedLinearMap p G s) (x y : ∀ i, G i)
    (hno : NoRel ρ β d x y) (μ : Fin r → ZMod p) :
    ∃ Z : Finset (G d), ((p : ℝ) ^ (2 * r + 2 * s))⁻¹ * (Fintype.card (G d) : ℝ) ≤ Z.card ∧
      ∀ z ∈ Z, (∀ l, ρ l (Function.update x d z) = μ l) ∧ (∀ l, ρ l (Function.update y d z) = μ l) ∧
        (∀ j, d ∈ β.supp j → β.comp j (Function.update x d z) = 0) ∧
        (∀ j, d ∈ β.supp j → β.comp j (Function.update y d z) = 0) := by
  set T := pairHom hd hρ β x y with hT
  set w := pairTarget (s := s) μ with hw
  have hmem : ∃ z₀, T z₀ = w := by
    by_contra hcon
    push Not at hcon
    let Tl : G d →ₗ[ZMod p] (Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s → ZMod p) := AddMonoidHom.toZModLinearMap p T
    have hwW : w ∉ LinearMap.range Tl := by
      rintro ⟨z, hz⟩
      exact hcon z hz
    obtain ⟨f, hfw, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwW inferInstance
    have hfT : ∀ z, f (T z) = 0 := by
      intro z
      have h1 : f (Tl z) ∈ (LinearMap.range Tl).map f := Submodule.mem_map_of_mem ⟨z, rfl⟩
      rw [hfW] at h1
      exact (Submodule.mem_bot _).1 h1
    set c : (Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s) → ZMod p := fun k => f (fun j => if k = j then 1 else 0) with hc
    have hexp : ∀ v : Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s → ZMod p, f v = ∑ k, v k * c k := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp [hc]
    refine hno (fun l => c (Sum.inl l)) (fun l => c (Sum.inr (Sum.inl l)))
      (fun j => c (Sum.inr (Sum.inr (Sum.inl j)))) (fun j => c (Sum.inr (Sum.inr (Sum.inr j)))) ?_ ?_
    · by_contra hh
      push Not at hh
      apply hfw
      have ha : (fun l => c (Sum.inl l)) = 0 := hh.1
      have hb : (fun l => c (Sum.inr (Sum.inl l))) = 0 := hh.2
      rw [hexp, hw]
      simp only [pairTarget, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      have h1 : ∀ l, c (Sum.inl l) = 0 := fun l => congrFun ha l
      have h2 : ∀ l, c (Sum.inr (Sum.inl l)) = 0 := fun l => congrFun hb l
      simp [h1, h2]
    · intro t
      have := hfT t
      rw [hexp] at this
      simpa [T, pairHom, Fintype.sum_sum_type, mul_comm, add_assoc] using this
  obtain ⟨z₀, hz₀⟩ := hmem
  refine ⟨Finset.univ.filter fun z => T z = w, ?_, ?_⟩
  · have hkerc : (Finset.univ.filter fun z => T z = w).card = Nat.card T.ker := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun z _ => z - z₀) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [map_sub, hz, hz₀]
      · intro a _ b _ h
        simpa using h
      · intro b hb
        refine ⟨b + z₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have : T b = 0 := by simpa using hb
        rw [map_add, this, zero_add, hz₀]
    rw [hkerc]
    have h1 := AddSubgroup.card_mul_index T.ker
    rw [AddSubgroup.index_ker] at h1
    have h2 : Nat.card T.range ≤ p ^ (2 * r + 2 * s) := by
      calc Nat.card T.range ≤ Nat.card (Fin r ⊕ Fin r ⊕ Fin s ⊕ Fin s → ZMod p) :=
            Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = p ^ (2 * r + 2 * s) := by
          simp [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_sum]; ring_nf
    have h3 : Nat.card (G d) ≤ p ^ (2 * r + 2 * s) * Nat.card T.ker := by
      rw [← h1]; exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ h2)
    rw [Nat.card_eq_fintype_card] at h3
    have h4 : (Fintype.card (G d) : ℝ) ≤ (p : ℝ) ^ (2 * r + 2 * s) * (Nat.card T.ker : ℝ) := by
      exact_mod_cast h3
    have hp : (0 : ℝ) < (p : ℝ) ^ (2 * r + 2 * s) := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [inv_mul_le_iff₀ hp]
    exact h4
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hz' : ∀ k, T z k = w k := fun k => congrFun hz k
    refine ⟨fun l => ?_, fun l => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · simpa [T, pairHom, w, pairTarget] using hz' (Sum.inl l)
    · simpa [T, pairHom, w, pairTarget] using hz' (Sum.inr (Sum.inl l))
    · simpa [T, pairHom, w, pairTarget, lineComp, hj] using hz' (Sum.inr (Sum.inr (Sum.inl j)))
    · simpa [T, pairHom, w, pairTarget, lineComp, hj] using hz' (Sum.inr (Sum.inr (Sum.inr j)))

end Independence

section FiberZero

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {E : Type*} [AddCommGroup E]

open Classical in
/-- If `A` is additive in the coordinate `cc` and `F - A` does not depend on it, then every fibre of `F` is at most as
large as the zero set of `A`. -/
lemma card_fiber_le_card_zero (cc : ι) (F A : (∀ i, G i) → E)
    (hA : ∀ (b : ∀ i, G i) (a₁ a₂ : G cc),
      A (Function.update b cc (a₁ + a₂)) = A (Function.update b cc a₁) + A (Function.update b cc a₂))
    (hconst : ∀ (b : ∀ i, G i) (a : G cc), F (Function.update b cc a) - A (Function.update b cc a) = F b - A b)
    (v : E) :
    (Finset.univ.filter fun x : ∀ i, G i => F x = v).card ≤
      (Finset.univ.filter fun x : ∀ i, G i => A x = 0).card := by
  set S := Finset.univ.filter fun x : ∀ i, G i => F x = v with hS
  set Z := Finset.univ.filter fun x : ∀ i, G i => A x = 0 with hZ
  have hmap : ∀ x ∈ S, Function.update x cc 0 ∈ (Finset.univ : Finset (∀ i, G i)) := fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Function.update x cc 0) (t := Finset.univ) hmap,
    Finset.card_eq_sum_card_fiberwise (s := Z) (f := fun x => Function.update x cc 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hne : (S.filter fun x => Function.update x cc 0 = b).Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    have hx₁' : F x₁ = v ∧ Function.update x₁ cc 0 = b := by
      have := Finset.mem_filter.1 hx₁
      exact ⟨(Finset.mem_filter.1 this.1).2, this.2⟩
    refine Finset.card_le_card_of_injOn (fun x => Function.update x cc (x cc - x₁ cc)) ?_ ?_
    · intro x hx
      have hx' : F x = v ∧ Function.update x cc 0 = b := by
        have := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        exact ⟨(Finset.mem_filter.1 this.1).2, this.2⟩
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
      · have hx1 : Function.update x cc (x₁ cc) = x₁ := by
          rw [show x = Function.update (Function.update x cc 0) cc (x cc) by
            rw [Function.update_idem, Function.update_eq_self], Function.update_idem, hx'.2,
            ← hx₁'.2, Function.update_idem, Function.update_eq_self]
        have e1 := hconst x (x₁ cc)
        rw [hx1] at e1
        have hAeq : A x = A x₁ := by
          rw [hx'.1, hx₁'.1] at e1
          have : v - A x₁ = v - A x := e1
          exact (sub_right_injective this).symm
        have hadd := hA x (x cc - x₁ cc) (x₁ cc)
        rw [sub_add_cancel, Function.update_eq_self, hx1, hAeq] at hadd
        have h2 : A x₁ = A (Function.update x cc (x cc - x₁ cc)) + A x₁ := hadd
        exact add_eq_right.1 h2.symm
      · rw [Function.update_idem]; exact hx'.2
    · intro x hx y hy h
      have hx' : Function.update x cc 0 = b := by
        have := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        exact this.2
      have hy' : Function.update y cc 0 = b := by
        have := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
        exact this.2
      have hxb : x = Function.update b cc (x cc) := by rw [← hx', Function.update_idem, Function.update_eq_self]
      have hyb : y = Function.update b cc (y cc) := by rw [← hy', Function.update_idem, Function.update_eq_self]
      have := congrFun h cc
      simp at this
      rw [hxb, hyb, this]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

end FiberZero

section CountZero

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

open Classical in
/-- The number of points `x` for which `t ↦ (∑ a_l ρ_l + ∑ ν_j β_j)(x[d := t])` vanishes identically is at most `η |G|`
when `∑ a_l ρ_l` is `η`-quasirandom with respect to `β` (`a ≠ 0`): the indicator is the average over `t` of a
character, and the average over `x` and `t` is the bias of the form. -/
lemma card_zero_le {I : Finset ι} {d : ι} (hd : d ∈ I) {ρ : Fin r → (∀ i, G i) → ZMod p}
    (hρ : ∀ l, IsFormOn p I (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η ρ β) (a : Fin r → ZMod p) (ha : a ≠ 0) (ν : Fin s → ZMod p)
    (hν : ∀ j, ν j ≠ 0 → d ∈ β.supp j) :
    ((Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d,
        ∑ l, a l * ρ l (Function.update x d t) + ∑ j, ν j * β.comp j (Function.update x d t) = 0).card : ℝ) ≤
      η * Fintype.card (∀ i, G i) := by
  set Ψ : (∀ i, G i) → ZMod p := fun z => ∑ l, a l * ρ l z + ∑ j, ν j * β.comp j z with hΨ
  have hadd : ∀ (x : ∀ i, G i) (t₁ t₂ : G d), Ψ (Function.update x d (t₁ + t₂)) =
      Ψ (Function.update x d t₁) + Ψ (Function.update x d t₂) := by
    intro x t₁ t₂
    simp only [hΨ, (hρ _).2 d hd x t₁ t₂, mul_add, Finset.sum_add_distrib]
    have : ∀ j, ν j * β.comp j (Function.update x d (t₁ + t₂)) =
        ν j * β.comp j (Function.update x d t₁) + ν j * β.comp j (Function.update x d t₂) := by
      intro j
      by_cases hj : ν j = 0
      · simp [hj]
      · rw [(β.isFormOn j).2 d (hν j hj) x t₁ t₂, mul_add]
    simp only [this, Finset.sum_add_distrib]
    ring
  have hzero : ∀ x, Ψ (Function.update x d 0) = 0 := by
    intro x
    simp only [hΨ]
    have h1 : ∀ l, ρ l (Function.update x d 0) = 0 := fun l => (hρ l).map_update_zero hd x
    have h2 : ∀ j, ν j * β.comp j (Function.update x d 0) = 0 := by
      intro j
      by_cases hj : ν j = 0
      · simp [hj]
      · rw [(β.isFormOn j).map_update_zero (hν j hj) x, mul_zero]
    simp [h1, h2]
  let ℓ : (∀ i, G i) → (G d →+ ZMod p) := fun x =>
    AddMonoidHom.mk' (fun t => Ψ (Function.update x d t)) (hadd x)
  have hind : ∀ x, (𝔼 t : G d, ep p (ℓ x t)) = if ∀ t, Ψ (Function.update x d t) = 0 then 1 else 0 := by
    intro x
    rw [expect_ep_addMonoidHom (ℓ x)]
    simp only [AddMonoidHom.ext_iff, AddMonoidHom.zero_apply]
    rfl
  have hbias : ‖𝔼 z : ∀ i, G i, ep p (Ψ z)‖ < η := by
    have h := hqr a ha ν
    simpa [hΨ] using h
  have hE : (𝔼 x : (∀ i, G i), 𝔼 t : G d, ep p (Ψ (Function.update x d t))) = 𝔼 z : ∀ i, G i, ep p (Ψ z) :=
    expect_expect_update d (fun z => ep p (Ψ z))
  have hE2 : (𝔼 x : (∀ i, G i), (if ∀ t, Ψ (Function.update x d t) = 0 then (1 : ℂ) else 0)) =
      𝔼 z : ∀ i, G i, ep p (Ψ z) := by
    rw [← hE]
    refine Finset.expect_congr rfl fun x _ => ?_
    exact (hind x).symm
  set N : ℕ := Fintype.card (∀ i, G i) with hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
    exact_mod_cast this
  have hcard : ((Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d, Ψ (Function.update x d t) = 0).card : ℂ) =
      (N : ℂ) * 𝔼 z : ∀ i, G i, ep p (Ψ z) := by
    rw [← hE2, Finset.expect_eq_sum_div_card, Finset.sum_boole]
    simp only [Finset.card_univ, hN]
    have : (Fintype.card (∀ i, G i) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp
  have hnorm : ((Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d, Ψ (Function.update x d t) = 0).card : ℝ) =
      N * ‖𝔼 z : ∀ i, G i, ep p (Ψ z)‖ := by
    have := congrArg norm hcard
    rw [norm_mul] at this
    simp only [Complex.norm_natCast] at this
    exact_mod_cast this
  have hfilt : (Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d,
      ∑ l, a l * ρ l (Function.update x d t) + ∑ j, ν j * β.comp j (Function.update x d t) = 0) =
      Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d, Ψ (Function.update x d t) = 0 := rfl
  rw [hfilt, hnorm, mul_comm]
  exact mul_le_mul_of_nonneg_right hbias.le hNpos.le

end CountZero

section FiberCount

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

lemma update_comm_apply {d cc : ι} (hne : cc ≠ d) (b : ∀ i, G i) (a : G cc) (t : G d) :
    Function.update (Function.update b cc a) d t = Function.update (Function.update b d t) cc a :=
  Function.update_comm hne a t b

open Classical in
/-- Each fibre of `x ↦ (t ↦ (∑ a_l ρ_l + ∑ c_j β_j-line)(x[d := t]))` has at most `η |G|` elements, when `∑ a_l ρ_l` is
`η`-quasirandom with respect to `β` (`a ≠ 0`) and there is a second coordinate `cc ∈ I` (`cc ≠ d`). This is the fibre
bound behind the bad pair count of `connectedlayerslemma` (the printed Cauchy-Schwarz step, here by the
affine-fibre argument: in the coordinate `cc` a fibre is a coset of the zero set of the part of the map that involves
`cc`, and the number of points of that zero set is controlled by the bias). -/
lemma fiber_count {I : Finset ι} {d cc : ι} (hd : d ∈ I) (hcc : cc ∈ I) (hne : cc ≠ d)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p I (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η ρ β) (a : Fin r → ZMod p) (ha : a ≠ 0) (c : Fin s → ZMod p)
    (v : G d → ZMod p) :
    ((Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d,
        ∑ l, a l * ρ l (Function.update x d t) + ∑ j, c j * lineComp β d x j t = v t).card : ℝ) ≤
      η * Fintype.card (∀ i, G i) := by
  let F : (∀ i, G i) → (G d → ZMod p) := fun x t =>
    ∑ l, a l * ρ l (Function.update x d t) + ∑ j, c j * lineComp β d x j t
  let A : (∀ i, G i) → (G d → ZMod p) := fun x t =>
    ∑ l, a l * ρ l (Function.update x d t) + ∑ j, (if cc ∈ β.supp j then c j * lineComp β d x j t else 0)
  have hA : ∀ (b : ∀ i, G i) (a₁ a₂ : G cc),
      A (Function.update b cc (a₁ + a₂)) = A (Function.update b cc a₁) + A (Function.update b cc a₂) := by
    intro b a₁ a₂
    funext t
    simp only [A, Pi.add_apply, update_comm_apply hne]
    have h1 : ∀ l, ρ l (Function.update (Function.update b d t) cc (a₁ + a₂)) =
        ρ l (Function.update (Function.update b d t) cc a₁) +
        ρ l (Function.update (Function.update b d t) cc a₂) := fun l => (hρ l).2 cc hcc _ a₁ a₂
    have h2 : ∀ j, (if cc ∈ β.supp j then c j * lineComp β d (Function.update b cc (a₁ + a₂)) j t else 0) =
        (if cc ∈ β.supp j then c j * lineComp β d (Function.update b cc a₁) j t else 0) +
        (if cc ∈ β.supp j then c j * lineComp β d (Function.update b cc a₂) j t else 0) := by
      intro j
      by_cases hj : cc ∈ β.supp j
      · simp only [hj, if_true, lineComp]
        by_cases hdj : d ∈ β.supp j
        · simp only [hdj, if_true, update_comm_apply hne]
          rw [(β.isFormOn j).2 cc hj _ a₁ a₂, mul_add]
        · simp [hdj]
      · simp [hj]
    simp only [h1, h2, mul_add, Finset.sum_add_distrib]
    ring
  let K : (∀ i, G i) → (G d → ZMod p) := fun x t =>
    ∑ j, (if cc ∈ β.supp j then 0 else c j * lineComp β d x j t)
  have hFA : ∀ x, F x - A x = K x := by
    intro x
    funext t
    simp only [F, A, K, Pi.sub_apply]
    have : ∀ j, c j * lineComp β d x j t - (if cc ∈ β.supp j then c j * lineComp β d x j t else 0) =
        (if cc ∈ β.supp j then 0 else c j * lineComp β d x j t) := by
      intro j; split_ifs <;> simp
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => this j
  have hK : ∀ (b : ∀ i, G i) (a₀ : G cc), K (Function.update b cc a₀) = K b := by
    intro b a₀
    funext t
    simp only [K]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : cc ∈ β.supp j
    · simp [hj]
    · simp only [hj, if_false, lineComp]
      by_cases hdj : d ∈ β.supp j
      · simp only [hdj, if_true]
        rw [update_comm_apply hne, (β.isFormOn j).1 (Function.update (Function.update b d t) cc a₀)
          (Function.update b d t) (fun i hi => Function.update_of_ne (by intro h; rw [h] at hi; exact hj hi) _ _)]
      · simp [hdj]
  have hconst : ∀ (b : ∀ i, G i) (a₀ : G cc),
      F (Function.update b cc a₀) - A (Function.update b cc a₀) = F b - A b := by
    intro b a₀; rw [hFA, hFA, hK]
  have h1 := card_fiber_le_card_zero cc F A hA hconst v
  -- the zero set of `A`
  set ν : Fin s → ZMod p := fun j => if cc ∈ β.supp j ∧ d ∈ β.supp j then c j else 0 with hν
  have hν' : ∀ j, ν j ≠ 0 → d ∈ β.supp j := by
    intro j hj
    by_contra hd'
    exact hj (by simp [hν, hd'])
  have h2 := card_zero_le hd hρ β hqr a ha ν hν'
  have hAiff : ∀ x : ∀ i, G i, A x = 0 ↔ ∀ t : G d,
        ∑ l, a l * ρ l (Function.update x d t) + ∑ j, ν j * β.comp j (Function.update x d t) = 0 := by
    intro x
    have key : ∀ t, A x t = ∑ l, a l * ρ l (Function.update x d t) +
        ∑ j, ν j * β.comp j (Function.update x d t) := by
      intro t
      simp only [A]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : cc ∈ β.supp j <;> by_cases hdj : d ∈ β.supp j <;> simp [hν, hc, hdj, lineComp]
    constructor
    · intro hx t; rw [← key t]; exact congrFun hx t
    · intro hx; funext t; rw [key t]; exact hx t
  refine le_trans (le_of_eq ?_) (le_trans (Nat.cast_le (α := ℝ).2 h1) ?_)
  · congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    rfl
  refine le_trans (le_of_eq ?_) h2
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hAiff x

end FiberCount

section BadPairs

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s : ℕ}

open Classical in
/-- The set of pairs `(x, y)` satisfying one given linear relation `(a, b, c, e)` among the functionals. -/
def relSet (ρ : Fin r → (∀ i, G i) → ZMod p) (β : MixedLinearMap p G s) (d : ι)
    (τ : (Fin r → ZMod p) × (Fin r → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p)) :
    Finset ((∀ i, G i) × (∀ i, G i)) :=
  Finset.univ.filter fun q => ∀ t : G d,
    ∑ l, τ.1 l * ρ l (Function.update q.1 d t) + ∑ l, τ.2.1 l * ρ l (Function.update q.2 d t) +
      ∑ j, τ.2.2.1 j * lineComp β d q.1 j t + ∑ j, τ.2.2.2 j * lineComp β d q.2 j t = 0

open Classical in
lemma card_relSet_le {I : Finset ι} {d cc : ι} (hd : d ∈ I) (hcc : cc ∈ I) (hne : cc ≠ d)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p I (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η ρ β)
    (τ : (Fin r → ZMod p) × (Fin r → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p))
    (hτ : τ.1 ≠ 0 ∨ τ.2.1 ≠ 0) :
    ((relSet ρ β d τ).card : ℝ) ≤ η * (Fintype.card (∀ i, G i) : ℝ) ^ 2 := by
  have hN : (Fintype.card (∀ i, G i) : ℝ) ^ 2 = (Fintype.card (∀ i, G i) : ℝ) * Fintype.card (∀ i, G i) := by ring
  rw [hN]
  by_cases ha : τ.1 ≠ 0
  · -- fibre over `y`
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Finset.univ : Finset (∀ i, G i)))
      (fun _ _ => Finset.mem_univ _)]
    push_cast
    calc ∑ y : (∀ i, G i), (((relSet ρ β d τ).filter fun q => q.2 = y).card : ℝ)
        ≤ ∑ _y : (∀ i, G i), η * (Fintype.card (∀ i, G i) : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hbound : ((relSet ρ β d τ).filter fun q => q.2 = y).card ≤
              (Finset.univ.filter fun x : ∀ i, G i => ∀ t : G d,
                ∑ l, τ.1 l * ρ l (Function.update x d t) + ∑ j, τ.2.2.1 j * lineComp β d x j t =
                  (fun t : G d => -(∑ l, τ.2.1 l * ρ l (Function.update y d t) +
                    ∑ j, τ.2.2.2 j * lineComp β d y j t)) t).card := by
            refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
            · intro q hq
              have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
              have h2 := (Finset.mem_filter.1 hq'.1).2
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              intro t
              have := h2 t
              rw [hq'.2] at this
              linear_combination this
            · intro q hq q' hq' h
              have hq1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
              have hq2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2
              exact Prod.ext h (hq1.trans hq2.symm)
          exact (Nat.cast_le.2 hbound).trans
            (fiber_count hd hcc hne hρ β hqr τ.1 ha τ.2.2.1 (fun t => -(∑ l, τ.2.1 l * ρ l (Function.update y d t) +
                    ∑ j, τ.2.2.2 j * lineComp β d y j t)))
      _ = Fintype.card (∀ i, G i) * (η * Fintype.card (∀ i, G i)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = η * (Fintype.card (∀ i, G i) * Fintype.card (∀ i, G i)) := by ring
  · have hb : τ.2.1 ≠ 0 := hτ.resolve_left ha
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset (∀ i, G i)))
      (fun _ _ => Finset.mem_univ _)]
    push_cast
    calc ∑ x : (∀ i, G i), (((relSet ρ β d τ).filter fun q => q.1 = x).card : ℝ)
        ≤ ∑ _x : (∀ i, G i), η * (Fintype.card (∀ i, G i) : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hbound : ((relSet ρ β d τ).filter fun q => q.1 = x).card ≤
              (Finset.univ.filter fun y : ∀ i, G i => ∀ t : G d,
                ∑ l, τ.2.1 l * ρ l (Function.update y d t) + ∑ j, τ.2.2.2 j * lineComp β d y j t =
                  (fun t : G d => -(∑ l, τ.1 l * ρ l (Function.update x d t) +
                    ∑ j, τ.2.2.1 j * lineComp β d x j t)) t).card := by
            refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
            · intro q hq
              have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
              have h2 := (Finset.mem_filter.1 hq'.1).2
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              intro t
              have := h2 t
              rw [hq'.2] at this
              linear_combination this
            · intro q hq q' hq' h
              have hq1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
              have hq2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2
              exact Prod.ext (hq1.trans hq2.symm) h
          exact (Nat.cast_le.2 hbound).trans
            (fiber_count hd hcc hne hρ β hqr τ.2.1 hb τ.2.2.2 (fun t => -(∑ l, τ.1 l * ρ l (Function.update x d t) +
                    ∑ j, τ.2.2.1 j * lineComp β d x j t)))
      _ = Fintype.card (∀ i, G i) * (η * Fintype.card (∀ i, G i)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = η * (Fintype.card (∀ i, G i) * Fintype.card (∀ i, G i)) := by ring

open Classical in
/-- **`connectedlayerslemma`, bad pair count** ([Mil26] L481-L496): if `ρ` (forms on `I`, with `|I| ≥ 2`,
`d ∈ I`) is `η`-quasirandom with respect to `β`, the number of pairs `(x, y)` of points whose functionals in direction
`d` admit a relation with nonzero `R`-part (`¬ NoRel`) is at most `p^{2r+2s} η |G|²`. (The printed bound is
`√η p^{2r+2s}`; the argument gives `η`, and `η ≤ √η` for `η ≤ 1`.) -/
theorem bad_pair_count {I : Finset ι} {d cc : ι} (hd : d ∈ I) (hcc : cc ∈ I) (hne : cc ≠ d)
    {ρ : Fin r → (∀ i, G i) → ZMod p} (hρ : ∀ l, IsFormOn p I (ρ l)) (β : MixedLinearMap p G s) {η : ℝ}
    (hη : 0 ≤ η) (hqr : IsQuasirandomMapWrt p η ρ β) :
    ((Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) => ¬ NoRel ρ β d q.1 q.2).card : ℝ) ≤
      (p : ℝ) ^ (2 * r + 2 * s) * η * (Fintype.card (∀ i, G i) : ℝ) ^ 2 := by
  set T : Finset ((Fin r → ZMod p) × (Fin r → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p)) :=
    Finset.univ.filter fun τ => τ.1 ≠ 0 ∨ τ.2.1 ≠ 0 with hT
  have hsub : (Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) => ¬ NoRel ρ β d q.1 q.2) ⊆
      T.biUnion (relSet ρ β d) := by
    intro q hq
    have hq' := (Finset.mem_filter.1 hq).2
    unfold NoRel at hq'
    push Not at hq'
    obtain ⟨a, b, c, e, hab, hrel⟩ := hq'
    refine Finset.mem_biUnion.2 ⟨(a, b, c, e), ?_, ?_⟩
    · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
    · simp only [relSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrel
  have hTcard : (T.card : ℝ) ≤ (p : ℝ) ^ (2 * r + 2 * s) := by
    have h1 : T.card ≤ Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p)) :=
      Finset.card_le_univ _
    have h2 : Fintype.card ((Fin r → ZMod p) × (Fin r → ZMod p) × (Fin s → ZMod p) × (Fin s → ZMod p)) =
        p ^ (2 * r + 2 * s) := by
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    have : T.card ≤ p ^ (2 * r + 2 * s) := h1.trans h2.le
    exact_mod_cast this
  calc ((Finset.univ.filter fun q : (∀ i, G i) × (∀ i, G i) => ¬ NoRel ρ β d q.1 q.2).card : ℝ)
      ≤ (T.biUnion (relSet ρ β d)).card := Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ∑ τ ∈ T, ((relSet ρ β d τ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ T, η * (Fintype.card (∀ i, G i) : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        have hτ' : τ.1 ≠ 0 ∨ τ.2.1 ≠ 0 := by
          simpa [hT] using hτ
        exact card_relSet_le hd hcc hne hρ β hqr τ hτ'
    _ = (T.card : ℝ) * (η * (Fintype.card (∀ i, G i) : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ (2 * r + 2 * s) * (η * (Fintype.card (∀ i, G i) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hTcard (by positivity)
    _ = (p : ℝ) ^ (2 * r + 2 * s) * η * (Fintype.card (∀ i, G i) : ℝ) ^ 2 := by ring

end BadPairs

end RestrictedAPInverse.Mil26E
