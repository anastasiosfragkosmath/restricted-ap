module

public import RestrictedAPInverse.Extension.Prelim
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# [Mil26] Lemma `quasirandomrest`

Source passages (arXiv:2609.33733v2/multihom2.tex L553-L573): `quasirandomrest`, pigeonhole step
(`pigeonhole_lambda`), `quasirandomrest`, Cauchy-Schwarz reduction (`expect_sq_norm_slice_lt`),
`quasirandomrest` (`quasirandomrest`).

Conventions: forms are functions of the full point (`IsFormOn`); the slice `α_{y_J}` is the function
`z ↦ α (J.piecewise y z)`, and "`y_J` ranges over `G_J`" is expressed by `y` ranging over the full product (the bad
set depends only on `y_J`, so counting `y_J` in `G_J` is the same as the density of bad `y` in `G`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Rank

section Averaging

/-- Averaging over a product type is iterated averaging. -/
lemma expect_prod_univ {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M] [Module ℚ≥0 M]
    (f : A → B → M) : 𝔼 z : A × B, f z.1 z.2 = 𝔼 a, 𝔼 b, f a b := by
  have := Finset.expect_product' (Finset.univ : Finset A) (Finset.univ : Finset B) f
  rwa [Finset.univ_product_univ] at this

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)]
  [∀ i, Nonempty (G i)]

/-- Averaging over a point `x` and then over the value of its `i₀`-coordinate is averaging over the product. -/
lemma expect_expect_update {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (i₀ : ι) (g : (∀ i, G i) → M) :
    𝔼 x, 𝔼 t : G i₀, g (Function.update x i₀ t) = 𝔼 x, g x := by
  classical
  let e : ((∀ i, G i) × G i₀) ≃ ((∀ i, G i) × G i₀) :=
    { toFun := fun z => (Function.update z.1 i₀ z.2, z.1 i₀)
      invFun := fun z => (Function.update z.1 i₀ z.2, z.1 i₀)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have h1 : 𝔼 x, 𝔼 t : G i₀, g (Function.update x i₀ t) =
      𝔼 z : (∀ i, G i) × G i₀, g (Function.update z.1 i₀ z.2) :=
    (expect_prod_univ fun x t => g (Function.update x i₀ t)).symm
  have h2 : 𝔼 z : (∀ i, G i) × G i₀, g (Function.update z.1 i₀ z.2) =
      𝔼 z : (∀ i, G i) × G i₀, g z.1 :=
    Fintype.expect_equiv e _ _ (fun z => by simp [e])
  rw [h1, h2, expect_prod_univ fun x (_ : G i₀) => g x]
  simp

/-- Averaging over `(y, w)` of a function of `J.piecewise y w` is averaging over the product. -/
lemma expect_expect_piecewise {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (J : Finset ι)
    (g : (∀ i, G i) → M) : 𝔼 y, 𝔼 w, g (J.piecewise y w) = 𝔼 x, g x := by
  classical
  let e : ((∀ i, G i) × (∀ i, G i)) ≃ ((∀ i, G i) × (∀ i, G i)) :=
    { toFun := fun z => (J.piecewise z.1 z.2, J.piecewise z.2 z.1)
      invFun := fun z => (J.piecewise z.1 z.2, J.piecewise z.2 z.1)
      left_inv := fun z => by
        ext1
        · funext i
          by_cases hi : i ∈ J <;> simp [hi]
        · funext i
          by_cases hi : i ∈ J <;> simp [hi]
      right_inv := fun z => by
        ext1
        · funext i
          by_cases hi : i ∈ J <;> simp [hi]
        · funext i
          by_cases hi : i ∈ J <;> simp [hi] }
  have h1 : 𝔼 y, 𝔼 w, g (J.piecewise y w) = 𝔼 z : (∀ i, G i) × (∀ i, G i), g (J.piecewise z.1 z.2) :=
    (expect_prod_univ fun y w => g (J.piecewise y w)).symm
  have h2 : 𝔼 z : (∀ i, G i) × (∀ i, G i), g (J.piecewise z.1 z.2) =
      𝔼 z : (∀ i, G i) × (∀ i, G i), g z.1 :=
    Fintype.expect_equiv e _ _ (fun z => by simp [e])
  rw [h1, h2, expect_prod_univ fun x (_ : ∀ i, G i) => g x]
  simp

end Averaging

section Pigeonhole

open Classical in
/-- **`quasirandomrest` (`pigeonhole-lambda`)** ([Mil26] L558-L561): if every `y` of a finite set has some
`λ ∈ F_p^r` with `P λ y`, then one `λ` works for at least a `p^{-r}`-fraction. -/
lemma pigeonhole_lambda {Y : Type*} [Fintype Y] (p r : ℕ) [NeZero p] (P : (Fin r → ZMod p) → Y → Prop) :
    ∃ μ : Fin r → ZMod p, ((univ.filter fun y => ∃ μ', P μ' y).card : ℝ) ≤
      (p : ℝ) ^ r * ((univ.filter fun y => P μ y).card : ℝ) := by
  classical
  obtain ⟨μ, -, hμ⟩ := Finset.exists_max_image (univ : Finset (Fin r → ZMod p))
    (fun μ => (univ.filter fun y => P μ y).card) univ_nonempty
  refine ⟨μ, ?_⟩
  have h1 : (univ.filter fun y => ∃ μ', P μ' y) ⊆
      (univ : Finset (Fin r → ZMod p)).biUnion fun μ' => univ.filter fun y => P μ' y := by
    intro y hy
    obtain ⟨μ', hμ'⟩ := (Finset.mem_filter.1 hy).2
    exact Finset.mem_biUnion.2 ⟨μ', Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ'⟩⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : ∑ μ' : Fin r → ZMod p, (univ.filter fun y => P μ' y).card ≤
      (p ^ r) * (univ.filter fun y => P μ y).card := by
    calc _ ≤ ∑ _μ' : Fin r → ZMod p, (univ.filter fun y => P μ y).card :=
          Finset.sum_le_sum fun μ' _ => hμ μ' (Finset.mem_univ _)
      _ = _ := by simp [Finset.sum_const, ZMod.card]
  exact_mod_cast h2.trans h3

end Pigeonhole

section Reduction

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- Difference of a form in the coordinate `i₀`. -/
lemma form_update_sub {K : Finset ι} {a : (∀ i, G i) → ZMod p} (ha : IsFormOn p K a) (i₀ : ι)
    (x : ∀ i, G i) (t t' : G i₀) :
    a (Function.update x i₀ t) - a (Function.update x i₀ t') =
      if i₀ ∈ K then a (Function.update x i₀ (t - t')) else 0 := by
  split_ifs with h
  · have := ha.2 i₀ h x (t - t') t'
    rw [sub_add_cancel] at this
    rw [this]; ring
  · rw [isFormOn_update_notMem ha h, isFormOn_update_notMem ha h]; ring

/-- The phase `Φ_μ = α + ∑ μ_j β_j`. -/
def phase {r : ℕ} (α : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G r) (μ : Fin r → ZMod p) :
    (∀ i, G i) → ZMod p :=
  fun x => α x + ∑ j, μ j * β.comp j x

/-- The coefficient vector with the entries of the forms not involving `i₀` removed. -/
def coeffAt {r : ℕ} (β : MixedLinearMap p G r) (i₀ : ι) (μ : Fin r → ZMod p) : Fin r → ZMod p :=
  fun j => if i₀ ∈ β.supp j then μ j else 0

lemma phase_update_sub {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β : MixedLinearMap p G r) (μ : Fin r → ZMod p) {i₀ : ι} (hi₀ : i₀ ∈ I) (x : ∀ i, G i) (t t' : G i₀) :
    phase α β μ (Function.update x i₀ t) - phase α β μ (Function.update x i₀ t') =
      phase α β (coeffAt β i₀ μ) (Function.update x i₀ (t - t')) := by
  unfold phase coeffAt
  have h1 := form_update_sub hα i₀ x t t'
  simp only [hi₀, if_true] at h1
  have h2 : ∀ j, μ j * β.comp j (Function.update x i₀ t) - μ j * β.comp j (Function.update x i₀ t') =
      (if i₀ ∈ β.supp j then μ j else 0) * β.comp j (Function.update x i₀ (t - t')) := by
    intro j
    rw [← mul_sub, form_update_sub (β.isFormOn j) i₀ x t t']
    split_ifs <;> simp
  have h3 : ∑ j, μ j * β.comp j (Function.update x i₀ t) - ∑ j, μ j * β.comp j (Function.update x i₀ t') =
      ∑ j, (if i₀ ∈ β.supp j then μ j else 0) * β.comp j (Function.update x i₀ (t - t')) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => h2 j
  calc _ = (α (Function.update x i₀ t) - α (Function.update x i₀ t')) +
        (∑ j, μ j * β.comp j (Function.update x i₀ t) - ∑ j, μ j * β.comp j (Function.update x i₀ t')) := by
        ring
    _ = _ := by rw [h1, h3]

/-- `‖𝔼_t e_p(Φ(x with i₀ := t))‖²` is the average of the character of the differenced phase. -/
lemma norm_sq_expect_phase {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β : MixedLinearMap p G r) (μ : Fin r → ZMod p) {i₀ : ι} (hi₀ : i₀ ∈ I) (u : ∀ i, G i) :
    (((‖𝔼 t : G i₀, ep p (phase α β μ (Function.update u i₀ t))‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 s : G i₀, ep p (phase α β (coeffAt β i₀ μ) (Function.update u i₀ s)) := by
  set z : ℂ := 𝔼 t : G i₀, ep p (phase α β μ (Function.update u i₀ t)) with hz
  have h1 : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * conj z := by
    rw [Complex.mul_conj']; push_cast; ring
  have h2 : conj z = 𝔼 t' : G i₀, ep p (-phase α β μ (Function.update u i₀ t')) := by
    rw [hz, map_expect]
    refine Finset.expect_congr rfl fun t' _ => ?_
    exact conj_ep p _
  rw [h1, h2, Finset.expect_mul_expect]
  have h3 : ∀ t t' : G i₀, ep p (phase α β μ (Function.update u i₀ t)) *
      ep p (-phase α β μ (Function.update u i₀ t')) =
      ep p (phase α β (coeffAt β i₀ μ) (Function.update u i₀ (t - t'))) := by
    intro t t'
    rw [← ep_add, ← phase_update_sub hα β μ hi₀ u t t']
    congr 1; ring
  simp_rw [h3]
  rw [Finset.expect_comm]
  have h4 : ∀ t' : G i₀, 𝔼 t : G i₀,
      ep p (phase α β (coeffAt β i₀ μ) (Function.update u i₀ (t - t'))) =
      𝔼 s : G i₀, ep p (phase α β (coeffAt β i₀ μ) (Function.update u i₀ s)) := fun t' =>
    Fintype.expect_equiv (Equiv.subRight t') _ _ (fun t => rfl)
  simp_rw [h4]
  simp

/-- **`quasirandomrest` (`cauchy-schwarz-reduction`)** ([Mil26] L563-L572): if `α` is `η`-quasirandom with respect
to `β`, `i₀ ∈ I ∖ J`, then `𝔼_y |𝔼_z e_p(Φ_μ(y_J, z_{J^c}))|² < η` for every `μ`. -/
theorem expect_sq_norm_slice_lt {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β : MixedLinearMap p G r) {η : ℝ} (hqr : IsQuasirandomWrt p η α β) (J : Finset ι) {i₀ : ι}
    (hi₀ : i₀ ∈ I) (hiJ : i₀ ∉ J) (μ : Fin r → ZMod p) :
    𝔼 y : ∀ i, G i, ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ ^ 2 < η := by
  set F : (∀ i, G i) → ℝ := fun u =>
    ‖𝔼 t : G i₀, ep p (phase α β μ (Function.update u i₀ t))‖ ^ 2 with hF
  have hstep : ∀ y : ∀ i, G i, ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ ^ 2 ≤
      𝔼 w : ∀ i, G i, F (J.piecewise y w) := by
    intro y
    have e1 : 𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z)) =
        𝔼 w : ∀ i, G i, 𝔼 t : G i₀,
          ep p (phase α β μ (Function.update (J.piecewise y w) i₀ t)) := by
      rw [← expect_expect_update i₀ (fun z => ep p (phase α β μ (J.piecewise y z)))]
      refine Finset.expect_congr rfl fun w _ => Finset.expect_congr rfl fun t _ => ?_
      rw [Finset.update_piecewise_of_notMem J y w hiJ]
    rw [e1]
    set g : (∀ i, G i) → ℂ := fun w => 𝔼 t : G i₀,
      ep p (phase α β μ (Function.update (J.piecewise y w) i₀ t)) with hg
    calc ‖𝔼 w, g w‖ ^ 2 ≤ (𝔼 w, ‖g w‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2
      _ = (𝔼 w, ‖g w‖ * 1) ^ 2 := by simp
      _ ≤ (𝔼 w, ‖g w‖ ^ 2) * 𝔼 w : ∀ i, G i, (1 : ℝ) ^ 2 := Finset.expect_mul_sq_le_sq_mul_sq _ _ _
      _ = 𝔼 w, F (J.piecewise y w) := by simp [hF, hg]
  have h1 : 𝔼 y : ∀ i, G i, ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ ^ 2 ≤ 𝔼 u, F u := by
    calc _ ≤ 𝔼 y : ∀ i, G i, 𝔼 w : ∀ i, G i, F (J.piecewise y w) :=
          Finset.expect_le_expect fun y _ => hstep y
      _ = _ := expect_expect_piecewise J F
  have h2 : (((𝔼 u, F u : ℝ)) : ℂ) = 𝔼 x, ep p (phase α β (coeffAt β i₀ μ) x) := by
    rw [← expect_expect_update i₀ (fun x => ep p (phase α β (coeffAt β i₀ μ) x))]
    push_cast
    refine Finset.expect_congr rfl fun u _ => ?_
    exact norm_sq_expect_phase hα β μ hi₀ u
  have h3 : 𝔼 u, F u = ‖𝔼 x, ep p (phase α β (coeffAt β i₀ μ) x)‖ := by
    rw [← h2, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.expect_nonneg fun u _ => by positivity
  have h4 := hqr (coeffAt β i₀ μ)
  have h5 : ‖𝔼 x, ep p (phase α β (coeffAt β i₀ μ) x)‖ < η := h4
  exact lt_of_le_of_lt (h1.trans h3.le) h5

open Classical in
/-- **`Mil26.quasirandomrest`** ([Mil26] L553-L573), Quasirandom restrictions: let `α` be a form on `I`, `η`-quasirandom
with respect to the mixed-linear map `β` with `r` components, and let `J` be a set with `I ∩ Jᶜ ≠ ∅`. Then for all but
at most `√η p^r |G_J|` points `y_J ∈ G_J` the slice `α_{y_{I∩J}}` is `η^{1/4}`-quasirandom with respect to `β_{y_J}`
(`β.slice J y`).

Representation: `y_J` is represented by a full point `y` (the slice depends only on `y_J`), so the bound on the number
of bad `y_J` is stated as the equivalent bound `#{bad y} ≤ √η p^r |G|` on full points. -/
theorem quasirandomrest {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β : MixedLinearMap p G r) {η : ℝ} (hqr : IsQuasirandomWrt p η α β) (J : Finset ι)
    (hIJ : (I ∩ Jᶜ).Nonempty) :
    ((univ.filter fun y : ∀ i, G i =>
        ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => α (J.piecewise y z)) (β.slice J y)).card : ℝ) ≤
      Real.sqrt η * (p : ℝ) ^ r * Fintype.card (∀ i, G i) := by
  obtain ⟨i₀, hi₀⟩ := hIJ
  have hiI : i₀ ∈ I := (Finset.mem_inter.1 hi₀).1
  have hiJ : i₀ ∉ J := by simpa using (Finset.mem_inter.1 hi₀).2
  have hη : 0 < η := lt_of_le_of_lt (norm_nonneg _) (hqr 0)
  set q : ℝ := η ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hη _
  have hq2 : q ^ 2 = Real.sqrt η := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]
    norm_num
  obtain ⟨μ, hμ⟩ := pigeonhole_lambda p r (fun μ (y : ∀ i, G i) =>
    q ≤ ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖)
  have hsub : (univ.filter fun y : ∀ i, G i =>
      ¬ IsQuasirandomWrt p q (fun z => α (J.piecewise y z)) (β.slice J y)) =
      univ.filter fun y => ∃ μ', q ≤ ‖𝔼 z : ∀ i, G i, ep p (phase α β μ' (J.piecewise y z))‖ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsQuasirandomWrt, not_forall, not_lt]
    rfl
  rw [hsub]
  refine hμ.trans ?_
  set F := univ.filter fun y : ∀ i, G i => q ≤ ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ with hF
  have hG : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have h1 : (F.card : ℝ) * Real.sqrt η ≤
      ∑ y : ∀ i, G i, ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ ^ 2 := by
    calc (F.card : ℝ) * Real.sqrt η = ∑ _y ∈ F, Real.sqrt η := by simp [Finset.sum_const]
      _ ≤ ∑ y ∈ F, ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [← hq2]
          exact pow_le_pow_left₀ hq0.le (Finset.mem_filter.1 hy).2 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have h2 := expect_sq_norm_slice_lt hα β hqr J hiI hiJ μ
  have h3 : ∑ y : ∀ i, G i, ‖𝔼 z : ∀ i, G i, ep p (phase α β μ (J.piecewise y z))‖ ^ 2 <
      η * Fintype.card (∀ i, G i) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_lt_iff₀ hG] at h2
    exact h2
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have h4 : (F.card : ℝ) ≤ Real.sqrt η * Fintype.card (∀ i, G i) := by
    have h5 : (F.card : ℝ) * Real.sqrt η < Real.sqrt η * Real.sqrt η * Fintype.card (∀ i, G i) := by
      rw [Real.mul_self_sqrt hη.le]; exact lt_of_le_of_lt h1 h3
    have := lt_of_mul_lt_mul_right (by linarith : (F.card : ℝ) * Real.sqrt η <
      (Real.sqrt η * Fintype.card (∀ i, G i)) * Real.sqrt η) hs.le
    exact this.le
  calc (p : ℝ) ^ r * (F.card : ℝ) ≤ (p : ℝ) ^ r * (Real.sqrt η * Fintype.card (∀ i, G i)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end Reduction

end RestrictedAPInverse.Mil26E
