module

public import RestrictedAPInverse.Mil26F.BiasedSystemMainSplit
public import RestrictedAPInverse.Mil26F.BiasedSystem

/-!
# [Mil26] §6: the dot-product map `A` of `biasedsystemmm`

Freiman multihomomorphism step of `biasedsystemmm` ([Mil26] L1482-L1484), the map `A : X × G_{[k-1]} → G_k` with
`A(x, y_{[k-1]}) · y_k = α_x(y_{[k]})`, realised as `dotMap f x w ∈ Module.Dual (ZMod p) (G_{i₀})` (the functional
`z ↦ f_x(w, z)`; for `x` with `f_x` not a form it is `0`, and it is only used on `X`).

* `dotMap_apply`, `dotMap_add_coord`: `A(x, ·)` is additive in each coordinate of `G_{[k-1]}`.
* `count_of_dirAddQuads`: from the corrected display `DirAddQuadsBoundCorr` ([Mil26] L1476-L1478) to the count of respected
  quadruples in direction `G₀` (the printed "`A` respects at least `c⁸|G₀|³|G_{[k-1]}|` additive quadruples").
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Dot

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] {G₀ : Type} (i₀ : ι)

/-- The dual of a finite `F_p`-space is finite. -/
@[instance_reducible] def dualFintype (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Fintype V] :
    Fintype (Module.Dual (ZMod p) V) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Finite (Module.Dual (ZMod p) V) :=
    Finite.of_injective (fun f : Module.Dual (ZMod p) V => (f : V → ZMod p)) DFunLike.coe_injective
  exact Fintype.ofFinite _

open Classical in
/-- The dot-product map `A(x, w) = (z ↦ f_x(w, z))` as an element of the dual of `G_{i₀}` (`0` if `f_x` is not a form). -/
def dotMap (f : G₀ → (∀ i, G i) → ZMod p) (x : G₀) (w : PP G i₀) : Module.Dual (ZMod p) (G i₀) :=
  if hx : IsFormOn p Finset.univ (f x) then
    (AddMonoidHom.mk' (fun z => f x (ins i₀ w z)) (fun a b => by
      have := hx.2 i₀ (Finset.mem_univ _) (ext0 i₀ w) a b
      simpa [ins] using this)).toZModLinearMap p
  else 0

lemma dotMap_apply {f : G₀ → (∀ i, G i) → ZMod p} {x : G₀} (hx : IsFormOn p Finset.univ (f x)) (w : PP G i₀)
    (z : G i₀) : dotMap i₀ f x w z = f x (ins i₀ w z) := by
  simp [dotMap, hx]

lemma dotMap_add_coord {f : G₀ → (∀ i, G i) → ZMod p} {x : G₀} (hx : IsFormOn p Finset.univ (f x))
    (w : PP G i₀) (j : {j : ι // j ≠ i₀}) (a b : G j.1) :
    dotMap i₀ f x (Function.update w j (a + b)) =
      dotMap i₀ f x (Function.update w j a) + dotMap i₀ f x (Function.update w j b) := by
  ext z
  simp only [LinearMap.add_apply, dotMap_apply i₀ hx, ins_update_ne]
  exact hx.2 j.1 (Finset.mem_univ _) (ins i₀ w z) a b

end Dot

section Count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] (i₀ : ι)

open Classical in
/-- From the corrected display (`eq:diraddquadsmultbogaux`, [Mil26] L1476-L1478) to "`A` respects at least
`c⁸|G₀|³|G_{[k-1]}|` additive quadruples in direction `G₀`" ([Mil26] L1483): the sum over `w ∈ G_{[k-1]}` of the number of
quadruples `(x + a, x, y + a, y)` in `X` with `A(x+a, w) - A(x, w) = A(y+a, w) - A(y, w)` is at least `c⁸ |G₀|³ |G_{[k-1]}|`
(`bias` of a form is the density of the fibres, `bias_eq_fibre`). -/
theorem count_of_dirAddQuads (c : ℝ) (X : Finset G₀) (f : G₀ → (∀ i, G i) → ZMod p)
    (hf : ∀ x ∈ X, IsFormOn p Finset.univ (f x)) (h : DirAddQuadsBoundCorr p c X f) :
    c ^ 8 * (Fintype.card G₀ : ℝ) ^ 3 * Fintype.card (PP G i₀) ≤
      ∑ w : PP G i₀, ((Finset.univ.filter fun t : G₀ × G₀ × G₀ =>
        t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.1 + t.2.2 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧
          dotMap i₀ f (t.1 + t.2.2) w - dotMap i₀ f t.1 w = dotMap i₀ f (t.2.1 + t.2.2) w - dotMap i₀ f t.2.1 w).card : ℝ) := by
  set Np : ℝ := (Fintype.card (PP G i₀) : ℝ) with hNp
  have hNppos : 0 < Np := by rw [hNp]; exact_mod_cast Fintype.card_pos
  have hN3 : (0 : ℝ) < (Fintype.card G₀ : ℝ) ^ 3 := by
    have : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
    positivity
  -- the fibre count of a quadruple
  let g : G₀ × G₀ × G₀ → (∀ i, G i) → ZMod p := fun t z =>
    f (t.1 + t.2.2) z - f t.1 z - f (t.2.1 + t.2.2) z + f t.2.1 z
  let D : G₀ × G₀ × G₀ → Prop := fun t => t.1 + t.2.2 ∈ X ∧ t.1 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧ t.2.1 ∈ X
  let cnt : G₀ × G₀ × G₀ → ℕ := fun t => (Finset.univ.filter fun w : PP G i₀ => ∀ z : G i₀, g t (ins i₀ w z) = 0).card
  have hbias : ∀ t, D t → bias p (g t) = ((cnt t : ℕ) : ℂ) / Np := by
    intro t ht
    have hg : IsFormOn p Finset.univ (g t) :=
      Rank.isFormOn_add (Rank.isFormOn_sub (Rank.isFormOn_sub (hf _ ht.1) (hf _ ht.2.1)) (hf _ ht.2.2.1)) (hf _ ht.2.2.2)
    rw [bias_eq_fibre i₀ (g t) hg]
    simp [hNp, cnt]
  set r : G₀ × G₀ × G₀ → ℝ := fun t => if D t then (cnt t : ℝ) / Np else 0 with hr
  have hexp : (𝔼 t : G₀ × G₀ × G₀, if D t then bias p (g t) else 0) = ((𝔼 t : G₀ × G₀ × G₀, r t : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun t _ => ?_
    by_cases ht : D t
    · simp [ht, hbias t ht, hr]
    · simp [ht, hr]
  have h1 : c ^ 8 ≤ 𝔼 t : G₀ × G₀ × G₀, r t := by
    have := h
    unfold DirAddQuadsBoundCorr at this
    have e : (𝔼 t : G₀ × G₀ × G₀, if D t then bias p (g t) else 0) =
        (𝔼 t : G₀ × G₀ × G₀, if t.1 + t.2.2 ∈ X ∧ t.1 ∈ X ∧ t.2.1 + t.2.2 ∈ X ∧ t.2.1 ∈ X then
          bias p (fun z : ∀ i, G i => f (t.1 + t.2.2) z - f t.1 z - f (t.2.1 + t.2.2) z + f t.2.1 z) else 0) := rfl
    rw [← e, hexp, Complex.ofReal_re] at this
    exact this
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by simp only [Fintype.card_prod]; positivity)] at h1
  have hcardT : (Fintype.card (G₀ × G₀ × G₀) : ℝ) = (Fintype.card G₀ : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod]; push_cast; ring
  rw [hcardT] at h1
  have h2 : c ^ 8 * (Fintype.card G₀ : ℝ) ^ 3 * Np ≤ ∑ t : G₀ × G₀ × G₀, (if D t then (cnt t : ℝ) else 0) := by
    have h1' := mul_le_mul_of_nonneg_right h1 hNppos.le
    refine le_trans h1' (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : D t
    · simp only [hr, ht, ite_true]; field_simp
    · simp [hr, ht]
  have h3 : ∑ t : G₀ × G₀ × G₀, (if D t then (cnt t : ℝ) else 0) =
      ∑ w : PP G i₀, ((Finset.univ.filter fun t : G₀ × G₀ × G₀ => D t ∧ ∀ z : G i₀, g t (ins i₀ w z) = 0).card : ℝ) := by
    simp only [cnt, Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : D t
    · simp [ht]
    · simp [ht]
  rw [h3] at h2
  refine le_trans h2 (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
  congr 1
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hD, hz⟩
    refine ⟨hD.2.1, hD.2.2.2, hD.1, hD.2.2.1, ?_⟩
    ext z
    simp only [LinearMap.sub_apply, dotMap_apply i₀ (hf _ hD.1), dotMap_apply i₀ (hf _ hD.2.1),
      dotMap_apply i₀ (hf _ hD.2.2.1), dotMap_apply i₀ (hf _ hD.2.2.2)]
    have := hz z
    simp only [g] at this
    linear_combination this
  · rintro ⟨h1, h2, h3, h4, he⟩
    refine ⟨⟨h3, h1, h4, h2⟩, fun z => ?_⟩
    have := LinearMap.congr_fun he z
    simp only [LinearMap.sub_apply, dotMap_apply i₀ (hf _ h3), dotMap_apply i₀ (hf _ h1),
      dotMap_apply i₀ (hf _ h4), dotMap_apply i₀ (hf _ h2)] at this
    simp only [g]
    linear_combination this

end Count

end RestrictedAPInverse.Mil26F
