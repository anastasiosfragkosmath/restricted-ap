module

public import RestrictedAPInverse.Mil26F.Phase2Profile
public import RestrictedAPInverse.Mil26F.RandomProduct
public import RestrictedAPInverse.Mil26E.Basic
public import RestrictedAPInverse.Multilinear.Character

/-!
# [Mil26] Phase 2 (`changecategorystep`), Lemma G: random restriction and broken forms

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419).

The grid is `e = (e_{i,j}) ∈ ∏_i G_i^s` together with `f = (f_j) ∈ H^s` (the coordinate `k+1`); the probability space is
the uniform one on `(e, f)`.  A form `Y(y, h)` (additive in `h`) is pulled back to the coefficient space
`CSp = (F_p^s)^{[k]} × F_p^s`, and `pullRe Y e f` is the real part of the bias of the pull-back.

* `pull_expect_le`: Lemma 1, `𝔼_{e,f} pullRe Y ≤ bias Y + (k+1) p^{-s}` (first moment; the surjectivity of
  `(e, f) ↦ (∑ c_{ij} e_{ij}, ∑ d_j f_j)` for `c_i ≠ 0`, `d ≠ 0`);
* `card_badGrid_le`: Markov in counting form;
* `bias_broken_ge`: Lemma 1', a sum of `b` products `μ_t(c_{J_t}) ν_t(c, d)` with `J_t ≠ ∅` has real bias `≥ p^{-k b}`
  (`bias = Pr_c[Θ(c, ·) = 0]` and `Mil26E.lowcodsize`);
* `isFormOn_pull_piecewise`: the pull-back of a form on `J` at `(z_S, grid)` is a form on `J ∖ S`.

Deviation from the source argument: Lemma 1 is the inequality (not an exact formula) with `m = k+1` coordinates, and Lemma 1' has
the exponent `k b` (`lowcodsize` over all `k` coordinates) instead of `(k-l) b`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Surj

variable {W X : Type*} [AddCommGroup W] [AddCommGroup X] [Fintype W] [Fintype X]

open Classical in
/-- Averaging over the domain of a surjective homomorphism of finite groups is averaging over the target. -/
lemma expect_comp_surjective (Ψ : W →+ X) (hΨ : Function.Surjective Ψ) (φ : X → ℝ) :
    𝔼 w, φ (Ψ w) = 𝔼 x, φ x := by
  have hfib : ∀ x, ((univ.filter fun w => Ψ w = x).card : ℝ) * Fintype.card X = Fintype.card W :=
    fun x => by exact_mod_cast card_fiber_mul_card Ψ hΨ x
  have h1 : ∑ w, φ (Ψ w) = ∑ x, ((univ.filter fun w => Ψ w = x).card : ℝ) * φ x := by
    rw [← Finset.sum_fiberwise (univ : Finset W) Ψ (fun w => φ (Ψ w))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => φ x) (fun w hw => by rw [(Finset.mem_filter.1 hw).2])]
    simp
  have hW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, h1, Finset.card_univ, Finset.card_univ]
  rw [div_eq_div_iff hW.ne' hX.ne', Finset.sum_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hfib x
  calc ((univ.filter fun w => Ψ w = x).card : ℝ) * φ x * Fintype.card X
      = (((univ.filter fun w => Ψ w = x).card : ℝ) * Fintype.card X) * φ x := by ring
    _ = _ := by rw [this]; ring

end Surj

section Pull

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]
  [Module (ZMod p) H] [Fintype H]

/-- The point `∑_j d_j f_j` of `H` determined by coefficients `d` and vectors `f`. -/
def hHom (d : Fin s → ZMod p) : (Fin s → H) →+ H where
  toFun f := ∑ j, d j • f j
  map_zero' := by simp
  map_add' a b := by simp [smul_add, Finset.sum_add_distrib]

lemma hHom_surjective (d : Fin s → ZMod p) (hd : d ≠ 0) : Function.Surjective (hHom (H := H) d) := by
  intro x
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
  refine ⟨Pi.single j ((d j)⁻¹ • x), ?_⟩
  show ∑ j', d j' • (Pi.single j ((d j)⁻¹ • x) : Fin s → H) j' = x
  rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
  simp only [Pi.single_eq_same]
  rw [smul_inv_smul₀ (by simpa using hj)]

/-- The coefficient space `(F_p^s)^{[k]} × F_p^s` (for the coordinates `[k]` and `h`). -/
abbrev CSp (p s : ℕ) (ι : Type) := (ι → Fin s → ZMod p) × (Fin s → ZMod p)

/-- The grid point `(∑_j c_{ij} e_{ij})_i, ∑_j d_j f_j` determined by `(c, d)`. -/
def gridPair (e : ∀ i, Fin s → G i) (f : Fin s → H) (v : CSp p s ι) : (∀ i, G i) × H :=
  (ptHom (p := p) v.1 e, hHom v.2 f)

/-- The map `(e, f) ↦ (ptHom c e, hHom d f)`. -/
def gridHom (v : CSp p s ι) : ((∀ i, Fin s → G i) × (Fin s → H)) →+ (∀ i, G i) × H :=
  (ptHom (p := p) (G := G) v.1).prodMap (hHom v.2)

lemma gridHom_surjective (v : CSp p s ι) (h1 : ∀ i, v.1 i ≠ 0) (h2 : v.2 ≠ 0) :
    Function.Surjective (gridHom (G := G) (H := H) v) :=
  Function.Surjective.prodMap (ptHom_surjective v.1 h1) (hHom_surjective v.2 h2)

lemma gridHom_apply (v : CSp p s ι) (w : (∀ i, Fin s → G i) × (Fin s → H)) :
    gridHom (G := G) (H := H) v w = gridPair w.1 w.2 v := rfl

/-- Real part of the bias of the pulled-back form `v ↦ Y(grid v)`. -/
def pullRe (Y : Frm p G H) (e : ∀ i, Fin s → G i) (f : Fin s → H) : ℝ :=
  𝔼 v : CSp p s ι, (ep p (Y (gridPair e f v).1 (gridPair e f v).2)).re

/-- Real part of the bias of `Y`. -/
def biasRe (Y : Frm p G H) : ℝ := 𝔼 x : (∀ i, G i) × H, (ep p (Y x.1 x.2)).re

open Classical in
lemma expect_h_re_nonneg (Y : Frm p G H) (hY : ∀ y h h', Y y (h + h') = Y y h + Y y h') (y : ∀ i, G i) :
    0 ≤ 𝔼 h : H, (ep p (Y y h)).re := by
  rw [← Complex.re_expect]
  have := expect_ep_addMonoidHom (AddMonoidHom.mk' (Y y) (hY y))
  simp only [AddMonoidHom.mk'_apply] at this
  rw [this]
  split_ifs <;> simp

lemma biasRe_nonneg (Y : Frm p G H) (hY : ∀ y h h', Y y (h + h') = Y y h + Y y h') : 0 ≤ biasRe Y := by
  unfold biasRe
  rw [← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_nonneg fun y _ => expect_h_re_nonneg Y hY y

lemma card_good_div (m : ℕ) (q : ℝ) (hq : 1 ≤ q) : 1 - ((q - 1) ^ m / q ^ m) ≤ m / q := by
  have hq0 : 0 < q := by linarith
  have h1 : (q - 1) ^ m / q ^ m = (1 + (-1 / q)) ^ m := by
    rw [← div_pow]; congr 1; field_simp; ring
  have h2 := one_add_mul_le_pow (a := -1 / q) (by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    rw [neg_div]; linarith) m
  rw [h1]
  have : (m : ℝ) * (-1 / q) = -((m : ℝ) / q) := by ring
  linarith

lemma card_CSp : (Fintype.card (CSp p s ι) : ℝ) = ((p : ℝ) ^ s) ^ (Fintype.card ι + 1) := by
  simp [CSp, Fintype.card_prod, ZMod.card, pow_succ]

lemma card_good (p s : ℕ) [Fact p.Prime] :
    (((Lam0 p s ι ×ˢ nz p s).card : ℕ) : ℝ) = ((p : ℝ) ^ s - 1) ^ (Fintype.card ι + 1) := by
  rw [Finset.card_product, card_Lam0, card_nz]
  have : 1 ≤ p ^ s := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  push_cast [Nat.cast_sub this]
  ring

open Classical in
/-- **Lemma 1 (bias under random restriction)**: for a form `Y` (additive in `h`), the average over the grid `(e, f)`
of the real part of the bias of the pulled-back form is at most `bias Y + (k+1) p^{-s}`. -/
theorem pull_expect_le (Y : Frm p G H) (hY : ∀ y h h', Y y (h + h') = Y y h + Y y h') :
    𝔼 w : (∀ i, Fin s → G i) × (Fin s → H), pullRe Y w.1 w.2 ≤
      biasRe Y + ((Fintype.card ι : ℝ) + 1) / (p : ℝ) ^ s := by
  set B := biasRe Y with hB
  have hB0 : 0 ≤ B := biasRe_nonneg Y hY
  set Good : Finset (CSp p s ι) := Lam0 p s ι ×ˢ nz p s with hGood
  unfold pullRe
  rw [Finset.expect_comm]
  have key : ∀ v : CSp p s ι, 𝔼 w : (∀ i, Fin s → G i) × (Fin s → H),
      (ep p (Y (gridPair w.1 w.2 v).1 (gridPair w.1 w.2 v).2)).re ≤ if v ∈ Good then B else 1 := by
    intro v
    split_ifs with hv
    · have h1 : ∀ i, v.1 i ≠ 0 := mem_Lam0.1 (Finset.mem_product.1 hv).1
      have h2 : v.2 ≠ 0 := (by simpa [nz] using (Finset.mem_product.1 hv).2)
      have := expect_comp_surjective (gridHom (G := G) (H := H) v) (gridHom_surjective v h1 h2)
        (fun x => (ep p (Y x.1 x.2)).re)
      exact le_of_eq this
    · calc 𝔼 w : (∀ i, Fin s → G i) × (Fin s → H),
            (ep p (Y (gridPair w.1 w.2 v).1 (gridPair w.1 w.2 v).2)).re
          ≤ 𝔼 w : (∀ i, Fin s → G i) × (Fin s → H), (1 : ℝ) :=
            Finset.expect_le_expect fun w _ => by
              calc _ ≤ ‖ep p (Y (gridPair w.1 w.2 v).1 (gridPair w.1 w.2 v).2)‖ := Complex.re_le_norm _
                _ = 1 := norm_ep _ _
        _ = 1 := by simp
  have h2 : 𝔼 v : CSp p s ι, 𝔼 w : (∀ i, Fin s → G i) × (Fin s → H),
      (ep p (Y (gridPair w.1 w.2 v).1 (gridPair w.1 w.2 v).2)).re ≤ 𝔼 v : CSp p s ι, (if v ∈ Good then B else 1) :=
    Finset.expect_le_expect fun v _ => key v
  refine h2.trans ?_
  -- compute the right-hand side
  have hV : (0 : ℝ) < Fintype.card (CSp p s ι) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ v : CSp p s ι, (if v ∈ Good then B else 1) =
      Fintype.card (CSp p s ι) + (B - 1) * Good.card := by
    have : ∀ v : CSp p s ι, (if v ∈ Good then B else 1) = 1 + (if v ∈ Good then B - 1 else 0) :=
      fun v => by split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp
    ring
  rw [Finset.expect_eq_sum_div_card, hsum, Finset.card_univ]
  have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hgood := card_good (ι := ι) p s
  have hVc := card_CSp (p := p) (s := s) (ι := ι)
  have hbern := card_good_div (Fintype.card ι + 1) ((p : ℝ) ^ s) hq1
  push_cast at hbern
  set q : ℝ := (p : ℝ) ^ s with hq
  have hq0 : 0 < q := by linarith
  have hu : (q - 1) ^ (Fintype.card ι + 1) / q ^ (Fintype.card ι + 1) ≤ 1 :=
    (div_le_one (pow_pos hq0 _)).2 (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have hr : (q ^ (Fintype.card ι + 1) + (B - 1) * (q - 1) ^ (Fintype.card ι + 1)) / q ^ (Fintype.card ι + 1) =
      1 + (B - 1) * ((q - 1) ^ (Fintype.card ι + 1) / q ^ (Fintype.card ι + 1)) := by
    field_simp
  rw [hVc, hgood, hr]
  nlinarith [mul_nonneg hB0 (sub_nonneg.2 hu)]

open Classical in
/-- **Lemma 1'**: a sum of `b` broken products `μ_t(c_{J_t}) ν_t(c, d)` (`J_t ⊆ [k]` non-empty, `ν_t` additive in
`d`, the coordinate of `h`) has real bias at least `p^{-k b}` (`lowcodsize` with `k = |ι|` coordinates; the source argument has the
sharper `|[k] ∖ S|`). -/
theorem bias_broken_ge {τ : Type} [Fintype τ] (J : τ → Finset ι) (hJ : ∀ t, (J t).Nonempty)
    (μ : τ → (ι → Fin s → ZMod p) → ZMod p)
    (hμ : ∀ t, IsFormOn (G := fun _ : ι => Fin s → ZMod p) p (J t) (μ t))
    (ν : τ → (ι → Fin s → ZMod p) → (Fin s → ZMod p) → ZMod p)
    (hν : ∀ t c d d', ν t c (d + d') = ν t c d + ν t c d')
    (Θ : CSp p s ι → ZMod p) (hΘ : ∀ v, Θ v = ∑ t, μ t v.1 * ν t v.1 v.2) :
    ((p : ℝ) ^ (Fintype.card ι * Fintype.card τ))⁻¹ ≤ 𝔼 v : CSp p s ι, (ep p (Θ v)).re := by
  -- the mixed-linear map
  let e := Fintype.equivFin τ
  let β : MixedLinearMap p (fun _ : ι => Fin s → ZMod p) (Fintype.card τ) :=
    { supp := fun j => J (e.symm j)
      comp := fun j => μ (e.symm j)
      isFormOn := fun j => hμ (e.symm j) }
  have hβ : β.IsHomogeneous := fun j => hJ _
  have hlow := Mil26E.lowcodsize β hβ
  have hzero : ∀ c, c ∈ β.zeroSet ↔ ∀ t, μ t c = 0 := fun c => by
    constructor
    · intro h t
      have := h (e t)
      simpa [β] using this
    · intro h j
      exact h _
  -- inner bias
  have hinner : ∀ c : ι → Fin s → ZMod p,
      (if (∀ t, μ t c = 0) then (1 : ℝ) else 0) ≤ 𝔼 d : Fin s → ZMod p, (ep p (Θ (c, d))).re := by
    intro c
    rw [← Complex.re_expect]
    have hadd : ∀ d d', Θ (c, d + d') = Θ (c, d) + Θ (c, d') := by
      intro d d'
      simp only [hΘ, hν, mul_add, Finset.sum_add_distrib]
    have := expect_ep_addMonoidHom (AddMonoidHom.mk' (fun d => Θ (c, d)) (fun d d' => hadd d d'))
    simp only [AddMonoidHom.mk'_apply] at this
    rw [this]
    split_ifs with h1 h2 h2
    · simp
    · exfalso
      apply h2
      ext d
      simp [hΘ, h1]
    · simp
    · simp
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have hC : (0 : ℝ) < Fintype.card (ι → Fin s → ZMod p) := by exact_mod_cast Fintype.card_pos
  calc ((p : ℝ) ^ (Fintype.card ι * Fintype.card τ))⁻¹
      ≤ (((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ)) / Fintype.card (∀ _ : ι, Fin s → ZMod p) := by
        rw [le_div_iff₀ hC]; exact hlow
    _ = 𝔼 c : ι → Fin s → ZMod p, (if (∀ t, μ t c = 0) then (1 : ℝ) else 0) := by
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
        congr 1
        rw [Finset.sum_boole]
        congr 2
        ext c
        simp [hzero]
    _ ≤ _ := Finset.expect_le_expect fun c _ => hinner c

lemma hHom_add_left (d d' : Fin s → ZMod p) (f : Fin s → H) :
    hHom (d + d') f = hHom d f + hHom d' f := by
  show ∑ j, (d + d') j • f j = ∑ j, d j • f j + ∑ j, d' j • f j
  simp [add_smul, Finset.sum_add_distrib]

lemma pullRe_nonneg (Y : Frm p G H) (hY : ∀ y h h', Y y (h + h') = Y y h + Y y h')
    (e : ∀ i, Fin s → G i) (f : Fin s → H) : 0 ≤ pullRe Y e f := by
  unfold pullRe
  rw [← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_nonneg fun c _ => ?_
  have := expect_h_re_nonneg (G := fun _ : ι => Fin s → ZMod p) (H := Fin s → ZMod p) (p := p)
    (fun c d => Y (ptHom (p := p) c e) (hHom d f)) (fun c d d' => by
      show Y (ptHom c e) (hHom (d + d') f) = Y (ptHom c e) (hHom d f) + Y (ptHom c e) (hHom d' f)
      rw [hHom_add_left, hY]) c
  exact this

open Classical in
/-- **Markov in counting form**: the number of grids `(e, f)` whose pulled-back bias is `≥ τ` is at most
`τ⁻¹ (bias Y + (k+1) p^{-s})` times the number of grids. -/
theorem card_badGrid_le (Y : Frm p G H) (hY : ∀ y h h', Y y (h + h') = Y y h + Y y h') (τ : ℝ) :
    τ * ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => τ ≤ pullRe Y w.1 w.2).card : ℝ) ≤
      Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) *
        (biasRe Y + ((Fintype.card ι : ℝ) + 1) / (p : ℝ) ^ s) := by
  have h1 := pull_expect_le (s := s) Y hY
  have hW : (0 : ℝ) < Fintype.card ((∀ i, Fin s → G i) × (Fin s → H)) := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hW] at h1
  have h2 : τ * ((Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => τ ≤ pullRe Y w.1 w.2).card : ℝ) ≤
      ∑ w : (∀ i, Fin s → G i) × (Fin s → H), pullRe Y w.1 w.2 := by
    calc _ = ∑ w ∈ (Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => τ ≤ pullRe Y w.1 w.2), τ := by
          simp [mul_comm]
      _ ≤ ∑ w ∈ (Finset.univ.filter fun w : (∀ i, Fin s → G i) × (Fin s → H) => τ ≤ pullRe Y w.1 w.2),
            pullRe Y w.1 w.2 := Finset.sum_le_sum fun w hw => (Finset.mem_filter.1 hw).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => pullRe_nonneg Y hY w.1 w.2)
  calc _ ≤ _ := h2
    _ ≤ _ := h1
    _ = _ := by rw [mul_comm]

/-- `ptHom` changes only the coordinate `i` when one coefficient vector changes. -/
lemma ptHom_update (c : ι → Fin s → ZMod p) (e : ∀ i, Fin s → G i) (i : ι) (a : Fin s → ZMod p) :
    ptHom (p := p) (Function.update c i a) e = Function.update (ptHom (p := p) c e) i (∑ j, a j • e i j) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [ptHom_apply]
  · simp [ptHom_apply, Function.update_of_ne hk]

/-- The pull-back of a form `Q` on `J` along `c ↦ (z_S, ∑_j c_{ij} e_{ij})_{i ∉ S}` is a form on `J ∖ S`. -/
lemma isFormOn_pull_piecewise {Q : (∀ i, G i) → ZMod p} {J : Finset ι} (hQ : IsFormOn p J Q) (S : Finset ι)
    (z : ∀ i, G i) (e : ∀ i, Fin s → G i) :
    IsFormOn (G := fun _ : ι => Fin s → ZMod p) p (J \ S) (fun c => Q (S.piecewise z (ptHom (p := p) c e))) := by
  refine ⟨fun c c' hc => hQ.1 _ _ fun i hi => ?_, fun i hi c a b => ?_⟩
  · by_cases hiS : i ∈ S
    · simp [Finset.piecewise_eq_of_mem _ _ _ hiS]
    · have := hc i (Finset.mem_sdiff.2 ⟨hi, hiS⟩)
      simp [Finset.piecewise_eq_of_notMem _ _ _ hiS, ptHom_apply, this]
  · have hiJ := (Finset.mem_sdiff.1 hi).1
    have hiS := (Finset.mem_sdiff.1 hi).2
    simp only [ptHom_update, ← Finset.update_piecewise_of_notMem S z _ hiS]
    have : ∑ j, (a + b) j • e i j = ∑ j, a j • e i j + ∑ j, b j • e i j := by
      simp [add_smul, Finset.sum_add_distrib]
    rw [this]
    exact hQ.2 i hiJ _ _ _

end Pull

end RestrictedAPInverse.Mil26F
