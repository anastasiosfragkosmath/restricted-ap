module

public import RestrictedKAP.PIT.UH4Perm
public import RestrictedKAP.PIT.UH4Van
public import RestrictedKAP.PIT.Thm14S5Final

/-!
# States with moving terms at `d = 4` ([U, Definition 4.3]) — rows, lists, the canonical state

[U] = `halving_UH.tex`, [H] = `halving_general.tex`.  No `sorry`.

* `URow J φ T_h R`: a row with cap `R` for the list `𝔏 = (J, φ)` ([U, Definition 4.3] at `d = 4`):
  a box `K` (the row lives on `B_h = K ⊓ Y(𝔏)`, `codim(B_h ≤ Y(𝔏)) ≤ R`), fixed coefficients
  `(c, θ)` in the spaces of `𝔏` (`F_h = phi c θ ∈ (𝔏)_{[4]}`), the three moving terms
  `α2 ∈ U^{12} ⊗ U^{34}`, `α3 ∈ U^{13} ⊗ U^{24}`, `α4 ∈ U^{14} ⊗ U^{23}` (the types
  `{12, 34}`, `{13, 24}`, `{14, 23}`; the six single-pair types never occur and are omitted) with
  moving supports spanned by families of `R` forms, an error `E` which is a sum of
  `k₂ + k₃ + k₄` binary-binary products, and the relation `T_h = F_h + ∑ α + E` on `B_h`.
  `URow.cost = k₂ + k₃ + k₄` is `m_h`; `URow.Lv Z`: the moving terms of the types in `Z` vanish.
* `URow.exists_upd`, `URow.transfer`: a new row from an old one; the ledger for a row
  ([U, Corollary 6.2], "Ledger").
* `USt T 𝔏₀ L Z R`: a state — a list strong at `L` dominating `𝔏₀`, and rows of level `Z`, cap `R`.
  `USt.ofList`: **the canonical state of a list**: a label has a row iff a row exists, and its row
  has the least cost.  So a state is a function of its list, and the decoder of [U, Theorem 7.1]
  has to produce the lists only.
* `row_zero`: the row of level `∅` of the canonical table ([U, Theorem 7.1], "Level 0"): no
  error, the non-unary cut components are the moving terms.
* `exists_cut_forms`: linear forms cutting a subspace out of `Y`; `strong_anti`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S5 RestrictedKAP.PIT.Thm14.S5.Transfer

/-! ### Linear algebra -/

section LA

variable {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Linear forms cutting `K` out of `Y`: `codim(K ⊓ Y ≤ Y)` forms suffice. -/
theorem exists_cut_forms (Y K : Submodule F E) {R : ℕ} (h : cdim Y K ≤ R) :
    ∃ ℓ : Fin R → E →ₗ[F] F, ∀ x ∈ Y, (∀ k, ℓ k x = 0) → x ∈ K := by
  obtain ⟨C, hCY, hbot, hsup⟩ := exists_rel_compl (Z := K ⊓ Y) (𝒯 := Y) inf_le_right
  obtain ⟨π, h1, h2, h3⟩ := exists_proj_along hbot
  obtain ⟨Q, φ, -, hφ⟩ := exists_coords_sub (M := E) C
  have hfin : finrank F C ≤ R := by
    have e : C ⊔ (K ⊓ Y) = Y := le_antisymm (sup_le hCY inf_le_right) hsup
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq C (K ⊓ Y)
    rw [e, hbot, finrank_bot, add_zero] at h4
    have h5 := cdim_add Y K
    omega
  refine ⟨fun k => if hk : k.1 < finrank F C then φ ⟨k.1, hk⟩ ∘ₗ π else 0, fun x hx hz => ?_⟩
  obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 (hsup hx)
  have hπ : π (c + d) = c := by rw [map_add, h2 c hc, h3 d hd, add_zero]
  have hc0 : c = 0 := by
    refine (hφ c hc).trans (Finset.sum_eq_zero fun a _ => ?_)
    have := hz ⟨a.1, lt_of_lt_of_le a.2 hfin⟩
    simp only [dif_pos a.2, Fin.eta, LinearMap.comp_apply, hπ] at this
    rw [this, zero_smul]
  rw [hc0, zero_add]
  exact hd.1

theorem subset_span_pad {M : Type} [AddCommGroup M] [Module F M] {e R : ℕ} (he : e ≤ R)
    (f : Fin e → M) (j : Fin e) : f j ∈ Submodule.span F (Set.range (Init.pad R f)) :=
  Submodule.subset_span ⟨Fin.castLE he j, by simp [Init.pad]⟩

theorem span_le_span_pad {M : Type} [AddCommGroup M] [Module F M] {e R : ℕ} (he : e ≤ R)
    (f : Fin e → M) :
    Submodule.span F (Set.range f) ≤ Submodule.span F (Set.range (Init.pad R f)) :=
  Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact subset_span_pad he f j)

end LA

section PT

variable {F : Type} [Field F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- The product of a form on `A, B` and a form on `C, P`, as a coefficient tensor. -/
def pT (a : Bil F A B) (b : Bil F C P) : Ten F C P A B :=
  b.compr₂ ((LinearMap.id : F →ₗ[F] F).smulRight a)

theorem pT_val (a : Bil F A B) (b : Bil F C P) (c : C) (q : P) : pT a b c q = b c q • a := rfl

@[simp] theorem pT_apply (a : Bil F A B) (b : Bil F C P) (c : C) (q : P) (x : A) (y : B) :
    pT a b c q x y = a x y * b c q := by
  rw [pT_val]
  simp [mul_comm]

theorem sumPT_apply {ι : Type} [Fintype ι] (a : ι → Bil F A B) (b : ι → Bil F C P) (c : C)
    (q : P) (x : A) (y : B) : (∑ e, pT (a e) (b e)) c q x y = ∑ e, a e x y * b e c q := by
  simp [LinearMap.sum_apply]

theorem sumPT_mem {ι : Type} [Fintype ι] (a : ι → Bil F A B) (b : ι → Bil F C P)
    (S : Submodule F (Bil F A B)) (hS : ∀ e, a e ∈ S) (c : C) (q : P) :
    (∑ e, pT (a e) (b e)) c q ∈ S := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun e _ => by rw [pT_val]; exact Submodule.smul_mem _ _ (hS e)

theorem sumPT_tr_mem {ι : Type} [Fintype ι] (a : ι → Bil F A B) (b : ι → Bil F C P)
    (S : Submodule F (Bil F C P)) (hS : ∀ e, b e ∈ S) (x : A) (y : B) :
    tr (∑ e, pT (a e) (b e)) x y ∈ S := by
  have e : tr (∑ e, pT (a e) (b e)) x y = ∑ e, a e x y • b e := by
    ext c q
    simp [LinearMap.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (hS e)

theorem tr_zero_apply (x : A) (y : B) : tr (0 : Ten F C P A B) x y = 0 := by
  ext c q
  simp

end PT

/-! ### Rows -/

section Rows

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p}

theorem strong_anti {L L' : ℝ} (h : L' ≤ L) (hs : StrongList p L J φ) : StrongList p L' J φ := by
  refine ⟨hs.1, hs.2.1, fun I h2 hI W hW hpos => ?_⟩
  obtain ⟨c, hc, hk⟩ := hs.2.2 I h2 hI W hW hpos
  exact ⟨c, hc, fun k hk' => hk k (hk'.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))⟩

theorem cd4_toBox4 (Y : ∀ i : Fin 4, Submodule (ZMod p) (G i))
    (K : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) :
    cd4 (toBox4 Y) K = cdim (Y 0) K.s1 + cdim (Y 1) K.s2 + cdim (Y 2) K.s3 + cdim (Y 3) K.s4 :=
  rfl

/-- **A row with moving terms** ([U, Definition 4.3] at `d = 4`; see the file docstring). -/
structure URow (J : Fin m → Finset (Fin 4)) (φ : Fin m → (∀ i, G i) → ZMod p)
    (Th : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)) (R : ℕ) where
  K : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)
  c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)
  θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)
  α2 : Ten (ZMod p) (G 2) (G 3) (G 0) (G 1)
  α3 : Ten (ZMod p) (G 1) (G 3) (G 0) (G 2)
  α4 : Ten (ZMod p) (G 1) (G 2) (G 0) (G 3)
  u12 : Fin R → Bil (ZMod p) (G 0) (G 1)
  u34 : Fin R → Bil (ZMod p) (G 2) (G 3)
  u13 : Fin R → Bil (ZMod p) (G 0) (G 2)
  u24 : Fin R → Bil (ZMod p) (G 1) (G 3)
  u14 : Fin R → Bil (ZMod p) (G 0) (G 3)
  u23 : Fin R → Bil (ZMod p) (G 1) (G 2)
  E : G 0 → G 1 → G 2 → G 3 → ZMod p
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  hK : cd4 (toBox4 (yBox J φ)) K ≤ R
  hc : CoefL J φ c
  hθ : TernL J φ θ
  h2 : ∀ c q, α2 c q ∈ Submodule.span (ZMod p) (Set.range u12)
  h2' : ∀ a b, tr α2 a b ∈ Submodule.span (ZMod p) (Set.range u34)
  h3 : ∀ c q, α3 c q ∈ Submodule.span (ZMod p) (Set.range u13)
  h3' : ∀ a b, tr α3 a b ∈ Submodule.span (ZMod p) (Set.range u24)
  h4 : ∀ c q, α4 c q ∈ Submodule.span (ZMod p) (Set.range u14)
  h4' : ∀ a b, tr α4 a b ∈ Submodule.span (ZMod p) (Set.range u23)
  hE : BB E k2 k3 k4
  row : ∀ x1 ∈ yBox J φ 0, ∀ x2 ∈ yBox J φ 1, ∀ x3 ∈ yBox J φ 2, ∀ x4 ∈ yBox J φ 3,
    x1 ∈ K.s1 → x2 ∈ K.s2 → x3 ∈ K.s3 → x4 ∈ K.s4 →
      Th x1 x2 x3 x4 = phi c θ x1 x2 x3 x4 +
        (α2 x3 x4 x1 x2 + α3 x2 x4 x1 x3 + α4 x2 x3 x1 x4) + E x1 x2 x3 x4

variable {Th : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)} {R R' : ℕ}

/-- The cost `m_h` of a row: the number of the error products. -/
def URow.cost (r : URow J φ Th R) : ℕ := r.k2 + r.k3 + r.k4

/-- The level of a row: the moving terms of the types in `Z` vanish
(`0`: `{12, 34}`, `1`: `{13, 24}`, `2`: `{14, 23}`). -/
def URow.Lv (r : URow J φ Th R) (Z : Finset (Fin 3)) : Prop :=
  (0 ∈ Z → r.α2 = 0) ∧ (1 ∈ Z → r.α3 = 0) ∧ (2 ∈ Z → r.α4 = 0)

/-- The moving supports of a row lie in the binary spaces of a list. -/
def URow.SupIn (r : URow J φ Th R) (J' : Fin m' → Finset (Fin 4))
    (φ' : Fin m' → (∀ i, G i) → ZMod p) : Prop :=
  Submodule.span (ZMod p) (Set.range r.u12) ≤ qS J' φ' 0 1 ∧
  Submodule.span (ZMod p) (Set.range r.u34) ≤ qS J' φ' 2 3 ∧
  Submodule.span (ZMod p) (Set.range r.u13) ≤ qS J' φ' 0 2 ∧
  Submodule.span (ZMod p) (Set.range r.u24) ≤ qS J' φ' 1 3 ∧
  Submodule.span (ZMod p) (Set.range r.u14) ≤ qS J' φ' 0 3 ∧
  Submodule.span (ZMod p) (Set.range r.u23) ≤ qS J' φ' 1 2

/-- The moving supports of a row lie in the binary spaces of a fixed list modulo the forms
vanishing on its box. -/
def URow.SupV (r : URow J φ Th R) (Φ' : Fixed4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) : Prop :=
  Submodule.span (ZMod p) (Set.range r.u12) ≤ Φ'.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2 ∧
  Submodule.span (ZMod p) (Set.range r.u34) ≤ Φ'.𝒬34 ⊔ van Φ'.Y.s3 Φ'.Y.s4 ∧
  Submodule.span (ZMod p) (Set.range r.u13) ≤ Φ'.𝒬13 ⊔ van Φ'.Y.s1 Φ'.Y.s3 ∧
  Submodule.span (ZMod p) (Set.range r.u24) ≤ Φ'.𝒬24 ⊔ van Φ'.Y.s2 Φ'.Y.s4 ∧
  Submodule.span (ZMod p) (Set.range r.u14) ≤ Φ'.𝒬14 ⊔ van Φ'.Y.s1 Φ'.Y.s4 ∧
  Submodule.span (ZMod p) (Set.range r.u23) ≤ Φ'.𝒬23 ⊔ van Φ'.Y.s2 Φ'.Y.s3

/-- The supports of the forms spanning the moving supports of a row. -/
def rowJ (R : ℕ) : Fin 6 × Fin R → Finset (Fin 4) := fun q =>
  match q.1 with
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {0, 2}
  | 3 => {1, 3}
  | 4 => {0, 3}
  | 5 => {1, 2}

/-- The forms spanning the moving supports of a row, as functions of the point. -/
def rowφ (r : URow J φ Th R) : Fin 6 × Fin R → (∀ i, G i) → ZMod p := fun q =>
  match q.1 with
  | 0 => bilF 0 1 (r.u12 q.2)
  | 1 => bilF 2 3 (r.u34 q.2)
  | 2 => bilF 0 2 (r.u13 q.2)
  | 3 => bilF 1 3 (r.u24 q.2)
  | 4 => bilF 0 3 (r.u14 q.2)
  | 5 => bilF 1 2 (r.u23 q.2)

theorem rowφ_proper (r : URow J φ Th R) (q : Fin 6 × Fin R) :
    (rowJ R q).Nonempty ∧ (rowJ R q)ᶜ.Nonempty ∧ IsFormOn p (rowJ R q) (rowφ r q) := by
  obtain ⟨t, e⟩ := q
  fin_cases t
  · exact ⟨(by decide : ({0, 1} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 1} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 0) (b := 1) (by decide) _⟩
  · exact ⟨(by decide : ({2, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({2, 3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 2) (b := 3) (by decide) _⟩
  · exact ⟨(by decide : ({0, 2} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 2} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 0) (b := 2) (by decide) _⟩
  · exact ⟨(by decide : ({1, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({1, 3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 1) (b := 3) (by decide) _⟩
  · exact ⟨(by decide : ({0, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 0) (b := 3) (by decide) _⟩
  · exact ⟨(by decide : ({1, 2} : Finset (Fin 4)).Nonempty),
      (by decide : ({1, 2} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_bilF (a := 1) (b := 2) (by decide) _⟩

theorem rowJ_proper (R : ℕ) (q : Fin 6 × Fin R) :
    (rowJ R q).Nonempty ∧ (rowJ R q)ᶜ.Nonempty := by
  obtain ⟨t, e⟩ := q
  fin_cases t
  · exact ⟨(by decide : ({0, 1} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 1} : Finset (Fin 4))ᶜ.Nonempty)⟩
  · exact ⟨(by decide : ({2, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({2, 3} : Finset (Fin 4))ᶜ.Nonempty)⟩
  · exact ⟨(by decide : ({0, 2} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 2} : Finset (Fin 4))ᶜ.Nonempty)⟩
  · exact ⟨(by decide : ({1, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({1, 3} : Finset (Fin 4))ᶜ.Nonempty)⟩
  · exact ⟨(by decide : ({0, 3} : Finset (Fin 4)).Nonempty),
      (by decide : ({0, 3} : Finset (Fin 4))ᶜ.Nonempty)⟩
  · exact ⟨(by decide : ({1, 2} : Finset (Fin 4)).Nonempty),
      (by decide : ({1, 2} : Finset (Fin 4))ᶜ.Nonempty)⟩

theorem zero_proper (R : ℕ) (q : Fin 6 × Fin R) :
    (rowJ R q).Nonempty ∧ (rowJ R q)ᶜ.Nonempty ∧
      IsFormOn p (rowJ R q) (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨(rowJ_proper R q).1, (rowJ_proper R q).2, isFormOn_zero' _⟩

theorem rowJ_card (R : ℕ) (q : Fin 6 × Fin R) : (rowJ R q).card = 2 := by
  obtain ⟨t, e⟩ := q
  fin_cases t <;> rfl

/-- A new row from an old one: new box, coefficients and error; each moving term is kept or
deleted; the cap may grow. -/
theorem URow.exists_upd (r : URow J φ Th R) (hR : R ≤ R')
    (K' : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (hK' : cd4 (toBox4 (yBox J' φ')) K' ≤ R')
    (c' : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (hc' : CoefL J' φ' c')
    (θ' : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (hθ' : TernL J' φ' θ')
    (α2' : Ten (ZMod p) (G 2) (G 3) (G 0) (G 1)) (α3' : Ten (ZMod p) (G 1) (G 3) (G 0) (G 2))
    (α4' : Ten (ZMod p) (G 1) (G 2) (G 0) (G 3))
    (h2 : α2' = r.α2 ∨ α2' = 0) (h3 : α3' = r.α3 ∨ α3' = 0) (h4 : α4' = r.α4 ∨ α4' = 0)
    (E' : G 0 → G 1 → G 2 → G 3 → ZMod p) (k2' k3' k4' : ℕ) (hE' : BB E' k2' k3' k4')
    (hrow : ∀ x1 ∈ yBox J' φ' 0, ∀ x2 ∈ yBox J' φ' 1, ∀ x3 ∈ yBox J' φ' 2, ∀ x4 ∈ yBox J' φ' 3,
      x1 ∈ K'.s1 → x2 ∈ K'.s2 → x3 ∈ K'.s3 → x4 ∈ K'.s4 →
        Th x1 x2 x3 x4 = phi c' θ' x1 x2 x3 x4 +
          (α2' x3 x4 x1 x2 + α3' x2 x4 x1 x3 + α4' x2 x3 x1 x4) + E' x1 x2 x3 x4) :
    ∃ r' : URow J' φ' Th R', r'.α2 = α2' ∧ r'.α3 = α3' ∧ r'.α4 = α4' ∧
      r'.cost = k2' + k3' + k4' := by
  refine ⟨{ K := K', c := c', θ := θ', α2 := α2', α3 := α3', α4 := α4'
            u12 := Init.pad R' r.u12, u34 := Init.pad R' r.u34, u13 := Init.pad R' r.u13
            u24 := Init.pad R' r.u24, u14 := Init.pad R' r.u14, u23 := Init.pad R' r.u23
            E := E', k2 := k2', k3 := k3', k4 := k4', hK := hK', hc := hc', hθ := hθ'
            h2 := ?_, h2' := ?_, h3 := ?_, h3' := ?_, h4 := ?_, h4' := ?_
            hE := hE', row := hrow }, rfl, rfl, rfl, rfl⟩
  · intro c q
    rcases h2 with rfl | rfl
    · exact span_le_span_pad hR _ (r.h2 c q)
    · simp
  · intro a b
    rcases h2 with rfl | rfl
    · exact span_le_span_pad hR _ (r.h2' a b)
    · rw [tr_zero_apply]; exact Submodule.zero_mem _
  · intro c q
    rcases h3 with rfl | rfl
    · exact span_le_span_pad hR _ (r.h3 c q)
    · simp
  · intro a b
    rcases h3 with rfl | rfl
    · exact span_le_span_pad hR _ (r.h3' a b)
    · rw [tr_zero_apply]; exact Submodule.zero_mem _
  · intro c q
    rcases h4 with rfl | rfl
    · exact span_le_span_pad hR _ (r.h4 c q)
    · simp
  · intro a b
    rcases h4 with rfl | rfl
    · exact span_le_span_pad hR _ (r.h4' a b)
    · rw [tr_zero_apply]; exact Submodule.zero_mem _

/-- **The ledger for a row** ([U, Corollary 6.2]): a row for a list is a row for a dominating
list, with the same box, moving terms, error and cost. -/
theorem URow.transfer (hP : ProperFactors p J φ) (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens J φ) (gens J' φ')) (r : URow J φ Th R) :
    ∃ r' : URow J' φ' Th R, r'.cost = r.cost ∧ ∀ Z, r.Lv Z → r'.Lv Z := by
  obtain ⟨c', θ', hc', hθ', he⟩ := transfer_coef hP hP' hG r.hc r.hθ
  have hY := Transfer.yBox_le_of_genLE hP hP' hG
  refine ⟨{ K := r.K, c := c', θ := θ', α2 := r.α2, α3 := r.α3, α4 := r.α4
            u12 := r.u12, u34 := r.u34, u13 := r.u13, u24 := r.u24, u14 := r.u14, u23 := r.u23
            E := r.E, k2 := r.k2, k3 := r.k3, k4 := r.k4, hK := ?_, hc := hc', hθ := hθ'
            h2 := r.h2, h2' := r.h2', h3 := r.h3, h3' := r.h3', h4 := r.h4, h4' := r.h4'
            hE := r.hE, row := ?_ }, rfl, fun Z h => h⟩
  · have h0 := r.hK
    rw [cd4_toBox4] at h0 ⊢
    have a1 := cdim_mono_left (hY 0) r.K.s1
    have a2 := cdim_mono_left (hY 1) r.K.s2
    have a3 := cdim_mono_left (hY 2) r.K.s3
    have a4 := cdim_mono_left (hY 3) r.K.s4
    omega
  · intro x1 h1 x2 h2 x3 h3 x4 h4 k1 k2 k3 k4
    rw [r.row x1 (hY 0 h1) x2 (hY 1 h2) x3 (hY 2 h3) x4 (hY 3 h4) k1 k2 k3 k4,
      he x1 h1 x2 h2 x3 h3 x4 h4]

theorem exists_min_row {Z : Finset (Fin 3)} (h : ∃ r : URow J φ Th R, r.Lv Z) :
    ∃ r : URow J φ Th R, r.Lv Z ∧ ∀ r' : URow J φ Th R, r'.Lv Z → r.cost ≤ r'.cost := by
  classical
  have hex : ∃ n : ℕ, ∃ r : URow J φ Th R, r.Lv Z ∧ r.cost = n := by
    obtain ⟨r, hr⟩ := h
    exact ⟨_, r, hr, rfl⟩
  obtain ⟨r, h1, h2⟩ := Nat.find_spec hex
  exact ⟨r, h1, fun r' h' => by rw [h2]; exact Nat.find_min' hex ⟨r', h', rfl⟩⟩

end Rows

/-! ### States -/

section States

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {T : Λ → (∀ i, G i) → ZMod p}

/-- **A state** ([U, Definition 4.3] at `d = 4`): a list strong at `L` dominating `𝔏₀`, and rows
of level `Z` with cap `R`. -/
structure USt (T : Λ → (∀ i, G i) → ZMod p) (J₀ : Fin m₀ → Finset (Fin 4))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (L : ℝ) (Z : Finset (Fin 3)) (R : ℕ) where
  m : ℕ
  J : Fin m → Finset (Fin 4)
  φ : Fin m → (∀ i, G i) → ZMod p
  hs : StrongList p L J φ
  hle : GenLE p (gens J₀ φ₀) (gens J φ)
  has : Λ → Prop
  row : ∀ h, has h → URow J φ (tenOf (T h)) R
  hZ : ∀ h hh, (row h hh).Lv Z

variable {L : ℝ} {Z : Finset (Fin 3)} {R : ℕ}

open Classical in
/-- The cost of the row of a label (`0` if there is no row). -/
def USt.cost (S : USt T J₀ φ₀ L Z R) (h : Λ) : ℕ :=
  if hh : S.has h then (S.row h hh).cost else 0

theorem USt.cost_eq (S : USt T J₀ φ₀ L Z R) {h : Λ} (hh : S.has h) :
    S.cost h = (S.row h hh).cost := by
  unfold USt.cost
  rw [dif_pos hh]

open Classical in
/-- The forms spanning the moving supports of the row of a label (`0` if there is no row). -/
def USt.fφ (S : USt T J₀ φ₀ L Z R) (h : Λ) : Fin 6 × Fin R → (∀ i, G i) → ZMod p :=
  if hh : S.has h then rowφ (S.row h hh) else fun _ _ => 0

theorem USt.fφ_eq (S : USt T J₀ φ₀ L Z R) {h : Λ} (hh : S.has h) :
    S.fφ h = rowφ (S.row h hh) := by
  unfold USt.fφ
  rw [dif_pos hh]

theorem USt.fφ_proper (S : USt T J₀ φ₀ L Z R) (h : Λ) (q : Fin 6 × Fin R) :
    (rowJ R q).Nonempty ∧ (rowJ R q)ᶜ.Nonempty ∧ IsFormOn p (rowJ R q) (S.fφ h q) := by
  classical
  by_cases hh : S.has h
  · rw [S.fφ_eq hh]
    exact rowφ_proper _ q
  · unfold USt.fφ
    rw [dif_neg hh]
    exact zero_proper R q

variable {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}

/-- **The canonical state of a list**: a label has a row iff a row of level `Z` with cap `R`
exists, and its row has the least cost. -/
def USt.ofList (hs : StrongList p L J φ) (hle : GenLE p (gens J₀ φ₀) (gens J φ))
    (Z : Finset (Fin 3)) (R : ℕ) : USt T J₀ φ₀ L Z R where
  m := m
  J := J
  φ := φ
  hs := hs
  hle := hle
  has := fun h => ∃ r : URow J φ (tenOf (T h)) R, r.Lv Z
  row := fun h hh => Classical.choose (exists_min_row hh)
  hZ := fun h hh => (Classical.choose_spec (exists_min_row hh)).1

theorem USt.ofList_cost_le (hs : StrongList p L J φ) (hle : GenLE p (gens J₀ φ₀) (gens J φ))
    {h : Λ} (r : URow J φ (tenOf (T h)) R) (hr : r.Lv Z) :
    (USt.ofList (T := T) hs hle Z R).has h ∧
      (USt.ofList (T := T) hs hle Z R).cost h ≤ r.cost := by
  have hh : (USt.ofList (T := T) hs hle Z R).has h := ⟨r, hr⟩
  refine ⟨hh, ?_⟩
  rw [USt.cost_eq _ hh]
  exact (Classical.choose_spec (exists_min_row hh)).2 r hr

/-! ### Level 0 -/

theorem BB.zero {F : Type} [Field F] {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1]
    [AddCommGroup X2] [Module F X2] [AddCommGroup X3] [Module F X3] [AddCommGroup X4]
    [Module F X4] : BB (fun (_ : X1) (_ : X2) (_ : X3) (_ : X4) => (0 : F)) 0 0 0 :=
  ⟨Empty, Empty, Empty, inferInstance, inferInstance, inferInstance, fun e => e.elim,
    fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim,
    by simp, by simp, by simp, fun x1 x2 x3 x4 => by simp⟩

/-- **The row of level `∅` of the canonical table** ([U, Theorem 7.1], "Level 0"): the error is
`0` and the three non-unary cut components are the moving terms. -/
theorem row_zero (hT : IsTensorPencil p T) {R₀ : ℕ} (𝔗 : Tab4 J₀ φ₀ T R₀) (h : Λ)
    (hh : 𝔗.has h) : ∃ r : URow J₀ φ₀ (tenOf (T h)) R₀, r.cost = 0 := by
  have hc := (𝔗.row h hh).hcount
  rw [Fin.sum_univ_four] at hc
  refine ⟨{ K := toBox4 (𝔗.row h hh).K
            c := ⟨(𝔗.row h hh).τ2, (𝔗.row h hh).τ3, (𝔗.row h hh).τ4, (𝔗.row h hh).σ23,
              (𝔗.row h hh).σ24, (𝔗.row h hh).σ34⟩
            θ := ⟨(𝔗.row h hh).θ1, (𝔗.row h hh).θ2, (𝔗.row h hh).θ3, (𝔗.row h hh).θ4⟩
            α2 := ∑ e, pT ((𝔗.row h hh).A2 e) ((𝔗.row h hh).B2 e)
            α3 := ∑ e, pT ((𝔗.row h hh).A3 e) ((𝔗.row h hh).B3 e)
            α4 := ∑ e, pT ((𝔗.row h hh).A4 e) ((𝔗.row h hh).B4 e)
            u12 := Init.pad R₀ (𝔗.row h hh).A2, u34 := Init.pad R₀ (𝔗.row h hh).B2
            u13 := Init.pad R₀ (𝔗.row h hh).A3, u24 := Init.pad R₀ (𝔗.row h hh).B3
            u14 := Init.pad R₀ (𝔗.row h hh).A4, u23 := Init.pad R₀ (𝔗.row h hh).B4
            E := fun _ _ _ _ => 0, k2 := 0, k3 := 0, k4 := 0
            hK := ?_
            hc := ⟨(𝔗.row h hh).hτ2, (𝔗.row h hh).hτ3, (𝔗.row h hh).hτ4, (𝔗.row h hh).hσ23,
              (𝔗.row h hh).hσ24, (𝔗.row h hh).hσ34⟩
            hθ := ⟨(𝔗.row h hh).hθ1, (𝔗.row h hh).hθ2, (𝔗.row h hh).hθ3, (𝔗.row h hh).hθ4⟩
            h2 := sumPT_mem _ _ _ (subset_span_pad (by omega) _)
            h2' := sumPT_tr_mem _ _ _ (subset_span_pad (by omega) _)
            h3 := sumPT_mem _ _ _ (subset_span_pad (by omega) _)
            h3' := sumPT_tr_mem _ _ _ (subset_span_pad (by omega) _)
            h4 := sumPT_mem _ _ _ (subset_span_pad (by omega) _)
            h4' := sumPT_tr_mem _ _ _ (subset_span_pad (by omega) _)
            hE := BB.zero, row := ?_ }, rfl⟩
  · rw [cd4_toBox4]
    have h0 := Three.cdim_le_quot (yBox J₀ φ₀ 0) ((𝔗.row h hh).K 0)
    have h1 := Three.cdim_le_quot (yBox J₀ φ₀ 1) ((𝔗.row h hh).K 1)
    have h2 := Three.cdim_le_quot (yBox J₀ φ₀ 2) ((𝔗.row h hh).K 2)
    have h3 := Three.cdim_le_quot (yBox J₀ φ₀ 3) ((𝔗.row h hh).K 3)
    show cdim (yBox J₀ φ₀ 0) ((𝔗.row h hh).K 0) + cdim (yBox J₀ φ₀ 1) ((𝔗.row h hh).K 1) +
      cdim (yBox J₀ φ₀ 2) ((𝔗.row h hh).K 2) + cdim (yBox J₀ φ₀ 3) ((𝔗.row h hh).K 3) ≤ R₀
    omega
  · intro x1 h1 x2 h2 x3 h3 x4 h4 k1 k2 k3 k4
    rw [tenOf_apply (hT.2 h)]
    have hs' := (𝔗.row h hh).hsum (vec4 x1 x2 x3 x4) (fun i => by
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4)
    have hA : ∑ s, (𝔗.row h hh).A s (vec4 x1 x2 x3 x4) = 0 :=
      Finset.sum_eq_zero (fun s _ => (𝔗.row h hh).hvan s _ (by
        fin_cases s
        · exact k1
        · exact k2
        · exact k3
        · exact k4))
    rw [hA] at hs'
    simp only [vec4_0, vec4_1, vec4_2, vec4_3] at hs'
    rw [hs']
    simp only [phi, sumPT_apply]
    ring

end States

end RestrictedKAP.PIT.Thm14.UH4
