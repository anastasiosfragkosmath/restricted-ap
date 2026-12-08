module

public import RestrictedAPInverse.Mil26F.Phase2LemmaG
public import RestrictedAPInverse.Mil26E.ARankPRank
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# [Mil26] Phase 2 (`changecategorystep`), Lemma G: the rank input

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419); the
use of `arankprank`.

`rankInput_of_spec` discharges `RankInput ρ L` of `Phase2LemmaG` from `Mil26E.arankprank_specialize`: a form
`Y(y_{S^c}, h)` of bias `≥ p^{-a_S}` is the form `α(z) = Y(y(z), z_none)` on `Option ↥Sᶜ` (arity `k - |S| + 1`), of the
same bias (`bias_alphaOf_re`), so `arankprank_specialize (k - |S|)` gives `α = ∑ β_t γ_t` with `none ∉ I_t`, and this is a
`Decomp` valid at `A = S` (`decompOf_valid`).

The constants are the sums over the arities `≤ k` (`exists_arpSpec_common`); this is legitimate because the statement
`ARPSpec` carries the hypothesis `1 ≤ log (2/c)` , which holds at every use.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Spec

/-- The statement of `Mil26E.arankprank_specialize j` with its constants named and with the extra hypothesis
`1 ≤ log (2/c)` (which makes the statement monotone in the constants). -/
def ARPSpec (j : ℕ) (C A : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ], Fintype.card κ = j + 1 → ∀ (s0 : κ)
    (G : κ → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α → ∀ c : ℝ, 0 < c → 1 ≤ Real.log (2 / c) →
      c ≤ (bias p α).re →
      ∃ r : ℕ, (r : ℝ) ≤ C * Real.log (2 / c) ^ A ∧
        ∃ (I : Fin r → Finset κ) (β γ : Fin r → (∀ i, G i) → ZMod p),
          (∀ t, (I t).Nonempty ∧ s0 ∉ I t ∧ IsFormOn p (I t) (β t) ∧ IsFormOn p (I t)ᶜ (γ t)) ∧
          ∀ x, α x = ∑ t, β t x * γ t x

lemma exists_arpSpec (j : ℕ) : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ARPSpec j C A := by
  obtain ⟨C, A, hC, hA, h⟩ := Mil26E.arankprank_specialize j
  exact ⟨C, A, hC, hA, fun p _ κ _ _ hκ s0 G _ _ _ α hα c hc _ hcb => h p hκ s0 G α hα c hc hcb⟩

lemma ARPSpec.mono {j : ℕ} {C A C' A' : ℝ} (h : ARPSpec j C A) (hC : C ≤ C') (hC' : 0 ≤ C') (hA : A ≤ A') :
    ARPSpec j C' A' := by
  intro p _ κ _ _ hκ s0 G _ _ _ α hα c hc hlog hcb
  obtain ⟨r, hr, rest⟩ := h p hκ s0 G α hα c hc hlog hcb
  refine ⟨r, hr.trans ?_, rest⟩
  have h1 : Real.log (2 / c) ^ A ≤ Real.log (2 / c) ^ A' := Real.rpow_le_rpow_of_exponent_le hlog hA
  have h0 : 0 ≤ Real.log (2 / c) ^ A := Real.rpow_nonneg (by linarith) _
  calc C * Real.log (2 / c) ^ A ≤ C' * Real.log (2 / c) ^ A := mul_le_mul_of_nonneg_right hC h0
    _ ≤ C' * Real.log (2 / c) ^ A' := mul_le_mul_of_nonneg_left h1 hC'

/-- Common constants for the arities `0, …, k` (sum of the constants, sum of the exponents). -/
lemma exists_arpSpec_common (k : ℕ) : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ j, j ≤ k → ARPSpec j C A := by
  choose C A hC hA h using exists_arpSpec
  refine ⟨∑ j ∈ Finset.range (k + 1), C j, ∑ j ∈ Finset.range (k + 1), A j,
    Finset.sum_pos (fun j _ => hC j) ⟨0, by simp⟩, Finset.sum_pos (fun j _ => hA j) ⟨0, by simp⟩, ?_⟩
  intro j hj
  have hjm : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  exact (h j).mono (Finset.single_le_sum (fun i _ => (hC i).le) hjm)
    (Finset.sum_nonneg fun i _ => (hC i).le) (Finset.single_le_sum (fun i _ => (hA i).le) hjm)

end Spec

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

/-- The coordinates outside `S`. -/
abbrev OutIdx (S : Finset ι) : Type := {i // i ∈ (Sᶜ : Finset ι)}

/-- The spaces of the coordinates outside `S`. -/
abbrev GOut (G : ι → Type) (S : Finset ι) : OutIdx S → Type := fun i => G i.1

/-- The point `(y|_{S^c}, h)` of the product over `Option (OutIdx S)`. -/
def zOf (S : Finset ι) (y : ∀ i, G i) (h : H) : ∀ o, ExtSp (GOut G S) H o :=
  extPt (G := GOut G S) (fun i => y i.1) h

/-- A point of `G_{[k]}` extending a point over `Option (OutIdx S)` by `0` on `S`. -/
def yOf (S : Finset ι) (z : ∀ o, ExtSp (GOut G S) H o) : ∀ i, G i :=
  fun i => if hi : i ∈ Sᶜ then z (some ⟨i, hi⟩) else 0

lemma yOf_zOf {S : Finset ι} (y : ∀ i, G i) (h : H) {i : ι} (hi : i ∈ Sᶜ) : yOf S (zOf S y h) i = y i := by
  simp [yOf, zOf, hi]

lemma zOf_yOf (S : Finset ι) (z : ∀ o, ExtSp (GOut G S) H o) : zOf S (yOf S z) (z none) = z := by
  funext o
  cases o with
  | none => rfl
  | some i => simp [zOf, yOf]

lemma zOf_update (S : Finset ι) (y : ∀ i, G i) (h : H) (j : OutIdx S) (c : G j.1) :
    zOf S (Function.update y j.1 c) h = Function.update (zOf S y h) (some j) c := by
  funext o
  cases o with
  | none => simp [zOf]
  | some i =>
    by_cases hij : i = j
    · subst hij; simp [zOf]
    · have : i.1 ≠ j.1 := fun h' => hij (Subtype.ext h')
      simp [zOf, Function.update_of_ne this, Function.update_of_ne (fun h' => hij (Option.some.inj h'))]

lemma yOf_update_some (S : Finset ι) (z : ∀ o, ExtSp (GOut G S) H o) (j : OutIdx S) (c : G j.1) :
    yOf S (Function.update z (some j) c) = Function.update (yOf S z) j.1 c := by
  funext i
  by_cases hij : i = j.1
  · subst hij
    simp [yOf, j.2]
  · by_cases hi : i ∈ Sᶜ
    · have : (some ⟨i, hi⟩ : Option (OutIdx S)) ≠ some j := fun h' =>
        hij (congrArg Subtype.val (Option.some.inj h'))
      simp [yOf, hi, Function.update_of_ne this, Function.update_of_ne hij]
    · simp [yOf, hi, Function.update_of_ne hij]

lemma yOf_update_none (S : Finset ι) (z : ∀ o, ExtSp (GOut G S) H o) (c : H) :
    yOf S (Function.update z none c) = yOf S z := by
  funext i
  simp [yOf]

/-- The form `α(z) = Y(y(z), z_{k+1})` of the proof of `RankInput`. -/
def alphaOf (S : Finset ι) (Y : Frm p G H) (z : ∀ o, ExtSp (GOut G S) H o) : ZMod p := Y (yOf S z) (z none)

lemma alphaOf_zOf {S : Finset ι} {Y : Frm p G H} (hY : IsFormOnD p Sᶜ Y) (y : ∀ i, G i) (h : H) :
    alphaOf S Y (zOf S y h) = Y y h := by
  unfold alphaOf
  have : (zOf S y h) none = h := rfl
  rw [this]
  exact hY.1 _ _ (fun i hi => yOf_zOf y h hi) h

lemma isFormOn_alphaOf {S : Finset ι} {Y : Frm p G H} (hY : IsFormOnD p Sᶜ Y) :
    IsFormOn p Finset.univ (alphaOf S Y) := by
  refine ⟨fun x y hxy => ?_, fun o _ z a b => ?_⟩
  · have : x = y := funext fun o => hxy o (Finset.mem_univ o)
    rw [this]
  · cases o with
    | none =>
      unfold alphaOf
      simp only [yOf_update_none, Function.update_self]
      exact hY.2.2 _ _ _
    | some j =>
      unfold alphaOf
      have hn : ∀ c : G j.1, (Function.update z (some j) c) none = z none := fun c =>
        Function.update_of_ne (Option.some_ne_none j).symm _ _
      simp only [yOf_update_some, hn]
      exact hY.2.1 j.1 j.2 _ a b _

/-- The coordinate projection as a homomorphism. -/
def psiHom (S : Finset ι) : ((∀ i, G i) × H) →+ (∀ o, ExtSp (GOut G S) H o) where
  toFun x := zOf S x.1 x.2
  map_zero' := by
    funext o
    cases o <;> rfl
  map_add' x y := by
    funext o
    cases o <;> rfl

lemma psiHom_surjective (S : Finset ι) : Function.Surjective (psiHom (G := G) (H := H) S) :=
  fun z => ⟨(yOf S z, z none), zOf_yOf S z⟩

lemma bias_alphaOf_re {S : Finset ι} {Y : Frm p G H} (hY : IsFormOnD p Sᶜ Y) :
    (bias p (alphaOf S Y)).re = biasRe Y := by
  unfold bias biasRe
  rw [Complex.re_expect]
  rw [← expect_comp_surjective (psiHom (G := G) (H := H) S) (psiHom_surjective S)
    (fun z => (ep p (alphaOf S Y z)).re)]
  refine Finset.expect_congr rfl fun x _ => ?_
  show (ep p (alphaOf S Y (zOf S x.1 x.2))).re = _
  rw [alphaOf_zOf hY]

/-- The image in `ι` of the non-`none` part of `I`. -/
def jOf {S : Finset ι} (I : Finset (Option (OutIdx S))) : Finset ι :=
  (Finset.eraseNone I).map (Function.Embedding.subtype _)

lemma mem_jOf {S : Finset ι} {I : Finset (Option (OutIdx S))} {i : ι} :
    i ∈ jOf I ↔ ∃ j : OutIdx S, some j ∈ I ∧ j.1 = i := by
  simp [jOf, Finset.mem_eraseNone]

lemma zOf_update_none (S : Finset ι) (y : ∀ i, G i) (h h' : H) :
    zOf S y h' = Function.update (zOf S y h) none h' :=
  extPt_update_none (G := GOut G S) (fun i => y i.1) h h'

lemma term_forms {S : Finset ι} {I : Finset (Option (OutIdx S))} (hI : (none : Option (OutIdx S)) ∉ I)
    {β γ : (∀ o, ExtSp (GOut G S) H o) → ZMod p} (hβ : IsFormOn p I β) (hγ : IsFormOn p Iᶜ γ) :
    IsFormOn p (jOf I) (fun y : ∀ i, G i => β (zOf S y (0 : H))) ∧
    IsFormOnD p (S ∪ jOf I)ᶜ (fun (y : ∀ i, G i) (h : H) => γ (zOf S y h)) ∧
    (∀ (y : ∀ i, G i) (h : H), β (zOf S y h) = β (zOf S y (0 : H))) := by
  refine ⟨⟨fun y y' hy => hβ.1 _ _ fun o ho => ?_, fun i hi y a b => ?_⟩,
    ⟨fun y y' hy h => hγ.1 _ _ fun o ho => ?_, fun i hi y a b h => ?_, fun y h h' => ?_⟩, fun y h => ?_⟩
  · cases o with
    | none => exact absurd ho hI
    | some j => exact hy j.1 (mem_jOf.2 ⟨j, ho, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := mem_jOf.1 hi
    simp only [zOf_update]
    exact hβ.2 (some j) hj _ a b
  · cases o with
    | none => rfl
    | some j =>
      have hjI : some j ∉ I := Finset.mem_compl.1 ho
      refine hy j.1 ?_
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (h1 | h1)
      · exact (Finset.mem_compl.1 j.2) h1
      · obtain ⟨j', hj', hjj⟩ := mem_jOf.1 h1
        have : j' = j := Subtype.ext hjj
        exact hjI (this ▸ hj')
  · rw [Finset.mem_compl, Finset.mem_union, not_or] at hi
    have hiS : i ∈ Sᶜ := Finset.mem_compl.2 hi.1
    have hj : some (⟨i, hiS⟩ : OutIdx S) ∈ Iᶜ := by
      rw [Finset.mem_compl]
      intro h'
      exact hi.2 (mem_jOf.2 ⟨⟨i, hiS⟩, h', rfl⟩)
    have e : ∀ c : G i, zOf S (Function.update y i c) h =
        Function.update (zOf S y h) (some ⟨i, hiS⟩) c := fun c => zOf_update S y h ⟨i, hiS⟩ c
    simp only [e]
    exact hγ.2 (some ⟨i, hiS⟩) hj (zOf S y h) a b
  · have hn : (none : Option (OutIdx S)) ∈ Iᶜ := Finset.mem_compl.2 hI
    have h1 := hγ.2 none hn (zOf S y 0) h h'
    rwa [← zOf_update_none S y 0 (h + h'), ← zOf_update_none S y 0 h, ← zOf_update_none S y 0 h'] at h1
  · refine hβ.1 _ _ fun o ho => ?_
    cases o with
    | none => exact absurd ho hI
    | some j => rfl

/-- The decomposition of `Y` read off from a decomposition of `α` over `Option (OutIdx S)`. -/
def decompOf (S : Finset ι) {r : ℕ} (I : Fin r → Finset (Option (OutIdx S)))
    (β γ : Fin r → (∀ o, ExtSp (GOut G S) H o) → ZMod p) : Decomp (p := p) G H where
  n := r
  J t := jOf (I t)
  μ t y := β t (zOf S y (0 : H))
  ν t y h := γ t (zOf S y h)

lemma decompOf_valid {S : Finset ι} {Y : Frm p G H} (hY : IsFormOnD p Sᶜ Y) {r : ℕ}
    {I : Fin r → Finset (Option (OutIdx S))} {β γ : Fin r → (∀ o, ExtSp (GOut G S) H o) → ZMod p}
    (hform : ∀ t, (I t).Nonempty ∧ (none : Option (OutIdx S)) ∉ I t ∧ IsFormOn p (I t) (β t) ∧
      IsFormOn p (I t)ᶜ (γ t))
    (heq : ∀ z, alphaOf S Y z = ∑ t, β t z * γ t z) : (decompOf S I β γ).Valid S Y := by
  refine ⟨fun t => ?_, fun y h => ?_⟩
  · obtain ⟨hne, hn, hβ, hγ⟩ := hform t
    obtain ⟨f1, f2, -⟩ := term_forms (G := G) (H := H) (S := S) hn hβ hγ
    refine ⟨?_, ?_, f1, f2⟩
    · obtain ⟨o, ho⟩ := hne
      cases o with
      | none => exact absurd ho hn
      | some j => exact ⟨j.1, mem_jOf.2 ⟨j, ho, rfl⟩⟩
    · refine Finset.disjoint_left.2 fun i hi => ?_
      obtain ⟨j, -, rfl⟩ := mem_jOf.1 hi
      exact Finset.mem_compl.1 j.2
  · rw [← alphaOf_zOf hY y h, heq]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨-, hn, hβ, hγ⟩ := hform t
    obtain ⟨-, -, f3⟩ := term_forms (G := G) (H := H) (S := S) hn hβ hγ
    show β t (zOf S y h) * γ t (zOf S y h) = β t (zOf S y 0) * γ t (zOf S y h)
    rw [f3 y h]

/-- **`RankInput` from the partition-vs-analytic rank theorem** (the rank step: the constants are
common to all arities `≤ k`, which is legitimate since `log (2/c) ≥ 1` at every use). -/
theorem rankInput_of_spec (Cm Am : ℝ)
    (hspec : ∀ j, j ≤ Fintype.card ι → ARPSpec j Cm Am) (ρ : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L)
    (hρ : ∀ S : Finset ι, S ≠ ∅ → S ≠ Finset.univ →
      Cm * (Real.log 2 + (aS ρ L S : ℝ) * Real.log p) ^ Am ≤ ρ S.card) :
    RankInput (p := p) (G := G) (H := H) ρ L := by
  intro S hS0 hSu Y hY hb
  set a := aS ρ L S with ha
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := by positivity
  set c : ℝ := ((p : ℝ) ^ a)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hpa
  have hlog : Real.log (2 / c) = Real.log 2 + (a : ℝ) * Real.log p := by
    rw [hc, div_inv_eq_mul, Real.log_mul (by norm_num) hpa.ne', Real.log_pow]
  have ha1 : (1 : ℝ) ≤ a := by
    have : 1 ≤ a := by
      have : L ≤ a := by unfold aS at ha; omega
      omega
    exact_mod_cast this
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hlog1 : 1 ≤ Real.log (2 / c) := by
    rw [hlog]
    nlinarith
  have hcard : Fintype.card (Option (OutIdx S)) = (Fintype.card ι - S.card) + 1 := by
    simp [Fintype.card_option, Finset.card_compl]
  have hj : Fintype.card ι - S.card ≤ Fintype.card ι := Nat.sub_le _ _
  obtain ⟨r, hr, I, β, γ, hform, heq⟩ := hspec _ hj p hcard none (ExtSp (GOut G S) H) (alphaOf S Y)
    (isFormOn_alphaOf hY) c hc0 hlog1 (by rw [bias_alphaOf_re hY]; exact hb)
  refine ⟨decompOf S I β γ, decompOf_valid hY hform heq, ?_⟩
  show r ≤ ρ S.card
  have h1 : (r : ℝ) ≤ ρ S.card := by
    refine hr.trans ?_
    rw [hlog]
    exact hρ S hS0 hSu
  exact_mod_cast h1

end Transport

end RestrictedAPInverse.Mil26F
