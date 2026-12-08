module

public import RestrictedAPInverse.Mil26F.Phase2Defs
public import RestrictedAPInverse.Extension.Prelim

/-!
# [Mil26] Phase 2: the claim `claimyqlrankdec`

Claim `claimyqlrankdec` (arXiv:2609.33733v2/multihom2.tex L1403-L1415; the source proof has a gap, see below): `claimyqlrankdec`, with the
layer `layerSet` (`Y_{q,λ}`), its size `layerSet_card` and the slice shape `SliceShape` of the remainder `L`.

**The printed claim is not proved as printed.** It asserts that the slice `δ` of the remainder `L_q` is a form on `G_I` "of partition
rank at most `r`". By maximality of `I` in `𝒫`, a term `β_m(y_{I_m}) γ_m(y_{[k+1]∖I_m})` of `L_q` has `I ⊄ I_m`, but `I_m ∩ I`
may be empty (`𝒫 = { {1,2}, {1}, {2}, {3} }`, `I = {1,2}`, `I_m = {3}`), and then its slice is a constant times an arbitrary multilinear
form on all of `I` (no decomposition into proper subsets of `I`). With the printed definition of partition rank (L457-L459, which
allows `I_i ∈ {∅, [k]}`) the assertion is vacuous (every form has partition rank at most `1`); with the definition of `[LukaRank]`
used in this repository (`PartitionRankLE`: `∅ ≠ I_j ≠ ι`) it is false (`δ(z₁,z₂) = y₃ h ⟨z₁, z₂⟩`, partition rank `n` for every
layer point with `λ ≠ 0`; for `|I| = 1` every non-zero linear form). What is true, and proved here, is `SliceShape`: `δ` is a sum
of at most `r` products `a(z_J) b(z_{I∖J})` with `J = I_m ∩ I`, a proper subset of `I`, in `𝒫 ∖ {I}` or empty.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Claim

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {G₀ : Type} [AddCommGroup G₀]

/-- A family of non-empty subsets of `[k]` closed under non-empty subsets (a down-set of `𝒫[k] ∖ {∅}`). -/
def IsDownNE (P : Finset (Finset ι)) : Prop := ∀ I ∈ P, ∀ J ⊆ I, J.Nonempty → J ∈ P

/-- The slice `z ↦ L(z_I, y_{I^c}, h)` of a form of the shape `PShape (𝒫 ∖ {I})`: at most `r` products `a(z_J) b(z_{I∖J})`
with `J = I_m ∩ I` a proper subset of `I`, in `𝒫 ∖ {I}` or **empty** (a constant times a form of all of `I`). -/
def SliceShape (p : ℕ) (P' : Finset (Finset ι)) (I0 : Finset ι) (r : ℕ) (δ : (∀ i, G i) → ZMod p) : Prop :=
  ∃ (t : ℕ) (_ : t ≤ r) (J : Fin t → Finset ι) (a b : Fin t → (∀ i, G i) → ZMod p),
    (∀ m, J m ⊆ I0 ∧ J m ≠ I0 ∧ (J m = ∅ ∨ J m ∈ P') ∧ IsFormOn p (J m) (a m) ∧ IsFormOn p (I0 \ J m) (b m)) ∧
    ∀ w, δ w = ∑ m, a m w * b m w

lemma isFormOn_slice_left {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (S : Finset ι)
    (a : ∀ i, G i) : IsFormOn p (I ∩ S) (fun x => f (S.piecewise x a)) := by
  refine ⟨fun x x' h => hf.1 _ _ fun i hi => ?_, fun i hi x u v => ?_⟩
  · by_cases hiS : i ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hiS]
      exact h i (Finset.mem_inter.2 ⟨hi, hiS⟩)
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hiS]
  · have hiI : i ∈ I := (Finset.mem_inter.1 hi).1
    have hiS : i ∈ S := (Finset.mem_inter.1 hi).2
    simp only [← Finset.update_piecewise_of_mem S x a hiS]
    exact hf.2 i hiI _ u v

/-- The slice of a form of the shape `PShape (𝒫 ∖ {I})` at a point outside `I` has the shape `SliceShape`. -/
lemma sliceShape_of_pshape {P : Finset (Finset ι)} (hdown : IsDownNE P) {I0 : Finset ι}
    (hmax : ∀ J ∈ P, I0 ⊆ J → J = I0) {r : ℕ} {L : (∀ i, G i) → H → ZMod p}
    (hL : PShape p (P.erase I0) r L) (y : ∀ i, G i) (h : H) :
    SliceShape p (P.erase I0) I0 r (fun w => L (I0.piecewise w y) h) := by
  obtain ⟨t, ht, I, β, γ, hform, hLeq⟩ := hL
  refine ⟨t, ht, fun m => I m ∩ I0, fun m w => β m (I0.piecewise w y), fun m w => γ m (I0.piecewise w y) h,
    fun m => ?_, fun w => ?_⟩
  · obtain ⟨hmem, hβ, hγ⟩ := hform m
    obtain ⟨hne, hP⟩ := Finset.mem_erase.1 hmem
    have hJne : I m ∩ I0 ≠ I0 := by
      intro hJ
      have hsub : I0 ⊆ I m := by
        calc I0 = I m ∩ I0 := hJ.symm
          _ ⊆ I m := Finset.inter_subset_left
      exact hne (hmax _ hP hsub)
    refine ⟨Finset.inter_subset_right, hJne, ?_, isFormOn_slice_left hβ I0 y, ?_⟩
    · by_cases hJ : (I m ∩ I0).Nonempty
      · exact Or.inr (Finset.mem_erase.2 ⟨hJne, hdown _ hP _ Finset.inter_subset_left hJ⟩)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 hJ)
    · have e : I0 \ (I m ∩ I0) = (I m)ᶜ ∩ I0 := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
        tauto
      rw [e]
      exact hγ.slice_left I0 y h
  · exact hLeq _ _

/-- A form `γ(y_J, h)` is multiaffine in every coordinate of `y`, for fixed `h`. -/
lemma IsFormOnD.affine_y {J : Finset ι} {f : (∀ i, G i) → H → ZMod p} (hf : IsFormOnD p J f) (i : ι)
    (y : ∀ i, G i) (a b c : G i) (h : H) :
    f (Function.update y i (a + b - c)) h =
      f (Function.update y i a) h + f (Function.update y i b) h - f (Function.update y i c) h :=
  Extension.isMultiaffine_of_isFormOn (hf.fix_h h) i y a b c

lemma IsFormOnD.affine_h {J : Finset ι} {f : (∀ i, G i) → H → ZMod p} (hf : IsFormOnD p J f)
    (y : ∀ i, G i) (a b c : H) : f y (a + b - c) = f y a + f y b - f y c := by
  have h1 := hf.2.2 y (a + b - c) c
  have h2 := hf.2.2 y a b
  rw [sub_add_cancel] at h1
  linear_combination h2 - h1

/-- The layer `Y_{q,λ}` of [Mil26] L1403-L1406 (as a set of points `(y, h)` of the product over `Option ι`): `y ∈ V_q^{([k]∖I)}`
(all components of all `V_{x_i}` whose coordinate set lies in `[k] ∖ I` vanish) and `γ_j(y, h) = λ_j` for `j < t'`. -/
def layerSet {n r t' : ℕ} (V : G₀ → MixedLinearMap p G r) (q : Fin n → G₀) (I0 : Finset ι)
    (γ : Fin t' → (∀ i, G i) → H → ZMod p) (lam : Fin t' → ZMod p) : Set (∀ o, ExtSp G H o) :=
  {z | (∀ i, restrExt z ∈ (V (q i)).subZeroSet I0ᶜ) ∧ ∀ j, γ j (restrExt z) (z none) = lam j}

open Classical in
/-- The size of a non-empty layer ([Mil26] L1414-L1415: "a non-empty multiaffine variety of codimension at most
`t'_q + 2dr`, so it has size at least `p^{-k(2d+1)r}|G_{[k+1]∖I}|`"): `lowcodsize` for the multiaffine variety (`varSize`) on the
product over `Option ι` (`k + 1` coordinates, so the exponent is `(k+1)(t' + n r)` and the density is that in the full product
`G_{[k]} × H`, the layer being independent of the coordinates of `I`). -/
theorem layerSet_card {n r t' : ℕ} (V : G₀ → MixedLinearMap p G r) (q : Fin n → G₀) (I0 : Finset ι)
    (γ : Fin t' → (∀ i, G i) → H → ZMod p) (hγ : ∀ j, IsFormOnD p I0ᶜ (γ j)) (lam : Fin t' → ZMod p)
    (hne : (layerSet V q I0 γ lam).Nonempty) :
    ((p : ℝ) ^ ((Fintype.card ι + 1) * (t' + n * r)))⁻¹ * Fintype.card (∀ o, ExtSp G H o) ≤
      ((Finset.univ.filter fun z : (∀ o, ExtSp G H o) => z ∈ layerSet V q I0 γ lam).card : ℝ) := by
  let B : (∀ o, ExtSp G H o) → (Fin t' → ZMod p) × (Fin n → Fin r → ZMod p) := fun z =>
    (fun j => γ j (restrExt z) (z none) - lam j,
     fun i m => if (V (q i)).supp m ⊆ I0ᶜ then (V (q i)).comp m (restrExt z) else 0)
  have hB : IsMultiaffine B := by
    intro o z a b c
    refine Prod.ext (funext fun j => ?_) (funext fun i => funext fun m => ?_)
    · cases o with
      | none =>
        simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, restrExt_update_none,
          Function.update_self, B]
        have := (hγ j).affine_h (restrExt z) a b c
        rw [this]; ring
      | some i0 =>
        have hn : ∀ x : G i0, (Function.update z (some i0) x) none = z none := fun x =>
          Function.update_of_ne (Option.some_ne_none i0).symm _ _
        simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, restrExt_update_some, hn, B]
        have := (hγ j).affine_y i0 (restrExt z) a b c (z none)
        rw [this]; ring
    · cases o with
      | none =>
        simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, restrExt_update_none, B]
        split_ifs <;> ring
      | some i0 =>
        simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, restrExt_update_some, B]
        split_ifs with hs
        · exact Extension.isMultiaffine_of_isFormOn ((V (q i)).isFormOn m) i0 (restrExt z) a b c
        · ring
  have hzero : ∀ z, B z = 0 ↔ z ∈ layerSet V q I0 γ lam := by
    intro z
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      refine ⟨fun i m hm => ?_, fun j => ?_⟩
      · have := congrFun (congrFun h2 i) m
        simpa [B, hm] using this
      · have := congrFun h1 j
        simpa [B, sub_eq_zero] using this
    · rintro ⟨h1, h2⟩
      refine Prod.ext (funext fun j => ?_) (funext fun i => funext fun m => ?_)
      · simp [B, h2 j]
      · by_cases hm : (V (q i)).supp m ⊆ I0ᶜ
        · simp [B, hm, h1 i m hm]
        · simp [B, hm]
  have hfr : Module.finrank (ZMod p) ((Fin t' → ZMod p) × (Fin n → Fin r → ZMod p)) ≤ t' + n * r := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const]
  have h := Extension.varSize (p := p) (G := ExtSp G H) B hB hfr (by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (hzero z).2 hz⟩)
  have hcard : Fintype.card (Option ι) = Fintype.card ι + 1 := Fintype.card_option
  rw [hcard] at h
  convert h using 3
  ext z
  simp [hzero]

open Classical in
/-- **`Mil26.claimyqlrankdec`** ([Mil26] L1403-L1415), in the form that is proved. Let `𝒫` be a down-set, `I` a maximal set of
`𝒫`, and `q` a tuple satisfying `controlledprankeqonvars`. Split the right-hand side as in `controlledprankeqonvars_newRHS`:
`∑_{j<t'} β_j(y_I) γ_j(y_{[k+1]∖I}) + L`. For every `λ ∈ Λ_q` (`layerSet` non-empty):

1. the layer `Y_{q,λ}` has at least `p^{-(k+1)(t'+nr)}|G_{[k]} × H|` points (`layerSet_card`);
2. for every `(y, h) ∈ Y_{q,λ}` and every `w` with `(w_I, y_{[k]∖I}) ∈ V_q`:
   `∑ (-1)^i Φ_{x_i}((w_I, y), h) = ∑_j λ_j β_j(w) + δ(w)` with `δ = L(w_I, y, h)` of the shape `SliceShape`.

**Deviation from the printed statement (the printed inference fails).** The printed claim says that
`δ` is a form on `G_I` "of partition rank at most `r`" and justifies it by "`L_q` does not involve `I`-dependent forms". The
slice of a term `β_m(y_{I_m}) γ_m(y_{[k+1]∖I_m})` of `L` at a point outside `I` is `a(z_{I ∩ I_m}) b(z_{I ∖ I_m})`, a product with
`I ∩ I_m` a proper subset of `I`, but **empty when `I_m ∩ I = ∅`**, which the maximality of `I` in `𝒫` does not exclude (e.g.
`𝒫 = { {1,2}, {1}, {2}, {3} }`, `I = {1,2}`, `I_m = {3}`). Then the term is a constant times an arbitrary multilinear form of all of
`I`, of unbounded partition rank (`δ(z₁, z₂) = y₃ h ⟨z₁, z₂⟩` for `λ = y₃ h`, `β₂(y₃) = y₃`: every layer point with `λ ≠ 0` has `δ` of
rank `n`), and for `|I| = 1` a non-zero linear form has no partition-rank decomposition at all. So the claim holds only in the
form `SliceShape` (`J = ∅` allowed), and the step of `changecategorystep` that peels off the new varieties cannot conclude "the `I`-part is replaced by terms
supported on proper subsets of `I`" for the terms with `J = ∅`.

Also, the exponent is `(k+1)(t'+nr)` (the product over `Option ι`, with `n = 2d` tuple elements) in place of the printed
`k(2d+1)r`; `t' ≤ r` gives `t' + nr ≤ (n+1)r`. -/
theorem claimyqlrankdec {n r : ℕ} {Φ : G₀ → (∀ i, G i) → H → ZMod p} {P : Finset (Finset ι)} (hdown : IsDownNE P)
    {I0 : Finset ι} (hmax : ∀ J ∈ P, I0 ⊆ J → J = I0) {V : G₀ → MixedLinearMap p G r} {q : Fin n → G₀}
    (hdec : ControlledPRankEq p Φ P V q) :
    ∃ (t' : ℕ) (_ : t' ≤ r) (β : Fin t' → (∀ i, G i) → ZMod p) (γ : Fin t' → (∀ i, G i) → H → ZMod p)
      (L : (∀ i, G i) → H → ZMod p),
      (∀ j, IsFormOn p I0 (β j) ∧ IsFormOnD p I0ᶜ (γ j)) ∧ PShape p (P.erase I0) (r - t') L ∧
      ∀ lam : Fin t' → ZMod p, (layerSet V q I0 γ lam).Nonempty →
        ((p : ℝ) ^ ((Fintype.card ι + 1) * (t' + n * r)))⁻¹ * Fintype.card (∀ o, ExtSp G H o) ≤
          ((Finset.univ.filter fun z : (∀ o, ExtSp G H o) => z ∈ layerSet V q I0 γ lam).card : ℝ) ∧
        ∀ z ∈ layerSet V q I0 γ lam,
          SliceShape p (P.erase I0) I0 (r - t') (fun w => L (I0.piecewise w (restrExt z)) (z none)) ∧
          ∀ w : ∀ i, G i, (∀ i, I0.piecewise w (restrExt z) ∈ (V (q i)).zeroSet) →
            ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • Φ (q i) (I0.piecewise w (restrExt z)) (z none) =
              ∑ j, lam j * β j w + L (I0.piecewise w (restrExt z)) (z none) := by
  obtain ⟨t', ht', β, γ, L, hform, hL, hS⟩ := controlledprankeqonvars_newRHS hdec I0
  refine ⟨t', ht', β, γ, L, hform, hL, fun lam hne => ⟨layerSet_card V q I0 γ (fun j => (hform j).2) lam hne,
    fun z hz => ⟨sliceShape_of_pshape hdown hmax hL (restrExt z) (z none), fun w hw => ?_⟩⟩⟩
  rw [hS _ _ hw]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hβ, hγ⟩ := hform j
  have e1 : β j (I0.piecewise w (restrExt z)) = β j w := by
    refine hβ.1 _ _ fun i hi => ?_
    simp [Finset.piecewise_eq_of_mem _ _ _ hi]
  have e2 : γ j (I0.piecewise w (restrExt z)) (z none) = γ j (restrExt z) (z none) := by
    refine hγ.1 _ _ (fun i hi => ?_) _
    have hi' : i ∉ I0 := Finset.mem_compl.1 hi
    simp [Finset.piecewise_eq_of_notMem _ _ _ hi']
  rw [e1, e2, hz.2 j, mul_comm]

end Claim

end RestrictedAPInverse.Mil26F
