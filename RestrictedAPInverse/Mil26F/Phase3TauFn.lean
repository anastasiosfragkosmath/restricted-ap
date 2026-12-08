module

public import RestrictedAPInverse.Mil26F.Phase3IiiDefs

/-!
# [Mil26] The `τ` extension claim: spans of mixed-linear maps and their compression

Generic API used by the quasirandomness transfers in the proof of the `τ` extension claim and the `τ` agreement claim of `inductivemlbogstep`
(arXiv:2609.33733v2/multihom2.tex L1576-L1611).

* `LinFn B g`: the function `g` is a linear combination of the components of the mixed-linear map `B`; `isQuasirandomWrt_iff_linFn`:
  `IsQuasirandomWrt p η f B` says `‖𝔼 ω(f + g)‖ < η` for all such `g`;
* `LinFn.of_comp`, `LinFn.of_append`, `linFn_append`, `LinFn.of_piVar`, `linFn_piVar`: comparison of spans along the structural
  operations (reindexing of components, `append`, `piVar`);
* `nzIdx B`, `nzVar B`: the components of `B` that are not identically zero, as a mixed-linear map with `(nzIdx B).card`
  components and the same variety; this is the *compression* that removes the `m` padding components of `padVar` (`Cvar`,
  `Lvar`), so that the codimension constants of the extension theorems depend on `r` only; `card_nzIdx_append`,
  `card_nzIdx_piVar`, `card_nzIdx_le`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section LinFn

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {N N' : ℕ}

/-- `g` is a linear combination of the components of `B`. -/
def LinFn (B : MixedLinearMap p G N) (g : (∀ i, G i) → ZMod p) : Prop :=
  ∃ w : Fin N → ZMod p, ∀ y, g y = ∑ j, w j * B.comp j y

lemma LinFn.zero (B : MixedLinearMap p G N) : LinFn B (fun _ => 0) :=
  ⟨0, fun y => by simp⟩

lemma LinFn.add {B : MixedLinearMap p G N} {g g' : (∀ i, G i) → ZMod p} (h : LinFn B g) (h' : LinFn B g') :
    LinFn B (fun y => g y + g' y) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w + w', fun y => by simp [hw y, hw' y, add_mul, Finset.sum_add_distrib]⟩

lemma LinFn.comp_mem (B : MixedLinearMap p G N) (j : Fin N) : LinFn B (B.comp j) :=
  ⟨Pi.single j 1, fun y => by simp [Pi.single_apply]⟩

/-- Reindexing of components: if every component of `B'` is a component of `B`, spans are included. -/
lemma LinFn.of_comp {B : MixedLinearMap p G N} {B' : MixedLinearMap p G N'} (σ : Fin N' → Fin N)
    (h : ∀ l y, B'.comp l y = B.comp (σ l) y) {g : (∀ i, G i) → ZMod p} (hg : LinFn B' g) : LinFn B g := by
  classical
  obtain ⟨w, hw⟩ := hg
  refine ⟨fun j => ∑ l ∈ univ.filter (fun l => σ l = j), w l, fun y => ?_⟩
  rw [hw y]
  calc ∑ l, w l * B'.comp l y = ∑ l, w l * B.comp (σ l) y := by simp [h]
    _ = ∑ j, ∑ l ∈ univ.filter (fun l => σ l = j), w l * B.comp (σ l) y :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' : σ l = j := by simpa using hl
        rw [hl']

lemma linFn_append {A : MixedLinearMap p G N} {B : MixedLinearMap p G N'} {g : (∀ i, G i) → ZMod p}
    (h : LinFn (A.append B) g) : ∃ g₁ g₂ : (∀ i, G i) → ZMod p, LinFn A g₁ ∧ LinFn B g₂ ∧ ∀ y, g y = g₁ y + g₂ y := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun y => ∑ j, w (Fin.castAdd N' j) * A.comp j y, fun y => ∑ j, w (Fin.natAdd N j) * B.comp j y,
    ⟨fun j => w (Fin.castAdd N' j), fun y => rfl⟩, ⟨fun j => w (Fin.natAdd N j), fun y => rfl⟩, fun y => ?_⟩
  rw [hw y, Fin.sum_univ_add]
  simp [MixedLinearMap.append]

lemma LinFn.of_append {A : MixedLinearMap p G N} {B : MixedLinearMap p G N'} {g₁ g₂ : (∀ i, G i) → ZMod p}
    (h₁ : LinFn A g₁) (h₂ : LinFn B g₂) : LinFn (A.append B) (fun y => g₁ y + g₂ y) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  refine ⟨Fin.append w₁ w₂, fun y => ?_⟩
  show g₁ y + g₂ y = _
  rw [Fin.sum_univ_add, hw₁ y, hw₂ y]
  simp [MixedLinearMap.append]

lemma LinFn.of_left {A : MixedLinearMap p G N} {B : MixedLinearMap p G N'} {g : (∀ i, G i) → ZMod p}
    (h : LinFn A g) : LinFn (A.append B) g := by
  have := LinFn.of_append h (LinFn.zero B)
  simpa using this

lemma LinFn.of_right {A : MixedLinearMap p G N} {B : MixedLinearMap p G N'} {g : (∀ i, G i) → ZMod p}
    (h : LinFn B g) : LinFn (A.append B) g := by
  have := LinFn.of_append (LinFn.zero A) h
  simpa using this

lemma isQuasirandomWrt_iff_linFn [∀ i, Fintype (G i)] [Fintype ι] (η : ℝ) (f : (∀ i, G i) → ZMod p)
    (B : MixedLinearMap p G N) :
    IsQuasirandomWrt p η f B ↔ ∀ g, LinFn B g → ‖𝔼 x, ep p (f x + g x)‖ < η := by
  constructor
  · intro h g ⟨w, hw⟩
    have := h w
    simpa only [hw] using this
  · intro h μ
    exact h (fun y => ∑ j, μ j * B.comp j y) ⟨μ, fun y => rfl⟩

/-- `piVar` spans: a combination of the components of `∩_i β_i` is a sum of combinations of the `β_i`. -/
lemma linFn_piVar {n s : ℕ} {β : Fin n → MixedLinearMap p G s} {g : (∀ i, G i) → ZMod p}
    (h : LinFn (piVar β) g) : ∃ gi : Fin n → (∀ i, G i) → ZMod p, (∀ i, LinFn (β i) (gi i)) ∧
      ∀ y, g y = ∑ i, gi i y := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun i y => ∑ j, w (finProdFinEquiv (i, j)) * (β i).comp j y,
    fun i => ⟨fun j => w (finProdFinEquiv (i, j)), fun y => rfl⟩, fun y => ?_⟩
  rw [hw y, ← Fintype.sum_equiv finProdFinEquiv
    (fun x : Fin n × Fin s => w (finProdFinEquiv x) * (piVar β).comp (finProdFinEquiv x) y) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [piVar, Equiv.symm_apply_apply]

lemma LinFn.of_piVar {n s : ℕ} {β : Fin n → MixedLinearMap p G s} {gi : Fin n → (∀ i, G i) → ZMod p}
    (h : ∀ i, LinFn (β i) (gi i)) : LinFn (piVar β) (fun y => ∑ i, gi i y) := by
  choose w hw using h
  refine ⟨fun j => w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, fun y => ?_⟩
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun x : Fin n × Fin s => w x.1 x.2 * (β x.1).comp x.2 y) _ (fun x => by simp only [piVar, Equiv.symm_apply_apply]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw i y]

end LinFn

section Nz

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {N : ℕ}

/-- The indices of the components of `B` that are not identically zero. -/
def nzIdx (B : MixedLinearMap p G N) : Finset (Fin N) :=
  open Classical in univ.filter fun j => ∃ y, B.comp j y ≠ 0

lemma mem_nzIdx {B : MixedLinearMap p G N} {j : Fin N} : j ∈ nzIdx B ↔ ∃ y, B.comp j y ≠ 0 := by
  classical
  simp [nzIdx]

lemma comp_eq_zero_of_not_mem_nzIdx {B : MixedLinearMap p G N} {j : Fin N} (hj : j ∉ nzIdx B) (y : ∀ i, G i) :
    B.comp j y = 0 := by
  by_contra h
  exact hj (mem_nzIdx.2 ⟨y, h⟩)

/-- The **compression** of `B`: only the components that are not identically zero. -/
def nzVar (B : MixedLinearMap p G N) : MixedLinearMap p G (nzIdx B).card where
  supp l := B.supp ((nzIdx B).equivFin.symm l).1
  comp l := B.comp ((nzIdx B).equivFin.symm l).1
  isFormOn _ := B.isFormOn _

lemma zeroSet_nzVar (B : MixedLinearMap p G N) : (nzVar B).zeroSet = B.zeroSet := by
  ext y
  constructor
  · intro h j
    by_cases hj : j ∈ nzIdx B
    · have := h ((nzIdx B).equivFin ⟨j, hj⟩)
      simpa [nzVar] using this
    · exact comp_eq_zero_of_not_mem_nzIdx hj y
  · intro h l
    exact h _

lemma LinFn.of_nzVar {B : MixedLinearMap p G N} {g : (∀ i, G i) → ZMod p} (h : LinFn (nzVar B) g) : LinFn B g :=
  LinFn.of_comp (fun l => ((nzIdx B).equivFin.symm l).1) (fun _ _ => rfl) h

lemma isHomogeneous_nzVar {B : MixedLinearMap p G N}
    (hadm : ∀ j, (B.supp j).Nonempty ∨ ∀ y, B.comp j y = 0) : (nzVar B).IsHomogeneous := by
  intro l
  rcases hadm ((nzIdx B).equivFin.symm l).1 with h | h
  · exact h
  · exfalso
    obtain ⟨y, hy⟩ := mem_nzIdx.1 ((nzIdx B).equivFin.symm l).2
    exact hy (h y)

lemma card_nzIdx_le {B : MixedLinearMap p G N} (A : Finset (Fin N)) (h : ∀ j ∉ A, ∀ y, B.comp j y = 0) :
    (nzIdx B).card ≤ A.card := by
  refine Finset.card_le_card fun j hj => ?_
  by_contra hjA
  obtain ⟨y, hy⟩ := mem_nzIdx.1 hj
  exact hy (h j hjA y)

lemma card_nzIdx_le_self (B : MixedLinearMap p G N) : (nzIdx B).card ≤ N := by
  simpa using Finset.card_le_univ (nzIdx B)

lemma card_nzIdx_append {M : ℕ} (A : MixedLinearMap p G N) (B : MixedLinearMap p G M) :
    (nzIdx (A.append B)).card = (nzIdx A).card + (nzIdx B).card := by
  classical
  unfold nzIdx
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp [MixedLinearMap.append]

lemma card_nzIdx_piVar {n s : ℕ} (β : Fin n → MixedLinearMap p G s) :
    (nzIdx (piVar β)).card = ∑ i, (nzIdx (β i)).card := by
  classical
  unfold nzIdx
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun x : Fin n × Fin s => if ∃ y, (piVar β).comp (finProdFinEquiv x) y ≠ 0 then 1 else 0) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [piVar, Equiv.symm_apply_apply]

end Nz

end RestrictedAPInverse.Mil26F
