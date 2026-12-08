module

public import RestrictedAPInverse.Mil26F.Basic
public import RestrictedAPInverse.Mil26E.LinSysVanishSys

/-!
# [Mil26] Phase 4, `ph4step1` and `ph4step3`: systems of MM-maps with a linear system of varieties

Vocabulary shared by the Phase 4 modules (arXiv:2609.33733v2/multihom2.tex L1744-L1747, L1927-L1931).

* `linSysAt α a`: the mixed-linear map `α(a, ·)` defining the variety `V_a` of a linear system `α`
  (`zeroSet_linSysAt`, `isHomogeneous_linSysAt`). The intersection `W ∩ V_a` is `W.append (linSysAt α a)`.
* `linSys_mem_add`, `linSys_mem_sub`: `V_a ∩ V_b ⊆ V_{a+b}`, `V_a ∩ V_b ⊆ V_{a-b}` (the system is linear in
  the index; this is the "`V_x` depends linearly on `x`" used throughout the proof of `ph4step1`).
* `mlonS_add`, `mlonS_sub`, `mlonS_neg`, `mlonS_zsmul`: sums of maps multilinear on a set `S` are multilinear on `S`.
* `sysMMMap W α φ hφ`: the system of MM-maps `(φ_x : W ∩ V_x → H)_{x ∈ G_0}` of the source, as a function `G_0 → MMMap`
  (the format of `IsVarietyRespected`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Sys

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {r : ℕ}

/-- The mixed-linear map `α(a, ·)` whose zero set is the variety `V_a` of the linear system `α`. -/
def linSysAt (α : LinSys p A G r) (a : A) : MixedLinearMap p G r where
  supp := α.supp
  comp := fun j => α.comp j a
  isFormOn := fun j => α.isFormOn j a

@[simp] lemma zeroSet_linSysAt (α : LinSys p A G r) (a : A) : (linSysAt α a).zeroSet = α.zeroSet a := rfl

lemma isHomogeneous_linSysAt (α : LinSys p A G r) (a : A) : (linSysAt α a).IsHomogeneous :=
  fun j => α.supp_nonempty j

lemma linSys_comp_zero (α : LinSys p A G r) (j : Fin r) (x : ∀ i, G i) : α.comp j 0 x = 0 := by
  have h := α.additive j x 0 0
  rw [add_zero] at h
  linear_combination (-1 : ZMod p) * h

lemma linSys_comp_neg (α : LinSys p A G r) (j : Fin r) (a : A) (x : ∀ i, G i) :
    α.comp j (-a) x = - α.comp j a x := by
  have h := α.additive j x a (-a)
  rw [add_neg_cancel, linSys_comp_zero] at h
  linear_combination (-1 : ZMod p) * h

lemma linSys_mem_add (α : LinSys p A G r) {a b : A} {x : ∀ i, G i} (ha : x ∈ α.zeroSet a)
    (hb : x ∈ α.zeroSet b) : x ∈ α.zeroSet (a + b) := by
  intro j
  rw [α.additive, ha j, hb j, add_zero]

lemma linSys_mem_neg (α : LinSys p A G r) {a : A} {x : ∀ i, G i} (ha : x ∈ α.zeroSet a) :
    x ∈ α.zeroSet (-a) := by
  intro j
  rw [linSys_comp_neg, ha j, neg_zero]

lemma linSys_mem_sub (α : LinSys p A G r) {a b : A} {x : ∀ i, G i} (ha : x ∈ α.zeroSet a)
    (hb : x ∈ α.zeroSet b) : x ∈ α.zeroSet (a - b) := by
  rw [sub_eq_add_neg]
  exact linSys_mem_add α ha (linSys_mem_neg α hb)

end Sys

section Mlon

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

lemma mlonS_add {S : Set (∀ i, G i)} {f g : (∀ i, G i) → H} (hf : IsMultilinearOn S f) (hg : IsMultilinearOn S g) :
    IsMultilinearOn S (fun z => f z + g z) := by
  intro i x a b ha hb hab
  have h1 := hf i x a b ha hb hab
  have h2 := hg i x a b ha hb hab
  simp only
  rw [← h1, ← h2]; abel

lemma mlonS_zsmul {S : Set (∀ i, G i)} {f : (∀ i, G i) → H} (hf : IsMultilinearOn S f) (n : ℤ) :
    IsMultilinearOn S (fun z => n • f z) := by
  intro i x a b ha hb hab
  have h1 := hf i x a b ha hb hab
  simp only
  rw [← smul_add, h1]

lemma mlonS_neg {S : Set (∀ i, G i)} {f : (∀ i, G i) → H} (hf : IsMultilinearOn S f) :
    IsMultilinearOn S (fun z => - f z) := by
  have := mlonS_zsmul hf (-1)
  simpa using this

lemma mlonS_sub {S : Set (∀ i, G i)} {f g : (∀ i, G i) → H} (hf : IsMultilinearOn S f) (hg : IsMultilinearOn S g) :
    IsMultilinearOn S (fun z => f z - g z) := by
  have := mlonS_add hf (mlonS_neg hg)
  simpa [sub_eq_add_neg] using this

end Mlon

section SysMM

variable {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H] {s r : ℕ}

/-- The system of MM-maps `(φ_x : W ∩ V_x → H)_{x ∈ G_0}` of [Mil26] L1744 (a system of MM-`(s+r)`-maps, the domain
`W ∩ V_x` being cut out by the `s` components of `W` and the `r` components of `α(x, ·)`). -/
def sysMMMap (W : MixedLinearMap p G s) (α : LinSys p A G r) (φ : A → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) (x : A) : MMMap p G H (s + r) where
  dom := W.append (linSysAt α x)
  toFun := φ x
  isMultilinearOn := by
    rw [MixedLinearMap.zeroSet_append, zeroSet_linSysAt]
    exact hφ x

lemma sysMMMap_dom_zeroSet (W : MixedLinearMap p G s) (α : LinSys p A G r) (φ : A → (∀ i, G i) → H)
    (hφ : ∀ x, IsMultilinearOn (W.zeroSet ∩ α.zeroSet x) (φ x)) (x : A) :
    (sysMMMap W α φ hφ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x := by
  simp [sysMMMap]

end SysMM

end RestrictedAPInverse.Mil26F
