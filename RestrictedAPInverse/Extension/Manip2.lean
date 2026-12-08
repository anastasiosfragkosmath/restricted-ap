module

public import RestrictedAPInverse.Extension.Manip

/-!
# [MultilinearExtensions] Theorem 3.1, §3.1: the one-step identity of `manipProp`
(`phi_step`)

For points `u, v` orthogonal to `E` (`Orth`) that agree outside the coordinate `d`,
`φ(v ⊖ u) = Fval φ E v - Fval φ E u`, where `Fval φ E y = φ(y + E) - ∑_{∅ ≠ I ⊊ [k]} φ(E_I, y_{[k] ∖ I})`. This is the
printed expansion of L376-L408, coordinate by coordinate: `P T` has `v_j + E_j` on `T` (`d ∉ T`) and the difference
`v_d - u_d` in the coordinate `d`; adding one coordinate `j` to `T` costs `φ(R^v_{T,j}) - φ(R^u_{T,j})` with
`R^c_{T,j} = (E_j, (c + E)_T, c_rest)`, and `Exp` expands `R^c_{T,j}` over the subsets of `T` (all the points used lie
in `B⁰` by `Mpt_mem_B0`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type*} [AddCommGroup H] [Module (ZMod p) H]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m} {φ : (∀ i, G i) → H}

/-- The proper non-empty subsets of the coordinates. -/
def properNE (ι : Type*) [DecidableEq ι] [Fintype ι] : Finset (Finset ι) :=
  Finset.univ.filter fun I => I.Nonempty ∧ I ≠ Finset.univ

lemma mem_properNE {I : Finset ι} : I ∈ properNE ι ↔ I.Nonempty ∧ I ≠ Finset.univ := by
  simp [properNE]

/-- `Fval φ E y = φ(y + E) - ∑_{∅ ≠ I ⊊ [k]} φ(E_I, y_{[k] ∖ I})`. -/
def Fval (φ : (∀ i, G i) → H) (E y : ∀ i, G i) : H :=
  φ (fun j => y j + E j) - ∑ I ∈ properNE ι, φ (I.piecewise E y)

/-- The difference point `x ⊖ y` of two points of `B⁰`-type: if `x, y ∈ B` agree outside `d` and `ρ x = ρ y`, the point
`(x_{[k] ∖ d}, x_d - y_d)` lies in `B⁰`. -/
lemma B0_of_diff (hρ : IsFormOn p Finset.univ ρ) {x y : ∀ i, G i} {d : ι} (hx : x ∈ β.zeroSet) (hy : y ∈ β.zeroSet)
    (hxy : ∀ j, j ≠ d → x j = y j) (hρxy : ρ x = ρ y) : Function.update x d (x d - y d) ∈ B0 ρ β := by
  refine ⟨zeroSet_update_sub hx hy hxy, ?_⟩
  have hye : Function.update x d (y d) = y := by
    funext k
    by_cases hk : k = d
    · subst hk; simp
    · rw [Function.update_of_ne hk, hxy k hk]
  rw [isFormOn_update_sub hρ (Finset.mem_univ d) x (x d) (y d), Function.update_eq_self, hye, hρxy, sub_self]

section Expand

variable [Nonempty ι]

lemma disjoint_insert_left_of {I T : Finset ι} {j : ι} (hj : j ∉ T) (h : Disjoint I T) : Disjoint (insert j I) T := by
  rw [Finset.disjoint_left]
  intro a ha haT
  rcases Finset.mem_insert.1 ha with rfl | h'
  · exact hj haT
  · exact Finset.disjoint_left.1 h h' haT

lemma phi_Mpt_add (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {E c : ∀ i, G i}
    (ho : Orth ρ β E c) {I T : Finset ι} {j : ι} (hjI : j ∉ I) (hjT : j ∉ T) (hdis : Disjoint I T) (hI0 : I ≠ ∅)
    (hne : I ∪ insert j T ≠ Finset.univ) :
    φ (Mpt E c I (insert j T)) = φ (Mpt E c I T) + φ (Mpt E c (insert j I) T) := by
  have hset : insert j I ∪ T = I ∪ insert j T := by
    ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hne1 : I ∪ T ≠ Finset.univ := fun h => hne (by
    rw [Finset.union_insert, h]; exact Finset.insert_eq_of_mem (Finset.mem_univ _))
  have hdis2 := disjoint_insert_left_of hjT hdis
  have hdis3 : Disjoint I (insert j T) := by
    rw [Finset.disjoint_left]
    intro a ha haT
    rcases Finset.mem_insert.1 haT with rfl | h'
    · exact hjI ha
    · exact Finset.disjoint_left.1 hdis ha h'
  have m1 : Mpt E c I T ∈ B0 ρ β := Mpt_mem_B0 hρ ho hdis (iff_of_false hI0 hne1)
  have m2 : Mpt E c (insert j I) T ∈ B0 ρ β :=
    Mpt_mem_B0 hρ ho hdis2 (iff_of_false (Finset.insert_ne_empty _ _) (by rw [hset]; exact hne))
  have m3 : Mpt E c I (insert j T) ∈ B0 ρ β := Mpt_mem_B0 hρ ho hdis3 (iff_of_false hI0 hne)
  have e2 := (Mpt_insert_I E c hjI hjT).symm
  have e3 := (Mpt_insert_T E c hjI hjT).symm
  have e1 := Mpt_self E c hjI hjT
  have h := hφ j (Mpt E c I T) (c j) (E j) (by rw [e1]; exact m1) (by rw [e2]; exact m2) (by rw [e3]; exact m3)
  rw [e1, e2, e3] at h
  exact h.symm

/-- The expansion `φ(E_I, (c + E)_T, c_rest) = ∑_{S ⊆ T} φ(E_{I ∪ S}, c_rest)` for `I ≠ ∅`, `I ∪ T ≠ [k]`. -/
lemma phi_Mpt_expand (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {E c : ∀ i, G i}
    (ho : Orth ρ β E c) :
    ∀ (T I : Finset ι), Disjoint I T → I ≠ ∅ → I ∪ T ≠ Finset.univ →
      φ (Mpt E c I T) = ∑ S ∈ T.powerset, φ (Mpt E c (I ∪ S) ∅) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro I _ _ _
    simp
  | insert j T hj ih =>
    intro I hdis hI0 hne
    have hjI : j ∉ I := fun h => Finset.disjoint_left.1 hdis h (Finset.mem_insert_self _ _)
    have hdis1 : Disjoint I T := Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hdis
    have hne' : I ∪ insert j T ≠ Finset.univ := hne
    have hset : insert j I ∪ T = I ∪ insert j T := by
      ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hne1 : I ∪ T ≠ Finset.univ := fun h => hne' (by
      rw [Finset.union_insert, h]; exact Finset.insert_eq_of_mem (Finset.mem_univ _))
    rw [phi_Mpt_add hρ hφ ho hjI hj hdis1 hI0 hne', ih I hdis1 hI0 hne1,
      ih (insert j I) (disjoint_insert_left_of hj hdis1) (Finset.insert_ne_empty _ _) (by rw [hset]; exact hne'),
      Finset.sum_powerset_insert hj]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.insert_union, Finset.union_insert]

end Expand

end RestrictedAPInverse.Extension
