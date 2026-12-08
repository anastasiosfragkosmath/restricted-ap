module

public import RestrictedAPInverse.Extension.ZeCancel5

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 6: the known grid values
For `E` orthogonal to `z` and `W = z + E`, the four points `(z_{c1} or E_{c1}, z_{c2} or E_{c2}, W_R)` are the points
`Mpt E z I R` for `I ⊆ {c1, c2}` (`R = [k] ∖ {c1, c2}`), so `ρ` takes the values `1, 0, 0, -1` on
`(z,z), (z,E), (E,z), (E,E)` and all `β_j` vanish (`Mpt_pair_vals`); the points with `-E_{c1}` follow by homogeneity
(`rho_neg`, `form_neg_zero`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

/-- The forms `ρ` (`none`) and `β_j` (`some j`). -/
def foF (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) : Option (Fin m) → (∀ i, G i) → ZMod p
  | none => ρ
  | some j => β.comp j

/-- Their coordinate sets. -/
def spF (β : MixedLinearMap p G m) : Option (Fin m) → Finset ι
  | none => Finset.univ
  | some j => β.supp j

lemma isFormOn_foF (hρ : IsFormOn p Finset.univ ρ) (o : Option (Fin m)) :
    IsFormOn p (spF β o) (foF ρ β o) := by
  cases o
  · exact hρ
  · exact β.isFormOn _

lemma rho_neg (hρ : IsFormOn p Finset.univ ρ) {c1 c2 : ι} (hc : c1 ≠ c2) (W : ∀ i, G i) (a : G c1) (b : G c2) :
    ρ (pt2 W c1 c2 (-a) b) = -ρ (pt2 W c1 c2 a b) := by
  simp only [pt2_comm W hc]
  have h := hρ.map_update_smul (Finset.mem_univ c1) (Function.update W c2 b) (-1) a
  rw [neg_smul, one_smul] at h
  rw [h]; ring

lemma form_neg_zero {S : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f) {c1 c2 : ι} (hc : c1 ≠ c2)
    (W : ∀ i, G i) (a : G c1) (b : G c2) (h0 : f (pt2 W c1 c2 a b) = 0) : f (pt2 W c1 c2 (-a) b) = 0 := by
  by_cases hc1 : c1 ∈ S
  · simp only [pt2_comm W hc] at h0 ⊢
    have h := hf.map_update_smul hc1 (Function.update W c2 b) (-1) a
    rw [neg_smul, one_smul] at h
    rw [h, h0]; ring
  · rw [pt2_const1 hf hc hc1 W (-a) a b]; exact h0

section Vals

variable [Nonempty ι]

/-- The points `Mpt E z I R` for `I ⊆ {c1, c2}` in the form `pt2 W c1 c2 …`. -/
lemma Mpt_eq_pt2 {E z : ∀ i, G i} {c1 c2 : ι} (hc : c1 ≠ c2) {R : Finset ι}
    (hR : ∀ a, a ∈ R ↔ a ≠ c1 ∧ a ≠ c2) {I : Finset ι} (hI : I ⊆ sPair c1 c2) :
    Mpt E z I R = pt2 (fun j => z j + E j) c1 c2 (if c1 ∈ I then E c1 else z c1)
      (if c2 ∈ I then E c2 else z c2) := by
  have hc1R : c1 ∉ R := fun h => ((hR c1).1 h).1 rfl
  have hc2R : c2 ∉ R := fun h => ((hR c2).1 h).2 rfl
  funext j
  by_cases h2 : j = c2
  · subst h2; simp [Mpt, pt2, hc2R]
  · by_cases h1 : j = c1
    · subst h1; simp [Mpt, pt2, hc1R, hc, Function.update_of_ne h2]
    · have hjR : j ∈ R := (hR j).2 ⟨h1, h2⟩
      have hjI : j ∉ I := fun h => by
        have := hI h
        simp only [sPair, Finset.mem_insert, Finset.mem_singleton] at this
        tauto
      simp [Mpt, pt2, hjR, hjI, h1, h2, Function.update_of_ne h1, Function.update_of_ne h2]

lemma Mpt_pair_vals (hρ : IsFormOn p Finset.univ ρ) {E z : ∀ i, G i} (ho : Orth ρ β E z) {c1 c2 : ι}
    (hc : c1 ≠ c2) {R : Finset ι} (hR : ∀ a, a ∈ R ↔ a ≠ c1 ∧ a ≠ c2) {I : Finset ι} (hI : I ⊆ sPair c1 c2) :
    ρ (pt2 (fun j => z j + E j) c1 c2 (if c1 ∈ I then E c1 else z c1) (if c2 ∈ I then E c2 else z c2)) =
        (if I = ∅ then 1 else 0) - (if I ∪ R = Finset.univ then 1 else 0) ∧
      ∀ j, β.comp j (pt2 (fun j => z j + E j) c1 c2 (if c1 ∈ I then E c1 else z c1)
        (if c2 ∈ I then E c2 else z c2)) = 0 := by
  have hdis : Disjoint I R := by
    rw [Finset.disjoint_left]
    intro a haI haR
    have := hI haI
    simp only [sPair, Finset.mem_insert, Finset.mem_singleton] at this
    have h := (hR a).1 haR
    tauto
  rw [← Mpt_eq_pt2 hc hR hI]
  exact ⟨Mpt_rho hρ ho R I hdis, fun j => Mpt_beta ho j R I hdis⟩

/-- The four known grid values. -/
lemma known_grid (hρ : IsFormOn p Finset.univ ρ) {E z : ∀ i, G i} (ho : Orth ρ β E z) {c1 c2 : ι}
    (hc : c1 ≠ c2) :
    ρ (pt2 (fun j => z j + E j) c1 c2 (z c1) (z c2)) = 1 ∧
    ρ (pt2 (fun j => z j + E j) c1 c2 (z c1) (E c2)) = 0 ∧
    ρ (pt2 (fun j => z j + E j) c1 c2 (E c1) (z c2)) = 0 ∧
    ρ (pt2 (fun j => z j + E j) c1 c2 (E c1) (E c2)) = -1 ∧
    ∀ j, β.comp j (pt2 (fun j => z j + E j) c1 c2 (z c1) (z c2)) = 0 ∧
      β.comp j (pt2 (fun j => z j + E j) c1 c2 (z c1) (E c2)) = 0 ∧
      β.comp j (pt2 (fun j => z j + E j) c1 c2 (E c1) (z c2)) = 0 ∧
      β.comp j (pt2 (fun j => z j + E j) c1 c2 (E c1) (E c2)) = 0 := by
  set R : Finset ι := (Finset.univ.erase c1).erase c2 with hRdef
  have hR : ∀ a, a ∈ R ↔ a ≠ c1 ∧ a ≠ c2 := fun a => by simp [hRdef, and_comm]
  have hc1R : c1 ∉ R := fun h => ((hR c1).1 h).1 rfl
  have hc2R : c2 ∉ R := fun h => ((hR c2).1 h).2 rfl
  have h0 := Mpt_pair_vals hρ ho hc hR (I := ∅) (Finset.empty_subset _)
  have h2 := Mpt_pair_vals hρ ho hc hR (I := {c2}) (by simp [sPair])
  have h1 := Mpt_pair_vals hρ ho hc hR (I := {c1}) (by simp [sPair])
  have h12 := Mpt_pair_vals hρ ho hc hR (I := {c1, c2}) (Finset.Subset.refl _)
  have hn0 : (∅ : Finset ι) ∪ R ≠ Finset.univ := fun h => hc1R (by
    have : c1 ∈ (∅ : Finset ι) ∪ R := h ▸ Finset.mem_univ c1
    simpa using this)
  have hn2 : ({c2} : Finset ι) ∪ R ≠ Finset.univ := fun h => by
    have : c1 ∈ ({c2} : Finset ι) ∪ R := h ▸ Finset.mem_univ c1
    rcases Finset.mem_union.1 this with h' | h'
    · exact hc (Finset.mem_singleton.1 h')
    · exact hc1R h'
  have hn1 : ({c1} : Finset ι) ∪ R ≠ Finset.univ := fun h => by
    have : c2 ∈ ({c1} : Finset ι) ∪ R := h ▸ Finset.mem_univ c2
    rcases Finset.mem_union.1 this with h' | h'
    · exact hc (Finset.mem_singleton.1 h').symm
    · exact hc2R h'
  have hn12 : ({c1, c2} : Finset ι) ∪ R = Finset.univ := Finset.eq_univ_of_forall fun a => by
    by_cases h1 : a = c1
    · simp [h1]
    · by_cases h2 : a = c2
      · simp [h2]
      · exact Finset.mem_union_right _ ((hR a).2 ⟨h1, h2⟩)
  have hn0' : R ≠ Finset.univ := by simpa using hn0
  have hn2' : insert c2 R ≠ Finset.univ := by rw [Finset.insert_eq]; exact hn2
  have hn1' : insert c1 R ≠ Finset.univ := by rw [Finset.insert_eq]; exact hn1
  have k11 : ρ (pt2 (fun j => z j + E j) c1 c2 (z c1) (z c2)) = 1 := by simpa [hn0'] using h0.1
  have k12 : ρ (pt2 (fun j => z j + E j) c1 c2 (z c1) (E c2)) = 0 := by simpa [hn2', hc] using h2.1
  have k21 : ρ (pt2 (fun j => z j + E j) c1 c2 (E c1) (z c2)) = 0 := by simpa [hn1', hc.symm] using h1.1
  have k22 : ρ (pt2 (fun j => z j + E j) c1 c2 (E c1) (E c2)) = -1 := by simpa [hn12] using h12.1
  refine ⟨k11, k12, k21, k22, fun j => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using h0.2 j
  · simpa [hc] using h2.2 j
  · simpa [hc.symm] using h1.2 j
  · simpa using h12.2 j

end Vals

end RestrictedAPInverse.Extension
