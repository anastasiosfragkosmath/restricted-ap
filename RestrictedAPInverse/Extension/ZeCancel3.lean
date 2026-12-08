module

public import RestrictedAPInverse.Extension.ZeCancel2

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 3: the step `(c1, c2)` given the points `u, v`
`pair_step`: if `θ` satisfies the hypotheses of the splitting lemma on the nine points `{z_{c1}, -E_{c1}, u} × {z_{c2}, E_{c2}, v}`
(`SplitData`), then rescaling `E_{c1}, E_{c2}` by `δ, η` with `δ η = 1` does not change `Fval φ E z`. This is the sentence
"it suffices to prove the claim for the case `σ_i = τ_i` for `i ∉ {c1, c2}` and `σ_{c1} = δ τ_{c1}`, `σ_{c2} = η τ_{c2}`".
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

/-- The rescaling vector: `δ` at `c1`, `η` at `c2`, `1` elsewhere. -/
def scVec (c1 c2 : ι) (δ η : ZMod p) : ι → ZMod p := fun j => if j = c1 then δ else if j = c2 then η else 1

lemma scVec_ne {c1 c2 : ι} (hc : c1 ≠ c2) {δ η : ZMod p} (hδ : δ ≠ 0) (hη : η ≠ 0) (j : ι) :
    scVec c1 c2 δ η j ≠ 0 := by
  unfold scVec
  by_cases h1 : j = c1
  · simp [h1, hδ]
  · by_cases h2 : j = c2 <;> simp [h1, h2, hη, hc.symm]

lemma prod_scVec {c1 c2 : ι} (hc : c1 ≠ c2) (δ η : ZMod p) : ∏ j, scVec c1 c2 δ η j = δ * η := by
  set sc := scVec c1 c2 δ η with hsc
  rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ c1) sc]
  rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (s := Finset.univ \ {c1}) (i := c2)
    (by simp [hc.symm]) sc]
  have : ∏ j ∈ (Finset.univ \ {c1}) \ {c2}, sc j = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
    simp [hsc, scVec, hj.1, hj.2]
  rw [this]; simp [hsc, scVec, hc.symm]

section Pair

variable [Nonempty ι]

lemma pt2_self (W : ∀ i, G i) (c1 c2 : ι) : pt2 W c1 c2 (W c1) (W c2) = W := by
  simp [pt2]

/-- **`MLExt.zeCancelation`, the step `(c1, c2)`**: if `θ` satisfies the hypotheses of the splitting lemma on the nine
points `{z_{c1}, -E_{c1}, u} × {z_{c2}, E_{c2}, v}`, then `Fval φ E z` is unchanged when `E_{c1}, E_{c2}` are replaced by
`δ E_{c1}, η E_{c2}` (`δ η = 1`). -/
theorem pair_step (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {E z : ∀ i, G i}
    (ho : Orth ρ β E z) {c1 c2 : ι} (hc : c1 ≠ c2) {δ η : ZMod p} (hδ : δ ≠ 0) (hη : η ≠ 0) (hδη : δ * η = 1)
    {u : G c1} {v : G c2}
    (hS : SplitData p (Dset ρ β (fun j => z j + E j) c1 c2) (theta φ (fun j => z j + E j) c1 c2)
      (z c1) (-E c1) u (z c2) (E c2) v) :
    Fval φ (fun j => scVec c1 c2 δ η j • E j) z = Fval φ E z := by
  set W : ∀ i, G i := fun j => z j + E j with hW
  set E' : ∀ i, G i := fun j => scVec c1 c2 δ η j • E j with hE'
  set R : Finset ι := (Finset.univ.erase c1).erase c2 with hRdef
  have hR : ∀ a, a ∈ R ↔ a ≠ c1 ∧ a ≠ c2 := fun a => by simp [hRdef, and_comm]
  have hO' : Orth ρ β E' z := by
    refine Orth.smul hρ ho _ ?_
    rw [prod_scVec hc, hδη]
  have hdec := Fval_decomp hρ hφ ho hc hR
  have hdec' := Fval_decomp hρ hφ hO' hc hR
  have hX : ∑ I ∈ (properNE ι).filter (fun I => (c1 ∈ I ↔ c2 ∈ I)), φ (I.piecewise E' z) =
      ∑ I ∈ (properNE ι).filter (fun I => (c1 ∈ I ↔ c2 ∈ I)), φ (I.piecewise E z) :=
    Finset.sum_congr rfl fun I hI => phi_pw_scale hρ hφ ho hc hδ hη hδη hI
  -- the middle terms in terms of `θ`
  have hdis1 : Disjoint ({c1} : Finset ι) R := by
    rw [Finset.disjoint_singleton_left]; exact fun h => ((hR c1).1 h).1 rfl
  have hdis2 : Disjoint ({c2} : Finset ι) R := by
    rw [Finset.disjoint_singleton_left]; exact fun h => ((hR c2).1 h).2 rfl
  have hne1 : ({c1} : Finset ι) ∪ R ≠ Finset.univ := fun h => by
    have : c2 ∈ ({c1} : Finset ι) ∪ R := h ▸ Finset.mem_univ c2
    rcases Finset.mem_union.1 this with h' | h'
    · exact hc (Finset.mem_singleton.1 h').symm
    · exact ((hR c2).1 h').2 rfl
  have hne2 : ({c2} : Finset ι) ∪ R ≠ Finset.univ := fun h => by
    have : c1 ∈ ({c2} : Finset ι) ∪ R := h ▸ Finset.mem_univ c1
    rcases Finset.mem_union.1 this with h' | h'
    · exact hc (Finset.mem_singleton.1 h')
    · exact ((hR c1).1 h').1 rfl
  have hM1 : ∀ E0 : ∀ i, G i, (∀ j, j ∈ R → E0 j = E j) →
      Mpt E0 z {c1} R = pt2 W c1 c2 (E0 c1) (z c2) := by
    intro E0 hE0
    funext j
    by_cases h2 : j = c2
    · subst h2; simp [Mpt, pt2, hc.symm, (hR j).1 |>.mt (fun h => h.2 rfl)]
    · by_cases h1 : j = c1
      · subst h1; simp [Mpt, pt2, hc]
      · have hjR : j ∈ R := (hR j).2 ⟨h1, h2⟩
        simp [Mpt, pt2, h1, h2, hjR, hE0 j hjR, hW, Function.update_of_ne h1, Function.update_of_ne h2]
  have hM2 : ∀ E0 : ∀ i, G i, (∀ j, j ∈ R → E0 j = E j) →
      Mpt E0 z {c2} R = pt2 W c1 c2 (z c1) (E0 c2) := by
    intro E0 hE0
    funext j
    by_cases h2 : j = c2
    · subst h2; simp [Mpt, pt2]
    · by_cases h1 : j = c1
      · subst h1; simp [Mpt, pt2, hc, (hR j).1 |>.mt (fun h => h.1 rfl)]
      · have hjR : j ∈ R := (hR j).2 ⟨h1, h2⟩
        simp [Mpt, pt2, h1, h2, hjR, hE0 j hjR, hW, Function.update_of_ne h1, Function.update_of_ne h2]
  have hM0 : ∀ (E0 : ∀ i, G i), (∀ j, j ∈ R → E0 j = E j) →
      (fun j => z j + E0 j) = pt2 W c1 c2 (z c1 + E0 c1) (z c2 + E0 c2) := by
    intro E0 hE0
    funext j
    by_cases h2 : j = c2
    · subst h2; simp [pt2]
    · by_cases h1 : j = c1
      · subst h1; simp [pt2, hc]
      · have hjR : j ∈ R := (hR j).2 ⟨h1, h2⟩
        simp [pt2, h1, h2, hE0 j hjR, hW, Function.update_of_ne h1, Function.update_of_ne h2]
  have hE'R : ∀ j, j ∈ R → E' j = E j := fun j hj => by
    have h1 := ((hR j).1 hj).1
    have h2 := ((hR j).1 hj).2
    simp [hE', scVec, h1, h2]
  have hEid : ∀ j, j ∈ R → E j = E j := fun _ _ => rfl
  have hE'1 : E' c1 = δ • E c1 := by simp [hE', scVec]
  have hE'2 : E' c2 = η • E c2 := by simp [hE', scVec, hc.symm]
  have hmem1 : (E c1, z c2) ∈ Dset ρ β W c1 c2 := by
    show pt2 W c1 c2 (E c1) (z c2) ∈ B0 ρ β
    rw [← hM1 E hEid]
    exact Mpt_mem_B0 hρ ho hdis1 (iff_of_false (Finset.singleton_ne_empty c1) hne1)
  have hmem2 : (z c1, E c2) ∈ Dset ρ β W c1 c2 := by
    show pt2 W c1 c2 (z c1) (E c2) ∈ B0 ρ β
    rw [← hM2 E hEid]
    exact Mpt_mem_B0 hρ ho hdis2 (iff_of_false (Finset.singleton_ne_empty c2) hne2)
  have hinv := theta_invariance hS (l := δ) hδ
  have hη' : δ⁻¹ = η := inv_eq_of_mul_eq_one_right hδη
  rw [hη'] at hinv
  have e1 : z c1 - δ • (-E c1) = z c1 + δ • E c1 := by module
  have e2 : z c1 - (1 : ZMod p) • (-E c1) = z c1 + E c1 := by module
  rw [e1, neg_neg, e2, inv_one, one_smul, one_smul, one_smul] at hinv
  -- the three terms for `E'`
  have hT0 : φ (fun j => z j + E' j) = theta φ W c1 c2 (z c1 + δ • E c1) (z c2 + η • E c2) := by
    rw [hM0 E' hE'R, hE'1, hE'2]; rfl
  have hT1 : φ (Mpt E' z {c1} R) = δ • theta φ W c1 c2 (E c1) (z c2) := by
    rw [hM1 E' hE'R, hE'1]
    exact hS.hhom₁ δ (E c1) (z c2) hmem1
  have hT2 : φ (Mpt E' z {c2} R) = η • theta φ W c1 c2 (z c1) (E c2) := by
    rw [hM2 E' hE'R, hE'2]
    exact hS.hhom₂ η (z c1) (E c2) hmem2
  have hT0' : φ (fun j => z j + E j) = theta φ W c1 c2 (z c1 + E c1) (z c2 + E c2) := by
    rw [hM0 E hEid]; rfl
  have hT1' : φ (Mpt E z {c1} R) = theta φ W c1 c2 (E c1) (z c2) := by rw [hM1 E hEid]; rfl
  have hT2' : φ (Mpt E z {c2} R) = theta φ W c1 c2 (z c1) (E c2) := by rw [hM2 E hEid]; rfl
  rw [hdec', hdec, hX, hT0, hT1, hT2, hT0', hT1', hT2', hinv]

end Pair

end RestrictedAPInverse.Extension
