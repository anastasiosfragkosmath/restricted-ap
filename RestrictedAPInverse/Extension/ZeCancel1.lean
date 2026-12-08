module

public import RestrictedAPInverse.Extension.OrthoStrong4

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 1: reduction to the two coordinates `c1, c2`
For `c1 ≠ c2` and `R = [k] ∖ {c1, c2}`, `Fval_decomp` writes
`Fval φ E z = (φ(z + E) - φ(E_{c1}, (z + E)_R, z_{c2}) - φ(z_{c1}, E_{c2}, (z + E)_R)) - ∑_{I ∈ A3} φ(E_I, z_rest)`,
where `A3` is the set of proper non-empty `I` that contain both or none of `c1, c2` (the proof expands the two middle
terms by `phi_Mpt_expand` and splits `properNE` into three classes). The terms of `A3` are invariant under the
rescaling `E_{c1} ↦ δ E_{c1}`, `E_{c2} ↦ η E_{c2}` with `δ η = 1` (`phi_pw_scale`), so that only the three displayed terms
change; this is the reduction "the claim now reduces to showing …" of the printed proof.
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

/-- The proper non-empty sets containing `c` but not `d` are the sets `insert c S` with `S ⊆ R = [k] ∖ {c, d}`. -/
lemma sum_class [Nonempty ι] {c d : ι} (hcd : c ≠ d) {R : Finset ι} (hR : ∀ a, a ∈ R ↔ a ≠ c ∧ a ≠ d)
    (f : Finset ι → H) :
    ∑ S ∈ R.powerset, f (insert c S) = ∑ I ∈ (properNE ι).filter (fun I => c ∈ I ∧ d ∉ I), f I := by
  refine Finset.sum_nbij' (fun S => insert c S) (fun I => I.erase c) (fun S hS => ?_) (fun I hI => ?_)
    (fun S hS => ?_) (fun I hI => ?_) (fun S _ => rfl)
  · have hS' : S ⊆ R := Finset.mem_powerset.1 hS
    have hdS : d ∉ insert c S := fun h => by
      rcases Finset.mem_insert.1 h with h | h
      · exact hcd h.symm
      · exact ((hR d).1 (hS' h)).2 rfl
    refine Finset.mem_filter.2 ⟨mem_properNE.2 ⟨⟨c, Finset.mem_insert_self _ _⟩, fun h => hdS (h ▸ Finset.mem_univ d)⟩,
      Finset.mem_insert_self _ _, hdS⟩
  · obtain ⟨hI, hc, hd⟩ := Finset.mem_filter.1 hI
    refine Finset.mem_powerset.2 fun a ha => (hR a).2 ⟨(Finset.mem_erase.1 ha).1, fun h => hd (h ▸ (Finset.mem_erase.1 ha).2)⟩
  · have hS' : S ⊆ R := Finset.mem_powerset.1 hS
    have hcS : c ∉ S := fun h => ((hR c).1 (hS' h)).1 rfl
    exact Finset.erase_insert hcS
  · obtain ⟨hI, hc, hd⟩ := Finset.mem_filter.1 hI
    exact Finset.insert_erase hc

lemma sum_properNE_split [Nonempty ι] {c1 c2 : ι} (hc : c1 ≠ c2) {R : Finset ι}
    (hR : ∀ a, a ∈ R ↔ a ≠ c1 ∧ a ≠ c2) (f : Finset ι → H) :
    ∑ I ∈ properNE ι, f I =
      ∑ S ∈ R.powerset, f (insert c1 S) + ∑ S ∈ R.powerset, f (insert c2 S) +
        ∑ I ∈ (properNE ι).filter (fun I => (c1 ∈ I ↔ c2 ∈ I)), f I := by
  have hR' : ∀ a, a ∈ R ↔ a ≠ c2 ∧ a ≠ c1 := fun a => by rw [hR a]; tauto
  rw [sum_class hc hR, sum_class hc.symm hR', ← Finset.sum_filter_add_sum_filter_not (properNE ι)
    (fun I => (c1 ∈ I ↔ c2 ∈ I)), add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not ((properNE ι).filter (fun I => ¬ (c1 ∈ I ↔ c2 ∈ I)))
    (fun I => c1 ∈ I)]
  rw [Finset.filter_filter, Finset.filter_filter]
  have e1 : (properNE ι).filter (fun I => ¬ (c1 ∈ I ↔ c2 ∈ I) ∧ c1 ∈ I) =
      (properNE ι).filter (fun I => c1 ∈ I ∧ c2 ∉ I) := by
    refine Finset.filter_congr fun I _ => ?_; tauto
  have e2 : (properNE ι).filter (fun I => ¬ (c1 ∈ I ↔ c2 ∈ I) ∧ ¬ c1 ∈ I) =
      (properNE ι).filter (fun I => c2 ∈ I ∧ c1 ∉ I) := by
    refine Finset.filter_congr fun I _ => ?_; tauto
  rw [e1, e2]

section Decomp

variable [Nonempty ι]

/-- The decomposition `Fval = Θ - X` of the introduction. -/
lemma Fval_decomp (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {E z : ∀ i, G i}
    (ho : Orth ρ β E z) {c1 c2 : ι} (hc : c1 ≠ c2) {R : Finset ι} (hR : ∀ a, a ∈ R ↔ a ≠ c1 ∧ a ≠ c2) :
    Fval φ E z = (φ (fun j => z j + E j) - φ (Mpt E z {c1} R) - φ (Mpt E z {c2} R)) -
      ∑ I ∈ (properNE ι).filter (fun I => (c1 ∈ I ↔ c2 ∈ I)), φ (I.piecewise E z) := by
  have hexp : ∀ c d : ι, c ≠ d → (∀ a, a ∈ R ↔ a ≠ c ∧ a ≠ d) →
      φ (Mpt E z {c} R) = ∑ S ∈ R.powerset, φ ((insert c S).piecewise E z) := by
    intro c d hcd hRcd
    have hdis : Disjoint ({c} : Finset ι) R := by
      rw [Finset.disjoint_singleton_left]; exact fun h => ((hRcd c).1 h).1 rfl
    have hne : ({c} : Finset ι) ∪ R ≠ Finset.univ := fun h => by
      have : d ∈ ({c} : Finset ι) ∪ R := h ▸ Finset.mem_univ d
      rcases Finset.mem_union.1 this with h' | h'
      · exact hcd (Finset.mem_singleton.1 h').symm
      · exact ((hRcd d).1 h').2 rfl
    rw [phi_Mpt_expand hρ hφ ho R {c} hdis (Finset.singleton_ne_empty c) hne]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Mpt_empty_right, ← Finset.insert_eq]
  have hR' : ∀ a, a ∈ R ↔ a ≠ c2 ∧ a ≠ c1 := fun a => by rw [hR a]; tauto
  have h1 := hexp c1 c2 hc hR
  have h2 := hexp c2 c1 hc.symm hR'
  unfold Fval
  rw [sum_properNE_split hc hR, h1, h2]
  abel

/-- Rescaling the coordinates `c1, c2` of `E` by `δ, η` with `δ η = 1` does not change the terms of `A3`. -/
lemma phi_pw_scale (hρ : IsFormOn p Finset.univ ρ) (hφ : IsMultilinearOn (B0 ρ β) φ) {E z : ∀ i, G i}
    (ho : Orth ρ β E z) {c1 c2 : ι} (hc : c1 ≠ c2) {δ η : ZMod p} (hδ : δ ≠ 0) (hη : η ≠ 0) (hδη : δ * η = 1)
    {I : Finset ι} (hI : I ∈ (properNE ι).filter (fun I => (c1 ∈ I ↔ c2 ∈ I))) :
    φ (I.piecewise (fun j => (if j = c1 then δ else if j = c2 then η else 1) • E j) z) = φ (I.piecewise E z) := by
  set sc : ι → ZMod p := fun j => if j = c1 then δ else if j = c2 then η else 1 with hsc
  obtain ⟨hI1, hI2⟩ := Finset.mem_filter.1 hI
  obtain ⟨hI3, hI4⟩ := mem_properNE.1 hI1
  have hscne : ∀ j, sc j ≠ 0 := by
    intro j; by_cases h1 : j = c1
    · simp [hsc, h1, hδ]
    · by_cases h2 : j = c2 <;> simp [hsc, h1, h2, hη, hc.symm]
  let lam : ι → ZMod p := fun j => if j ∈ I then sc j else 1
  have hlam : ∀ j, lam j ≠ 0 := fun j => by
    by_cases h : j ∈ I <;> simp [lam, h, hscne j]
  have e : (fun j => lam j • (I.piecewise E z) j) = I.piecewise (fun j => sc j • E j) z := by
    funext j; by_cases h : j ∈ I <;> simp [lam, h, Finset.piecewise]
  have hprod : ∏ j, lam j = 1 := by
    have h1 : ∀ j, lam j = (if j = c1 ∧ c1 ∈ I then δ else 1) * (if j = c2 ∧ c2 ∈ I then η else 1) := by
      intro j
      by_cases hj : j ∈ I
      · by_cases h1 : j = c1
        · subst h1; simp [lam, hsc, hj, hc]
        · by_cases h2 : j = c2
          · subst h2; simp [lam, hsc, hj, h1]
          · simp [lam, hsc, hj, h1, h2]
      · have h1 : ¬ (j = c1 ∧ c1 ∈ I) := fun h => hj (h.1 ▸ h.2)
        have h2 : ¬ (j = c2 ∧ c2 ∈ I) := fun h => hj (h.1 ▸ h.2)
        simp [lam, hj, h1, h2]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib]
    by_cases hc1 : c1 ∈ I
    · have hc2 : c2 ∈ I := hI2.1 hc1
      simp [Finset.prod_ite_eq', hc1, hc2, hδη]
    · have hc2 : c2 ∉ I := fun h => hc1 (hI2.2 h)
      simp [hc1, hc2]
  have hO : Orth ρ β (fun j => sc j • E j) z := by
    refine Orth.smul hρ ho sc ?_
    have : ∏ j, sc j = δ * η := by
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ c1) sc]
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (s := Finset.univ \ {c1}) (i := c2)
        (by simp [hc.symm]) sc]
      have : ∏ j ∈ (Finset.univ \ {c1}) \ {c2}, sc j = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
        simp [hsc, hj.1, hj.2]
      rw [this]; simp [hsc, hc.symm]
    rw [this, hδη]
  have hmem : (fun j => lam j • (I.piecewise E z) j) ∈ B0 ρ β := by
    rw [e, ← Mpt_empty_right]
    exact Mpt_mem_B0 hρ hO (Finset.disjoint_empty_right _)
      (iff_of_false (Finset.nonempty_iff_ne_empty.1 hI3) (by simpa using hI4))
  have := phi_scale_of_mem hρ hφ hlam hmem
  rw [e, hprod, one_smul] at this
  exact this

end Decomp

end RestrictedAPInverse.Extension
