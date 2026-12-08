module

public import RestrictedAPInverse.Extension.ZeCancel6

/-!
# [MultilinearExtensions] Proposition `zeCancelation`, part 7: the points `u, v`
`exists_gridData`: by property (iv) of `orthoStrong` (here `hiv`) and `nonzeroPtLemma` on the index set `↥{c1, c2}` for the
form `ρ(·, ·, w')`, `w' = z + E` outside `{c1, c2}`, there are `u ∈ G_{c1}`, `v ∈ G_{c2}` with `ρ(u, v, w') = 1`,
`ρ`, `β_j` vanishing at the grid points that involve `u` or `v` (the forms `gam2`: one free coordinate, the other equal
to `z` or to `E`; at most `4(m+1)` of them, and at most `m` full-support `β_j` (both of `c1, c2` in `I_j`)), so that with
the known values (`known_grid`) the nine grid values of `GridData` are as required. The hypothesis on the bias holds
because `(m+1) 2^{k+2} > 2 (5m + 4)` for `k ≥ 2`, which is the exponent bookkeeping of the repair.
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

/-- The forms of the two-coordinate instance with one free coordinate: `d = (o, sd, vl)`; `sd` says that `c1` is free (else
`c2`), `vl` that the other coordinate equals `z` (else `E`). -/
def gam2 (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) (W z E : ∀ i, G i) (c1 c2 : ι)
    (d : Option (Fin m) × Bool × Bool) (y : ∀ i : ↥(sPair c1 c2), G i.1) : ZMod p :=
  if d.2.1 then foF ρ β d.1 (Function.update (Function.update W c2 (if d.2.2 then z c2 else E c2)) c1 (y (i1 c1 c2)))
  else foF ρ β d.1 (Function.update (Function.update W c1 (if d.2.2 then z c1 else E c1)) c2 (y (i2 c1 c2)))

/-- The coordinate set of `gam2 d`. -/
def Ival (c1 c2 : ι) (d : Option (Fin m) × Bool × Bool) : Finset ↥(sPair c1 c2) :=
  if d.2.1 then {i1 c1 c2} else {i2 c1 c2}

lemma isFormOn_slice_pair (c1 c2 : ι) {S : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f)
    (i : ↥(sPair c1 c2)) (hi : i.1 ∈ S) (P : ∀ i, G i) :
    IsFormOn (ι := ↥(sPair c1 c2)) (G := fun i : ↥(sPair c1 c2) => G i.1) p {i}
      (fun y => f (Function.update P i.1 (y i))) := by
  refine ⟨fun x y h => ?_, fun j hj x a b => ?_⟩
  · have : x i = y i := h i (Finset.mem_singleton_self i)
    simp only [this]
  · have hji : j = i := Finset.mem_singleton.1 hj
    subst hji
    simp only [Function.update_self]
    exact hf.2 j.1 hi P a b

lemma isFormOn_gam2 (hρ : IsFormOn p Finset.univ ρ) (W z E : ∀ i, G i) (c1 c2 : ι)
    (d : Option (Fin m) × Bool × Bool) (hd : (if d.2.1 then c1 else c2) ∈ spF β d.1) :
    IsFormOn (ι := ↥(sPair c1 c2)) (G := fun i : ↥(sPair c1 c2) => G i.1) p (Ival c1 c2 d)
      (gam2 ρ β W z E c1 c2 d) := by
  unfold gam2 Ival
  by_cases hsd : d.2.1
  · simp only [hsd, if_true] at hd ⊢
    exact isFormOn_slice_pair c1 c2 (isFormOn_foF hρ d.1) (i1 c1 c2) hd _
  · simp only [hsd, if_false] at hd ⊢
    exact isFormOn_slice_pair c1 c2 (isFormOn_foF hρ d.1) (i2 c1 c2) hd _

section Exists

variable [Nonempty ι]

/-- **The points `u, v`** (amended `zeCancelation`: nonzeroPtLemma on `G_{c1} × G_{c2}` for `ρ(·, ·, w')`). -/
theorem exists_gridData (hρ : IsFormOn p Finset.univ ρ) {E z : ∀ i, G i} (ho : Orth ρ β E z) {c1 c2 : ι}
    (hc : c1 ≠ c2) {a : ℕ} (ha : 10 * m + 9 ≤ a)
    (hiv : ∀ μ : Fin m → ZMod p, (∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0) →
      ‖innerAvg ρ β μ c1 c2 (fun j => z j + E j)‖ ≤ ((p : ℝ) ^ a)⁻¹) :
    ∃ (u : G c1) (v : G c2),
      GridData ρ β (fun j => z j + E j) c1 c2 (z c1) (-E c1) u (z c2) (E c2) v := by
  classical
  obtain ⟨k11, k12, k21, k22, kb⟩ := known_grid hρ ho hc
  set W : ∀ i, G i := fun j => z j + E j with hW
  haveI : Nonempty (↥(sPair c1 c2)) := ⟨i1 c1 c2⟩
  -- the forms of the two-coordinate instance
  let ρ' : (∀ i : ↥(sPair c1 c2), G i.1) → ZMod p := fun y => ρ (extPt c1 c2 W y)
  have hρ' : IsFormOn (ι := ↥(sPair c1 c2)) (G := fun i : ↥(sPair c1 c2) => G i.1) p Finset.univ ρ' :=
    isFormOn_extPt c1 c2 W (fun c _ x a b => hρ.2 c (Finset.mem_univ c) x a b)
  let β' : Fin m → (∀ i : ↥(sPair c1 c2), G i.1) → ZMod p := fun j y =>
    if (c1 ∈ β.supp j ∧ c2 ∈ β.supp j) then β.comp j (extPt c1 c2 W y) else 0
  have hβ' : ∀ j, IsFormOn (ι := ↥(sPair c1 c2)) (G := fun i : ↥(sPair c1 c2) => G i.1) p Finset.univ (β' j) := by
    intro j
    by_cases hj : c1 ∈ β.supp j ∧ c2 ∈ β.supp j
    · have : β' j = fun y => β.comp j (extPt c1 c2 W y) := by funext y; simp [β', hj]
      rw [this]
      refine isFormOn_extPt c1 c2 W (fun c hcs x a b => ?_)
      have hcs' : c ∈ β.supp j := by
        simp only [sPair, Finset.mem_insert, Finset.mem_singleton] at hcs
        rcases hcs with rfl | rfl
        exacts [hj.1, hj.2]
      exact (β.isFormOn j).2 c hcs' x a b
    · have : β' j = fun _ => 0 := by funext y; simp [β', hj]
      rw [this]; exact isFormOn_zero _
  let Γ2 : Finset (Option (Fin m) × Bool × Bool) :=
    Finset.univ.filter fun d => (if d.2.1 then c1 else c2) ∈ spF β d.1
  have hΓ2 : ∀ d, d ∈ Γ2 ↔ (if d.2.1 then c1 else c2) ∈ spF β d.1 := fun d => by simp [Γ2]
  have hI : ∀ d : ↥Γ2, (Ival c1 c2 d.1).Nonempty ∧ Ival c1 c2 d.1 ≠ Finset.univ := by
    intro d
    have hne : i1 c1 c2 ≠ i2 c1 c2 := fun h => hc (by simpa [i1, i2, Subtype.ext_iff] using h)
    cases hb : d.1.2.1
    · have e : Ival c1 c2 d.1 = {i2 c1 c2} := by simp [Ival, hb]
      rw [e]
      refine ⟨Finset.singleton_nonempty _, fun h => hne ?_⟩
      have : i1 c1 c2 ∈ ({i2 c1 c2} : Finset ↥(sPair c1 c2)) := h ▸ Finset.mem_univ _
      exact Finset.mem_singleton.1 this
    · have e : Ival c1 c2 d.1 = {i1 c1 c2} := by simp [Ival, hb]
      rw [e]
      refine ⟨Finset.singleton_nonempty _, fun h => hne ?_⟩
      have : i2 c1 c2 ∈ ({i1 c1 c2} : Finset ↥(sPair c1 c2)) := h ▸ Finset.mem_univ _
      exact (Finset.mem_singleton.1 this).symm
  have hcard2 : Γ2.card ≤ (m + 1) * (2 * 2) := by
    calc Γ2.card ≤ (Finset.univ : Finset (Option (Fin m) × Bool × Bool)).card := Finset.card_filter_le _ _
      _ = (m + 1) * (2 * 2) := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_option]
  have hcardS : Fintype.card ↥(sPair c1 c2) = 2 := by
    rw [Fintype.card_coe]; exact Finset.card_pair hc
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨y, hy1, hy2, hy3⟩ := nonzeroPt_idx (p := p) (ι := ↥(sPair c1 c2))
    (G := fun i : ↥(sPair c1 c2) => G i.1) ρ' hρ' (κ₁ := Fin m) (κ₂ := ↥Γ2) β' hβ'
    (fun d => Ival c1 c2 d.1) (fun d => gam2 ρ β W z E c1 c2 d.1) hI
    (fun d => isFormOn_gam2 hρ W z E c1 c2 d.1 ((hΓ2 d.1).1 d.2)) (by
      intro lam
      set μ : Fin m → ZMod p := fun j => if (c1 ∈ β.supp j ∧ c2 ∈ β.supp j) then -lam j else 0 with hμdef
      have hμ : ∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0 := fun i h => by simp [hμdef, h]
      have hfun : (fun y => ρ' y + ∑ j, lam j * β' j y) =
          fun y => gForm ρ β μ (extPt c1 c2 W y) := by
        funext y
        simp only [ρ', β', gForm, hμdef]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : c1 ∈ β.supp j ∧ c2 ∈ β.supp j <;> simp [hj]
      have hb : bias p (fun y => ρ' y + ∑ j, lam j * β' j y) = innerAvg ρ β μ c1 c2 W := by
        rw [hfun]
        unfold bias
        rw [expect_extPt c1 c2 hc W (fun x => ep p (gForm ρ β μ x))]
        rfl
      rw [hb]
      refine lt_of_le_of_lt (hiv μ hμ) ?_
      rw [hcardS, Fintype.card_fin, Fintype.card_coe]
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      refine pow_lt_pow_right₀ (by linarith) ?_
      omega)
  set u : G c1 := y (i1 c1 c2) with hu
  set v : G c2 := y (i2 c1 c2) with hv
  have hext : extPt c1 c2 W y = pt2 W c1 c2 u v := extPt_eq_pt2 c1 c2 hc W y
  have hρuv : ρ (pt2 W c1 c2 u v) = 1 := by rw [← hext]; exact hy1
  -- the slice facts, from the forms `gam2`
  have G1 : ∀ o : Option (Fin m), c1 ∈ spF β o → foF ρ β o (pt2 W c1 c2 u (z c2)) = 0 := by
    intro o ho1
    have h := hy3 ⟨(o, true, true), (hΓ2 _).2 (by simpa using ho1)⟩
    simp [gam2] at h
    rw [pt2_comm W hc]; exact h
  have G2 : ∀ o : Option (Fin m), c1 ∈ spF β o → foF ρ β o (pt2 W c1 c2 u (E c2)) = 0 := by
    intro o ho1
    have h := hy3 ⟨(o, true, false), (hΓ2 _).2 (by simpa using ho1)⟩
    simp [gam2] at h
    rw [pt2_comm W hc]; exact h
  have G3 : ∀ o : Option (Fin m), c2 ∈ spF β o → foF ρ β o (pt2 W c1 c2 (z c1) v) = 0 := by
    intro o ho2
    have h := hy3 ⟨(o, false, true), (hΓ2 _).2 (by simpa using ho2)⟩
    simp [gam2] at h
    exact h
  have G4 : ∀ o : Option (Fin m), c2 ∈ spF β o → foF ρ β o (pt2 W c1 c2 (E c1) v) = 0 := by
    intro o ho2
    have h := hy3 ⟨(o, false, false), (hΓ2 _).2 (by simpa using ho2)⟩
    simp [gam2] at h
    exact h
  -- the components `β_j` on the grid
  have Bu1 : ∀ j, β.comp j (pt2 W c1 c2 u (z c2)) = 0 := fun j => by
    by_cases h : c1 ∈ β.supp j
    · exact G1 (some j) h
    · rw [pt2_const1 (β.isFormOn j) hc h W u (z c1) (z c2)]; exact (kb j).1
  have Bu2 : ∀ j, β.comp j (pt2 W c1 c2 u (E c2)) = 0 := fun j => by
    by_cases h : c1 ∈ β.supp j
    · exact G2 (some j) h
    · rw [pt2_const1 (β.isFormOn j) hc h W u (z c1) (E c2)]; exact (kb j).2.1
  have Bv1 : ∀ j, β.comp j (pt2 W c1 c2 (z c1) v) = 0 := fun j => by
    by_cases h : c2 ∈ β.supp j
    · exact G3 (some j) h
    · rw [pt2_const2 (β.isFormOn j) h W (z c1) v (z c2)]; exact (kb j).1
  have Bv2 : ∀ j, β.comp j (pt2 W c1 c2 (E c1) v) = 0 := fun j => by
    by_cases h : c2 ∈ β.supp j
    · exact G4 (some j) h
    · rw [pt2_const2 (β.isFormOn j) h W (E c1) v (z c2)]; exact (kb j).2.2.1
  have Buv : ∀ j, β.comp j (pt2 W c1 c2 u v) = 0 := fun j => by
    by_cases hj : c1 ∈ β.supp j ∧ c2 ∈ β.supp j
    · have h := hy2 j
      simp only [β', hj, and_self, if_true] at h
      rw [hext] at h
      exact h
    · by_cases h1 : c1 ∈ β.supp j
      · have h2 : c2 ∉ β.supp j := fun h2 => hj ⟨h1, h2⟩
        rw [pt2_const2 (β.isFormOn j) h2 W u v (z c2)]; exact Bu1 j
      · rw [pt2_const1 (β.isFormOn j) hc h1 W u (z c1) v]; exact Bv1 j
  refine ⟨u, v, GridData.mk k11 k12 (G3 none (Finset.mem_univ _)) ?_ ?_ ?_
    (G1 none (Finset.mem_univ _)) (G2 none (Finset.mem_univ _)) hρuv ?_⟩
  · rw [rho_neg hρ hc W (E c1) (z c2), k21, neg_zero]
  · rw [rho_neg hρ hc W (E c1) (E c2), k22, neg_neg]
  · have h4 : ρ (pt2 W c1 c2 (E c1) v) = 0 := G4 none (Finset.mem_univ _)
    rw [rho_neg hρ hc W (E c1) v, h4, neg_zero]
  · intro j X hX Y hY
    have hN : ∀ (b : G c2), β.comp j (pt2 W c1 c2 (E c1) b) = 0 →
        β.comp j (pt2 W c1 c2 (-E c1) b) = 0 := fun b hb => form_neg_zero (β.isFormOn j) hc W (E c1) b hb
    rcases hX with hX | hX | hX <;> rcases hY with hY | hY | hY <;> subst hX <;> subst hY
    · exact (kb j).1
    · exact (kb j).2.1
    · exact Bv1 j
    · exact hN _ (kb j).2.2.1
    · exact hN _ (kb j).2.2.2
    · exact hN _ (Bv2 j)
    · exact Bu1 j
    · exact Bu2 j
    · exact Buv j

end Exists

end RestrictedAPInverse.Extension
