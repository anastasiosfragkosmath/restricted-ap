module

public import RestrictedKAP.PIT.UH4TableA

/-!
# The cleaned list of a triangle of rows ([U, Proposition 5.1] at `d = 4`)

[U] = `halving_UH.tex`.  No `sorry`.

`tri_clean`: for three rows `r_h, r_a, r_b` (cap `R`) of a list `𝔏` strong at `L ≥ 12 ω_*²`, the
`18 R` forms spanning the moving supports of the three rows (binary) and `12 R` linear forms
cutting the boxes `B_h, B_a, B_b` out of `Y(𝔏)` are appended, and `clean_fixed` gives a list
`𝔏''` strong at `L_*` whose `Fixed4` is a cleaning of size `n ≤ 2 W`, `W = (18 ω_* + 12) R`, of
the `Fixed4` of `𝔏`, such that the moving supports of the three rows lie in the binary spaces of
`𝔏''` modulo `van K` (`URow.SupV`; [U, Proposition 5.1(ii)]) and `K = Y(𝔏'') ≤ B_h ⊓ B_a ⊓ B_b`.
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

section Tri

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}
  {m' : ℕ} {J' : Fin m' → Finset (Fin 4)} {φ' : Fin m' → (∀ i, G i) → ZMod p} {R : ℕ}

/-- Unary forms on the four slots, as functions of the point. -/
def unφ (ℓ0 : Fin R → G 0 →ₗ[ZMod p] ZMod p) (ℓ1 : Fin R → G 1 →ₗ[ZMod p] ZMod p)
    (ℓ2 : Fin R → G 2 →ₗ[ZMod p] ZMod p) (ℓ3 : Fin R → G 3 →ₗ[ZMod p] ZMod p) :
    Fin 4 × Fin R → (∀ i, G i) → ZMod p := fun v =>
  match v.1 with
  | 0 => fun x => ℓ0 v.2 (x 0)
  | 1 => fun x => ℓ1 v.2 (x 1)
  | 2 => fun x => ℓ2 v.2 (x 2)
  | 3 => fun x => ℓ3 v.2 (x 3)

theorem unφ_proper (ℓ0 : Fin R → G 0 →ₗ[ZMod p] ZMod p) (ℓ1 : Fin R → G 1 →ₗ[ZMod p] ZMod p)
    (ℓ2 : Fin R → G 2 →ₗ[ZMod p] ZMod p) (ℓ3 : Fin R → G 3 →ₗ[ZMod p] ZMod p)
    (v : Fin 4 × Fin R) :
    ({v.1} : Finset (Fin 4)).Nonempty ∧ ({v.1} : Finset (Fin 4))ᶜ.Nonempty ∧
      IsFormOn p {v.1} (unφ ℓ0 ℓ1 ℓ2 ℓ3 v) := by
  obtain ⟨u, e⟩ := v
  fin_cases u
  · exact ⟨Finset.singleton_nonempty _, (by decide : ({0} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_slot 0 (ℓ0 e)⟩
  · exact ⟨Finset.singleton_nonempty _, (by decide : ({1} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_slot 1 (ℓ1 e)⟩
  · exact ⟨Finset.singleton_nonempty _, (by decide : ({2} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_slot 2 (ℓ2 e)⟩
  · exact ⟨Finset.singleton_nonempty _, (by decide : ({3} : Finset (Fin 4))ᶜ.Nonempty),
      isFormOn_slot 3 (ℓ3 e)⟩

/-- The supports of the forms appended for a triangle. -/
def triJ (R : ℕ) : Fin 3 × (Fin 6 × Fin R ⊕ Fin 4 × Fin R) → Finset (Fin 4) := fun q =>
  Sum.elim (rowJ R) (fun v => {v.1}) q.2

/-- The forms appended for a triangle. -/
def triφ (f : Fin 3 → Fin 6 × Fin R → (∀ i, G i) → ZMod p)
    (g : Fin 3 → Fin 4 × Fin R → (∀ i, G i) → ZMod p) :
    Fin 3 × (Fin 6 × Fin R ⊕ Fin 4 × Fin R) → (∀ i, G i) → ZMod p := fun q =>
  Sum.elim (f q.1) (g q.1) q.2

theorem triW (ωs : ℝ) (R : ℕ) :
    ∑ k : Fin 3 × (Fin 6 × Fin R ⊕ Fin 4 × Fin R), ωs ^ ((triJ R k).card - 1) =
      3 * (6 * R * ωs + 4 * R) := by
  rw [Fintype.sum_prod_type]
  simp only [triJ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rowJ_card,
    Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

variable {Th : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)}
  {f : Fin 3 → Fin 6 × Fin R → (∀ i, G i) → ZMod p}
  {g : Fin 3 → Fin 4 × Fin R → (∀ i, G i) → ZMod p}

theorem URow.exists_cuts (r : URow J φ Th R) :
    ∃ (ℓ0 : Fin R → G 0 →ₗ[ZMod p] ZMod p) (ℓ1 : Fin R → G 1 →ₗ[ZMod p] ZMod p)
      (ℓ2 : Fin R → G 2 →ₗ[ZMod p] ZMod p) (ℓ3 : Fin R → G 3 →ₗ[ZMod p] ZMod p),
      (∀ x ∈ yBox J φ 0, (∀ k, ℓ0 k x = 0) → x ∈ r.K.s1) ∧
      (∀ x ∈ yBox J φ 1, (∀ k, ℓ1 k x = 0) → x ∈ r.K.s2) ∧
      (∀ x ∈ yBox J φ 2, (∀ k, ℓ2 k x = 0) → x ∈ r.K.s3) ∧
      (∀ x ∈ yBox J φ 3, (∀ k, ℓ3 k x = 0) → x ∈ r.K.s4) := by
  have h0 := r.hK
  rw [cd4_toBox4] at h0
  obtain ⟨ℓ0, c0⟩ := exists_cut_forms (yBox J φ 0) r.K.s1 (R := R) (by omega)
  obtain ⟨ℓ1, c1⟩ := exists_cut_forms (yBox J φ 1) r.K.s2 (R := R) (by omega)
  obtain ⟨ℓ2, c2⟩ := exists_cut_forms (yBox J φ 2) r.K.s3 (R := R) (by omega)
  obtain ⟨ℓ3, c3⟩ := exists_cut_forms (yBox J φ 3) r.K.s4 (R := R) (by omega)
  exact ⟨ℓ0, ℓ1, ℓ2, ℓ3, c0, c1, c2, c3⟩

/-- The appended moving supports of a row lie in the binary spaces of the cleaned list modulo
the forms vanishing on its box ([U, Proposition 5.1(ii)]). -/
theorem tri_supV (hPe : ProperFactors p (extJ J (triJ R)) (extφ φ (triφ f g)))
    (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens (extJ J (triJ R)) (extφ φ (triφ f g))) (gens J' φ'))
    {L' : ℕ} (hs' : Slopes4 J' φ' L') (i : Fin 3) (r : URow J φ Th R) (hf : f i = rowφ r) :
    r.SupV (fixedOf hs') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact appended_bil_mem hPe hP' hG (a := 0) (b := 1) (by decide) (r.u12 e)
      (i, Sum.inl (0, e)) rfl (by show f i (0, e) = _; rw [hf]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact appended_bil_mem hPe hP' hG (a := 2) (b := 3) (by decide) (r.u34 e)
      (i, Sum.inl (1, e)) rfl (by show f i (1, e) = _; rw [hf]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact appended_bil_mem hPe hP' hG (a := 0) (b := 2) (by decide) (r.u13 e)
      (i, Sum.inl (2, e)) rfl (by show f i (2, e) = _; rw [hf]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact appended_bil_mem hPe hP' hG (a := 1) (b := 3) (by decide) (r.u24 e)
      (i, Sum.inl (3, e)) rfl (by show f i (3, e) = _; rw [hf]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact appended_bil_mem hPe hP' hG (a := 0) (b := 3) (by decide) (r.u14 e)
      (i, Sum.inl (4, e)) rfl (by show f i (4, e) = _; rw [hf]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact appended_bil_mem hPe hP' hG (a := 1) (b := 2) (by decide) (r.u23 e)
      (i, Sum.inl (5, e)) rfl (by show f i (5, e) = _; rw [hf]; rfl)

/-- The box of the cleaned list lies in the box of a row whose cutting forms were appended. -/
theorem tri_box (hP : ProperFactors p J φ)
    (hPe : ProperFactors p (extJ J (triJ R)) (extφ φ (triφ f g)))
    (hP' : ProperFactors p J' φ')
    (hG : GenLE p (gens (extJ J (triJ R)) (extφ φ (triφ f g))) (gens J' φ'))
    (i : Fin 3) (r : URow J φ Th R)
    (ℓ0 : Fin R → G 0 →ₗ[ZMod p] ZMod p) (ℓ1 : Fin R → G 1 →ₗ[ZMod p] ZMod p)
    (ℓ2 : Fin R → G 2 →ₗ[ZMod p] ZMod p) (ℓ3 : Fin R → G 3 →ₗ[ZMod p] ZMod p)
    (hg : g i = unφ ℓ0 ℓ1 ℓ2 ℓ3)
    (c0 : ∀ x ∈ yBox J φ 0, (∀ k, ℓ0 k x = 0) → x ∈ r.K.s1)
    (c1 : ∀ x ∈ yBox J φ 1, (∀ k, ℓ1 k x = 0) → x ∈ r.K.s2)
    (c2 : ∀ x ∈ yBox J φ 2, (∀ k, ℓ2 k x = 0) → x ∈ r.K.s3)
    (c3 : ∀ x ∈ yBox J φ 3, (∀ k, ℓ3 k x = 0) → x ∈ r.K.s4) :
    (toBox4 (yBox J' φ')).le r.K := by
  have hGJ : GenLE p (gens J φ) (gens J' φ') := genLE_trans (genLE_ext _ _) hG
  have hY := Transfer.yBox_le_of_genLE hP hP' hGJ
  refine ⟨fun x hx => c0 x (hY 0 hx) fun k => ?_, fun x hx => c1 x (hY 1 hx) fun k => ?_,
    fun x hx => c2 x (hY 2 hx) fun k => ?_, fun x hx => c3 x (hY 3 hx) fun k => ?_⟩
  · have h := appended_un_van hPe hP' hG (u := 0) (i, Sum.inr (0, k)) rfl (vec4 x 0 0 0) hx
    have e : triφ f g (i, Sum.inr (0, k)) = fun y => ℓ0 k (y 0) := by
      show g i (0, k) = _
      rw [hg]; rfl
    rw [e] at h
    exact h
  · have h := appended_un_van hPe hP' hG (u := 1) (i, Sum.inr (1, k)) rfl (vec4 0 x 0 0) hx
    have e : triφ f g (i, Sum.inr (1, k)) = fun y => ℓ1 k (y 1) := by
      show g i (1, k) = _
      rw [hg]; rfl
    rw [e] at h
    exact h
  · have h := appended_un_van hPe hP' hG (u := 2) (i, Sum.inr (2, k)) rfl (vec4 0 0 x 0) hx
    have e : triφ f g (i, Sum.inr (2, k)) = fun y => ℓ2 k (y 2) := by
      show g i (2, k) = _
      rw [hg]; rfl
    rw [e] at h
    exact h
  · have h := appended_un_van hPe hP' hG (u := 3) (i, Sum.inr (3, k)) rfl (vec4 0 0 0 x) hx
    have e : triφ f g (i, Sum.inr (3, k)) = fun y => ℓ3 k (y 3) := by
      show g i (3, k) = _
      rw [hg]; rfl
    rw [e] at h
    exact h

/-- **The cleaned list of a triangle of rows** (see the file docstring). -/
theorem tri_clean {Ls ωs L : ℝ} (hreg : RegOK p 4 Ls ωs) (hLs : 0 ≤ Ls) (hω : 1 ≤ ωs)
    (hL : 12 * ωs ^ 2 ≤ L) (hL0 : 0 ≤ L) (hs : StrongList p L J φ)
    {Th Ta Tb : Ten (ZMod p) (G 0) (G 1) (G 2) (G 3)} (rh : URow J φ Th R) (ra : URow J φ Ta R)
    (rb : URow J φ Tb R) :
    ∃ (m' : ℕ) (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p)
      (hs' : StrongList p Ls J' φ') (n : ℕ),
      (n : ℝ) ≤ 2 * (3 * (6 * R * ωs + 4 * R)) ∧
      Clean (fixedOf (slopes4_of_strong hL0 hs)) (fixedOf (slopes4_of_strong hLs hs')) n ∧
      rh.SupV (fixedOf (slopes4_of_strong hLs hs')) ∧
      ra.SupV (fixedOf (slopes4_of_strong hLs hs')) ∧
      rb.SupV (fixedOf (slopes4_of_strong hLs hs')) ∧
      (toBox4 (yBox J' φ')).le rh.K ∧ (toBox4 (yBox J' φ')).le ra.K ∧
      (toBox4 (yBox J' φ')).le rb.K := by
  obtain ⟨a0, a1, a2, a3, ca0, ca1, ca2, ca3⟩ := rh.exists_cuts
  obtain ⟨b0, b1, b2, b3, cb0, cb1, cb2, cb3⟩ := ra.exists_cuts
  obtain ⟨d0, d1, d2, d3, cd0, cd1, cd2, cd3⟩ := rb.exists_cuts
  have hn : ∀ k, (triJ R k).Nonempty ∧ (triJ R k)ᶜ.Nonempty ∧
      IsFormOn p (triJ R k) (triφ ![rowφ rh, rowφ ra, rowφ rb]
        ![unφ a0 a1 a2 a3, unφ b0 b1 b2 b3, unφ d0 d1 d2 d3] k) := by
    rintro ⟨i, q | v⟩
    · fin_cases i
      · exact rowφ_proper rh q
      · exact rowφ_proper ra q
      · exact rowφ_proper rb q
    · fin_cases i
      · exact unφ_proper a0 a1 a2 a3 v
      · exact unφ_proper b0 b1 b2 b3 v
      · exact unφ_proper d0 d1 d2 d3 v
  obtain ⟨m', J', φ', hs', n, hG, hn2, hcl⟩ := clean_fixed hreg hLs hω hL hL0 hs hn
  have hPe := proper_ext hs.1 hn
  rw [triW] at hn2
  exact ⟨m', J', φ', hs', n, hn2, hcl, tri_supV hPe hs'.1 hG _ 0 rh rfl,
    tri_supV hPe hs'.1 hG _ 1 ra rfl, tri_supV hPe hs'.1 hG _ 2 rb rfl,
    tri_box hs.1 hPe hs'.1 hG 0 rh a0 a1 a2 a3 rfl ca0 ca1 ca2 ca3,
    tri_box hs.1 hPe hs'.1 hG 1 ra b0 b1 b2 b3 rfl cb0 cb1 cb2 cb3,
    tri_box hs.1 hPe hs'.1 hG 2 rb d0 d1 d2 d3 rfl cd0 cd1 cd2 cd3⟩

end Tri

end RestrictedKAP.PIT.Thm14.UH4
