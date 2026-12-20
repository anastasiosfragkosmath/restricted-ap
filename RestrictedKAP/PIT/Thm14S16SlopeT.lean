module

public import RestrictedKAP.PIT.Thm14S16Slope

/-!
# Arity four, stage (S1): `HasSlope` on triples gives `SlopeT`

`evT`, `tS`: the space of ternary forms of the list with support exactly `{a, b, c}`;
`slopeT_of_hasSlope`: `HasSlope p J₀ φ₀ {a, b, c} L` gives the slope `⌊L⌋` of `tS a b c` for the
relative slice rank on the box `yBox a × yBox b × yBox c` (`Thm14.SlopeT`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14S16
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (slotLin slotLin_eq slotLin_apply lin_of_form isFormOn_slot
  isFormOn_fix decomp exists_cutmap prOn_of_fintype inIdealOf_indexed cdim)
open RestrictedKAP.PIT.Thm14 (Bil Ten Tri van SlopeS SlopeT Low3)
open RestrictedKAP.PIT.RanSteps.Ledger (isFormOn_sum isFormOn_zero isFormOn_add isFormOn_smul
  isFormOn_mul)

section SlopeT

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin d)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- The ternary forms of the list with support `{a, b, c}`, as a map from labels. -/
def evT (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (a b c : Fin d) :
    (Fin m₀ → ZMod p) →ₗ[ZMod p] Tri (ZMod p) (G a) (G b) (G c) :=
  ∑ j : Fin m₀, if J₀ j = {a, b, c} then (LinearMap.proj j).smulRight (triOf (φ₀ j) a b c) else 0

/-- **The space `𝒯^{abc}`** of ternary forms with support `{a, b, c}`. -/
def tS (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (a b c : Fin d) :
    Submodule (ZMod p) (Tri (ZMod p) (G a) (G b) (G c)) :=
  LinearMap.range (evT J₀ φ₀ a b c)

theorem evT_eval (hP : ProperFactors p J₀ φ₀) {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (l : Fin m₀ → ZMod p) (x : ∀ i, G i) :
    evT J₀ φ₀ a b c l (x a) (x b) (x c) = ∑ j, if J₀ j = {a, b, c} then l j * φ₀ j x else 0 := by
  unfold evT
  rw [LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [triOf_apply hab hac hbc (h ▸ (hP j).2.2) x]
  · simp

theorem evT_proj {a b c : Fin d} (l : Fin m₀ → ZMod p) :
    evT J₀ φ₀ a b c (projSupp J₀ {a, b, c} l) = evT J₀ φ₀ a b c l := by
  unfold evT
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp [projSupp_apply, h]
  · simp

theorem exists_secB (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p)
    (a b : Fin d) : ∃ s : ↥(qS J₀ φ₀ a b) →ₗ[ZMod p] (Fin m₀ → ZMod p),
      ∀ z, evB J₀ φ₀ a b (s z) = z := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (evB J₀ φ₀ a b).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  exact ⟨s, fun z => congrArg Subtype.val (LinearMap.congr_fun hs z)⟩

theorem sdiff_ab {a b c : Fin d} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin d)) \ {a, b} = {c} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h, h'⟩
    · exact absurd (Or.inl h) h'
    · exact absurd (Or.inr h) h'
    · exact h
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), by rintro (h | h) <;> [exact hac h.symm; exact hbc h.symm]⟩

theorem sdiff_ac {a b c : Fin d} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin d)) \ {a, c} = {b} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h, h'⟩
    · exact absurd (Or.inl h) h'
    · exact h
    · exact absurd (Or.inr h) h'
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), by rintro (h | h) <;> [exact hab h.symm; exact hbc h]⟩

theorem sdiff_bc {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset (Fin d)) \ {b, c} = {a} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h, h'⟩
    · exact h
    · exact absurd (Or.inl h) h'
    · exact absurd (Or.inr h) h'
  · rintro rfl
    exact ⟨Or.inl rfl, by rintro (h | h) <;> [exact hab h; exact hac h]⟩

theorem triple_card {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 ≤ ({a, b, c} : Finset (Fin d)).card := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  omega

theorem ssub_ab {a b c : Fin d} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b} : Finset (Fin d)) ⊂ {a, b, c} := by
  rw [Finset.ssubset_iff]
  refine ⟨c, by simp [hac.symm, hbc.symm], ?_⟩
  intro y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem ssub_ac {a b c : Fin d} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, c} : Finset (Fin d)) ⊂ {a, b, c} := by
  rw [Finset.ssubset_iff]
  refine ⟨b, by simp [hab.symm, hbc], ?_⟩
  intro y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem ssub_bc {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) :
    ({b, c} : Finset (Fin d)) ⊂ {a, b, c} := by
  rw [Finset.ssubset_iff]
  refine ⟨a, by simp [hab, hac], ?_⟩
  intro y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **`HasSlope` on the triple `{a, b, c}` gives the slope of `𝒯^{abc}` for the relative slice
rank on the box of the unary factors.** -/
theorem slopeT_of_hasSlope (hP : ProperFactors p J₀ φ₀) {a b c : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {L : ℝ} (hL : 0 ≤ L) (hs : HasSlope p J₀ φ₀ {a, b, c} L) :
    SlopeT (yBox J₀ φ₀ a) (yBox J₀ φ₀ b) (yBox J₀ φ₀ c) ⌊L⌋₊ (qS J₀ φ₀ a b) (qS J₀ φ₀ a c)
      (qS J₀ φ₀ b c) (tS J₀ φ₀ a b c) := by
  classical
  intro T hT hpos0
  obtain ⟨W, hWπ, hWe, hWr⟩ := exists_lift (evT J₀ φ₀ a b c) (projSupp J₀ {a, b, c})
    (fun l => evT_proj l) (fun l => projSupp_idem _ l) T hT
  have hpos : 0 < finrank (ZMod p) W := by rw [hWr]; exact hpos0
  obtain ⟨l, hlW, hl⟩ := hs W (fun l hl j hj => by
    have := congrFun (hWπ l hl) j
    rw [projSupp_apply] at this
    by_contra hne
    rw [if_neg hne] at this
    exact hj this.symm) hpos
  refine ⟨evT J₀ φ₀ a b c l, hWe l hlW, ?_⟩
  intro N1 N2 N3 h1 h2 h3 hlow
  by_contra hcon
  push Not at hcon
  obtain ⟨c3, c2, c1, m3, m2, m1, hrel⟩ := hlow
  have hlsupp : ∀ j, l j ≠ 0 → J₀ j = {a, b, c} := fun j hj => by
    have := congrFun (hWπ l hlW) j
    rw [projSupp_apply] at this
    by_contra hne
    rw [if_neg hne] at this
    exact hj this.symm
  set α : (∀ i, G i) → ZMod p := fun x => ∑ j, l j * φ₀ j x with hα
  have hαf : IsFormOn p {a, b, c} α := isFormOn_label hP l hlsupp
  have hev : ∀ x : ∀ i, G i, α x = evT J₀ φ₀ a b c l (x a) (x b) (x c) := fun x => by
    rw [evT_eval hP hab hac hbc]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : J₀ j = {a, b, c}
    · simp [h]
    · have : l j = 0 := by
        by_contra hne
        exact h (hlsupp j hne)
      simp [h, this]
  -- sections
  obtain ⟨sab, hsab⟩ := exists_secB J₀ φ₀ a b
  obtain ⟨sac, hsac⟩ := exists_secB J₀ φ₀ a c
  obtain ⟨sbc, hsbc⟩ := exists_secB J₀ φ₀ b c
  set lam3 : G c →ₗ[ZMod p] (Fin m₀ → ZMod p) := sab ∘ₗ c3.codRestrict (qS J₀ φ₀ a b) m3 with hlam3
  set lam2 : G b →ₗ[ZMod p] (Fin m₀ → ZMod p) := sac ∘ₗ c2.codRestrict (qS J₀ φ₀ a c) m2 with hlam2
  set lam1 : G a →ₗ[ZMod p] (Fin m₀ → ZMod p) := sbc ∘ₗ c1.codRestrict (qS J₀ φ₀ b c) m1 with hlam1
  have e3 : ∀ z, evB J₀ φ₀ a b (lam3 z) = c3 z := fun z => by
    simp only [hlam3, LinearMap.comp_apply]
    exact hsab _
  have e2 : ∀ z, evB J₀ φ₀ a c (lam2 z) = c2 z := fun z => by
    simp only [hlam2, LinearMap.comp_apply]
    exact hsac _
  have e1 : ∀ z, evB J₀ φ₀ b c (lam1 z) = c1 z := fun z => by
    simp only [hlam1, LinearMap.comp_apply]
    exact hsbc _
  set ψ : Fin m₀ → (∀ i, G i) → ZMod p := fun j x =>
    ((if J₀ j = {a, b} then lam3 (x c) j else 0) + (if J₀ j = {a, c} then lam2 (x b) j else 0)) +
      (if J₀ j = {b, c} then lam1 (x a) j else 0) with hψ
  set E : (∀ i, G i) → ZMod p := fun x =>
    (c3 (x c) (x a) (x b) + c2 (x b) (x a) (x c)) + c1 (x a) (x b) (x c) with hE
  have hsumψ : ∀ x, ∑ j, φ₀ j x * ψ j x = E x := fun x => by
    have q3 := evB_eval hP hab (lam3 (x c)) x
    have q2 := evB_eval hP hac (lam2 (x b)) x
    have q1 := evB_eval hP hbc (lam1 (x a)) x
    rw [e3] at q3
    rw [e2] at q2
    rw [e1] at q1
    simp only [hE, q3, q2, q1, hψ, mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp [mul_comm]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp [mul_comm]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp [mul_comm]
  set f : (∀ i, G i) → ZMod p := fun x => α x + (-1) * E x with hf
  have hEf : IsFormOn p {a, b, c} E := by
    have g3 := isFormOn_tri (p := p) hab hac hbc (fun u v w => c3 w u v)
      (fun v w u u' => by simp) (fun u w v v' => by simp) (fun u v w w' => by simp)
    have g2 := isFormOn_tri (p := p) hab hac hbc (fun u v w => c2 v u w)
      (fun v w u u' => by simp) (fun u w v v' => by simp) (fun u v w w' => by simp)
    have g1 := isFormOn_tri (p := p) hab hac hbc (fun u v w => c1 u v w)
      (fun v w u u' => by simp) (fun u w v v' => by simp) (fun u v w w' => by simp)
    exact isFormOn_add (isFormOn_add g3 g2) g1
  have hff : IsFormOn p {a, b, c} f := isFormOn_add hαf (isFormOn_smul _ hEf)
  set Nf : ∀ i, Submodule (ZMod p) (G i) :=
    Function.update (Function.update (Function.update (fun i => (⊤ : Submodule (ZMod p) (G i))) a N1)
      b N2) c N3 with hNf
  have hNc : Nf c = N3 := by rw [hNf, Function.update_self]
  have hNb : Nf b = N2 := by rw [hNf, Function.update_of_ne hbc, Function.update_self]
  have hNa : Nf a = N1 := by
    rw [hNf, Function.update_of_ne hac, Function.update_of_ne hab, Function.update_self]
  have hbox := box_relrank hP (triple_card hab hac hbc) hff Nf (fun x hx => by
    have ha := hx a (by simp)
    have hb := hx b (by simp)
    have hc := hx c (by simp)
    rw [hNa] at ha
    rw [hNb] at hb
    rw [hNc] at hc
    have := hrel (x a) ha.2 (x b) hb.2 (x c) hc.2
    simp only [hf, hE, hev x, this]
    ring)
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, hNa, hNb, hNc] at hbox
  obtain ⟨E', hE', ψu, hψu, hfx⟩ := hbox
  refine hl _ ?_ ⟨E', hE', fun j => ψu j + ψ j, ?_, ?_⟩
  · have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL
    rw [hWr]
    calc ((cdim (yBox J₀ φ₀ a) N1 + (cdim (yBox J₀ φ₀ b) N2 + cdim (yBox J₀ φ₀ c) N3) : ℕ) : ℝ)
        ≤ ((⌊L⌋₊ * finrank (ZMod p) T : ℕ) : ℝ) := by
          exact_mod_cast (by omega : cdim (yBox J₀ φ₀ a) N1 + (cdim (yBox J₀ φ₀ b) N2 +
            cdim (yBox J₀ φ₀ c) N3) ≤ ⌊L⌋₊ * finrank (ZMod p) T)
      _ = (⌊L⌋₊ : ℝ) * finrank (ZMod p) T := by push_cast; ring
      _ ≤ L * finrank (ZMod p) T := by gcongr
  · intro j hj
    have hjs := (Finset.mem_filter.1 hj).2
    refine isFormOn_add (hψu j hj) ?_
    refine isFormOn_add (isFormOn_add ?_ ?_) ?_
    · by_cases h : J₀ j = {a, b}
      · simp only [h, if_true]
        rw [sdiff_ab hac hbc]
        exact isFormOn_slot c (LinearMap.proj j ∘ₗ lam3)
      · simp only [h, if_false]
        exact isFormOn_zero _
    · by_cases h : J₀ j = {a, c}
      · simp only [h, if_true]
        rw [sdiff_ac hab hbc]
        exact isFormOn_slot b (LinearMap.proj j ∘ₗ lam2)
      · simp only [h, if_false]
        exact isFormOn_zero _
    · by_cases h : J₀ j = {b, c}
      · simp only [h, if_true]
        rw [sdiff_bc hab hac]
        exact isFormOn_slot a (LinearMap.proj j ∘ₗ lam1)
      · simp only [h, if_false]
        exact isFormOn_zero _
  · intro x
    have hfx' := hfx x
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin m₀)), j ∉ Finset.univ.filter
        (fun j => J₀ j ⊂ {a, b, c}) → φ₀ j x * ψ j x = 0 := by
      intro j _ hj
      have hn : ¬ J₀ j ⊂ {a, b, c} := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have s1 : J₀ j ≠ {a, b} := fun h => hn (by rw [h]; exact ssub_ab hac hbc)
      have s2 : J₀ j ≠ {a, c} := fun h => hn (by rw [h]; exact ssub_ac hab hbc)
      have s3 : J₀ j ≠ {b, c} := fun h => hn (by rw [h]; exact ssub_bc hab hac)
      simp [hψ, s1, s2, s3]
    have hsub := Finset.sum_subset (Finset.filter_subset (fun j => J₀ j ⊂ {a, b, c})
      (Finset.univ : Finset (Fin m₀))) hzero
    have : ∑ j ∈ Finset.univ.filter (fun j => J₀ j ⊂ {a, b, c}), φ₀ j x * (ψu j x + ψ j x) =
        ∑ j ∈ Finset.univ.filter (fun j => J₀ j ⊂ {a, b, c}), φ₀ j x * ψu j x + E x := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hsub, hsumψ]
    show α x - E' x = ∑ j ∈ Finset.univ.filter (fun j => J₀ j ⊂ {a, b, c}),
      φ₀ j x * (ψu j x + ψ j x)
    rw [this, ← hfx']
    simp only [hf]
    ring

end SlopeT

end RestrictedKAP.PIT.Thm14S16
