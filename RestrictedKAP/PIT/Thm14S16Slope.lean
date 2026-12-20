module

public import RestrictedKAP.PIT.Thm14S16Forms

/-!
# Arity four, stage (S1): `HasSlope` on pairs gives `SlopeS`

`evB`, `qS`: the space of binary forms of the list with support exactly `{a, b}`;
`slopeS_of_hasSlope`: `HasSlope p J₀ φ₀ {a, b} L` gives the strict common-box slope `⌊L⌋` of `qS a b`
on the box `yBox a × yBox b` (`Thm14.SlopeS`).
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

section Lift

variable {F : Type} [Field F] {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U]
  [Module F U]

/-- Lifting a subspace of the range of `e` to a subspace of `V` of the same dimension, inside the
fixed set of an idempotent `π` with `e ∘ π = e`. -/
theorem exists_lift (e : V →ₗ[F] U) (π : V →ₗ[F] V) (hπ : ∀ c, e (π c) = e c)
    (hππ : ∀ c, π (π c) = π c) (T : Submodule F U) (hT : T ≤ LinearMap.range e) :
    ∃ W : Submodule F V, (∀ c ∈ W, π c = c) ∧ (∀ c ∈ W, e c ∈ T) ∧
      Module.finrank F W = Module.finrank F T := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective e.rangeRestrict
    (LinearMap.range_rangeRestrict e)
  have hs' : ∀ z, e (s z) = z := fun z => by
    have := congrArg (fun f => (f z : U)) hs
    simpa using this
  set f : LinearMap.range e →ₗ[F] V := π ∘ₗ s with hf
  have hf' : ∀ z, e (f z) = z := fun z => by simp [hf, hπ, hs']
  have hinj : Function.Injective f := fun z z' h => by
    apply Subtype.ext
    rw [← hf' z, ← hf' z', h]
  set T' : Submodule F (LinearMap.range e) := T.comap (LinearMap.range e).subtype with hT'
  refine ⟨T'.map f, ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    simp [hf, hππ]
  · rintro _ ⟨z, hz, rfl⟩
    rw [hf']
    exact hz
  · rw [(Submodule.equivMapOfInjective f hinj T').finrank_eq.symm]
    exact (Submodule.comapSubtypeEquivOfLe hT).finrank_eq

end Lift

section Forms2

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin d)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- The bilinear forms of the list with support `{a, b}`, as a map from labels. -/
def evB (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (a b : Fin d) :
    (Fin m₀ → ZMod p) →ₗ[ZMod p] Bil (ZMod p) (G a) (G b) :=
  ∑ j : Fin m₀, if J₀ j = {a, b} then (LinearMap.proj j).smulRight (bilOf (φ₀ j) a b) else 0

/-- **The space `𝒬^{ab}`** of binary forms with support `{a, b}`. -/
def qS (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (a b : Fin d) :
    Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)) :=
  LinearMap.range (evB J₀ φ₀ a b)

theorem evB_eval (hP : ProperFactors p J₀ φ₀) {a b : Fin d} (hab : a ≠ b)
    (c : Fin m₀ → ZMod p) (x : ∀ i, G i) :
    evB J₀ φ₀ a b c (x a) (x b) = ∑ j, if J₀ j = {a, b} then c j * φ₀ j x else 0 := by
  unfold evB
  rw [LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [bilOf_apply hab (h ▸ (hP j).2.2) x]
  · simp

theorem sdiff_pair {a b : Fin d} : ({a, b} : Finset (Fin d)) ⊂ {a, b} ∪ {a, b} → True :=
  fun _ => trivial

/-- A function of the slots `a, b` that is additive in each is a form on `{a, b}`. -/
theorem isFormOn_bil {a b : Fin d} (hab : a ≠ b) (g : G a → G b → ZMod p)
    (h1 : ∀ v u u', g (u + u') v = g u v + g u' v) (h2 : ∀ u v v', g u (v + v') = g u v + g u v') :
    IsFormOn p {a, b} (fun x => g (x a) (x b)) := by
  refine ⟨fun x y h => ?_, fun i hi x u v => ?_⟩
  · simp only [h a (by simp), h b (by simp)]
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · simp [hab, hab.symm, h1]
    · obtain rfl := Finset.mem_singleton.1 hi
      simp [hab, hab.symm, h2]

/-- A function of the slots `a, b, c` that is additive in each is a form on `{a, b, c}`. -/
theorem isFormOn_tri {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : G a → G b → G c → ZMod p)
    (h1 : ∀ v w u u', g (u + u') v w = g u v w + g u' v w)
    (h2 : ∀ u w v v', g u (v + v') w = g u v w + g u v' w)
    (h3 : ∀ u v w w', g u v (w + w') = g u v w + g u v w') :
    IsFormOn p {a, b, c} (fun x => g (x a) (x b) (x c)) := by
  refine ⟨fun x y h => ?_, fun i hi x u v => ?_⟩
  · simp only [h a (by simp), h b (by simp), h c (by simp)]
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · simp [hab, hac, hab.symm, hac.symm, h1]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [hab, hbc, hab.symm, hbc.symm, h2]
      · obtain rfl := Finset.mem_singleton.1 hi
        simp [hac, hbc, hac.symm, hbc.symm, h3]

/-- The label form of a label supported on `I`. -/
theorem isFormOn_label (hP : ProperFactors p J₀ φ₀) {I : Finset (Fin d)} (c : Fin m₀ → ZMod p)
    (hc : ∀ j, c j ≠ 0 → J₀ j = I) : IsFormOn p I (fun x => ∑ j, c j * φ₀ j x) := by
  refine isFormOn_sum _ (fun j x => c j * φ₀ j x) (fun j _ => ?_)
  by_cases h0 : c j = 0
  · simp only [h0, zero_mul]
    exact isFormOn_zero _
  · exact isFormOn_smul _ (hc j h0 ▸ (hP j).2.2)

end Forms2

section SlopeS

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin d)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p}

/-- The projection of labels onto those with support `I`. -/
def projSupp (J₀ : Fin m₀ → Finset (Fin d)) (I : Finset (Fin d)) :
    (Fin m₀ → ZMod p) →ₗ[ZMod p] (Fin m₀ → ZMod p) :=
  LinearMap.pi fun j => if J₀ j = I then LinearMap.proj j else 0

theorem projSupp_apply (I : Finset (Fin d)) (c : Fin m₀ → ZMod p) (j : Fin m₀) :
    projSupp J₀ I c j = if J₀ j = I then c j else 0 := by
  unfold projSupp
  rw [LinearMap.pi_apply]
  split_ifs <;> simp

theorem projSupp_idem (I : Finset (Fin d)) (c : Fin m₀ → ZMod p) :
    projSupp J₀ I (projSupp J₀ I c) = projSupp J₀ I c := by
  funext j
  simp only [projSupp_apply]
  split_ifs <;> rfl

theorem evB_proj {a b : Fin d} (c : Fin m₀ → ZMod p) :
    evB J₀ φ₀ a b (projSupp J₀ {a, b} c) = evB J₀ φ₀ a b c := by
  unfold evB
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp [projSupp_apply, h]
  · simp

theorem pair_card {a b : Fin d} (hab : a ≠ b) : 2 ≤ ({a, b} : Finset (Fin d)).card := by
  rw [Finset.card_pair hab]

/-- **`HasSlope` on the pair `{a, b}` gives the strict slope of `𝒬^{ab}` on the box of the unary
factors.** -/
theorem slopeS_of_hasSlope (hP : ProperFactors p J₀ φ₀) {a b : Fin d} (hab : a ≠ b) {L : ℝ}
    (hs : HasSlope p J₀ φ₀ {a, b} L) :
    SlopeS (yBox J₀ φ₀ a) (yBox J₀ φ₀ b) ⌊L⌋₊ (qS J₀ φ₀ a b) := by
  classical
  intro T hT N1 N2 h1 h2 hv
  by_contra hcon
  push Not at hcon
  obtain ⟨W, hWπ, hWe, hWr⟩ := exists_lift (evB J₀ φ₀ a b) (projSupp J₀ {a, b})
    (fun c => evB_proj c) (fun c => projSupp_idem _ c) T hT
  have hpos : 0 < finrank (ZMod p) W := by
    rw [hWr]
    by_contra h0
    have : finrank (ZMod p) T = 0 := by omega
    rw [this] at hcon
    simp at hcon
  obtain ⟨c, hcW, hc⟩ := hs W (fun c hc j hj => by
    have := congrFun (hWπ c hc) j
    rw [projSupp_apply] at this
    by_contra hne
    rw [if_neg hne] at this
    exact hj this.symm) hpos
  set α : (∀ i, G i) → ZMod p := fun x => ∑ j, c j * φ₀ j x with hα
  have hcsupp : ∀ j, c j ≠ 0 → J₀ j = {a, b} := fun j hj => by
    have := congrFun (hWπ c hcW) j
    rw [projSupp_apply] at this
    by_contra hne
    rw [if_neg hne] at this
    exact hj this.symm
  have hαf : IsFormOn p {a, b} α := isFormOn_label hP c hcsupp
  set Nf : ∀ i, Submodule (ZMod p) (G i) :=
    Function.update (Function.update (fun i => (⊤ : Submodule (ZMod p) (G i))) a N1) b N2 with hNf
  have hNa : Nf a = N1 := by
    rw [hNf, Function.update_of_ne hab, Function.update_self]
  have hNb : Nf b = N2 := by
    rw [hNf, Function.update_self]
  have hq : evB J₀ φ₀ a b c ∈ T := hWe c hcW
  have hev : ∀ x : ∀ i, G i, α x = evB J₀ φ₀ a b c (x a) (x b) := fun x => by
    rw [evB_eval hP hab]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : J₀ j = {a, b}
    · simp [h]
    · have : c j = 0 := by
        by_contra hne
        exact h (hcsupp j hne)
      simp [h, this]
  have hrel := box_relrank hP (pair_card hab) hαf Nf (fun x hx => by
    rw [hev x]
    have ha := hx a (by simp)
    have hb := hx b (by simp)
    rw [hNa] at ha
    rw [hNb] at hb
    exact hv hq (x a) ha.2 (x b) hb.2)
  rw [Finset.sum_pair hab, hNa, hNb] at hrel
  refine hc _ ?_ hrel
  have hfl : (⌊L⌋₊ : ℝ) ≤ L := by
    refine Nat.floor_le ?_
    by_contra hneg
    push Not at hneg
    have : ⌊L⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    rw [this] at hcon
    simp at hcon
  rw [hWr]
  calc ((cdim (yBox J₀ φ₀ a) N1 + cdim (yBox J₀ φ₀ b) N2 : ℕ) : ℝ)
      ≤ ((⌊L⌋₊ * finrank (ZMod p) T : ℕ) : ℝ) := by exact_mod_cast hcon.le
    _ = (⌊L⌋₊ : ℝ) * finrank (ZMod p) T := by push_cast; ring
    _ ≤ L * finrank (ZMod p) T := by
        gcongr

end SlopeS

end RestrictedKAP.PIT.Thm14S16
