module

public import RestrictedKAP.PIT.Thm14S5Shift1

/-!
# (S5) at arity four: relabelling of the slots, base lemmas

Transposition of the arguments of trilinear forms (`flT12`, `flT23`) and the corresponding
transport of the ternary slope `SlopeT` (`slopeT_flip12`, `slopeT_flip23`).  Used in
`Thm14S5SlotA/B/C.lean` to transport the shifts at the slot `1` to the slots `2, 3, 4`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section Tri

variable {F : Type} [Field F]
  {A B C : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]

/-- Transposition of the first two arguments of a trilinear form. -/
def flT12 : Tri F A B C ≃ₗ[F] Tri F B A C where
  toFun t := t.flip
  invFun t := t.flip
  map_add' t t' := by ext; simp
  map_smul' r t := by ext; simp
  left_inv t := by ext; simp
  right_inv t := by ext; simp

@[simp] theorem flT12_apply (t : Tri F A B C) (b : B) (a : A) (c : C) :
    flT12 t b a c = t a b c := rfl

/-- Transposition of the last two arguments of a trilinear form. -/
def flT23 : Tri F A B C ≃ₗ[F] Tri F A C B where
  toFun t := (LinearMap.lflip (R := F) (M := B) (N := C) (P := F)).toLinearMap ∘ₗ t
  invFun t := (LinearMap.lflip (R := F) (M := C) (N := B) (P := F)).toLinearMap ∘ₗ t
  map_add' t t' := by ext; simp
  map_smul' r t := by ext; simp
  left_inv t := by ext; simp
  right_inv t := by ext; simp

@[simp] theorem flT23_apply (t : Tri F A B C) (a : A) (c : C) (b : B) :
    flT23 t a c b = t a b c := rfl

theorem slopeT_flip12 {Y1 : Submodule F A} {Y2 : Submodule F B} {Y3 : Submodule F C} {L : ℕ}
    {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {𝒯 : Submodule F (Tri F A B C)}
    (h : SlopeT Y1 Y2 Y3 L 𝒬AB 𝒬AC 𝒬BC 𝒯) :
    SlopeT Y2 Y1 Y3 L (flS 𝒬AB) 𝒬BC 𝒬AC (𝒯.map (flT12 : Tri F A B C ≃ₗ[F] _).toLinearMap) := by
  intro T' hT' hpos
  have hT : T'.map (flT12 : Tri F B A C ≃ₗ[F] Tri F A B C).toLinearMap ≤ 𝒯 := by
    rintro _ ⟨t', ht', rfl⟩
    obtain ⟨t, ht, e⟩ := hT' ht'
    have : (flT12 : Tri F B A C ≃ₗ[F] Tri F A B C) t' = t := by
      rw [← e]; ext; simp
    simp only [LinearEquiv.coe_toLinearMap, this]
    exact ht
  have hfr : finrank F ↥(T'.map (flT12 : Tri F B A C ≃ₗ[F] Tri F A B C).toLinearMap) =
      finrank F T' := LinearEquiv.finrank_map_eq _ _
  obtain ⟨t, ht, key⟩ := h _ hT (by rw [hfr]; exact hpos)
  obtain ⟨t', ht', rfl⟩ := ht
  refine ⟨t', ht', fun N1 N2 N3 h1 h2 h3 hlow => ?_⟩
  obtain ⟨c3, c2, c1, m3, m2, m1, e⟩ := hlow
  have := key N2 N1 N3 h2 h1 h3 ⟨(fl : Bil F B A ≃ₗ[F] Bil F A B).toLinearMap ∘ₗ c3, c1, c2,
    fun x => mem_flS (m3 x), m1, m2, fun a ha b hb c hc => by
      have := e b hb a ha c hc
      change t' b a c = (fl (c3 c)) a b + (c1 b) a c + (c2 a) b c
      rw [this]; simp only [fl_apply]; ring⟩
  rw [hfr] at this
  omega

theorem slopeT_flip23 {Y1 : Submodule F A} {Y2 : Submodule F B} {Y3 : Submodule F C} {L : ℕ}
    {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {𝒯 : Submodule F (Tri F A B C)}
    (h : SlopeT Y1 Y2 Y3 L 𝒬AB 𝒬AC 𝒬BC 𝒯) :
    SlopeT Y1 Y3 Y2 L 𝒬AC 𝒬AB (flS 𝒬BC) (𝒯.map (flT23 : Tri F A B C ≃ₗ[F] _).toLinearMap) := by
  intro T' hT' hpos
  have hT : T'.map (flT23 : Tri F A C B ≃ₗ[F] Tri F A B C).toLinearMap ≤ 𝒯 := by
    rintro _ ⟨t', ht', rfl⟩
    obtain ⟨t, ht, e⟩ := hT' ht'
    have : (flT23 : Tri F A C B ≃ₗ[F] Tri F A B C) t' = t := by
      rw [← e]; ext; simp
    simp only [LinearEquiv.coe_toLinearMap, this]
    exact ht
  have hfr : finrank F ↥(T'.map (flT23 : Tri F A C B ≃ₗ[F] Tri F A B C).toLinearMap) =
      finrank F T' := LinearEquiv.finrank_map_eq _ _
  obtain ⟨t, ht, key⟩ := h _ hT (by rw [hfr]; exact hpos)
  obtain ⟨t', ht', rfl⟩ := ht
  refine ⟨t', ht', fun N1 N3 N2 h1 h3 h2 hlow => ?_⟩
  obtain ⟨c3, c2, c1, m3, m2, m1, e⟩ := hlow
  have := key N1 N2 N3 h1 h2 h3 ⟨c2, c3, (fl : Bil F C B ≃ₗ[F] Bil F B C).toLinearMap ∘ₗ c1, m2, m3,
    fun x => mem_flS (m1 x), fun a ha b hb c hc => by
      have := e a ha c hc b hb
      change t' a c b = (c2 c) a b + (c3 b) a c + (fl (c1 a)) b c
      rw [this]; simp only [fl_apply]; ring⟩
  rw [hfr] at this
  omega

end Tri

end RestrictedKAP.PIT.Thm14.S5
