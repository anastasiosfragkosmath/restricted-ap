module

public import RestrictedKAP.PIT.Thm14S5SlotC
public import RestrictedKAP.PIT.Thm14S5Tab
public import RestrictedKAP.PIT.Thm14S5Init
public import RestrictedKAP.PIT.Thm14S5OutT

/-!
# (S5) at arity four, §6 of `Thm14S5.lean`: the assembly, part A (the one-label ingredients)

* `mono4_*`: the pattern families of §2 are monotone.
* `anchor_row2`, `anchor_row3`, `anchor_row4`: the anchor expansion (`anchor_row`) at the slots
  `2, 3, 4` (transport along the transpositions).
* `oneShift3_slot2`, `oneShift2_slot2`, `oneShift2_slot3`, `oneShift1_slot2`, `oneShift1_slot3`,
  `oneShift1_slot4`: the one-label shifts at the slots `2, 3, 4` in the form `OneShift`.
* `proper_ext_tri`, `wlen_ext_tri`, `tS_ext_tri`: a list extended by new ternary factors on any
  three slots.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5.Final
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S4 RestrictedKAP.PIT.Thm14.S5.Transfer RestrictedKAP.PIT.Thm14.S5

/-! ### The families are monotone -/

theorem mono4_U1 : Mono4 Fam.U1 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Fam.U1 at *; tauto
theorem mono4_U2 : Mono4 Fam.U2 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Fam.U2 at *; tauto
theorem mono4_U3 : Mono4 Fam.U3 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Fam.U3 at *; tauto
theorem mono4_Pat3 : Mono4 Pat3 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Pat3 at *; tauto
theorem mono4_U5 : Mono4 Fam.U5 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Fam.U5 at *; tauto
theorem mono4_U6 : Mono4 Fam.U6 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Fam.U6 at *; tauto
theorem mono4_Pat2 : Mono4 Pat2 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Pat2 at *; tauto
theorem mono4_U8 : Mono4 Fam.U8 := fun a b c d a' b' c' d' ha hb hc hd h => by
  unfold Fam.U8 at *; tauto

section Anchor

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The anchor expansion at the slot `2`. -/
theorem anchor_row2 {𝒰 : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True) (Ta : Ten F X1 X2 X3 X4) (ca : Coef4 F X1 X2 X3 X4)
    (θa : Tern4 F X1 X2 X3 X4) (Ea : X1 → X2 → X3 → X4 → F) {ka2 ka3 ka4 : ℕ}
    (hEa : BB Ea ka2 ka3 ka4) (Na Ka X₀ : Box4 F X1 X2 X3 X4)
    (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰) :
    ∃ (r : ℕ) (ℓ : Fin r → X2 →ₗ[F] F) (c : Fin r → Tri F X1 X3 X4),
      r ≤ cdim X₀.s2 Ka.s2 ∧
      ∀ z ∈ Na.s2 ⊓ X₀.s2, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
        ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
          Ta x1 z x3 x4 = phi ca θa x1 z x3 x4 + Ea x1 z x3 x4 + ∑ k, ℓ k z * c k x1 x3 x4 := by
  obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row (mono_fam12 hmono) h4 (ten12 Ta) (coef12 ca) (tern12 θa)
    (E12 Ea) (bb_s12 hEa) (bx12 Na) (bx12 Ka) (bx12 X₀)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ca θa x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) ra)
  refine ⟨r, ℓ, c, hr, fun z hz x1 h1 x3 h3 x4 h4 => ?_⟩
  have := h z hz x1 h1 x3 h3 x4 h4
  rw [phi12] at this
  exact this

/-- The anchor expansion at the slot `3`. -/
theorem anchor_row3 {𝒰 : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True) (Ta : Ten F X1 X2 X3 X4) (ca : Coef4 F X1 X2 X3 X4)
    (θa : Tern4 F X1 X2 X3 X4) (Ea : X1 → X2 → X3 → X4 → F) {ka2 ka3 ka4 : ℕ}
    (hEa : BB Ea ka2 ka3 ka4) (Na Ka X₀ : Box4 F X1 X2 X3 X4)
    (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰) :
    ∃ (r : ℕ) (ℓ : Fin r → X3 →ₗ[F] F) (c : Fin r → Tri F X1 X2 X4),
      r ≤ cdim X₀.s3 Ka.s3 ∧
      ∀ z ∈ Na.s3 ⊓ X₀.s3, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
        ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
          Ta x1 x2 z x4 = phi ca θa x1 x2 z x4 + Ea x1 x2 z x4 + ∑ k, ℓ k z * c k x1 x2 x4 := by
  obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row2 (mono_fam23 hmono) h4 (ten23 Ta) (coef23 ca)
    (tern23 θa) (E23 Ea) (bb_s23 hEa) (bx23 Na) (bx23 Ka) (bx23 X₀)
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 ca θa x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) ra)
  refine ⟨r, ℓ, c, hr, fun z hz x1 h1 x2 h2 x4 h4 => ?_⟩
  have := h z hz x1 h1 x2 h2 x4 h4
  rw [phi23] at this
  exact this

/-- The anchor expansion at the slot `4`. -/
theorem anchor_row4 {𝒰 : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True) (Ta : Ten F X1 X2 X3 X4) (ca : Coef4 F X1 X2 X3 X4)
    (θa : Tern4 F X1 X2 X3 X4) (Ea : X1 → X2 → X3 → X4 → F) {ka2 ka3 ka4 : ℕ}
    (hEa : BB Ea ka2 ka3 ka4) (Na Ka X₀ : Box4 F X1 X2 X3 X4)
    (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰) :
    ∃ (r : ℕ) (ℓ : Fin r → X4 →ₗ[F] F) (c : Fin r → Tri F X1 X2 X3),
      r ≤ cdim X₀.s4 Ka.s4 ∧
      ∀ z ∈ Na.s4 ⊓ X₀.s4, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
        ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2, ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3,
          Ta x1 x2 x3 z = phi ca θa x1 x2 x3 z + Ea x1 x2 x3 z + ∑ k, ℓ k z * c k x1 x2 x3 := by
  obtain ⟨r, ℓ, c, hr, h⟩ := anchor_row3 (mono_fam34 hmono) h4 (ten34 Ta) (coef34 ca)
    (tern34 θa) (E34 Ea) (bb_s34 hEa) (bx34 Na) (bx34 Ka) (bx34 X₀)
    (holds_s34 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi34 ca θa x1 x2 x4 x3)
      (fun _ _ _ _ => rfl) ra)
  refine ⟨r, ℓ, c, hr, fun z hz x1 h1 x2 h2 x3 h3 => ?_⟩
  have := h z hz x1 h1 x2 h2 x3 h3
  rw [phi34] at this
  exact this

end Anchor

/-! ### The one-label shifts at the slots `2, 3, 4` have the shape `OneShift` -/

section Inst

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem oneShift3_slot2 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h2 : ∀ a b c d : Prop, Pat2 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a True c d)
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun _ _ _ _ _ Ka => X₀'.s1 ≤ Ka.s1 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
      (fun Kh _ Kb => binf Kh Kb) (slotGap Box4.s2 X₀') 7130043161695288268 2 1 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hKa
  obtain ⟨n, N', E', r', bb, hn, hcd⟩ := shift3_slot2 hF Φ hL hmono h2 h𝒰' Th Ta Tb hadd ch ca cb
    θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb Kh Ka Kb X₀ X₀' hX₀ hX₀'
    hKa rh ra rb
  exact ⟨n, N', ch, θh, E', hch, hθh, r', bb, hn, le_trans hcd (by unfold slotGap; omega)⟩

theorem oneShift2_slot2 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a True c d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ b → (c ∨ d) ∧ (a ∨ d) ∧ (a ∨ c))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun _ _ _ _ _ Ka => X₀'.s1 ≤ Ka.s1 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
      (fun Kh _ Kb => binf Kh Kb) (slotGap Box4.s2 X₀') 23224896292167062 1 2 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hKa
  obtain ⟨n, N', c', E', hc', r', bb, hn, hcd⟩ := shift2_slot2 hF Φ hL hmono h3 h𝒰' hbt Th Ta Tb
    hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb Kh Ka Kb X₀ X₀'
    hX₀ hX₀' hKa rh ra rb
  exact ⟨n, N', c', θh, E', hc', hθh, r', bb.mono (by omega) (by omega) (by omega), hn,
    le_trans hcd (by unfold slotGap; omega)⟩

theorem oneShift2_slot3 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a b True d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ c → (b ∨ d) ∧ (a ∨ d) ∧ (a ∨ b))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun _ _ _ _ _ Ka => X₀'.s1 ≤ Ka.s1 ∧ X₀'.s2 ≤ Ka.s2 ∧ X₀'.s4 ≤ Ka.s4)
      (fun Kh _ Kb => binf Kh Kb) (slotGap Box4.s3 X₀') 23224896292167062 1 2 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hKa
  obtain ⟨n, N', c', E', hc', r', bb, hn, hcd⟩ := shift2_slot3 hF Φ hL hmono h3 h𝒰' hbt Th Ta Tb
    hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb Kh Ka Kb X₀ X₀'
    hX₀ hX₀' hKa rh ra rb
  exact ⟨n, N', c', θh, E', hc', hθh, r', bb.mono (by omega) (by omega) (by omega), hn,
    le_trans hcd (by unfold slotGap; omega)⟩

theorem oneShift1_slot2 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (b ∧ 𝒰 a b c d) ∨ (a ∧ c ∧ d))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    {r : ℕ} (ℓ : Fin r → X2 →ₗ[F] F) (c : Fin r → Tri F X1 X3 X4) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 (Φ.𝒯2 ⊔ Submodule.span F (Set.range c)) Φ.𝒯3 Φ.𝒯4) X₀ X₀'
      (fun Ta ca θa Ea Na Ka => ∀ z ∈ Na.s2 ⊓ X₀.s2, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
        ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
          Ta x1 z x3 x4 = phi ca θa x1 z x3 x4 + Ea x1 z x3 x4 + ∑ k, ℓ k z * c k x1 x3 x4)
      (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (slotGap Box4.s2 X₀') 36923523516958 1 1 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hanc
  obtain ⟨n, N', c', θ', E', hc', t2, t1, t3, t4, r', bb, hn, hcd⟩ := shift1_slot2 hF Φ hL hmono
    h4 h𝒰' Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb
    Kh Ka Kb X₀ X₀' hX₀ hX₀' rh ra rb ℓ c hanc
  refine ⟨n, N', c', θ', E', hc', ⟨?_, t2, ?_, ?_⟩, r', bb.mono (by omega) (by omega) (by omega),
    hn, le_trans hcd (by unfold slotGap; omega)⟩
  · rw [t1]; exact hθh.1
  · rw [t3]; exact hθh.2.2.1
  · rw [t4]; exact hθh.2.2.2

theorem oneShift1_slot3 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (c ∧ 𝒰 a b c d) ∨ (a ∧ b ∧ d))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    {r : ℕ} (ℓ : Fin r → X3 →ₗ[F] F) (c : Fin r → Tri F X1 X2 X4) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 (Φ.𝒯3 ⊔ Submodule.span F (Set.range c)) Φ.𝒯4) X₀ X₀'
      (fun Ta ca θa Ea Na Ka => ∀ z ∈ Na.s3 ⊓ X₀.s3, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
        ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
          Ta x1 x2 z x4 = phi ca θa x1 x2 z x4 + Ea x1 x2 z x4 + ∑ k, ℓ k z * c k x1 x2 x4)
      (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (slotGap Box4.s3 X₀') 36923523516958 1 1 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hanc
  obtain ⟨n, N', c', θ', E', hc', t3, t1, t2, t4, r', bb, hn, hcd⟩ := shift1_slot3 hF Φ hL hmono
    h4 h𝒰' Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb
    Kh Ka Kb X₀ X₀' hX₀ hX₀' rh ra rb ℓ c hanc
  refine ⟨n, N', c', θ', E', hc', ⟨?_, ?_, t3, ?_⟩, r', bb.mono (by omega) (by omega) (by omega),
    hn, le_trans hcd (by unfold slotGap; omega)⟩
  · rw [t1]; exact hθh.1
  · rw [t2]; exact hθh.2.1
  · rw [t4]; exact hθh.2.2.2

theorem oneShift1_slot4 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (d ∧ 𝒰 a b c d) ∨ (a ∧ b ∧ c))
    (X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    {r : ℕ} (ℓ : Fin r → X4 →ₗ[F] F) (c : Fin r → Tri F X1 X2 X3) :
    OneShift Φ.L Φ.Y 𝒰 𝒰' (CoefIn Φ) (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (CoefIn Φ)
      (fun θ => θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 (Φ.𝒯4 ⊔ Submodule.span F (Set.range c))) X₀ X₀'
      (fun Ta ca θa Ea Na Ka => ∀ z ∈ Na.s4 ⊓ X₀.s4, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
        ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2, ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3,
          Ta x1 x2 x3 z = phi ca θa x1 x2 x3 z + Ea x1 x2 x3 z + ∑ k, ℓ k z * c k x1 x2 x3)
      (fun Kh Ka Kb => binf (binf Kh Ka) Kb) (slotGap Box4.s4 X₀') 36923523516958 1 1 := by
  intro Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb kh2 kh3 kh4 ka2 ka3 ka4
    kb2 kb3 kb4 hEh hEa hEb Nh Na Nb Kh Ka Kb rh ra rb hanc
  obtain ⟨n, N', c', θ', E', hc', t4, t1, t2, t3, r', bb, hn, hcd⟩ := shift1_slot4 hF Φ hL hmono
    h4 h𝒰' Th Ta Tb hadd ch ca cb θh θa θb hch hca hcb hθh hθa hθb Eh Ea Eb hEh hEa hEb Nh Na Nb
    Kh Ka Kb X₀ X₀' hX₀ hX₀' rh ra rb ℓ c hanc
  refine ⟨n, N', c', θ', E', hc', ⟨?_, ?_, ?_, t4⟩, r', bb.mono (by omega) (by omega) (by omega),
    hn, le_trans hcd (by unfold slotGap; omega)⟩
  · rw [t1]; exact hθh.1
  · rw [t2]; exact hθh.2.1
  · rw [t3]; exact hθh.2.2.1

end Inst

/-! ### Lists extended by new ternary factors on three slots -/

section ExtTri

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {m : ℕ} {J : Fin m → Finset (Fin 4)} {φ : Fin m → (∀ i, G i) → ZMod p}

theorem proper_ext_tri (hP : ProperFactors p J φ) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hne : ({a, b, c} : Finset (Fin 4)).Nonempty)
    (hco : ({a, b, c} : Finset (Fin 4))ᶜ.Nonempty) {r : ℕ}
    (cc : Fin r → Tri (ZMod p) (G a) (G b) (G c)) :
    ProperFactors p (extJ J (fun _ : Fin r => ({a, b, c} : Finset (Fin 4))))
      (extφ φ (fun k => triF a b c (cc k))) :=
  proper_ext hP (fun k => ⟨hne, hco, isFormOn_triF hab hac hbc (cc k)⟩)

theorem wlen_ext_tri (ω : ℝ) {a b c : Fin 4} (hcard : ({a, b, c} : Finset (Fin 4)).card = 3)
    (r : ℕ) :
    wlen ω (extJ J (fun _ : Fin r => ({a, b, c} : Finset (Fin 4)))) = wlen ω J + r * ω ^ 2 := by
  rw [wlen_ext_card ω _ 3 (fun _ => hcard), Fintype.card_fin]

theorem tS_ext_tri (hP : ProperFactors p J φ) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hne : ({a, b, c} : Finset (Fin 4)).Nonempty)
    (hco : ({a, b, c} : Finset (Fin 4))ᶜ.Nonempty) {r : ℕ}
    (cc : Fin r → Tri (ZMod p) (G a) (G b) (G c)) :
    tS J φ a b c ⊔ Submodule.span (ZMod p) (Set.range cc) ≤
      tS (extJ J (fun _ : Fin r => ({a, b, c} : Finset (Fin 4))))
        (extφ φ (fun k => triF a b c (cc k))) a b c := by
  have hPe := proper_ext_tri hP hab hac hbc hne hco cc
  refine sup_le (tS_mono hPe (gens_subset_ext _ _) a b c) (Submodule.span_le.2 ?_)
  rintro t ⟨k, rfl⟩
  exact tri_mem_tS_ext hPe hab hac hbc (cc k) k rfl rfl

end ExtTri

end RestrictedKAP.PIT.Thm14.S5.Final
