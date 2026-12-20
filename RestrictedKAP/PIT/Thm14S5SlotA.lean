module

public import RestrictedKAP.PIT.Thm14S5SlotBase

/-!
# (S5) at arity four: the shifts at the slot `2`

Transport of the shifts at the slot `1` (`shift3_slot1`, `shift2_slot1`, `shift1_slot1`) along
the transposition `(1 2)` of the slots: relabelling maps `bx12` (boxes), `ten12`, `coef12`,
`tern12`, `E12`, `fam12`, `fix12` (the fixed list), their compatibility (`phi12`, `holds_s12`,
`bb_s12`, `cd4_bx12`, `fix12` slopes) and the statements `shift3_slot2`, `shift2_slot2`,
`shift1_slot2` with the bounds of the slot `1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section Rel12

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The box with the slots `1, 2` exchanged. -/
def bx12 (N : Box4 F X1 X2 X3 X4) : Box4 F X2 X1 X3 X4 := ⟨N.s2, N.s1, N.s3, N.s4⟩

theorem cd4_bx12 (K N : Box4 F X1 X2 X3 X4) : cd4 (bx12 K) (bx12 N) = cd4 K N := by
  simp only [cd4, bx12]; ring

theorem le_bx12 {A B : Box4 F X1 X2 X3 X4} (h : A.le B) : (bx12 A).le (bx12 B) :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩

/-- The pattern family with the slots `1, 2` exchanged. -/
def fam12 (𝒰 : Prop → Prop → Prop → Prop → Prop) : Prop → Prop → Prop → Prop → Prop :=
  fun a b c d => 𝒰 b a c d

theorem mono_fam12 {𝒰 : Prop → Prop → Prop → Prop → Prop} (h : Mono4 𝒰) : Mono4 (fam12 𝒰) :=
  fun a b c d a' b' c' d' ha hb hc hd hu => h b a c d b' a' c' d' hb ha hc hd hu

/-- The tensor with the slots `1, 2` exchanged. -/
def ten12 (T : Ten F X1 X2 X3 X4) : Ten F X2 X1 X3 X4 := T.flip

@[simp] theorem ten12_apply (T : Ten F X1 X2 X3 X4) (y1 : X2) (y2 : X1) (y3 : X3) (y4 : X4) :
    ten12 T y1 y2 y3 y4 = T y2 y1 y3 y4 := rfl

theorem ten12_add (T T' : Ten F X1 X2 X3 X4) : ten12 (T + T') = ten12 T + ten12 T' := by
  ext; simp

/-- The coefficients with the slots `1, 2` exchanged. -/
def coef12 (c : Coef4 F X1 X2 X3 X4) : Coef4 F X2 X1 X3 X4 :=
  ⟨fi c.τ2, c.σ23, c.σ24, c.τ3, c.τ4, c.σ34.flip⟩

/-- The ternary coefficients with the slots `1, 2` exchanged. -/
def tern12 (θ : Tern4 F X1 X2 X3 X4) : Tern4 F X2 X1 X3 X4 :=
  ⟨θ.θ2, θ.θ1, (flT12 : Tri F X1 X2 X4 ≃ₗ[F] Tri F X2 X1 X4).toLinearMap ∘ₗ θ.θ3,
    (flT12 : Tri F X1 X2 X3 ≃ₗ[F] Tri F X2 X1 X3).toLinearMap ∘ₗ θ.θ4⟩

theorem phi12 (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (y1 : X2) (y2 : X1) (y3 : X3)
    (y4 : X4) : phi (coef12 c) (tern12 θ) y1 y2 y3 y4 = phi c θ y2 y1 y3 y4 := by
  simp only [phi, coef12, tern12, fi_apply4, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, flT12_apply]
  ring

/-- The error function with the slots `1, 2` exchanged. -/
def E12 (E : X1 → X2 → X3 → X4 → F) : X2 → X1 → X3 → X4 → F := fun y1 y2 y3 y4 => E y2 y1 y3 y4

theorem bb_s12 {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) :
    BB (E12 E) k2 k4 k3 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  refine ⟨I2, I4, I3, f2, f4, f3, fun i => fl (A2 i), B2, B4, A4, B3, A3, c2, c4, c3,
    fun y1 y2 y3 y4 => ?_⟩
  have h1 : ∑ i, A3 i y2 y3 * B3 i y1 y4 = ∑ i, B3 i y1 y4 * A3 i y2 y3 :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i, A4 i y2 y4 * B4 i y1 y3 = ∑ i, B4 i y1 y3 * A4 i y2 y4 :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  show E y2 y1 y3 y4 = _
  rw [e, h1, h2]
  simp only [fl_apply]
  ring

theorem holds_s12 {T : Ten F X1 X2 X3 X4} {T' : Ten F X2 X1 X3 X4}
    (hT : ∀ x1 x2 x3 x4, T' x2 x1 x3 x4 = T x1 x2 x3 x4)
    {c : Coef4 F X1 X2 X3 X4} {c' : Coef4 F X2 X1 X3 X4} {θ : Tern4 F X1 X2 X3 X4}
    {θ' : Tern4 F X2 X1 X3 X4}
    (hφ : ∀ x1 x2 x3 x4, phi c' θ' x2 x1 x3 x4 = phi c θ x1 x2 x3 x4)
    {E : X1 → X2 → X3 → X4 → F} {E' : X2 → X1 → X3 → X4 → F}
    (hE : ∀ x1 x2 x3 x4, E' x2 x1 x3 x4 = E x1 x2 x3 x4)
    {N K X₀ : Box4 F X1 X2 X3 X4} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    (h : Holds T c θ E N K X₀ 𝒰) :
    Holds T' c' θ' E' (bx12 N) (bx12 K) (bx12 X₀) (fam12 𝒰) := by
  intro y1 hy1 y2 hy2 y3 hy3 y4 hy4 hp
  have := h y2 hy2 y1 hy1 y3 hy3 y4 hy4 hp
  rw [hT y2 y1 y3 y4, hφ y2 y1 y3 y4, hE y2 y1 y3 y4]
  exact this

/-- The fixed list with the slots `1, 2` exchanged. -/
def fix12 (Φ : Fixed4 F X1 X2 X3 X4) : Fixed4 F X2 X1 X3 X4 where
  Y := bx12 Φ.Y
  L := Φ.L
  𝒬12 := flS Φ.𝒬12
  𝒬13 := Φ.𝒬23
  𝒬14 := Φ.𝒬24
  𝒬23 := Φ.𝒬13
  𝒬24 := Φ.𝒬14
  𝒬34 := Φ.𝒬34
  h12 := slopeS_flip Φ.h12
  h13 := Φ.h23
  h14 := Φ.h24
  h23 := Φ.h13
  h24 := Φ.h14
  h34 := Φ.h34
  𝒯1 := Φ.𝒯2
  𝒯2 := Φ.𝒯1
  𝒯3 := Φ.𝒯3.map (flT12 : Tri F X1 X2 X4 ≃ₗ[F] Tri F X2 X1 X4).toLinearMap
  𝒯4 := Φ.𝒯4.map (flT12 : Tri F X1 X2 X3 ≃ₗ[F] Tri F X2 X1 X3).toLinearMap
  hT1 := Φ.hT2
  hT2 := Φ.hT1
  hT3 := slopeT_flip12 Φ.hT3
  hT4 := slopeT_flip12 Φ.hT4

theorem coefIn_fw12 {Φ : Fixed4 F X1 X2 X3 X4} {c : Coef4 F X1 X2 X3 X4} (h : CoefIn Φ c) :
    CoefIn (fix12 Φ) (coef12 c) :=
  ⟨fun a b => fl_mem (h.1 a b), h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1,
    fun a b => h.2.2.2.2.2 b a⟩

theorem coefIn_bw12 {Φ : Fixed4 F X1 X2 X3 X4} {c : Coef4 F X2 X1 X3 X4}
    (h : CoefIn (fix12 Φ) c) : CoefIn Φ (coef12 c) :=
  ⟨fun a b => mem_flS (h.1 a b), h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1,
    fun a b => h.2.2.2.2.2 b a⟩

theorem tern_fw12 {Φ : Fixed4 F X1 X2 X3 X4} {θ : Tern4 F X1 X2 X3 X4}
    (h : θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) :
    (tern12 θ).In (fix12 Φ).𝒯1 (fix12 Φ).𝒯2 (fix12 Φ).𝒯3 (fix12 Φ).𝒯4 :=
  ⟨h.2.1, h.1, fun x => Submodule.mem_map_of_mem (h.2.2.1 x),
    fun x => Submodule.mem_map_of_mem (h.2.2.2 x)⟩

theorem tern_bw12 {Φ : Fixed4 F X1 X2 X3 X4} {θ : Tern4 F X2 X1 X3 X4}
    (h : θ.In (fix12 Φ).𝒯1 (fix12 Φ).𝒯2 (fix12 Φ).𝒯3 (fix12 Φ).𝒯4) :
    (tern12 θ).In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 := by
  refine ⟨h.2.1, h.1, fun x => ?_, fun x => ?_⟩
  · obtain ⟨t, ht, e⟩ := h.2.2.1 x
    have : (flT12 : Tri F X2 X1 X4 ≃ₗ[F] Tri F X1 X2 X4) (θ.θ3 x) = t := by
      rw [← e]; ext; simp
    exact this ▸ ht
  · obtain ⟨t, ht, e⟩ := h.2.2.2 x
    have : (flT12 : Tri F X2 X1 X3 ≃ₗ[F] Tri F X1 X2 X3) (θ.θ4 x) = t := by
      rw [← e]; ext; simp
    exact this ▸ ht

theorem tern12_tern12 (θ : Tern4 F X1 X2 X3 X4) : tern12 (tern12 θ) = θ := by
  cases θ
  simp only [tern12, Tern4.mk.injEq, true_and]
  constructor <;> (ext; simp)

theorem pat2_s12 {a b c d : Prop} (h : Pat2 a b c d) : Pat2 b a c d := by
  unfold Pat2 at *; tauto

theorem pat3_s12 {a b c d : Prop} (h : Pat3 a b c d) : Pat3 b a c d := by
  unfold Pat3 at *; tauto

end Rel12

section Shift12

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- **One shift of type 3 at the slot `2`, for one label** (transport of `shift3_slot1` along
`(1 2)`; same bounds). -/
theorem shift3_slot2 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h2 : ∀ a b c d : Prop, Pat2 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a True c d)
    (Th Ta Tb : Ten F X1 X2 X3 X4) (hadd : Tb = Th + Ta)
    (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4)
    (hch : CoefIn Φ ch) (hca : CoefIn Φ ca) (hcb : CoefIn Φ cb)
    (hθh : θh.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (hθa : θa.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (hθb : θb.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (Eh Ea Eb : X1 → X2 → X3 → X4 → F) {kh2 kh3 kh4 ka2 ka3 ka4 kb2 kb3 kb4 : ℕ}
    (hEh : BB Eh kh2 kh3 kh4) (hEa : BB Ea ka2 ka3 ka4) (hEb : BB Eb kb2 kb3 kb4)
    (Nh Na Nb Kh Ka Kb X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    (hKa : X₀'.s1 ≤ Ka.s1 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
    (rh : Holds Th ch θh Eh Nh Kh X₀ 𝒰) (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰)
    (rb : Holds Tb cb θb Eb Nb Kb X₀ 𝒰) :
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      Holds Th ch θh E' N' (binf Kh Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + 2 * n) (2 * kh3 + ka3 + kb3 + 2 * n)
        (2 * kh4 + ka4 + kb4 + 2 * n) ∧
      Φ.L * n ≤ 7130043161695288268 *
        (Φ.L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
          cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + n) +
        cdim X₀'.s2 ((Kh.s2 ⊓ X₀'.s2) ⊔ (Kb.s2 ⊓ X₀'.s2)) := by
  obtain ⟨n, N', E', hH, hB, hc, hcd⟩ := shift3_slot1 hF (fix12 Φ) hL (mono_fam12 hmono)
    (fun a b c d h => h2 b a c d (pat2_s12 h)) (fun a b c d h => h𝒰' b a c d h)
    (ten12 Th) (ten12 Ta) (ten12 Tb) (by rw [hadd, ten12_add])
    (coef12 ch) (coef12 ca) (coef12 cb) (tern12 θh) (tern12 θa) (tern12 θb)
    (coefIn_fw12 hch) (coefIn_fw12 hca) (coefIn_fw12 hcb)
    (tern_fw12 hθh) (tern_fw12 hθa) (tern_fw12 hθb)
    (E12 Eh) (E12 Ea) (E12 Eb) (bb_s12 hEh) (bb_s12 hEa) (bb_s12 hEb)
    (bx12 Nh) (bx12 Na) (bx12 Nb) (bx12 Kh) (bx12 Ka) (bx12 Kb) (bx12 X₀) (bx12 X₀')
    (le_bx12 hX₀) (le_bx12 hX₀') hKa
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ch θh x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) rh)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ca θa x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) ra)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 cb θb x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) rb)
  refine ⟨n, bx12 N', E12 E', ?_, ?_, ?_, ?_⟩
  · exact holds_s12 (fun _ _ _ _ => rfl)
      (fun x1 x2 x3 x4 => (phi12 ch θh x1 x2 x3 x4).symm) (fun _ _ _ _ => rfl) hH
  · exact bb_s12 hB
  · have e : cd4 (fix12 Φ).Y (binf (binf (binf (binf (bx12 Nh) (bx12 Na)) (bx12 Nb)) (bx12 X₀))
        (binf (binf (bx12 Kh) (bx12 Ka)) (bx12 Kb))) =
        cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) :=
      cd4_bx12 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))
    have s : (kh2 + ka2 + kb2) + (kh4 + ka4 + kb4) + (kh3 + ka3 + kb3) =
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by ring
    rw [e, s] at hc
    exact hc
  · have e1 : cd4 X₀' (bx12 N') = cd4 (bx12 X₀') N' := cd4_bx12 (bx12 X₀') N'
    have e2 : cd4 (bx12 X₀) (bx12 Nh) = cd4 X₀ Nh := cd4_bx12 _ _
    have e3 : cd4 (bx12 X₀) (bx12 Na) = cd4 X₀ Na := cd4_bx12 _ _
    have e4 : cd4 (bx12 X₀) (bx12 Nb) = cd4 X₀ Nb := cd4_bx12 _ _
    have hcd' : cd4 (bx12 X₀') N' ≤ 2 * (cd4 (bx12 X₀) (bx12 Nh) + cd4 (bx12 X₀) (bx12 Na) +
        cd4 (bx12 X₀) (bx12 Nb) + n) + cdim X₀'.s2 ((Kh.s2 ⊓ X₀'.s2) ⊔ (Kb.s2 ⊓ X₀'.s2)) := hcd
    omega

/-- **One shift of type 2 at the slot `2`, for one label** (transport of `shift2_slot1` along
`(1 2)`; same bounds). -/
theorem shift2_slot2 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a True c d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ b → (c ∨ d) ∧ (a ∨ d) ∧ (a ∨ c))
    (Th Ta Tb : Ten F X1 X2 X3 X4) (hadd : Tb = Th + Ta)
    (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4)
    (hch : CoefIn Φ ch) (hca : CoefIn Φ ca) (hcb : CoefIn Φ cb)
    (hθh : θh.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (hθa : θa.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (hθb : θb.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (Eh Ea Eb : X1 → X2 → X3 → X4 → F) {kh2 kh3 kh4 ka2 ka3 ka4 kb2 kb3 kb4 : ℕ}
    (hEh : BB Eh kh2 kh3 kh4) (hEa : BB Ea ka2 ka3 ka4) (hEb : BB Eb kb2 kb3 kb4)
    (Nh Na Nb Kh Ka Kb X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    (hKa : X₀'.s1 ≤ Ka.s1 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
    (rh : Holds Th ch θh Eh Nh Kh X₀ 𝒰) (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰)
    (rb : Holds Tb cb θb Eb Nb Kb X₀ 𝒰) :
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
      (E' : X1 → X2 → X3 → X4 → F),
      CoefIn Φ c' ∧ Holds Th c' θh E' N' (binf Kh Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + n) (2 * kh3 + ka3 + kb3 + n) (2 * kh4 + ka4 + kb4 + n) ∧
      Φ.L * n ≤ 23224896292167062 *
        (Φ.L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
          cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + 2 * n) +
        cdim X₀'.s2 ((Kh.s2 ⊓ X₀'.s2) ⊔ (Kb.s2 ⊓ X₀'.s2)) := by
  obtain ⟨n, N', c', E', hc', hH, hB, hc, hcd⟩ := shift2_slot1 hF (fix12 Φ) hL
    (mono_fam12 hmono)
    (fun a b c d h => h3 b a c d (pat3_s12 h)) (fun a b c d h => h𝒰' b a c d h)
    (fun a b c d h => hbt b a c d h)
    (ten12 Th) (ten12 Ta) (ten12 Tb) (by rw [hadd, ten12_add])
    (coef12 ch) (coef12 ca) (coef12 cb) (tern12 θh) (tern12 θa) (tern12 θb)
    (coefIn_fw12 hch) (coefIn_fw12 hca) (coefIn_fw12 hcb)
    (tern_fw12 hθh) (tern_fw12 hθa) (tern_fw12 hθb)
    (E12 Eh) (E12 Ea) (E12 Eb) (bb_s12 hEh) (bb_s12 hEa) (bb_s12 hEb)
    (bx12 Nh) (bx12 Na) (bx12 Nb) (bx12 Kh) (bx12 Ka) (bx12 Kb) (bx12 X₀) (bx12 X₀')
    (le_bx12 hX₀) (le_bx12 hX₀') hKa
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ch θh x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) rh)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ca θa x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) ra)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 cb θb x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) rb)
  refine ⟨n, bx12 N', coef12 c', E12 E', coefIn_bw12 hc', ?_, ?_, ?_, ?_⟩
  · refine holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => ?_) (fun _ _ _ _ => rfl) hH
    have := phi12 c' (tern12 θh) x2 x1 x3 x4
    rw [tern12_tern12] at this
    exact this
  · exact bb_s12 hB
  · have e : cd4 (fix12 Φ).Y (binf (binf (binf (binf (bx12 Nh) (bx12 Na)) (bx12 Nb)) (bx12 X₀))
        (binf (binf (bx12 Kh) (bx12 Ka)) (bx12 Kb))) =
        cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) :=
      cd4_bx12 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))
    have s : (kh2 + ka2 + kb2) + (kh4 + ka4 + kb4) + (kh3 + ka3 + kb3) =
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by ring
    rw [e, s] at hc
    exact hc
  · have e1 : cd4 X₀' (bx12 N') = cd4 (bx12 X₀') N' := cd4_bx12 (bx12 X₀') N'
    have e2 : cd4 (bx12 X₀) (bx12 Nh) = cd4 X₀ Nh := cd4_bx12 _ _
    have e3 : cd4 (bx12 X₀) (bx12 Na) = cd4 X₀ Na := cd4_bx12 _ _
    have e4 : cd4 (bx12 X₀) (bx12 Nb) = cd4 X₀ Nb := cd4_bx12 _ _
    have hcd' : cd4 (bx12 X₀') N' ≤ 2 * (cd4 (bx12 X₀) (bx12 Nh) + cd4 (bx12 X₀) (bx12 Na) +
        cd4 (bx12 X₀) (bx12 Nb) + 2 * n) + cdim X₀'.s2 ((Kh.s2 ⊓ X₀'.s2) ⊔ (Kb.s2 ⊓ X₀'.s2)) :=
      hcd
    omega

/-- **One shift of type 1 at the slot `2`, for one label** (transport of `shift1_slot1` along
`(1 2)`; same bounds).  The anchor expansion is `∑_k ℓ_k(x₂) c_k(x₁, x₃, x₄)`. -/
theorem shift1_slot2 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (b ∧ 𝒰 a b c d) ∨ (a ∧ c ∧ d))
    (Th Ta Tb : Ten F X1 X2 X3 X4) (hadd : Tb = Th + Ta)
    (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4)
    (hch : CoefIn Φ ch) (hca : CoefIn Φ ca) (hcb : CoefIn Φ cb)
    (hθh : θh.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (hθa : θa.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (hθb : θb.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (Eh Ea Eb : X1 → X2 → X3 → X4 → F) {kh2 kh3 kh4 ka2 ka3 ka4 kb2 kb3 kb4 : ℕ}
    (hEh : BB Eh kh2 kh3 kh4) (hEa : BB Ea ka2 ka3 ka4) (hEb : BB Eb kb2 kb3 kb4)
    (Nh Na Nb Kh Ka Kb X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    (rh : Holds Th ch θh Eh Nh Kh X₀ 𝒰) (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰)
    (rb : Holds Tb cb θb Eb Nb Kb X₀ 𝒰)
    {r : ℕ} (ℓ : Fin r → X2 →ₗ[F] F) (c : Fin r → Tri F X1 X3 X4)
    (hanc : ∀ z ∈ Na.s2 ⊓ X₀.s2, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
      ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
        Ta x1 z x3 x4 = phi ca θa x1 z x3 x4 + Ea x1 z x3 x4 + ∑ k, ℓ k z * c k x1 x3 x4) :
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
      (θ' : Tern4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      CoefIn Φ c' ∧ (∀ x, θ'.θ2 x ∈ Φ.𝒯2 ⊔ Submodule.span F (Set.range c)) ∧
      θ'.θ1 = θh.θ1 ∧ θ'.θ3 = θh.θ3 ∧ θ'.θ4 = θh.θ4 ∧
      Holds Th c' θ' E' N' (binf (binf Kh Ka) Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + n) (2 * kh3 + ka3 + kb3 + n) (2 * kh4 + ka4 + kb4 + n) ∧
      Φ.L * n ≤ 36923523516958 *
        (Φ.L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
          cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + n) +
        cdim X₀'.s2 ((Kh.s2 ⊓ X₀'.s2) ⊔ (Kb.s2 ⊓ X₀'.s2)) := by
  obtain ⟨n, N', c', θ', E', hc', hθ1, hθ2, hθ3, hθ4, hH, hB, hc, hcd⟩ :=
    shift1_slot1 hF (fix12 Φ) hL (mono_fam12 hmono) h4 (fun a b c d h => h𝒰' b a c d h)
    (ten12 Th) (ten12 Ta) (ten12 Tb) (by rw [hadd, ten12_add])
    (coef12 ch) (coef12 ca) (coef12 cb) (tern12 θh) (tern12 θa) (tern12 θb)
    (coefIn_fw12 hch) (coefIn_fw12 hca) (coefIn_fw12 hcb)
    (tern_fw12 hθh) (tern_fw12 hθa) (tern_fw12 hθb)
    (E12 Eh) (E12 Ea) (E12 Eb) (bb_s12 hEh) (bb_s12 hEa) (bb_s12 hEb)
    (bx12 Nh) (bx12 Na) (bx12 Nb) (bx12 Kh) (bx12 Ka) (bx12 Kb) (bx12 X₀) (bx12 X₀')
    (le_bx12 hX₀) (le_bx12 hX₀')
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ch θh x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) rh)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 ca θa x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) ra)
    (holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 cb θb x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) rb)
    ℓ c (fun z hz x2 h2 x3 h3 x4 h4 => by
      have := hanc z hz x2 h2 x3 h3 x4 h4
      show Ta x2 z x3 x4 = phi (coef12 ca) (tern12 θa) z x2 x3 x4 + Ea x2 z x3 x4 +
        ∑ k, ℓ k z * c k x2 x3 x4
      rw [phi12]; exact this)
  refine ⟨n, bx12 N', coef12 c', tern12 θ', E12 E', coefIn_bw12 hc', hθ1, hθ2, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have := congrArg Tern4.θ3 (tern12_tern12 θh)
    show (flT12 : Tri F X2 X1 X4 ≃ₗ[F] Tri F X1 X2 X4).toLinearMap ∘ₗ θ'.θ3 = θh.θ3
    rw [hθ3]; exact this
  · have := congrArg Tern4.θ4 (tern12_tern12 θh)
    show (flT12 : Tri F X2 X1 X3 ≃ₗ[F] Tri F X1 X2 X3).toLinearMap ∘ₗ θ'.θ4 = θh.θ4
    rw [hθ4]; exact this
  · exact holds_s12 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi12 c' θ' x2 x1 x3 x4)
      (fun _ _ _ _ => rfl) hH
  · exact bb_s12 hB
  · have e : cd4 (fix12 Φ).Y (binf (binf (binf (binf (bx12 Nh) (bx12 Na)) (bx12 Nb)) (bx12 X₀))
        (binf (binf (bx12 Kh) (bx12 Ka)) (bx12 Kb))) =
        cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) :=
      cd4_bx12 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))
    have s : (kh2 + ka2 + kb2) + (kh4 + ka4 + kb4) + (kh3 + ka3 + kb3) =
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by ring
    rw [e, s] at hc
    exact hc
  · have e1 : cd4 X₀' (bx12 N') = cd4 (bx12 X₀') N' := cd4_bx12 (bx12 X₀') N'
    have e2 : cd4 (bx12 X₀) (bx12 Nh) = cd4 X₀ Nh := cd4_bx12 _ _
    have e3 : cd4 (bx12 X₀) (bx12 Na) = cd4 X₀ Na := cd4_bx12 _ _
    have e4 : cd4 (bx12 X₀) (bx12 Nb) = cd4 X₀ Nb := cd4_bx12 _ _
    have hcd' : cd4 (bx12 X₀') N' ≤ 2 * (cd4 (bx12 X₀) (bx12 Nh) + cd4 (bx12 X₀) (bx12 Na) +
        cd4 (bx12 X₀) (bx12 Nb) + n) + cdim X₀'.s2 ((Kh.s2 ⊓ X₀'.s2) ⊔ (Kb.s2 ⊓ X₀'.s2)) :=
      hcd
    omega

end Shift12

end RestrictedKAP.PIT.Thm14.S5
