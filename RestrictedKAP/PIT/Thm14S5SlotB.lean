module

public import RestrictedKAP.PIT.Thm14S5SlotA

/-!
# (S5) at arity four: the shifts at the slot `3`

Transport of the shifts at the slot `2` (`shift2_slot2`, `shift1_slot2`, `Thm14S5SlotA.lean`)
along the transposition `(2 3)` of the slots: relabelling maps `bx23`, `ten23`, `coef23`,
`tern23`, `E23`, `fam23`, `fix23` and their compatibility, and the statements `shift2_slot3`,
`shift1_slot3` with the bounds of the slot `1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section Rel23

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The box with the slots `2, 3` exchanged. -/
def bx23 (N : Box4 F X1 X2 X3 X4) : Box4 F X1 X3 X2 X4 := ⟨N.s1, N.s3, N.s2, N.s4⟩

theorem cd4_bx23 (K N : Box4 F X1 X2 X3 X4) : cd4 (bx23 K) (bx23 N) = cd4 K N := by
  simp only [cd4, bx23]; ring

theorem le_bx23 {A B : Box4 F X1 X2 X3 X4} (h : A.le B) : (bx23 A).le (bx23 B) :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

/-- The pattern family with the slots `2, 3` exchanged. -/
def fam23 (𝒰 : Prop → Prop → Prop → Prop → Prop) : Prop → Prop → Prop → Prop → Prop :=
  fun a b c d => 𝒰 a c b d

theorem mono_fam23 {𝒰 : Prop → Prop → Prop → Prop → Prop} (h : Mono4 𝒰) : Mono4 (fam23 𝒰) :=
  fun a b c d a' b' c' d' ha hb hc hd hu => h a c b d a' c' b' d' ha hc hb hd hu

/-- The tensor with the slots `2, 3` exchanged. -/
def ten23 (T : Ten F X1 X2 X3 X4) : Ten F X1 X3 X2 X4 :=
  (LinearMap.lflip (R := F) (M := X2) (N := X3) (P := X4 →ₗ[F] F)).toLinearMap ∘ₗ T

@[simp] theorem ten23_apply (T : Ten F X1 X2 X3 X4) (y1 : X1) (y2 : X3) (y3 : X2) (y4 : X4) :
    ten23 T y1 y2 y3 y4 = T y1 y3 y2 y4 := rfl

theorem ten23_add (T T' : Ten F X1 X2 X3 X4) : ten23 (T + T') = ten23 T + ten23 T' := by
  ext; simp

/-- The coefficients with the slots `2, 3` exchanged. -/
def coef23 (c : Coef4 F X1 X2 X3 X4) : Coef4 F X1 X3 X2 X4 :=
  ⟨c.τ3, c.τ2, c.τ4.flip, fi c.σ23, c.σ34, c.σ24⟩

/-- The ternary coefficients with the slots `2, 3` exchanged. -/
def tern23 (θ : Tern4 F X1 X2 X3 X4) : Tern4 F X1 X3 X2 X4 :=
  ⟨(flT12 : Tri F X2 X3 X4 ≃ₗ[F] Tri F X3 X2 X4).toLinearMap ∘ₗ θ.θ1, θ.θ3, θ.θ2,
    (flT23 : Tri F X1 X2 X3 ≃ₗ[F] Tri F X1 X3 X2).toLinearMap ∘ₗ θ.θ4⟩

theorem phi23 (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (y1 : X1) (y2 : X3) (y3 : X2)
    (y4 : X4) : phi (coef23 c) (tern23 θ) y1 y2 y3 y4 = phi c θ y1 y3 y2 y4 := by
  simp only [phi, coef23, tern23, fi_apply4, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, flT12_apply, flT23_apply]
  ring

/-- The error function with the slots `2, 3` exchanged. -/
def E23 (E : X1 → X2 → X3 → X4 → F) : X1 → X3 → X2 → X4 → F := fun y1 y2 y3 y4 => E y1 y3 y2 y4

theorem bb_s23 {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) :
    BB (E23 E) k3 k2 k4 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  refine ⟨I3, I2, I4, f3, f2, f4, A3, B3, A2, B2, A4, fun i => fl (B4 i), c3, c2, c4,
    fun y1 y2 y3 y4 => ?_⟩
  show E y1 y3 y2 y4 = _
  rw [e]
  simp only [fl_apply]
  ring

theorem holds_s23 {T : Ten F X1 X2 X3 X4} {T' : Ten F X1 X3 X2 X4}
    (hT : ∀ x1 x2 x3 x4, T' x1 x3 x2 x4 = T x1 x2 x3 x4)
    {c : Coef4 F X1 X2 X3 X4} {c' : Coef4 F X1 X3 X2 X4} {θ : Tern4 F X1 X2 X3 X4}
    {θ' : Tern4 F X1 X3 X2 X4}
    (hφ : ∀ x1 x2 x3 x4, phi c' θ' x1 x3 x2 x4 = phi c θ x1 x2 x3 x4)
    {E : X1 → X2 → X3 → X4 → F} {E' : X1 → X3 → X2 → X4 → F}
    (hE : ∀ x1 x2 x3 x4, E' x1 x3 x2 x4 = E x1 x2 x3 x4)
    {N K X₀ : Box4 F X1 X2 X3 X4} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    (h : Holds T c θ E N K X₀ 𝒰) :
    Holds T' c' θ' E' (bx23 N) (bx23 K) (bx23 X₀) (fam23 𝒰) := by
  intro y1 hy1 y2 hy2 y3 hy3 y4 hy4 hp
  have := h y1 hy1 y3 hy3 y2 hy2 y4 hy4 hp
  rw [hT y1 y3 y2 y4, hφ y1 y3 y2 y4, hE y1 y3 y2 y4]
  exact this

/-- The fixed list with the slots `2, 3` exchanged. -/
def fix23 (Φ : Fixed4 F X1 X2 X3 X4) : Fixed4 F X1 X3 X2 X4 where
  Y := bx23 Φ.Y
  L := Φ.L
  𝒬12 := Φ.𝒬13
  𝒬13 := Φ.𝒬12
  𝒬14 := Φ.𝒬14
  𝒬23 := flS Φ.𝒬23
  𝒬24 := Φ.𝒬34
  𝒬34 := Φ.𝒬24
  h12 := Φ.h13
  h13 := Φ.h12
  h14 := Φ.h14
  h23 := slopeS_flip Φ.h23
  h24 := Φ.h34
  h34 := Φ.h24
  𝒯1 := Φ.𝒯1.map (flT12 : Tri F X2 X3 X4 ≃ₗ[F] Tri F X3 X2 X4).toLinearMap
  𝒯2 := Φ.𝒯3
  𝒯3 := Φ.𝒯2
  𝒯4 := Φ.𝒯4.map (flT23 : Tri F X1 X2 X3 ≃ₗ[F] Tri F X1 X3 X2).toLinearMap
  hT1 := slopeT_flip12 Φ.hT1
  hT2 := Φ.hT3
  hT3 := Φ.hT2
  hT4 := slopeT_flip23 Φ.hT4

theorem coefIn_fw23 {Φ : Fixed4 F X1 X2 X3 X4} {c : Coef4 F X1 X2 X3 X4} (h : CoefIn Φ c) :
    CoefIn (fix23 Φ) (coef23 c) :=
  ⟨h.2.1, h.1, fun a b => h.2.2.1 b a, fun a b => fl_mem (h.2.2.2.1 a b), h.2.2.2.2.2,
    h.2.2.2.2.1⟩

theorem coefIn_bw23 {Φ : Fixed4 F X1 X2 X3 X4} {c : Coef4 F X1 X3 X2 X4}
    (h : CoefIn (fix23 Φ) c) : CoefIn Φ (coef23 c) :=
  ⟨h.2.1, h.1, fun a b => h.2.2.1 b a, fun a b => mem_flS (h.2.2.2.1 a b), h.2.2.2.2.2,
    h.2.2.2.2.1⟩

theorem tern_fw23 {Φ : Fixed4 F X1 X2 X3 X4} {θ : Tern4 F X1 X2 X3 X4}
    (h : θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) :
    (tern23 θ).In (fix23 Φ).𝒯1 (fix23 Φ).𝒯2 (fix23 Φ).𝒯3 (fix23 Φ).𝒯4 :=
  ⟨fun x => Submodule.mem_map_of_mem (h.1 x), h.2.2.1, h.2.1,
    fun x => Submodule.mem_map_of_mem (h.2.2.2 x)⟩

theorem tern_bw23 {Φ : Fixed4 F X1 X2 X3 X4} {θ : Tern4 F X1 X3 X2 X4}
    (h : θ.In (fix23 Φ).𝒯1 (fix23 Φ).𝒯2 (fix23 Φ).𝒯3 (fix23 Φ).𝒯4) :
    (tern23 θ).In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 := by
  refine ⟨fun x => ?_, h.2.2.1, h.2.1, fun x => ?_⟩
  · obtain ⟨t, ht, e⟩ := h.1 x
    have : (flT12 : Tri F X3 X2 X4 ≃ₗ[F] Tri F X2 X3 X4) (θ.θ1 x) = t := by
      rw [← e]; ext; simp
    exact this ▸ ht
  · obtain ⟨t, ht, e⟩ := h.2.2.2 x
    have : (flT23 : Tri F X1 X3 X2 ≃ₗ[F] Tri F X1 X2 X3) (θ.θ4 x) = t := by
      rw [← e]; ext; simp
    exact this ▸ ht

theorem tern23_tern23 (θ : Tern4 F X1 X2 X3 X4) : tern23 (tern23 θ) = θ := by
  cases θ
  simp only [tern23, Tern4.mk.injEq, true_and]
  refine ⟨?_, ?_⟩ <;> (ext; simp)

theorem pat3_s23 {a b c d : Prop} (h : Pat3 a b c d) : Pat3 a c b d := by
  unfold Pat3 at *; tauto

end Rel23

section Shift23

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- **One shift of type 2 at the slot `3`, for one label** (transport of `shift2_slot2` along
`(2 3)`; same bounds as at the slot `1`). -/
theorem shift2_slot3 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 a b True d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ c → (b ∨ d) ∧ (a ∨ d) ∧ (a ∨ b))
    (Th Ta Tb : Ten F X1 X2 X3 X4) (hadd : Tb = Th + Ta)
    (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4)
    (hch : CoefIn Φ ch) (hca : CoefIn Φ ca) (hcb : CoefIn Φ cb)
    (hθh : θh.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (hθa : θa.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (hθb : θb.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (Eh Ea Eb : X1 → X2 → X3 → X4 → F) {kh2 kh3 kh4 ka2 ka3 ka4 kb2 kb3 kb4 : ℕ}
    (hEh : BB Eh kh2 kh3 kh4) (hEa : BB Ea ka2 ka3 ka4) (hEb : BB Eb kb2 kb3 kb4)
    (Nh Na Nb Kh Ka Kb X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    (hKa : X₀'.s1 ≤ Ka.s1 ∧ X₀'.s2 ≤ Ka.s2 ∧ X₀'.s4 ≤ Ka.s4)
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
        cdim X₀'.s3 ((Kh.s3 ⊓ X₀'.s3) ⊔ (Kb.s3 ⊓ X₀'.s3)) := by
  obtain ⟨n, N', c', E', hc', hH, hB, hc, hcd⟩ := shift2_slot2 hF (fix23 Φ) hL
    (mono_fam23 hmono)
    (fun a b c d h => h3 a c b d (pat3_s23 h)) (fun a b c d h => h𝒰' a c b d h)
    (fun a b c d h => hbt a c b d h)
    (ten23 Th) (ten23 Ta) (ten23 Tb) (by rw [hadd, ten23_add])
    (coef23 ch) (coef23 ca) (coef23 cb) (tern23 θh) (tern23 θa) (tern23 θb)
    (coefIn_fw23 hch) (coefIn_fw23 hca) (coefIn_fw23 hcb)
    (tern_fw23 hθh) (tern_fw23 hθa) (tern_fw23 hθb)
    (E23 Eh) (E23 Ea) (E23 Eb) (bb_s23 hEh) (bb_s23 hEa) (bb_s23 hEb)
    (bx23 Nh) (bx23 Na) (bx23 Nb) (bx23 Kh) (bx23 Ka) (bx23 Kb) (bx23 X₀) (bx23 X₀')
    (le_bx23 hX₀) (le_bx23 hX₀') hKa
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 ch θh x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) rh)
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 ca θa x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) ra)
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 cb θb x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) rb)
  refine ⟨n, bx23 N', coef23 c', E23 E', coefIn_bw23 hc', ?_, ?_, ?_, ?_⟩
  · refine holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => ?_) (fun _ _ _ _ => rfl) hH
    have := phi23 c' (tern23 θh) x1 x3 x2 x4
    rw [tern23_tern23] at this
    exact this
  · have := bb_s23 hB
    exact this.mono (by omega) (by omega) (by omega)
  · have e : cd4 (fix23 Φ).Y (binf (binf (binf (binf (bx23 Nh) (bx23 Na)) (bx23 Nb)) (bx23 X₀))
        (binf (binf (bx23 Kh) (bx23 Ka)) (bx23 Kb))) =
        cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) :=
      cd4_bx23 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))
    have s : (kh3 + ka3 + kb3) + (kh2 + ka2 + kb2) + (kh4 + ka4 + kb4) =
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by ring
    rw [e, s] at hc
    exact hc
  · have e1 : cd4 X₀' (bx23 N') = cd4 (bx23 X₀') N' := cd4_bx23 (bx23 X₀') N'
    have e2 : cd4 (bx23 X₀) (bx23 Nh) = cd4 X₀ Nh := cd4_bx23 _ _
    have e3 : cd4 (bx23 X₀) (bx23 Na) = cd4 X₀ Na := cd4_bx23 _ _
    have e4 : cd4 (bx23 X₀) (bx23 Nb) = cd4 X₀ Nb := cd4_bx23 _ _
    have hcd' : cd4 (bx23 X₀') N' ≤ 2 * (cd4 (bx23 X₀) (bx23 Nh) + cd4 (bx23 X₀) (bx23 Na) +
        cd4 (bx23 X₀) (bx23 Nb) + 2 * n) +
        cdim X₀'.s3 ((Kh.s3 ⊓ X₀'.s3) ⊔ (Kb.s3 ⊓ X₀'.s3)) := hcd
    omega

/-- **One shift of type 1 at the slot `3`, for one label** (transport of `shift1_slot2` along
`(2 3)`; same bounds as at the slot `1`).  The anchor expansion is
`∑_k ℓ_k(x₃) c_k(x₁, x₂, x₄)`. -/
theorem shift1_slot3 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (c ∧ 𝒰 a b c d) ∨ (a ∧ b ∧ d))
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
    {r : ℕ} (ℓ : Fin r → X3 →ₗ[F] F) (c : Fin r → Tri F X1 X2 X4)
    (hanc : ∀ z ∈ Na.s3 ⊓ X₀.s3, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
      ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
        Ta x1 x2 z x4 = phi ca θa x1 x2 z x4 + Ea x1 x2 z x4 + ∑ k, ℓ k z * c k x1 x2 x4) :
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
      (θ' : Tern4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      CoefIn Φ c' ∧ (∀ x, θ'.θ3 x ∈ Φ.𝒯3 ⊔ Submodule.span F (Set.range c)) ∧
      θ'.θ1 = θh.θ1 ∧ θ'.θ2 = θh.θ2 ∧ θ'.θ4 = θh.θ4 ∧
      Holds Th c' θ' E' N' (binf (binf Kh Ka) Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + n) (2 * kh3 + ka3 + kb3 + n) (2 * kh4 + ka4 + kb4 + n) ∧
      Φ.L * n ≤ 36923523516958 *
        (Φ.L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
          cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + n) +
        cdim X₀'.s3 ((Kh.s3 ⊓ X₀'.s3) ⊔ (Kb.s3 ⊓ X₀'.s3)) := by
  obtain ⟨n, N', c', θ', E', hc', hθ1, hθ2, hθ3, hθ4, hH, hB, hc, hcd⟩ :=
    shift1_slot2 hF (fix23 Φ) hL (mono_fam23 hmono) h4 (fun a b c d h => h𝒰' a c b d h)
    (ten23 Th) (ten23 Ta) (ten23 Tb) (by rw [hadd, ten23_add])
    (coef23 ch) (coef23 ca) (coef23 cb) (tern23 θh) (tern23 θa) (tern23 θb)
    (coefIn_fw23 hch) (coefIn_fw23 hca) (coefIn_fw23 hcb)
    (tern_fw23 hθh) (tern_fw23 hθa) (tern_fw23 hθb)
    (E23 Eh) (E23 Ea) (E23 Eb) (bb_s23 hEh) (bb_s23 hEa) (bb_s23 hEb)
    (bx23 Nh) (bx23 Na) (bx23 Nb) (bx23 Kh) (bx23 Ka) (bx23 Kb) (bx23 X₀) (bx23 X₀')
    (le_bx23 hX₀) (le_bx23 hX₀')
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 ch θh x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) rh)
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 ca θa x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) ra)
    (holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 cb θb x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) rb)
    ℓ c (fun z hz x1 h1 x3 h3 x4 h4 => by
      have := hanc z hz x1 h1 x3 h3 x4 h4
      show Ta x1 x3 z x4 = phi (coef23 ca) (tern23 θa) x1 z x3 x4 + Ea x1 x3 z x4 +
        ∑ k, ℓ k z * c k x1 x3 x4
      rw [phi23]; exact this)
  refine ⟨n, bx23 N', coef23 c', tern23 θ', E23 E', coefIn_bw23 hc', hθ1, ?_, hθ3, ?_, ?_, ?_,
    ?_, ?_⟩
  · have := congrArg Tern4.θ1 (tern23_tern23 θh)
    show (flT12 : Tri F X3 X2 X4 ≃ₗ[F] Tri F X2 X3 X4).toLinearMap ∘ₗ θ'.θ1 = θh.θ1
    rw [hθ2]; exact this
  · have := congrArg Tern4.θ4 (tern23_tern23 θh)
    show (flT23 : Tri F X1 X3 X2 ≃ₗ[F] Tri F X1 X2 X3).toLinearMap ∘ₗ θ'.θ4 = θh.θ4
    rw [hθ4]; exact this
  · exact holds_s23 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi23 c' θ' x1 x3 x2 x4)
      (fun _ _ _ _ => rfl) hH
  · have := bb_s23 hB
    exact this.mono (by omega) (by omega) (by omega)
  · have e : cd4 (fix23 Φ).Y (binf (binf (binf (binf (bx23 Nh) (bx23 Na)) (bx23 Nb)) (bx23 X₀))
        (binf (binf (bx23 Kh) (bx23 Ka)) (bx23 Kb))) =
        cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) :=
      cd4_bx23 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))
    have s : (kh3 + ka3 + kb3) + (kh2 + ka2 + kb2) + (kh4 + ka4 + kb4) =
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by ring
    rw [e, s] at hc
    exact hc
  · have e1 : cd4 X₀' (bx23 N') = cd4 (bx23 X₀') N' := cd4_bx23 (bx23 X₀') N'
    have e2 : cd4 (bx23 X₀) (bx23 Nh) = cd4 X₀ Nh := cd4_bx23 _ _
    have e3 : cd4 (bx23 X₀) (bx23 Na) = cd4 X₀ Na := cd4_bx23 _ _
    have e4 : cd4 (bx23 X₀) (bx23 Nb) = cd4 X₀ Nb := cd4_bx23 _ _
    have hcd' : cd4 (bx23 X₀') N' ≤ 2 * (cd4 (bx23 X₀) (bx23 Nh) + cd4 (bx23 X₀) (bx23 Na) +
        cd4 (bx23 X₀) (bx23 Nb) + n) +
        cdim X₀'.s3 ((Kh.s3 ⊓ X₀'.s3) ⊔ (Kb.s3 ⊓ X₀'.s3)) := hcd
    omega

end Shift23

end RestrictedKAP.PIT.Thm14.S5
