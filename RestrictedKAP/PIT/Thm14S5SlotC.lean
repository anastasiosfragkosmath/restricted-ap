module

public import RestrictedKAP.PIT.Thm14S5SlotB

/-!
# (S5) at arity four: the shift of type 1 at the slot `4`

Transport of `shift1_slot3` (`Thm14S5SlotB.lean`) along the transposition `(3 4)` of the slots:
relabelling maps `bx34`, `ten34`, `coef34`, `tern34`, `E34`, `fam34`, `fix34` and their
compatibility, and the statement `shift1_slot4` with the bounds of the slot `1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section Rel34

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The box with the slots `3, 4` exchanged. -/
def bx34 (N : Box4 F X1 X2 X3 X4) : Box4 F X1 X2 X4 X3 := ⟨N.s1, N.s2, N.s4, N.s3⟩

theorem cd4_bx34 (K N : Box4 F X1 X2 X3 X4) : cd4 (bx34 K) (bx34 N) = cd4 K N := by
  simp only [cd4, bx34]; ring

theorem le_bx34 {A B : Box4 F X1 X2 X3 X4} (h : A.le B) : (bx34 A).le (bx34 B) :=
  ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- The pattern family with the slots `3, 4` exchanged. -/
def fam34 (𝒰 : Prop → Prop → Prop → Prop → Prop) : Prop → Prop → Prop → Prop → Prop :=
  fun a b c d => 𝒰 a b d c

theorem mono_fam34 {𝒰 : Prop → Prop → Prop → Prop → Prop} (h : Mono4 𝒰) : Mono4 (fam34 𝒰) :=
  fun a b c d a' b' c' d' ha hb hc hd hu => h a b d c a' b' d' c' ha hb hd hc hu

/-- The tensor with the slots `3, 4` exchanged. -/
def ten34 (T : Ten F X1 X2 X3 X4) : Ten F X1 X2 X4 X3 := fi T

@[simp] theorem ten34_apply (T : Ten F X1 X2 X3 X4) (y1 : X1) (y2 : X2) (y3 : X4) (y4 : X3) :
    ten34 T y1 y2 y3 y4 = T y1 y2 y4 y3 := rfl

theorem ten34_add (T T' : Ten F X1 X2 X3 X4) : ten34 (T + T') = ten34 T + ten34 T' := by
  ext; simp

/-- The coefficients with the slots `3, 4` exchanged. -/
def coef34 (c : Coef4 F X1 X2 X3 X4) : Coef4 F X1 X2 X4 X3 :=
  ⟨c.τ2.flip, c.τ4, c.τ3, c.σ24, c.σ23, fi c.σ34⟩

/-- The ternary coefficients with the slots `3, 4` exchanged. -/
def tern34 (θ : Tern4 F X1 X2 X3 X4) : Tern4 F X1 X2 X4 X3 :=
  ⟨(flT23 : Tri F X2 X3 X4 ≃ₗ[F] Tri F X2 X4 X3).toLinearMap ∘ₗ θ.θ1,
    (flT23 : Tri F X1 X3 X4 ≃ₗ[F] Tri F X1 X4 X3).toLinearMap ∘ₗ θ.θ2, θ.θ4, θ.θ3⟩

theorem phi34 (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (y1 : X1) (y2 : X2) (y3 : X4)
    (y4 : X3) : phi (coef34 c) (tern34 θ) y1 y2 y3 y4 = phi c θ y1 y2 y4 y3 := by
  simp only [phi, coef34, tern34, fi_apply4, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, flT23_apply]
  ring

/-- The error function with the slots `3, 4` exchanged. -/
def E34 (E : X1 → X2 → X3 → X4 → F) : X1 → X2 → X4 → X3 → F := fun y1 y2 y3 y4 => E y1 y2 y4 y3

theorem bb_s34 {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) :
    BB (E34 E) k2 k4 k3 := by
  obtain ⟨I2, I3, I4, f2, f3, f4, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  refine ⟨I2, I4, I3, f2, f4, f3, A2, fun i => fl (B2 i), A4, B4, A3, B3, c2, c4, c3,
    fun y1 y2 y3 y4 => ?_⟩
  show E y1 y2 y4 y3 = _
  rw [e]
  simp only [fl_apply]
  ring

theorem holds_s34 {T : Ten F X1 X2 X3 X4} {T' : Ten F X1 X2 X4 X3}
    (hT : ∀ x1 x2 x3 x4, T' x1 x2 x4 x3 = T x1 x2 x3 x4)
    {c : Coef4 F X1 X2 X3 X4} {c' : Coef4 F X1 X2 X4 X3} {θ : Tern4 F X1 X2 X3 X4}
    {θ' : Tern4 F X1 X2 X4 X3}
    (hφ : ∀ x1 x2 x3 x4, phi c' θ' x1 x2 x4 x3 = phi c θ x1 x2 x3 x4)
    {E : X1 → X2 → X3 → X4 → F} {E' : X1 → X2 → X4 → X3 → F}
    (hE : ∀ x1 x2 x3 x4, E' x1 x2 x4 x3 = E x1 x2 x3 x4)
    {N K X₀ : Box4 F X1 X2 X3 X4} {𝒰 : Prop → Prop → Prop → Prop → Prop}
    (h : Holds T c θ E N K X₀ 𝒰) :
    Holds T' c' θ' E' (bx34 N) (bx34 K) (bx34 X₀) (fam34 𝒰) := by
  intro y1 hy1 y2 hy2 y3 hy3 y4 hy4 hp
  have := h y1 hy1 y2 hy2 y4 hy4 y3 hy3 hp
  rw [hT y1 y2 y4 y3, hφ y1 y2 y4 y3, hE y1 y2 y4 y3]
  exact this

/-- The fixed list with the slots `3, 4` exchanged. -/
def fix34 (Φ : Fixed4 F X1 X2 X3 X4) : Fixed4 F X1 X2 X4 X3 where
  Y := bx34 Φ.Y
  L := Φ.L
  𝒬12 := Φ.𝒬12
  𝒬13 := Φ.𝒬14
  𝒬14 := Φ.𝒬13
  𝒬23 := Φ.𝒬24
  𝒬24 := Φ.𝒬23
  𝒬34 := flS Φ.𝒬34
  h12 := Φ.h12
  h13 := Φ.h14
  h14 := Φ.h13
  h23 := Φ.h24
  h24 := Φ.h23
  h34 := slopeS_flip Φ.h34
  𝒯1 := Φ.𝒯1.map (flT23 : Tri F X2 X3 X4 ≃ₗ[F] Tri F X2 X4 X3).toLinearMap
  𝒯2 := Φ.𝒯2.map (flT23 : Tri F X1 X3 X4 ≃ₗ[F] Tri F X1 X4 X3).toLinearMap
  𝒯3 := Φ.𝒯4
  𝒯4 := Φ.𝒯3
  hT1 := slopeT_flip23 Φ.hT1
  hT2 := slopeT_flip23 Φ.hT2
  hT3 := Φ.hT4
  hT4 := Φ.hT3

theorem coefIn_fw34 {Φ : Fixed4 F X1 X2 X3 X4} {c : Coef4 F X1 X2 X3 X4} (h : CoefIn Φ c) :
    CoefIn (fix34 Φ) (coef34 c) :=
  ⟨fun a b => h.1 b a, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1,
    fun a b => fl_mem (h.2.2.2.2.2 a b)⟩

theorem coefIn_bw34 {Φ : Fixed4 F X1 X2 X3 X4} {c : Coef4 F X1 X2 X4 X3}
    (h : CoefIn (fix34 Φ) c) : CoefIn Φ (coef34 c) :=
  ⟨fun a b => h.1 b a, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1,
    fun a b => mem_flS (h.2.2.2.2.2 a b)⟩

theorem tern_fw34 {Φ : Fixed4 F X1 X2 X3 X4} {θ : Tern4 F X1 X2 X3 X4}
    (h : θ.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) :
    (tern34 θ).In (fix34 Φ).𝒯1 (fix34 Φ).𝒯2 (fix34 Φ).𝒯3 (fix34 Φ).𝒯4 :=
  ⟨fun x => Submodule.mem_map_of_mem (h.1 x), fun x => Submodule.mem_map_of_mem (h.2.1 x),
    h.2.2.2, h.2.2.1⟩

theorem tern_bw34 {Φ : Fixed4 F X1 X2 X3 X4} {θ : Tern4 F X1 X2 X4 X3}
    (h : θ.In (fix34 Φ).𝒯1 (fix34 Φ).𝒯2 (fix34 Φ).𝒯3 (fix34 Φ).𝒯4) :
    (tern34 θ).In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 := by
  refine ⟨fun x => ?_, fun x => ?_, h.2.2.2, h.2.2.1⟩
  · obtain ⟨t, ht, e⟩ := h.1 x
    have : (flT23 : Tri F X2 X4 X3 ≃ₗ[F] Tri F X2 X3 X4) (θ.θ1 x) = t := by
      rw [← e]; ext; simp
    exact this ▸ ht
  · obtain ⟨t, ht, e⟩ := h.2.1 x
    have : (flT23 : Tri F X1 X4 X3 ≃ₗ[F] Tri F X1 X3 X4) (θ.θ2 x) = t := by
      rw [← e]; ext; simp
    exact this ▸ ht

theorem tern34_tern34 (θ : Tern4 F X1 X2 X3 X4) : tern34 (tern34 θ) = θ := by
  cases θ
  simp only [tern34, Tern4.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> (ext; simp)

end Rel34

section Shift34

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- **One shift of type 1 at the slot `4`, for one label** (transport of `shift1_slot3` along
`(3 4)`; same bounds as at the slot `1`).  The anchor expansion is
`∑_k ℓ_k(x₄) c_k(x₁, x₂, x₃)`. -/
theorem shift1_slot4 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (d ∧ 𝒰 a b c d) ∨ (a ∧ b ∧ c))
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
    {r : ℕ} (ℓ : Fin r → X4 →ₗ[F] F) (c : Fin r → Tri F X1 X2 X3)
    (hanc : ∀ z ∈ Na.s4 ⊓ X₀.s4, ∀ x1 ∈ (Na.s1 ⊓ X₀.s1) ⊓ Ka.s1,
      ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2, ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3,
        Ta x1 x2 x3 z = phi ca θa x1 x2 x3 z + Ea x1 x2 x3 z + ∑ k, ℓ k z * c k x1 x2 x3) :
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
      (θ' : Tern4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      CoefIn Φ c' ∧ (∀ x, θ'.θ4 x ∈ Φ.𝒯4 ⊔ Submodule.span F (Set.range c)) ∧
      θ'.θ1 = θh.θ1 ∧ θ'.θ2 = θh.θ2 ∧ θ'.θ3 = θh.θ3 ∧
      Holds Th c' θ' E' N' (binf (binf Kh Ka) Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + n) (2 * kh3 + ka3 + kb3 + n) (2 * kh4 + ka4 + kb4 + n) ∧
      Φ.L * n ≤ 36923523516958 *
        (Φ.L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
          cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + n) +
        cdim X₀'.s4 ((Kh.s4 ⊓ X₀'.s4) ⊔ (Kb.s4 ⊓ X₀'.s4)) := by
  obtain ⟨n, N', c', θ', E', hc', hθ1, hθ2, hθ3, hθ4, hH, hB, hc, hcd⟩ :=
    shift1_slot3 hF (fix34 Φ) hL (mono_fam34 hmono) h4 (fun a b c d h => h𝒰' a b d c h)
    (ten34 Th) (ten34 Ta) (ten34 Tb) (by rw [hadd, ten34_add])
    (coef34 ch) (coef34 ca) (coef34 cb) (tern34 θh) (tern34 θa) (tern34 θb)
    (coefIn_fw34 hch) (coefIn_fw34 hca) (coefIn_fw34 hcb)
    (tern_fw34 hθh) (tern_fw34 hθa) (tern_fw34 hθb)
    (E34 Eh) (E34 Ea) (E34 Eb) (bb_s34 hEh) (bb_s34 hEa) (bb_s34 hEb)
    (bx34 Nh) (bx34 Na) (bx34 Nb) (bx34 Kh) (bx34 Ka) (bx34 Kb) (bx34 X₀) (bx34 X₀')
    (le_bx34 hX₀) (le_bx34 hX₀')
    (holds_s34 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi34 ch θh x1 x2 x4 x3)
      (fun _ _ _ _ => rfl) rh)
    (holds_s34 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi34 ca θa x1 x2 x4 x3)
      (fun _ _ _ _ => rfl) ra)
    (holds_s34 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi34 cb θb x1 x2 x4 x3)
      (fun _ _ _ _ => rfl) rb)
    ℓ c (fun z hz x1 h1 x2 h2 x4 h4 => by
      have := hanc z hz x1 h1 x2 h2 x4 h4
      show Ta x1 x2 x4 z = phi (coef34 ca) (tern34 θa) x1 x2 z x4 + Ea x1 x2 x4 z +
        ∑ k, ℓ k z * c k x1 x2 x4
      rw [phi34]; exact this)
  refine ⟨n, bx34 N', coef34 c', tern34 θ', E34 E', coefIn_bw34 hc', hθ1, ?_, ?_, hθ4, ?_,
    ?_, ?_, ?_⟩
  · have := congrArg Tern4.θ1 (tern34_tern34 θh)
    show (flT23 : Tri F X2 X4 X3 ≃ₗ[F] Tri F X2 X3 X4).toLinearMap ∘ₗ θ'.θ1 = θh.θ1
    rw [hθ2]; exact this
  · have := congrArg Tern4.θ2 (tern34_tern34 θh)
    show (flT23 : Tri F X1 X4 X3 ≃ₗ[F] Tri F X1 X3 X4).toLinearMap ∘ₗ θ'.θ2 = θh.θ2
    rw [hθ3]; exact this
  · exact holds_s34 (fun _ _ _ _ => rfl) (fun x1 x2 x3 x4 => phi34 c' θ' x1 x2 x4 x3)
      (fun _ _ _ _ => rfl) hH
  · have := bb_s34 hB
    exact this.mono (by omega) (by omega) (by omega)
  · have e : cd4 (fix34 Φ).Y (binf (binf (binf (binf (bx34 Nh) (bx34 Na)) (bx34 Nb)) (bx34 X₀))
        (binf (binf (bx34 Kh) (bx34 Ka)) (bx34 Kb))) =
        cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb)) :=
      cd4_bx34 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))
    have s : (kh2 + ka2 + kb2) + (kh4 + ka4 + kb4) + (kh3 + ka3 + kb3) =
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by ring
    rw [e, s] at hc
    exact hc
  · have e1 : cd4 X₀' (bx34 N') = cd4 (bx34 X₀') N' := cd4_bx34 (bx34 X₀') N'
    have e2 : cd4 (bx34 X₀) (bx34 Nh) = cd4 X₀ Nh := cd4_bx34 _ _
    have e3 : cd4 (bx34 X₀) (bx34 Na) = cd4 X₀ Na := cd4_bx34 _ _
    have e4 : cd4 (bx34 X₀) (bx34 Nb) = cd4 X₀ Nb := cd4_bx34 _ _
    have hcd' : cd4 (bx34 X₀') N' ≤ 2 * (cd4 (bx34 X₀) (bx34 Nh) + cd4 (bx34 X₀) (bx34 Na) +
        cd4 (bx34 X₀) (bx34 Nb) + n) +
        cdim X₀'.s4 ((Kh.s4 ⊓ X₀'.s4) ⊔ (Kb.s4 ⊓ X₀'.s4)) := hcd
    omega

end Shift34

end RestrictedKAP.PIT.Thm14.S5
