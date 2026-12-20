module

public import RestrictedKAP.PIT.Thm14S5Shift2

/-!
# (S5) at arity four: the shift of type 1 at the slot `1` (tensor form)

* `exists_defect`: the defect `D_a = T_a - Φ_a - E_a` of a row is a 4-linear form.
* `anchor_coords`: **the anchor of a shift of type 1**: if `D_a` vanishes at the points whose
  slot `1` is in `(K_a)_1 ⊓ W_a` and whose slots `2, 3, 4` are in given subspaces, then on `W_a`
  it is `∑_{k < r} ℓ_k(x₁) c_k(x₂, x₃, x₄)` with `r = cdim W_a (K_a)_1` trilinear forms `c_k`
  (the **new ternary fixed factors**; they depend on the row of the anchor only).
* `shift1_slot1`: **one shift of type 1 for one label** (§2 of `Thm14S5.lean`): the consumption
  of `s3_normal` with the box lifting.  The new row has the kernel box `K_h ⊓ K_a ⊓ K_b`; its
  ternary coefficient at the slot `1` takes its values in `𝒯₁ + span(c_k)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section Comb

variable {F : Type} [Field F] {A B C D N : Type} [AddCommGroup A] [Module F A]
  [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]
  [AddCommGroup N] [Module F N]

/-- Exchange of the second and the third argument. -/
def mid (T : A →ₗ[F] B →ₗ[F] C →ₗ[F] N) : A →ₗ[F] C →ₗ[F] B →ₗ[F] N :=
  (LinearMap.lflip (R₀ := F) :
    (B →ₗ[F] C →ₗ[F] N) ≃ₗ[F] (C →ₗ[F] B →ₗ[F] N)).toLinearMap ∘ₗ T

@[simp] theorem mid_apply (T : A →ₗ[F] B →ₗ[F] C →ₗ[F] N) (a : A) (c : C) (b : B) :
    mid T a c b = T a b c := rfl

/-- `(a, d, b, c) ↦ (a, b, c, d)`. -/
def adbc (T : A →ₗ[F] D →ₗ[F] B →ₗ[F] C →ₗ[F] F) : A →ₗ[F] B →ₗ[F] C →ₗ[F] D →ₗ[F] F :=
  (mid T).compr₂ (LinearMap.lflip (R₀ := F) :
    (D →ₗ[F] C →ₗ[F] F) ≃ₗ[F] (C →ₗ[F] D →ₗ[F] F)).toLinearMap

@[simp] theorem adbc_apply (T : A →ₗ[F] D →ₗ[F] B →ₗ[F] C →ₗ[F] F) (a : A) (b : B) (c : C)
    (d : D) : adbc T a b c d = T a d b c := rfl

/-- The product of a bilinear form with a vector. -/
def pr (q : A →ₗ[F] B →ₗ[F] F) (n : N) : A →ₗ[F] B →ₗ[F] N :=
  q.compr₂ ((LinearMap.lsmul F N).flip n)

@[simp] theorem pr_apply (q : A →ₗ[F] B →ₗ[F] F) (n : N) (a : A) (b : B) :
    pr q n a b = q a b • n := rfl

end Comb

section Shift

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The element `phi c θ` of the fixed ideal is a 4-linear form. -/
theorem exists_phiTen (c : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) :
    ∃ P : Ten F X1 X2 X3 X4, ∀ x1 x2 x3 x4, P x1 x2 x3 x4 = phi c θ x1 x2 x3 x4 :=
  ⟨(tr c.τ2 + c.σ34) + (mid (tr c.τ3) + mid c.σ24) + (adbc (tr c.τ4) + adbc c.σ23) +
      (θ.θ1 + θ.θ2.flip + mid θ.θ3.flip + adbc θ.θ4.flip), fun x1 x2 x3 x4 => by
    simp only [phi, LinearMap.add_apply, tr_apply, mid_apply, adbc_apply, LinearMap.flip_apply]⟩

/-- A sum of binary-binary products is a 4-linear form. -/
theorem BB.exists_ten {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) :
    ∃ P : Ten F X1 X2 X3 X4, ∀ x1 x2 x3 x4, P x1 x2 x3 x4 = E x1 x2 x3 x4 := by
  obtain ⟨I2, I3, I4, _, _, _, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := h
  refine ⟨∑ i, pr (A2 i) (B2 i) + ∑ i, mid (pr (A3 i) (B3 i)) + ∑ i, adbc (pr (A4 i) (B4 i)),
    fun x1 x2 x3 x4 => ?_⟩
  rw [e]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, pr_apply, mid_apply, adbc_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- The defect `T - Φ - E` of a row is a 4-linear form. -/
theorem exists_defect (T : Ten F X1 X2 X3 X4) (c : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4) :
    ∃ Da : Ten F X1 X2 X3 X4, ∀ x1 x2 x3 x4,
      Da x1 x2 x3 x4 = T x1 x2 x3 x4 - phi c θ x1 x2 x3 x4 - E x1 x2 x3 x4 := by
  obtain ⟨P, hP⟩ := exists_phiTen c θ
  obtain ⟨Q, hQ⟩ := h.exists_ten
  exact ⟨T - P - Q, fun x1 x2 x3 x4 => by simp only [LinearMap.sub_apply, hP, hQ]⟩

/-- **The anchor of a shift of type 1.**  A 4-linear form `Da` which vanishes at the points with
the slot `1` in `Ka ⊓ Wa` and the slots `2, 3, 4` in `B₂, B₃, B₄` is, for the slot `1` in `Wa`,
a sum of `cdim Wa Ka` products of a linear form of the slot `1` with a trilinear form of the
other slots (a slice of `Da`). -/
theorem anchor_coords (Da : Ten F X1 X2 X3 X4) (Wa Ka : Submodule F X1) (B2 : Submodule F X2)
    (B3 : Submodule F X3) (B4 : Submodule F X4)
    (hDa : ∀ v ∈ Ka ⊓ Wa, ∀ x2 ∈ B2, ∀ x3 ∈ B3, ∀ x4 ∈ B4, Da v x2 x3 x4 = 0) :
    ∃ (r : ℕ) (ℓ : Fin r → X1 →ₗ[F] F) (c : Fin r → Tri F X2 X3 X4), r = cdim Wa Ka ∧
      ∀ z ∈ Wa, ∀ x2 ∈ B2, ∀ x3 ∈ B3, ∀ x4 ∈ B4,
        Da z x2 x3 x4 = ∑ k, ℓ k z * c k x2 x3 x4 := by
  obtain ⟨D₀, hD₀⟩ := Submodule.exists_isCompl (Ka ⊓ Wa)
  set D : Submodule F X1 := D₀ ⊓ Wa with hD
  have hXD : (Ka ⊓ Wa) ⊓ D = ⊥ := by
    rw [hD, ← inf_assoc, hD₀.inf_eq_bot, bot_inf_eq]
  have hsup : (Ka ⊓ Wa) ⊔ D = Wa := by
    rw [hD, ← sup_inf_assoc_of_le D₀ (inf_le_right : Ka ⊓ Wa ≤ Wa), hD₀.sup_eq_top, top_inf_eq]
  have hr : finrank F D = cdim Wa Ka := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Ka ⊓ Wa) D
    rw [hXD, finrank_bot, hsup] at h2
    unfold cdim
    omega
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_shift0 (Ka ⊓ Wa) D
  let b := Module.finBasis F D
  refine ⟨finrank F D, fun k => (b.coord k) ∘ₗ (π.codRestrict D hπ1), fun k => Da (b k : X1), hr,
    fun z hz x2 h2 x3 h3 x4 h4 => ?_⟩
  have h0 := hDa (z - π z) (hπ2 z (by rw [hsup]; exact hz)) x2 h2 x3 h3 x4 h4
  have e1 : Da z x2 x3 x4 = Da (π z) x2 x3 x4 := by
    rw [map_sub] at h0
    simp only [LinearMap.sub_apply] at h0
    exact sub_eq_zero.1 h0
  have e2 : π z = ∑ k, (b.repr (π.codRestrict D hπ1 z) k) • (b k : X1) := by
    have h := congrArg (fun y : D => (y : X1)) (b.sum_repr (π.codRestrict D hπ1 z))
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.codRestrict_apply] at h
    exact h.symm
  rw [e1, e2]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, Module.Basis.coord_apply]

/-- **The anchor expansion of a row** (the hypothesis `hanc` of `shift1_slot1`): the defect of
a row for a family `𝒰 ∋ [4]` is, at the points of the free box with the slots `2, 3, 4` in the
kernel box, a sum of `r ≤ cdim (X₀)₁ (K_a)₁` products `ℓ_k(x₁) c_k(x₂, x₃, x₄)`. -/
theorem anchor_row {𝒰 : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True) (Ta : Ten F X1 X2 X3 X4) (ca : Coef4 F X1 X2 X3 X4)
    (θa : Tern4 F X1 X2 X3 X4) (Ea : X1 → X2 → X3 → X4 → F) {ka2 ka3 ka4 : ℕ}
    (hEa : BB Ea ka2 ka3 ka4) (Na Ka X₀ : Box4 F X1 X2 X3 X4)
    (ra : Holds Ta ca θa Ea Na Ka X₀ 𝒰) :
    ∃ (r : ℕ) (ℓ : Fin r → X1 →ₗ[F] F) (c : Fin r → Tri F X2 X3 X4),
      r ≤ cdim X₀.s1 Ka.s1 ∧
      ∀ z ∈ Na.s1 ⊓ X₀.s1, ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2,
        ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
          Ta z x2 x3 x4 = phi ca θa z x2 x3 x4 + Ea z x2 x3 x4 + ∑ k, ℓ k z * c k x2 x3 x4 := by
  obtain ⟨Da, hDa⟩ := exists_defect Ta ca θa hEa
  obtain ⟨r, ℓ, c, hr, h⟩ := anchor_coords Da (Na.s1 ⊓ X₀.s1) Ka.s1 ((Na.s2 ⊓ X₀.s2) ⊓ Ka.s2)
    ((Na.s3 ⊓ X₀.s3) ⊓ Ka.s3) ((Na.s4 ⊓ X₀.s4) ⊓ Ka.s4) (fun v hv x2 h2 x3 h3 x4 h4' => by
      rw [hDa, ra v hv.2 x2 h2.1 x3 h3.1 x4 h4'.1
        (hmono _ _ _ _ _ _ _ _ (fun _ => hv.1) (fun _ => h2.2) (fun _ => h3.2) (fun _ => h4'.2)
          h4)]
      ring)
  refine ⟨r, ℓ, c, ?_, fun z hz x2 h2 x3 h3 x4 h4' => ?_⟩
  · rw [hr]
    exact cdim_mono_left inf_le_right _
  · have := h z hz x2 h2 x3 h3 x4 h4'
    rw [hDa] at this
    linear_combination this

/-- The ternary coefficients of the new row of a shift of type 1 at the slot `1`. -/
def shiftT (θh θΔ : Tern4 F X1 X2 X3 X4) (M : X1 →ₗ[F] X1) {r : ℕ} (ℓ : Fin r → X1 →ₗ[F] F)
    (c : Fin r → Tri F X2 X3 X4) : Tern4 F X1 X2 X3 X4 :=
  ⟨θh.θ1 - θΔ.θ1.comp M - ∑ k, ((ℓ k).comp M).smulRight (c k), θh.θ2, θh.θ3, θh.θ4⟩

theorem shiftT_apply (θh θΔ : Tern4 F X1 X2 X3 X4) (M : X1 →ₗ[F] X1) {r : ℕ}
    (ℓ : Fin r → X1 →ₗ[F] F) (c : Fin r → Tri F X2 X3 X4) (x1 : X1) (x2 : X2) (x3 : X3)
    (x4 : X4) : (shiftT θh θΔ M ℓ c).θ1 x1 x2 x3 x4 =
      θh.θ1 x1 x2 x3 x4 - θΔ.θ1 (M x1) x2 x3 x4 - ∑ k, ℓ k (M x1) * c k x2 x3 x4 := by
  simp only [shiftT, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]

variable [Fintype F]

set_option maxHeartbeats 1600000 in
/-- **One shift of type 1 at the slot `1`, for one label** (§2 of `Thm14S5.lean`).
`h`, `a`, `b = h + a` have rows for the monotone family `𝒰 ∋ [4]` on the fixed box `X₀ ≤ Y`;
the defect of the row of `a` is `∑_k ℓ_k(x₁) c_k(x₂, x₃, x₄)` at the points of its free box with
the slots `2, 3, 4` in its kernel box (`anchor_coords`); `X₀' ≤ X₀`; `𝒰'` is a family whose
patterns either contain the slot `1` and are in `𝒰`, or contain the slots `2, 3, 4`.  Then `h` has
a row on `X₀'` for the kernel box `K_h ⊓ K_a ⊓ K_b` and the family `𝒰'`; the binary coefficients
are in the fixed spaces, the ternary coefficient at the slot `1` is in `𝒯₁ + span(c_k)`, the
others are unchanged; `2 m_h + m_a + m_b + n` products on each cut,
`L n ≤ 36923523516958 (L w + cd(Y, N ⊓ K))`, free box of codimension
`≤ 2 (cd(X₀, N_h) + cd(X₀, N_a) + cd(X₀, N_b) + n) + g(h, b)` in `X₀'`. -/
theorem shift1_slot1 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h4 : 𝒰 True True True True)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → (a ∧ 𝒰 a b c d) ∨ (b ∧ c ∧ d))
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
    {r : ℕ} (ℓ : Fin r → X1 →ₗ[F] F) (c : Fin r → Tri F X2 X3 X4)
    (hanc : ∀ z ∈ Na.s1 ⊓ X₀.s1, ∀ x2 ∈ (Na.s2 ⊓ X₀.s2) ⊓ Ka.s2,
      ∀ x3 ∈ (Na.s3 ⊓ X₀.s3) ⊓ Ka.s3, ∀ x4 ∈ (Na.s4 ⊓ X₀.s4) ⊓ Ka.s4,
        Ta z x2 x3 x4 = phi ca θa z x2 x3 x4 + Ea z x2 x3 x4 + ∑ k, ℓ k z * c k x2 x3 x4) :
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (c' : Coef4 F X1 X2 X3 X4)
      (θ' : Tern4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      CoefIn Φ c' ∧ (∀ x, θ'.θ1 x ∈ Φ.𝒯1 ⊔ Submodule.span F (Set.range c)) ∧
      θ'.θ2 = θh.θ2 ∧ θ'.θ3 = θh.θ3 ∧ θ'.θ4 = θh.θ4 ∧
      Holds Th c' θ' E' N' (binf (binf Kh Ka) Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + n) (2 * kh3 + ka3 + kb3 + n) (2 * kh4 + ka4 + kb4 + n) ∧
      Φ.L * n ≤ 36923523516958 *
        (Φ.L * ((kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4)) +
          cd4 Φ.Y (binf (binf (binf (binf Nh Na) Nb) X₀) (binf (binf Kh Ka) Kb))) ∧
      cd4 X₀' N' ≤ 2 * (cd4 X₀ Nh + cd4 X₀ Na + cd4 X₀ Nb + n) +
        cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1)) := by
  -- the triangle
  set N : Box4 F X1 X2 X3 X4 := binf (binf (binf Nh Na) Nb) X₀ with hN
  set K : Box4 F X1 X2 X3 X4 := binf (binf Kh Ka) Kb with hK
  have hXN : (binf N K).le N := ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
  have hNX₀ : N.le X₀ := ⟨inf_le_right, inf_le_right, inf_le_right, inf_le_right⟩
  have hNY : N.le Φ.Y := Box4.le_trans hNX₀ hX₀
  have hbb := ((hEh.add hEa).sub hEb).neg
  obtain ⟨I2, I3, I4, _, _, _, A2, B2, A3, B3, A4, B4, c2, c3, c4, e⟩ := hbb
  have e' : ∀ x1 x2 x3 x4, -(Eh x1 x2 x3 x4 + Ea x1 x2 x3 x4 - Eb x1 x2 x3 x4) =
      ∑ i, A2 i x1 x2 * B2 i x3 x4 + ∑ i, A3 i x1 x3 * B3 i x2 x4 +
        ∑ i, A4 i x1 x4 * B4 i x2 x3 := e
  let S : Setup F X1 X2 X3 X4 I2 I3 I4 :=
    Φ.setup (binf N K) (Box4.le_trans hXN hNY) A2 B2 A3 B3 A4 B4
  have hTin : (triC ch ca cb).In S := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hch
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hca
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hcb
    exact ⟨fun c p => Submodule.sub_mem _ (Submodule.add_mem _ (a1 c p) (b1 c p)) (d1 c p),
      fun c p => Submodule.sub_mem _ (Submodule.add_mem _ (a2 c p) (b2 c p)) (d2 c p),
      fun c p => Submodule.sub_mem _ (Submodule.add_mem _ (a3 c p) (b3 c p)) (d3 c p),
      fun c p => Submodule.sub_mem _ (Submodule.add_mem _ (a4 c p) (b4 c p)) (d4 c p),
      fun c p => Submodule.sub_mem _ (Submodule.add_mem _ (a5 c p) (b5 c p)) (d5 c p),
      fun c p => Submodule.sub_mem _ (Submodule.add_mem _ (a6 c p) (b6 c p)) (d6 c p)⟩
  have hθin : (triT θh θa θb).In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 := by
    obtain ⟨a1, a2, a3, a4⟩ := hθh
    obtain ⟨b1, b2, b3, b4⟩ := hθa
    obtain ⟨d1, d2, d3, d4⟩ := hθb
    exact ⟨fun x => Submodule.sub_mem _ (Submodule.add_mem _ (a1 x) (b1 x)) (d1 x),
      fun x => Submodule.sub_mem _ (Submodule.add_mem _ (a2 x) (b2 x)) (d2 x),
      fun x => Submodule.sub_mem _ (Submodule.add_mem _ (a3 x) (b3 x)) (d3 x),
      fun x => Submodule.sub_mem _ (Submodule.add_mem _ (a4 x) (b4 x)) (d4 x)⟩
  have hsyz : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      S.Rel (triC ch ca cb) (triT θh θa θb) x1 x2 x3 x4 := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4
    have hx1 : x1 ∈ N.s1 ⊓ K.s1 := hx1
    have hx2 : x2 ∈ N.s2 ⊓ K.s2 := hx2
    have hx3 : x3 ∈ N.s3 ⊓ K.s3 := hx3
    have hx4 : x4 ∈ N.s4 ⊓ K.s4 := hx4
    have e1 := rh x1 ⟨hx1.1.1.1.1, hx1.1.2⟩ x2 ⟨hx2.1.1.1.1, hx2.1.2⟩ x3 ⟨hx3.1.1.1.1, hx3.1.2⟩
      x4 ⟨hx4.1.1.1.1, hx4.1.2⟩
      (hmono _ _ _ _ _ _ _ _ (fun _ => hx1.2.1.1) (fun _ => hx2.2.1.1) (fun _ => hx3.2.1.1)
        (fun _ => hx4.2.1.1) h4)
    have e2 := ra x1 ⟨hx1.1.1.1.2, hx1.1.2⟩ x2 ⟨hx2.1.1.1.2, hx2.1.2⟩ x3 ⟨hx3.1.1.1.2, hx3.1.2⟩
      x4 ⟨hx4.1.1.1.2, hx4.1.2⟩
      (hmono _ _ _ _ _ _ _ _ (fun _ => hx1.2.1.2) (fun _ => hx2.2.1.2) (fun _ => hx3.2.1.2)
        (fun _ => hx4.2.1.2) h4)
    have e3 := rb x1 ⟨hx1.1.1.2, hx1.1.2⟩ x2 ⟨hx2.1.1.2, hx2.1.2⟩ x3 ⟨hx3.1.1.2, hx3.1.2⟩
      x4 ⟨hx4.1.1.2, hx4.1.2⟩
      (hmono _ _ _ _ _ _ _ _ (fun _ => hx1.2.2) (fun _ => hx2.2.2) (fun _ => hx3.2.2)
        (fun _ => hx4.2.2) h4)
    have e4 : Tb x1 x2 x3 x4 = Th x1 x2 x3 x4 + Ta x1 x2 x3 x4 := by
      rw [hadd]; simp only [LinearMap.add_apply]
    show phi (triC ch ca cb) (triT θh θa θb) x1 x2 x3 x4 =
      ∑ i, A2 i x1 x2 * B2 i x3 x4 + ∑ i, A3 i x1 x3 * B3 i x2 x4 +
        ∑ i, A4 i x1 x4 * B4 i x2 x3
    rw [phi_tri, ← e']
    linear_combination e3 - e1 - e2 - e4
  obtain ⟨n, Mo, D, T', hMoX, hcdM, ⟨k1, k2, k3, k4⟩, hDle,
    ⟨d12, d13, d14, d23, d24, d34⟩, hT', hEqv, ⟨u2, u3, u4, u23, u24, u34⟩, hn⟩ :=
    s3_normal hF S hL Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 Φ.hT1 Φ.hT2 Φ.hT3 Φ.hT4
      (triC ch ca cb) (triT θh θa θb) hTin hθin hsyz
  -- box lifting
  obtain ⟨N₁, hMoN₁, hN₁, hlift, hcdl⟩ := exists_lift4 N K Mo hMoX
  -- projections onto the small spaces
  obtain ⟨π2, p2, q2⟩ := exists_proj D.D12
  obtain ⟨π3, p3, q3⟩ := exists_proj D.D13
  obtain ⟨π4, p4, q4⟩ := exists_proj D.D14
  obtain ⟨Q2, Ψ2, e2⟩ := exists_expand D.D12 n d12 (T'.τ2.compr₂ π2) (fun c p => p2 _)
  obtain ⟨Q3, Ψ3, e3⟩ := exists_expand D.D13 n d13 (T'.τ3.compr₂ π3) (fun c p => p3 _)
  obtain ⟨Q4, Ψ4, e4⟩ := exists_expand D.D14 n d14 (T'.τ4.compr₂ π4) (fun c p => p4 _)
  -- the shifted slot
  set V : Submodule F X1 := N₁.s1 ⊓ X₀'.s1 with hV
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_shift0 (Kh.s1 ⊓ V) (Kb.s1 ⊓ V)
  set W : Submodule F X1 := (Kh.s1 ⊓ V) ⊔ (Kb.s1 ⊓ V) with hW
  have hWV : W ≤ V := sup_le inf_le_right inf_le_right
  let G : X1 → X2 → X3 → X4 → F := fun x1 x2 x3 x4 =>
    ∑ j, ((Q2 j).comp M) x1 x2 * Ψ2 j x3 x4 + ∑ j, ((Q3 j).comp M) x1 x3 * Ψ3 j x2 x4 +
      ∑ j, ((Q4 j).comp M) x1 x4 * Ψ4 j x2 x3
  have hG : BB G n n n := by
    have b2 := BB.cut2 (X3 := X3) (X4 := X4) (fun j => (Q2 j).comp M) Ψ2
    have b3 := BB.cut3 (X2 := X2) (X4 := X4) (fun j => (Q3 j).comp M) Ψ3
    have b4 := BB.cut4 (X2 := X2) (X3 := X3) (fun j => (Q4 j).comp M) Ψ4
    exact ((b2.add b3).add b4).mono (by omega) (by omega) (by omega)
  have hΔ := ((hEh.add hEa).sub hEb).comp1 M
  obtain ⟨t2, t3, t4, s23, s24, s34⟩ := hT'
  refine ⟨n, ⟨W, N₁.s2, N₁.s3, N₁.s4⟩, shiftC ch T' M, shiftT θh (triT θh θa θb) M ℓ c,
    fun x1 x2 x3 x4 => Eh x1 x2 x3 x4 -
      ((Eh (M x1) x2 x3 x4 + Ea (M x1) x2 x3 x4 - Eb (M x1) x2 x3 x4) + G x1 x2 x3 x4),
    ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hch
    exact ⟨a1, a2, a3, fun a b => Submodule.sub_mem _ (a4 a b) (s23 _ _),
      fun a b => Submodule.sub_mem _ (a5 a b) (s24 _ _),
      fun a b => Submodule.sub_mem _ (a6 a b) (s34 _ _)⟩
  · intro x
    show θh.θ1 x - ((triT θh θa θb).θ1.comp M) x - (∑ k, ((ℓ k).comp M).smulRight (c k)) x ∈ _
    rw [LinearMap.sum_apply]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.mem_sup_left (hθh.1 x))
      (Submodule.mem_sup_left (hθin.1 _))) (Submodule.mem_sup_right (Submodule.sum_mem _
        (fun k _ => ?_)))
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 hp
    have hx1W : x1 ∈ W := hx1.1
    have hy := hM2 x1 hx1W
    have hz := hM1 x1
    have n1 : ∀ y ∈ V, y ∈ Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1 := fun y hy => hN₁.1 hy.1
    have m2 : x2 ∈ Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2 := hN₁.2.1 hx2.1
    have m3 : x3 ∈ Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3 := hN₁.2.2.1 hx3.1
    have m4 : x4 ∈ Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4 := hN₁.2.2.2 hx4.1
    have hE0 : ∀ {E : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ}, BB E k2 k3 k4 →
        E 0 x2 x3 x4 = 0 := fun {E k2 k3 k4} hE => by
      have := hE.sub1 0 0 x2 x3 x4
      simpa using this
    rcases h𝒰' _ _ _ _ hp with ⟨ha, hu⟩ | ⟨hb, hc, hd⟩
    · -- the slot 1 is in the pattern: the old row
      have ha' : x1 ∈ (Kh.s1 ⊓ Ka.s1) ⊓ Kb.s1 := ha
      have hM0 : M x1 = 0 := hM3 x1 ⟨ha'.1.1, hWV hx1W⟩
      have e1 := rh x1 ⟨(n1 _ (hWV hx1W)).1.1.1, (n1 _ (hWV hx1W)).2⟩ x2 ⟨m2.1.1.1, m2.2⟩
        x3 ⟨m3.1.1.1, m3.2⟩ x4 ⟨m4.1.1.1, m4.2⟩
        (hmono _ _ _ _ _ _ _ _ (fun h => h.1.1) (fun h => h.1.1) (fun h => h.1.1)
          (fun h => h.1.1) hu)
      rw [e1]
      simp only [phi, shiftC, shiftT_apply, G, LinearMap.sub_apply, LinearMap.comp_apply, hM0,
        map_zero, LinearMap.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
        add_zero, hE0 hEh, hE0 hEa, hE0 hEb]
      rfl
    · -- the slots 2, 3, 4 are in the pattern: the shift
      have hb' : x2 ∈ (Kh.s2 ⊓ Ka.s2) ⊓ Kb.s2 := hb
      have hc' : x3 ∈ (Kh.s3 ⊓ Ka.s3) ⊓ Kb.s3 := hc
      have hd' : x4 ∈ (Kh.s4 ⊓ Ka.s4) ⊓ Kb.s4 := hd
      have i2 : x2 ∈ Mo.s2 := hlift.2.1 ⟨hx2.1, hb'⟩
      have i3 : x3 ∈ Mo.s3 := hlift.2.2.1 ⟨hx3.1, hc'⟩
      have i4 : x4 ∈ Mo.s4 := hlift.2.2.2 ⟨hx4.1, hd'⟩
      have nz := n1 _ hz.2
      have ny := n1 _ hy.2
      have eh := rh (x1 - M x1) ⟨ny.1.1.1, ny.2⟩ x2 ⟨m2.1.1.1, m2.2⟩ x3 ⟨m3.1.1.1, m3.2⟩
        x4 ⟨m4.1.1.1, m4.2⟩
        (hmono _ _ _ _ _ _ _ _ (fun _ => hy.1) (fun _ => hb'.1.1) (fun _ => hc'.1.1)
          (fun _ => hd'.1.1) h4)
      have eb := rb (M x1) ⟨nz.1.2, nz.2⟩ x2 ⟨m2.1.2, m2.2⟩ x3 ⟨m3.1.2, m3.2⟩ x4 ⟨m4.1.2, m4.2⟩
        (hmono _ _ _ _ _ _ _ _ (fun _ => hz.1) (fun _ => hb'.2) (fun _ => hc'.2)
          (fun _ => hd'.2) h4)
      have ea := hanc (M x1) ⟨nz.1.1.2, nz.2⟩ x2 ⟨⟨m2.1.1.2, m2.2⟩, hb'.1.2⟩
        x3 ⟨⟨m3.1.1.2, m3.2⟩, hc'.1.2⟩ x4 ⟨⟨m4.1.1.2, m4.2⟩, hd'.1.2⟩
      have e4' : Tb (M x1) x2 x3 x4 = Th (M x1) x2 x3 x4 + Ta (M x1) x2 x3 x4 := by
        rw [hadd]; simp only [LinearMap.add_apply]
      have e5 : Th x1 x2 x3 x4 = Th (x1 - M x1) x2 x3 x4 + Th (M x1) x2 x3 x4 := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      rw [phi_sub1, hEh.sub1] at eh
      have ptri := phi_tri ch ca cb θh θa θb (M x1) x2 x3 x4
      have f2 : T'.τ2 x3 x4 (M x1) x2 = (T'.τ2.compr₂ π2) x3 x4 (M x1) x2 := by
        rw [LinearMap.compr₂_apply, q2 _ (u2 x3 i3 x4 i4)]
      have f3 : T'.τ3 x2 x4 (M x1) x3 = (T'.τ3.compr₂ π3) x2 x4 (M x1) x3 := by
        rw [LinearMap.compr₂_apply, q3 _ (u3 x2 i2 x4 i4)]
      have f4 : T'.τ4 x2 x3 (M x1) x4 = (T'.τ4.compr₂ π4) x2 x3 (M x1) x4 := by
        rw [LinearMap.compr₂_apply, q4 _ (u4 x2 i2 x3 i3)]
      have y2 : (triT θh θa θb).θ2 x2 (M x1) x3 x4 = 0 := by
        rw [LinearMap.mem_ker.1 (k2 i2)]; rfl
      have y3 : (triT θh θa θb).θ3 x3 (M x1) x2 x4 = 0 := by
        rw [LinearMap.mem_ker.1 (k3 i3)]; rfl
      have y4 : (triT θh θa θb).θ4 x4 (M x1) x2 x3 = 0 := by
        rw [LinearMap.mem_ker.1 (k4 i4)]; rfl
      obtain ⟨g2, g3, g4⟩ := hEqv (M x1) x2 x3 x4
      rw [f2] at g2; rw [f3] at g3; rw [f4] at g4
      rw [e2] at g2; rw [e3] at g3; rw [e4] at g4
      simp only [phi, shiftC, shiftT_apply, G, LinearMap.sub_apply,
        LinearMap.comp_apply] at g2 g3 g4 ptri eh eb ea ⊢
      have s2 : (shiftT θh (triT θh θa θb) M ℓ c).θ2 = θh.θ2 := rfl
      have s3 : (shiftT θh (triT θh θa θb) M ℓ c).θ3 = θh.θ3 := rfl
      have s4 : (shiftT θh (triT θh θa θb) M ℓ c).θ4 = θh.θ4 := rfl
      rw [s2, s3, s4]
      linear_combination e5 + eh + eb - ea - e4' + ptri + g2 + g3 + g4 - y2 - y3 - y4
  · exact (hEh.sub (hΔ.add hG)).mono (by omega) (by omega) (by omega)
  · have hc : Fintype.card I2 + Fintype.card I3 + Fintype.card I4 ≤
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by omega
    refine hn.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
    exact Nat.mul_le_mul_left _ hc
  · have g1 := cdim_chain' X₀'.s1 hWV
    have g2 : cdim V W ≤ cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1)) + cdim X₀'.s1 V :=
      cdim_sup_le X₀'.s1 V Kh.s1 Kb.s1 inf_le_right
    have g3 : cdim X₀'.s1 V = cdim X₀'.s1 N₁.s1 := cdim_inf_self _ _
    have t1 := cdim_tri_le X₀'.s1 X₀.s1 Nh.s1 Na.s1 Nb.s1 N₁.s1 hX₀'.1 hN₁.1
    have t2 := cdim_tri_le X₀'.s2 X₀.s2 Nh.s2 Na.s2 Nb.s2 N₁.s2 hX₀'.2.1 hN₁.2.1
    have t3 := cdim_tri_le X₀'.s3 X₀.s3 Nh.s3 Na.s3 Nb.s3 N₁.s3 hX₀'.2.2.1 hN₁.2.2.1
    have t4 := cdim_tri_le X₀'.s4 X₀.s4 Nh.s4 Na.s4 Nb.s4 N₁.s4 hX₀'.2.2.2 hN₁.2.2.2
    have hcdM' : cdim (N.s1 ⊓ K.s1) Mo.s1 + cdim (N.s2 ⊓ K.s2) Mo.s2 +
        cdim (N.s3 ⊓ K.s3) Mo.s3 + cdim (N.s4 ⊓ K.s4) Mo.s4 ≤ n := hcdM
    have hcdl' : cdim (Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1) N₁.s1 +
        cdim (Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2) N₁.s2 +
        cdim (Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3) N₁.s3 +
        cdim (Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4) N₁.s4 ≤
        cdim (N.s1 ⊓ K.s1) Mo.s1 + cdim (N.s2 ⊓ K.s2) Mo.s2 +
        cdim (N.s3 ⊓ K.s3) Mo.s3 + cdim (N.s4 ⊓ K.s4) Mo.s4 := hcdl
    show cdim X₀'.s1 W + cdim X₀'.s2 N₁.s2 + cdim X₀'.s3 N₁.s3 + cdim X₀'.s4 N₁.s4 ≤
      2 * ((cdim X₀.s1 Nh.s1 + cdim X₀.s2 Nh.s2 + cdim X₀.s3 Nh.s3 + cdim X₀.s4 Nh.s4) +
        (cdim X₀.s1 Na.s1 + cdim X₀.s2 Na.s2 + cdim X₀.s3 Na.s3 + cdim X₀.s4 Na.s4) +
        (cdim X₀.s1 Nb.s1 + cdim X₀.s2 Nb.s2 + cdim X₀.s3 Nb.s3 + cdim X₀.s4 Nb.s4) + n) +
        cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1))
    omega

end Shift

end RestrictedKAP.PIT.Thm14.S5
