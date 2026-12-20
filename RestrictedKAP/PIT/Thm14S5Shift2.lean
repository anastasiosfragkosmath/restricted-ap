module

public import RestrictedKAP.PIT.Thm14S5Shift

/-!
# (S5) at arity four: the shift of type 2 at the slot `1` (tensor form)

`shift2_slot1`: **one shift of type 2 for one label** (§2 of `Thm14S5.lean`): the consumption of
`lemmaR_pat3` with the box lifting `exists_lift4`.  From the rows of `h`, `a`, `b = h + a` for a
monotone family `𝒰 ⊇ Pat3` and a new fixed box `X₀' ≤ X₀` whose slots `2, 3, 4` lie in the
kernel box of the anchor `a`, a row of `h` on `X₀'` for the kernel box `K_h ⊓ K_b` and any family
`𝒰'` with `𝒰'(P) → 𝒰(P ∪ {1})` and (BT).  The coefficients change (the terms of `ΦT'` with the
shifted slot in a coefficient slot stay in the fixed ideal); the terms with the shifted slot in
the fixed factor give `n` products on each cut.

This checks in Lean the matching between the conclusion of `lemmaR_pat3` and the shift, which
`Thm14S3.lean` left open "by design".
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section Shift

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The coefficients of the new row of a shift of type 2 at the slot `1`. -/
def shiftC (ch T' : Coef4 F X1 X2 X3 X4) (M : X1 →ₗ[F] X1) : Coef4 F X1 X2 X3 X4 :=
  ⟨ch.τ2, ch.τ3, ch.τ4, ch.σ23 - T'.σ23.comp M, ch.σ24 - T'.σ24.comp M,
    ch.σ34 - T'.σ34.comp M⟩

variable [Fintype F]

/-- **One shift of type 2 at the slot `1`, for one label** (§2 of `Thm14S5.lean`).
`h`, `a`, `b = h + a` have rows for the monotone family `𝒰 ⊇ Pat3` on the fixed box `X₀ ≤ Y`;
`X₀' ≤ X₀` is a new fixed box whose slots `2, 3, 4` lie in the kernel box of `a`; `𝒰'` is a
family with `𝒰'(P) → 𝒰(P ∪ {1})` and (BT): if `𝒰'(P)` and `1 ∉ P`, then for every `b ≠ 1` one
of the two slots of `[4] ∖ {1, b}` is in `P`.  Then `h` has a row on `X₀'` for the kernel box
`K_h ⊓ K_b` and the family `𝒰'`, with coefficients in the fixed spaces, the same ternary
coefficients, `2 m_h + m_a + m_b + n` products on each cut,
`L n ≤ 23224896292167062 (L w + cd(Y, N ⊓ K))`, and a free box of codimension
`≤ 2 (cd(X₀, N_h) + cd(X₀, N_a) + cd(X₀, N_b) + 2n) + g(h, b)` in `X₀'`. -/
theorem shift2_slot1 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h3 : ∀ a b c d : Prop, Pat3 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 True b c d)
    (hbt : ∀ a b c d : Prop, 𝒰' a b c d → ¬ a → (c ∨ d) ∧ (b ∨ d) ∧ (b ∨ c))
    (Th Ta Tb : Ten F X1 X2 X3 X4) (hadd : Tb = Th + Ta)
    (ch ca cb : Coef4 F X1 X2 X3 X4) (θh θa θb : Tern4 F X1 X2 X3 X4)
    (hch : CoefIn Φ ch) (hca : CoefIn Φ ca) (hcb : CoefIn Φ cb)
    (hθh : θh.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4) (hθa : θa.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (hθb : θb.In Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4)
    (Eh Ea Eb : X1 → X2 → X3 → X4 → F) {kh2 kh3 kh4 ka2 ka3 ka4 kb2 kb3 kb4 : ℕ}
    (hEh : BB Eh kh2 kh3 kh4) (hEa : BB Ea ka2 ka3 ka4) (hEb : BB Eb kb2 kb3 kb4)
    (Nh Na Nb Kh Ka Kb X₀ X₀' : Box4 F X1 X2 X3 X4) (hX₀ : X₀.le Φ.Y) (hX₀' : X₀'.le X₀)
    (hKa : X₀'.s2 ≤ Ka.s2 ∧ X₀'.s3 ≤ Ka.s3 ∧ X₀'.s4 ≤ Ka.s4)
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
  have hsyz : S.IsSyzP N Pat3 (triC ch ca cb) (triT θh θa θb) := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 hp
    have hu : 𝒰 (x1 ∈ K.s1) (x2 ∈ K.s2) (x3 ∈ K.s3) (x4 ∈ K.s4) :=
      hmono _ _ _ _ _ _ _ _ (fun h => h.2) (fun h => h.2) (fun h => h.2) (fun h => h.2)
        (h3 _ _ _ _ hp)
    have e1 := rh x1 ⟨hx1.1.1.1, hx1.2⟩ x2 ⟨hx2.1.1.1, hx2.2⟩ x3 ⟨hx3.1.1.1, hx3.2⟩
      x4 ⟨hx4.1.1.1, hx4.2⟩
      (hmono _ _ _ _ _ _ _ _ (fun h => h.1.1) (fun h => h.1.1) (fun h => h.1.1)
        (fun h => h.1.1) hu)
    have e2 := ra x1 ⟨hx1.1.1.2, hx1.2⟩ x2 ⟨hx2.1.1.2, hx2.2⟩ x3 ⟨hx3.1.1.2, hx3.2⟩
      x4 ⟨hx4.1.1.2, hx4.2⟩
      (hmono _ _ _ _ _ _ _ _ (fun h => h.1.2) (fun h => h.1.2) (fun h => h.1.2)
        (fun h => h.1.2) hu)
    have e3 := rb x1 ⟨hx1.1.2, hx1.2⟩ x2 ⟨hx2.1.2, hx2.2⟩ x3 ⟨hx3.1.2, hx3.2⟩
      x4 ⟨hx4.1.2, hx4.2⟩
      (hmono _ _ _ _ _ _ _ _ (fun h => h.2) (fun h => h.2) (fun h => h.2) (fun h => h.2) hu)
    have e4 : Tb x1 x2 x3 x4 = Th x1 x2 x3 x4 + Ta x1 x2 x3 x4 := by
      rw [hadd]; simp only [LinearMap.add_apply]
    show phi (triC ch ca cb) (triT θh θa θb) x1 x2 x3 x4 =
      ∑ i, A2 i x1 x2 * B2 i x3 x4 + ∑ i, A3 i x1 x3 * B3 i x2 x4 +
        ∑ i, A4 i x1 x4 * B4 i x2 x3
    rw [phi_tri, ← e']
    linear_combination e3 - e1 - e2 - e4
  obtain ⟨n, Mo, N1', D, T', ⟨hMoX, hMoN, hN1'⟩, ⟨hcdM, hcdN⟩, ⟨k1, k2, k3, k4⟩, hDle,
    ⟨d12, d13, d14, d23, d24, d34⟩, hT', hEqv, ⟨u2, u3, u4, u23, u24, u34⟩,
    ⟨w2, w3, w4, w23, w24, w34⟩, hn⟩ :=
    lemmaR_pat3 hF S hL Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 Φ.hT1 Φ.hT2 Φ.hT3 Φ.hT4
      (triC ch ca cb) (triT θh θa θb) hTin hθin N hXN hsyz
  -- box lifting
  have hMoK : Mo.le (binf N1' K) :=
    ⟨le_inf hMoN.1 (hMoX.1.trans inf_le_right), le_inf hMoN.2.1 (hMoX.2.1.trans inf_le_right),
      le_inf hMoN.2.2.1 (hMoX.2.2.1.trans inf_le_right),
      le_inf hMoN.2.2.2 (hMoX.2.2.2.trans inf_le_right)⟩
  obtain ⟨N₁, hMoN₁, hN₁, hlift, hcdl⟩ := exists_lift4 N1' K Mo hMoK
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
  refine ⟨n, ⟨W, N₁.s2, N₁.s3, N₁.s4⟩, shiftC ch T' M,
    fun x1 x2 x3 x4 => Eh x1 x2 x3 x4 -
      ((Eh (M x1) x2 x3 x4 + Ea (M x1) x2 x3 x4 - Eb (M x1) x2 x3 x4) + G x1 x2 x3 x4),
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hch
    exact ⟨a1, a2, a3, fun a b => Submodule.sub_mem _ (a4 a b) (s23 _ _),
      fun a b => Submodule.sub_mem _ (a5 a b) (s24 _ _),
      fun a b => Submodule.sub_mem _ (a6 a b) (s34 _ _)⟩
  · intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 hp
    have hx1W : x1 ∈ W := hx1.1
    have hy := hM2 x1 hx1W
    have hz := hM1 x1
    have n1 : ∀ y ∈ V, y ∈ Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1 := fun y hy => hN1'.1 (hN₁.1 hy.1)
    have m2 : x2 ∈ N1'.s2 := hN₁.2.1 hx2.1
    have m3 : x3 ∈ N1'.s3 := hN₁.2.2.1 hx3.1
    have m4 : x4 ∈ N1'.s4 := hN₁.2.2.2 hx4.1
    have mz : M x1 ∈ N1'.s1 := hN₁.1 hz.2.1
    have key := shift_id1 hmono h3 Th Ta Tb hadd
      ch ca cb θh θa θb Eh Ea Eb hEh Nh Na Nb Kh Ka Kb X₀ rh ra rb x1 (M x1) x2 x3 x4
      ⟨hy.1, (n1 _ hy.2).1.1.1, (n1 _ hy.2).2⟩ ⟨hz.1, n1 _ hz.2⟩
      ⟨hN1'.2.1 m2, hKa.1 hx2.2⟩ ⟨hN1'.2.2.1 m3, hKa.2.1 hx3.2⟩
      ⟨hN1'.2.2.2 m4, hKa.2.2 hx4.2⟩ (h𝒰' _ _ _ _ hp)
    -- the slots of the pattern lie in `Mo`
    have i2 : x2 ∈ Kh.s2 ⊓ Kb.s2 → x2 ∈ Mo.s2 := fun h =>
      hlift.2.1 ⟨hx2.1, ⟨⟨h.1, hKa.1 hx2.2⟩, h.2⟩⟩
    have i3 : x3 ∈ Kh.s3 ⊓ Kb.s3 → x3 ∈ Mo.s3 := fun h =>
      hlift.2.2.1 ⟨hx3.1, ⟨⟨h.1, hKa.2.1 hx3.2⟩, h.2⟩⟩
    have i4 : x4 ∈ Kh.s4 ⊓ Kb.s4 → x4 ∈ Mo.s4 := fun h =>
      hlift.2.2.2 ⟨hx4.1, ⟨⟨h.1, hKa.2.2 hx4.2⟩, h.2⟩⟩
    have f2 : T'.τ2 x3 x4 (M x1) x2 = (T'.τ2.compr₂ π2) x3 x4 (M x1) x2 := by
      by_cases ha : x1 ∈ Kh.s1 ⊓ Kb.s1
      · rw [hM3 x1 ⟨ha.1, hWV hx1W⟩]; simp
      · have hD : T'.τ2 x3 x4 ∈ D.D12 := by
          rcases (hbt _ _ _ _ hp ha).1 with h | h
          · exact u2 x3 (i3 h) x4 m4
          · exact w2 x3 m3 x4 (i4 h)
        rw [LinearMap.compr₂_apply, q2 _ hD]
    have f3 : T'.τ3 x2 x4 (M x1) x3 = (T'.τ3.compr₂ π3) x2 x4 (M x1) x3 := by
      by_cases ha : x1 ∈ Kh.s1 ⊓ Kb.s1
      · rw [hM3 x1 ⟨ha.1, hWV hx1W⟩]; simp
      · have hD : T'.τ3 x2 x4 ∈ D.D13 := by
          rcases (hbt _ _ _ _ hp ha).2.1 with h | h
          · exact u3 x2 (i2 h) x4 m4
          · exact w3 x2 m2 x4 (i4 h)
        rw [LinearMap.compr₂_apply, q3 _ hD]
    have f4 : T'.τ4 x2 x3 (M x1) x4 = (T'.τ4.compr₂ π4) x2 x3 (M x1) x4 := by
      by_cases ha : x1 ∈ Kh.s1 ⊓ Kb.s1
      · rw [hM3 x1 ⟨ha.1, hWV hx1W⟩]; simp
      · have hD : T'.τ4 x2 x3 ∈ D.D14 := by
          rcases (hbt _ _ _ _ hp ha).2.2 with h | h
          · exact u4 x2 (i2 h) x3 m3
          · exact w4 x2 m2 x3 (i3 h)
        rw [LinearMap.compr₂_apply, q4 _ hD]
    have z1 : θh.θ1 (M x1) + θa.θ1 (M x1) - θb.θ1 (M x1) = 0 := by
      have := LinearMap.mem_ker.1 (k1 mz); simpa [triT] using this
    have z2 : θh.θ2 x2 + θa.θ2 x2 - θb.θ2 x2 = 0 := by
      have := LinearMap.mem_ker.1 (k2 m2); simpa [triT] using this
    have z3 : θh.θ3 x3 + θa.θ3 x3 - θb.θ3 x3 = 0 := by
      have := LinearMap.mem_ker.1 (k3 m3); simpa [triT] using this
    have z4 : θh.θ4 x4 + θa.θ4 x4 - θb.θ4 x4 = 0 := by
      have := LinearMap.mem_ker.1 (k4 m4); simpa [triT] using this
    have y1 := congrArg (fun f : Tri F X2 X3 X4 => f x2 x3 x4) z1
    have y2 := congrArg (fun f : Tri F X1 X3 X4 => f (M x1) x3 x4) z2
    have y3 := congrArg (fun f : Tri F X1 X2 X4 => f (M x1) x2 x4) z3
    have y4 := congrArg (fun f : Tri F X1 X2 X3 => f (M x1) x2 x3) z4
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply] at y1 y2 y3 y4
    obtain ⟨g2, g3, g4⟩ := hEqv (M x1) x2 x3 x4
    rw [f2] at g2; rw [f3] at g3; rw [f4] at g4
    rw [e2] at g2; rw [e3] at g3; rw [e4] at g4
    rw [key]
    simp only [phi, triC, triT, shiftC, G, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply] at g2 g3 g4 ⊢
    linear_combination g2 + g3 + g4 - y1 - y2 - y3 - y4
  · exact (hEh.sub (hΔ.add hG)).mono (by omega) (by omega) (by omega)
  · have hc : Fintype.card I2 + Fintype.card I3 + Fintype.card I4 ≤
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by omega
    refine hn.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
    exact Nat.mul_le_mul_left _ hc
  · have g1 := cdim_chain' X₀'.s1 hWV
    have g2 : cdim V W ≤ cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1)) + cdim X₀'.s1 V :=
      cdim_sup_le X₀'.s1 V Kh.s1 Kb.s1 inf_le_right
    have g3 : cdim X₀'.s1 V = cdim X₀'.s1 N₁.s1 := cdim_inf_self _ _
    have t1 := cdim_tri_le X₀'.s1 X₀.s1 Nh.s1 Na.s1 Nb.s1 N₁.s1 hX₀'.1 (hN₁.1.trans hN1'.1)
    have t2 := cdim_tri_le X₀'.s2 X₀.s2 Nh.s2 Na.s2 Nb.s2 N₁.s2 hX₀'.2.1
      (hN₁.2.1.trans hN1'.2.1)
    have t3 := cdim_tri_le X₀'.s3 X₀.s3 Nh.s3 Na.s3 Nb.s3 N₁.s3 hX₀'.2.2.1
      (hN₁.2.2.1.trans hN1'.2.2.1)
    have t4 := cdim_tri_le X₀'.s4 X₀.s4 Nh.s4 Na.s4 Nb.s4 N₁.s4 hX₀'.2.2.2
      (hN₁.2.2.2.trans hN1'.2.2.2)
    have c1 := cdim_chain' (Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1) hN₁.1
    have c2' := cdim_chain' (Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2) hN₁.2.1
    have c3' := cdim_chain' (Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3) hN₁.2.2.1
    have c4' := cdim_chain' (Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4) hN₁.2.2.2
    have l1 := cdim_mono_left (inf_le_inf_right K.s1 hN1'.1) Mo.s1
    have l2 := cdim_mono_left (inf_le_inf_right K.s2 hN1'.2.1) Mo.s2
    have l3 := cdim_mono_left (inf_le_inf_right K.s3 hN1'.2.2.1) Mo.s3
    have l4 := cdim_mono_left (inf_le_inf_right K.s4 hN1'.2.2.2) Mo.s4
    have hcdN' : cdim (Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1) N1'.s1 +
        cdim (Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2) N1'.s2 +
        cdim (Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3) N1'.s3 +
        cdim (Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4) N1'.s4 ≤ n := hcdN
    have hcdM' : cdim (N.s1 ⊓ K.s1) Mo.s1 + cdim (N.s2 ⊓ K.s2) Mo.s2 +
        cdim (N.s3 ⊓ K.s3) Mo.s3 + cdim (N.s4 ⊓ K.s4) Mo.s4 ≤ n := hcdM
    have hcdl' : cdim N1'.s1 N₁.s1 + cdim N1'.s2 N₁.s2 + cdim N1'.s3 N₁.s3 +
        cdim N1'.s4 N₁.s4 ≤ cdim (N1'.s1 ⊓ K.s1) Mo.s1 + cdim (N1'.s2 ⊓ K.s2) Mo.s2 +
        cdim (N1'.s3 ⊓ K.s3) Mo.s3 + cdim (N1'.s4 ⊓ K.s4) Mo.s4 := hcdl
    show cdim X₀'.s1 W + cdim X₀'.s2 N₁.s2 + cdim X₀'.s3 N₁.s3 + cdim X₀'.s4 N₁.s4 ≤
      2 * ((cdim X₀.s1 Nh.s1 + cdim X₀.s2 Nh.s2 + cdim X₀.s3 Nh.s3 + cdim X₀.s4 Nh.s4) +
        (cdim X₀.s1 Na.s1 + cdim X₀.s2 Na.s2 + cdim X₀.s3 Na.s3 + cdim X₀.s4 Na.s4) +
        (cdim X₀.s1 Nb.s1 + cdim X₀.s2 Nb.s2 + cdim X₀.s3 Nb.s3 + cdim X₀.s4 Nb.s4) +
        2 * n) + cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1))
    omega

end Shift

end RestrictedKAP.PIT.Thm14.S5
