module

public import RestrictedKAP.PIT.Thm14S5Row

/-!
# (S5) at arity four: the shift of type 3 at the slot `1` (tensor form)

The tensor consumption of Lemma R in a shift (§2 of `Thm14S5.lean`), for the type 3
(`lemmaR_pat2_sum`, family `𝒰 ⊇ Pat2`), at the slot `1`:

* `bb_phiD`: an element `ΦT₁` whose six coefficient tensors take their values in spaces of
  dimension `≤ n`, with the slot `1` composed with an endomorphism, is a sum of `2n` binary-binary
  products on each cut.
* `cdim_tri_le`: the cost of a sub-box of the triangle box, seen from a smaller fixed box.
* `shift3_slot1`: **one shift of type 3 for one label**.  From the rows of `h`, `a`, `b = h + a`
  for a monotone family `𝒰 ⊇ Pat2` and a new fixed box `X₀' ≤ X₀` whose slots `2, 3, 4` lie in
  the kernel box of the anchor `a`, a row of `h` with the same coefficients `Φ_h`, the kernel box
  `K_h ⊓ K_b`, and any family `𝒰'` with `𝒰'(P) → 𝒰(P ∪ {1})`; with the bounds of §2
  ("cost of a shift") on the number of products and on the codimension of the new free box.

Not in this file: the types 2 and 1 (`Thm14S5Shift2.lean`, `Thm14S5Shift1.lean`).  Open (see
`Thm14S5.lean` §8): the shifts at
the slots `2, 3, 4` (the statements of (S3) are written with the slot `1` distinguished only in
the orientation of the tensors, so these need the transport along a permutation of the slots),
the averaging over the labels, the ledger transfer (§4), Lemma N (§5) and the decoder (§6).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T

section LA

variable {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The cost of a subspace `N''` of the triangle space `A ⊓ B ⊓ C ⊓ X`, seen from `V₀ ≤ X`. -/
theorem cdim_tri_le (V₀ X A B C N'' : Submodule F E) (hV : V₀ ≤ X)
    (hN : N'' ≤ A ⊓ B ⊓ C ⊓ X) :
    cdim V₀ N'' ≤ cdim X A + cdim X B + cdim X C + cdim (A ⊓ B ⊓ C ⊓ X) N'' := by
  have h1 := cdim_chain' V₀ hN
  have h2 := cdim_mono_left hV (A ⊓ B ⊓ C ⊓ X)
  have h3 := cdim_inf_le X (A ⊓ B ⊓ C) X
  have h4 := cdim_inf_le X (A ⊓ B) C
  have h5 := cdim_inf_le X A B
  have h6 := cdim_self X
  omega

end LA

section Shift

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem BB.congr {E E' : X1 → X2 → X3 → X4 → F} {k2 k3 k4 : ℕ} (h : BB E k2 k3 k4)
    (he : ∀ x1 x2 x3 x4, E' x1 x2 x3 x4 = E x1 x2 x3 x4) : BB E' k2 k3 k4 := by
  have : E' = E := by funext x1 x2 x3 x4; exact he x1 x2 x3 x4
  rw [this]; exact h

/-- `ΦT₁` with the slot `1` composed with `M`, for coefficient tensors with values in spaces of
dimension `≤ n`: `2n` binary-binary products on each cut. -/
theorem bb_phiD (D : Sp6 F X1 X2 X3 X4) (n : ℕ) (hD : D.DimLE n) (T₁ : Coef4 F X1 X2 X3 X4)
    (h2 : ∀ c p, T₁.τ2 c p ∈ D.D12) (h3 : ∀ c p, T₁.τ3 c p ∈ D.D13)
    (h4 : ∀ c p, T₁.τ4 c p ∈ D.D14) (h23 : ∀ a b, T₁.σ23 a b ∈ D.D23)
    (h24 : ∀ a b, T₁.σ24 a b ∈ D.D24) (h34 : ∀ a b, T₁.σ34 a b ∈ D.D34) (M : X1 →ₗ[F] X1) :
    BB (fun x1 x2 x3 x4 =>
      (T₁.τ2 x3 x4 (M x1) x2 + T₁.σ34 (M x1) x2 x3 x4) +
        (T₁.τ3 x2 x4 (M x1) x3 + T₁.σ24 (M x1) x3 x2 x4) +
        (T₁.τ4 x2 x3 (M x1) x4 + T₁.σ23 (M x1) x4 x2 x3)) (2 * n) (2 * n) (2 * n) := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := hD
  obtain ⟨q2, ψ2, e2⟩ := exists_expand D.D12 n d12 T₁.τ2 h2
  obtain ⟨q3, ψ3, e3⟩ := exists_expand D.D13 n d13 T₁.τ3 h3
  obtain ⟨q4, ψ4, e4⟩ := exists_expand D.D14 n d14 T₁.τ4 h4
  obtain ⟨q23, ψ23, e23⟩ := exists_expand D.D23 n d23 T₁.σ23 h23
  obtain ⟨q24, ψ24, e24⟩ := exists_expand D.D24 n d24 T₁.σ24 h24
  obtain ⟨q34, ψ34, e34⟩ := exists_expand D.D34 n d34 T₁.σ34 h34
  have b2 := BB.cut2 (X3 := X3) (X4 := X4) (fun j => (q2 j).comp M) ψ2
  have b34 := BB.cut2 (X3 := X3) (X4 := X4) (fun j => (ψ34 j).comp M) q34
  have b3 := BB.cut3 (X2 := X2) (X4 := X4) (fun j => (q3 j).comp M) ψ3
  have b24 := BB.cut3 (X2 := X2) (X4 := X4) (fun j => (ψ24 j).comp M) q24
  have b4 := BB.cut4 (X2 := X2) (X3 := X3) (fun j => (q4 j).comp M) ψ4
  have b23 := BB.cut4 (X2 := X2) (X3 := X3) (fun j => (ψ23 j).comp M) q23
  refine ((((b2.add b34).add (b3.add b24)).add (b4.add b23)).mono (by omega) (by omega)
    (by omega)).congr (fun x1 x2 x3 x4 => ?_)
  rw [e2, e3, e4, e23, e24, e34]
  simp only [LinearMap.comp_apply]
  have c1 : ∀ j, q34 j x3 x4 * ψ34 j (M x1) x2 = ψ34 j (M x1) x2 * q34 j x3 x4 :=
    fun j => mul_comm _ _
  have c2 : ∀ j, q24 j x2 x4 * ψ24 j (M x1) x3 = ψ24 j (M x1) x3 * q24 j x2 x4 :=
    fun j => mul_comm _ _
  have c3 : ∀ j, q23 j x2 x3 * ψ23 j (M x1) x4 = ψ23 j (M x1) x4 * q23 j x2 x3 :=
    fun j => mul_comm _ _
  simp only [c1, c2, c3]

variable [Fintype F]

/-- **One shift of type 3 at the slot `1`, for one label** (§2 of `Thm14S5.lean`).
`h`, `a`, `b = h + a` have rows for the monotone family `𝒰 ⊇ Pat2` on the fixed box `X₀ ≤ Y`;
`X₀' ≤ X₀` is a new fixed box whose slots `2, 3, 4` lie in the kernel box of `a`; `𝒰'` is a
family with `𝒰'(P) → 𝒰(P ∪ {1})`.  Then `h` has a row with the same coefficients on `X₀'` for
the kernel box `K_h ⊓ K_b` and the family `𝒰'`, with `2 m_h + m_a + m_b + 2n` products on each
cut, `L n ≤ C_R (L w + cd(Y, N ⊓ K))`, and a free box of codimension
`≤ 2 (cd(X₀, N_h) + cd(X₀, N_a) + cd(X₀, N_b) + n) + g(h, b)` in `X₀'`. -/
theorem shift3_slot1 (hF : 3 ≤ Fintype.card F) (Φ : Fixed4 F X1 X2 X3 X4) (hL : 866602 ≤ Φ.L)
    {𝒰 𝒰' : Prop → Prop → Prop → Prop → Prop} (hmono : Mono4 𝒰)
    (h2 : ∀ a b c d : Prop, Pat2 a b c d → 𝒰 a b c d)
    (h𝒰' : ∀ a b c d : Prop, 𝒰' a b c d → 𝒰 True b c d)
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
    ∃ (n : ℕ) (N' : Box4 F X1 X2 X3 X4) (E' : X1 → X2 → X3 → X4 → F),
      Holds Th ch θh E' N' (binf Kh Kb) X₀' 𝒰' ∧
      BB E' (2 * kh2 + ka2 + kb2 + 2 * n) (2 * kh3 + ka3 + kb3 + 2 * n)
        (2 * kh4 + ka4 + kb4 + 2 * n) ∧
      Φ.L * n ≤ 7130043161695288268 *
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
  have hsyz : S.IsSyzP N Pat2 (triC ch ca cb) (triT θh θa θb) := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 hp
    have hu : 𝒰 (x1 ∈ K.s1) (x2 ∈ K.s2) (x3 ∈ K.s3) (x4 ∈ K.s4) :=
      hmono _ _ _ _ _ _ _ _ (fun h => h.2) (fun h => h.2) (fun h => h.2) (fun h => h.2)
        (h2 _ _ _ _ hp)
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
  obtain ⟨n, N'', D, T₁, hN'', hcd, hDle, hDdim, ⟨v2, v3, v4, v23, v24, v34⟩, hsum, hn⟩ :=
    lemmaR_pat2_sum hF S hL Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 Φ.hT1 Φ.hT2 Φ.hT3 Φ.hT4
      (triC ch ca cb) (triT θh θa θb) hTin hθin N hXN hNY hsyz
  -- the shifted slot
  set V : Submodule F X1 := N''.s1 ⊓ X₀'.s1 with hV
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_shift0 (Kh.s1 ⊓ V) (Kb.s1 ⊓ V)
  set W : Submodule F X1 := (Kh.s1 ⊓ V) ⊔ (Kb.s1 ⊓ V) with hW
  have hWV : W ≤ V := sup_le inf_le_right inf_le_right
  let G : X1 → X2 → X3 → X4 → F := fun x1 x2 x3 x4 =>
    (T₁.τ2 x3 x4 (M x1) x2 + T₁.σ34 (M x1) x2 x3 x4) +
      (T₁.τ3 x2 x4 (M x1) x3 + T₁.σ24 (M x1) x3 x2 x4) +
      (T₁.τ4 x2 x3 (M x1) x4 + T₁.σ23 (M x1) x4 x2 x3)
  have hG : BB G (2 * n) (2 * n) (2 * n) := bb_phiD D n hDdim T₁ v2 v3 v4 v23 v24 v34 M
  have hΔ := ((hEh.add hEa).sub hEb).comp1 M
  refine ⟨n, ⟨W, N''.s2, N''.s3, N''.s4⟩,
    fun x1 x2 x3 x4 => Eh x1 x2 x3 x4 -
      ((Eh (M x1) x2 x3 x4 + Ea (M x1) x2 x3 x4 - Eb (M x1) x2 x3 x4) + G x1 x2 x3 x4),
    ?_, ?_, ?_, ?_⟩
  · intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 hp
    have hx1W : x1 ∈ W := hx1.1
    have hy := hM2 x1 hx1W
    have hz := hM1 x1
    have n1 : ∀ y ∈ V, y ∈ Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1 := fun y hy => hN''.1 hy.1
    have key := shift_id1 hmono (fun a b c d h => h2 a b c d (pat2_of_pat3 h)) Th Ta Tb hadd
      ch ca cb θh θa θb Eh Ea Eb hEh Nh Na Nb Kh Ka Kb X₀ rh ra rb x1 (M x1) x2 x3 x4
      ⟨hy.1, (n1 _ hy.2).1.1.1, (n1 _ hy.2).2⟩ ⟨hz.1, n1 _ hz.2⟩
      ⟨hN''.2.1 hx2.1, hKa.1 hx2.2⟩ ⟨hN''.2.2.1 hx3.1, hKa.2.1 hx3.2⟩
      ⟨hN''.2.2.2 hx4.1, hKa.2.2 hx4.2⟩ (h𝒰' _ _ _ _ hp)
    have hs : phi (triC ch ca cb) (triT θh θa θb) (M x1) x2 x3 x4 = G x1 x2 x3 x4 :=
      hsum (M x1) hz.2.1 x2 hx2.1 x3 hx3.1 x4 hx4.1
    rw [key, hs]
    ring
  · exact (hEh.sub (hΔ.add hG)).mono (by omega) (by omega) (by omega)
  · have hc : Fintype.card I2 + Fintype.card I3 + Fintype.card I4 ≤
        (kh2 + ka2 + kb2) + (kh3 + ka3 + kb3) + (kh4 + ka4 + kb4) := by omega
    refine hn.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
    exact Nat.mul_le_mul_left _ hc
  · have g1 := cdim_chain' X₀'.s1 hWV
    have g2 : cdim V W ≤ cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1)) + cdim X₀'.s1 V :=
      cdim_sup_le X₀'.s1 V Kh.s1 Kb.s1 inf_le_right
    have g3 : cdim X₀'.s1 V = cdim X₀'.s1 N''.s1 := cdim_inf_self _ _
    have t1 := cdim_tri_le X₀'.s1 X₀.s1 Nh.s1 Na.s1 Nb.s1 N''.s1 hX₀'.1 hN''.1
    have t2 := cdim_tri_le X₀'.s2 X₀.s2 Nh.s2 Na.s2 Nb.s2 N''.s2 hX₀'.2.1 hN''.2.1
    have t3 := cdim_tri_le X₀'.s3 X₀.s3 Nh.s3 Na.s3 Nb.s3 N''.s3 hX₀'.2.2.1 hN''.2.2.1
    have t4 := cdim_tri_le X₀'.s4 X₀.s4 Nh.s4 Na.s4 Nb.s4 N''.s4 hX₀'.2.2.2 hN''.2.2.2
    have hcd' : cdim (Nh.s1 ⊓ Na.s1 ⊓ Nb.s1 ⊓ X₀.s1) N''.s1 +
        cdim (Nh.s2 ⊓ Na.s2 ⊓ Nb.s2 ⊓ X₀.s2) N''.s2 +
        cdim (Nh.s3 ⊓ Na.s3 ⊓ Nb.s3 ⊓ X₀.s3) N''.s3 +
        cdim (Nh.s4 ⊓ Na.s4 ⊓ Nb.s4 ⊓ X₀.s4) N''.s4 ≤ n := hcd
    show cdim X₀'.s1 W + cdim X₀'.s2 N''.s2 + cdim X₀'.s3 N''.s3 + cdim X₀'.s4 N''.s4 ≤
      2 * ((cdim X₀.s1 Nh.s1 + cdim X₀.s2 Nh.s2 + cdim X₀.s3 Nh.s3 + cdim X₀.s4 Nh.s4) +
        (cdim X₀.s1 Na.s1 + cdim X₀.s2 Na.s2 + cdim X₀.s3 Na.s3 + cdim X₀.s4 Na.s4) +
        (cdim X₀.s1 Nb.s1 + cdim X₀.s2 Nb.s2 + cdim X₀.s3 Nb.s3 + cdim X₀.s4 Nb.s4) + n) +
        cdim X₀'.s1 ((Kh.s1 ⊓ X₀'.s1) ⊔ (Kb.s1 ⊓ X₀'.s1))
    omega

end Shift

end RestrictedKAP.PIT.Thm14.S5
