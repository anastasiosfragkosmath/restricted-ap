module

public import RestrictedKAP.PIT.Thm14S3Slot

/-!
# (S3) at arity four: Lemma R for the pattern "three slots in the kernel box" (`k = 2`)

`lemmaR_pat3`; statement and proof in `Thm14S3.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

theorem r3_arith {L n0 w c : ℕ} (hL : 1 ≤ L) (hn0 : L * n0 ≤ 36923523516958 * (L * w + c))
    {l1 l2 l3 l4 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ}
    (h1 : L * l1 ≤ c + n0 + 3 * (w + n0)) (h2 : L * l2 ≤ c + n0 + 3 * (w + n0))
    (h3 : L * l3 ≤ c + n0 + 3 * (w + n0)) (h4 : L * l4 ≤ c + n0 + 3 * (w + n0))
    (g1 : L * b1 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g2 : L * b2 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g3 : L * b3 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g4 : L * b4 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g5 : L * b5 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g6 : L * b6 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g7 : L * b7 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g8 : L * b8 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g9 : L * b9 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g10 : L * b10 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g11 : L * b11 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0))))
    (g12 : L * b12 ≤ 3 * (L * (w + n0) + 4 * (c + n0 + 3 * (w + n0)))) :
    L * (n0 + (l1 + l2 + l3 + l4) +
        (b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12)) ≤
      23224896292167062 * (L * w + c) := by
  have e : L * (n0 + (l1 + l2 + l3 + l4) +
      (b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12)) =
      L * n0 + (L * l1 + L * l2 + L * l3 + L * l4) + (L * b1 + L * b2 + L * b3 + L * b4 +
        L * b5 + L * b6 + L * b7 + L * b8 + L * b9 + L * b10 + L * b11 + L * b12) := by ring
  have e' : L * (w + n0) = L * w + L * n0 := Nat.mul_add _ _ _
  have p1 : n0 ≤ L * n0 := Nat.le_mul_of_pos_left _ hL
  have p2 : w ≤ L * w := Nat.le_mul_of_pos_left _ hL
  rw [e]
  generalize L * n0 = N0 at *
  generalize L * w = W at *
  omega

section Main

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

theorem finrank_sup_le2 {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (D D' : Submodule F U) : finrank F ↥(D ⊔ D') ≤ finrank F D + finrank F D' :=
  Submodule.finrank_add_le_finrank_add_finrank D D'

theorem cdim_inf3_le {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (V A B C : Submodule F U) : cdim V (A ⊓ B ⊓ C) ≤ cdim V A + cdim V B + cdim V C := by
  have h1 := cdim_inf_le V (A ⊓ B) C
  have h2 := cdim_inf_le V A B
  omega

/-- **Lemma R at arity four, pattern "three slots in the kernel box"** (`k = 2`).
If `ΦT + Φθ = E` at the points of the box `N` with at least three slots in the kernel box `S.X`,
then up to Koszul terms (`T.Eqv T'`) there are boxes `M ≤ S.X`, `M ≤ N' ≤ N` and spaces
`D^{ab} ≤ 𝒬^{ab}` such that `θ` vanishes on `N'` and `T'^{ab}(x_c, x_d) ∈ D^{ab}` whenever one of
`x_c, x_d` is in `M` and the other in `N'`; all costs are `≤ n`,
`L n ≤ 23224896292167062 (L w + codim(X ≤ Y))`. -/
theorem lemmaR_pat3 (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (T : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (hT : T.In S)
    (hθ : θ.In 𝒯1 𝒯2 𝒯3 𝒯4) (N : Box4 F X1 X2 X3 X4) (hXN : S.X.le N)
    (hsyz : S.IsSyzP N Pat3 T θ) :
    ∃ (n : ℕ) (M N' : Box4 F X1 X2 X3 X4) (D : Sp6 F X1 X2 X3 X4) (T' : Coef4 F X1 X2 X3 X4),
      (M.le S.X ∧ M.le N' ∧ N'.le N) ∧ (cd4 S.X M ≤ n ∧ cd4 N N' ≤ n) ∧ θ.KerOn N' ∧
      D.Le S ∧ D.DimLE n ∧ T'.In S ∧ T.Eqv T' ∧ T'.On D M N' ∧ T'.On D N' M ∧
      S.L * n ≤ 23224896292167062 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  obtain ⟨n0, M, D0, T', hMX, hcd, hker, hD0, hfr0, hT', hE, hOn, hn0⟩ :=
    s3_normal hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 T θ hT hθ
      (fun x1 h1 x2 h2 x3 h3 x4 h4 => hsyz x1 (hXN.1 h1) x2 (hXN.2.1 h2) x3 (hXN.2.2.1 h3)
        x4 (hXN.2.2.2 h4) (Or.inl ⟨h2, h3, h4⟩))
  have hMY : M.le S.Y := Box4.le_trans hMX S.hXY
  have hL4 : 4 ≤ S.L := by omega
  have hcYM : cdim S.Y.s1 M.s1 + cdim S.Y.s2 M.s2 + cdim S.Y.s3 M.s3 + cdim S.Y.s4 M.s4 ≤
      cd4 S.Y S.X + n0 := (cd4_chain (K := S.Y) hMX).trans (by omega)
  obtain ⟨t2, t3, t4, s23, s24, s34⟩ := hT'
  obtain ⟨o2, o3, o4, o23, o24, o34⟩ := hOn
  obtain ⟨k1, k2, k3, k4⟩ := hker
  have z1 : ∀ x ∈ M.s1, θ.θ1 x = 0 := fun x hx => LinearMap.mem_ker.1 (k1 hx)
  have z2 : ∀ x ∈ M.s2, θ.θ2 x = 0 := fun x hx => LinearMap.mem_ker.1 (k2 hx)
  have z3 : ∀ x ∈ M.s3, θ.θ3 x = 0 := fun x hx => LinearMap.mem_ker.1 (k3 hx)
  have z4 : ∀ x ∈ M.s4, θ.θ4 x = 0 := fun x hx => LinearMap.mem_ker.1 (k4 hx)
  have i1 : ∀ x ∈ M.s1, x ∈ S.X.s1 := fun x hx => hMX.1 hx
  have i2 : ∀ x ∈ M.s2, x ∈ S.X.s2 := fun x hx => hMX.2.1 hx
  have i3 : ∀ x ∈ M.s3, x ∈ S.X.s3 := fun x hx => hMX.2.2.1 hx
  have i4 : ∀ x ∈ M.s4, x ∈ S.X.s4 := fun x hx => hMX.2.2.2 hx
  -- the view from the slot 1
  obtain ⟨l1, M21, M31, M41, D341, D241, D231, ⟨a21, a31, a41⟩, ⟨b341, b241, b231⟩,
    ⟨q21, q31, q41⟩, p341, p241, p231⟩ :=
    viewA hF hL4 S.h23 S.h24 S.h34 hT1 θ.θ1 hθ.1 T'.σ34 T'.σ24 T'.σ23 s34 s24 s23 N.s1
      M.s2 M.s3 M.s4 hMY.2.1 hMY.2.2.1 hMY.2.2.2 (cd4 S.Y S.X + n0)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n0)
      (by omega) (fun x1 hx1 => by
        obtain ⟨K2, K3, K4, c2, c3, c4, hk⟩ := slot1_pt S T T' θ hE D0 n0 hfr0 x1
        exact ⟨K2, K3, K4, c2, c3, c4, fun a ha b hb c hc =>
          hk a ha.2 b hb.2 c hc.2 (o2 b hb.1 c hc.1) (o3 a ha.1 c hc.1) (o4 a ha.1 b hb.1)
            (z2 a ha.1) (z3 b hb.1) (z4 c hc.1)
            (hsyz x1 hx1 a (hXN.2.1 (i2 a ha.1)) b (hXN.2.2.1 (i3 b hb.1))
              c (hXN.2.2.2 (i4 c hc.1)) (Or.inl ⟨i2 a ha.1, i3 b hb.1, i4 c hc.1⟩))⟩)
  -- the view from the slot 2
  obtain ⟨l2, M12, M32, M42, D342, D142, D132, ⟨a12, a32, a42⟩, ⟨b342, b142, b132⟩,
    ⟨q12, q32, q42⟩, p342, p142, p132⟩ :=
    viewA hF hL4 S.h13 S.h14 S.h34 hT2 θ.θ2 hθ.2.1 T'.σ34.flip T'.τ4 T'.τ3
      (fun x a => s34 a x) t4 t3 N.s2
      M.s1 M.s3 M.s4 hMY.1 hMY.2.2.1 hMY.2.2.2 (cd4 S.Y S.X + n0)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n0)
      (by omega) (fun x2 hx2 => by
        obtain ⟨K1, K3, K4, c1, c3, c4, hk⟩ := slot2_pt S T T' θ hE D0 n0 hfr0 x2
        exact ⟨K1, K3, K4, c1, c3, c4, fun a ha b hb c hc =>
          hk a ha.2 b hb.2 c hc.2 (o2 b hb.1 c hc.1) (o23 a ha.1 c hc.1) (o24 a ha.1 b hb.1)
            (z1 a ha.1) (z3 b hb.1) (z4 c hc.1)
            (hsyz a (hXN.1 (i1 a ha.1)) x2 hx2 b (hXN.2.2.1 (i3 b hb.1))
              c (hXN.2.2.2 (i4 c hc.1)) (Or.inr (Or.inl ⟨i1 a ha.1, i3 b hb.1, i4 c hc.1⟩)))⟩)
  -- the view from the slot 3
  obtain ⟨l3, M13, M23, M43, D243, D143, D123, ⟨a13, a23, a43⟩, ⟨b243, b143, b123⟩,
    ⟨q13, q23, q43⟩, p243, p143, p123⟩ :=
    viewA hF hL4 S.h12 S.h14 S.h24 hT3 θ.θ3 hθ.2.2.1 T'.σ24.flip T'.τ4.flip T'.τ2
      (fun x a => s24 a x) (fun x b => t4 b x) t2 N.s3
      M.s1 M.s2 M.s4 hMY.1 hMY.2.1 hMY.2.2.2 (cd4 S.Y S.X + n0)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n0)
      (by omega) (fun x3 hx3 => by
        obtain ⟨K1, K2, K4, c1, c2, c4, hk⟩ := slot3_pt S T T' θ hE D0 n0 hfr0 x3
        exact ⟨K1, K2, K4, c1, c2, c4, fun a ha b hb c hc =>
          hk a ha.2 b hb.2 c hc.2 (o3 b hb.1 c hc.1) (o23 a ha.1 c hc.1) (o34 a ha.1 b hb.1)
            (z1 a ha.1) (z2 b hb.1) (z4 c hc.1)
            (hsyz a (hXN.1 (i1 a ha.1)) b (hXN.2.1 (i2 b hb.1)) x3 hx3
              c (hXN.2.2.2 (i4 c hc.1))
              (Or.inr (Or.inr (Or.inl ⟨i1 a ha.1, i2 b hb.1, i4 c hc.1⟩))))⟩)
  -- the view from the slot 4
  obtain ⟨l4, M14, M24, M34, D234, D134, D124, ⟨a14, a24, a34⟩, ⟨b234, b134, b124⟩,
    ⟨q14, q24, q34⟩, p234, p134, p124⟩ :=
    viewA hF hL4 S.h12 S.h13 S.h23 hT4 θ.θ4 hθ.2.2.2 T'.σ23.flip T'.τ3.flip T'.τ2.flip
      (fun x a => s23 a x) (fun x b => t3 b x) (fun x c => t2 c x) N.s4
      M.s1 M.s2 M.s3 hMY.1 hMY.2.1 hMY.2.2.1 (cd4 S.Y S.X + n0)
      (Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n0)
      (by omega) (fun x4 hx4 => by
        obtain ⟨K1, K2, K3, c1, c2, c3, hk⟩ := slot4_pt S T T' θ hE D0 n0 hfr0 x4
        exact ⟨K1, K2, K3, c1, c2, c3, fun a ha b hb c hc =>
          hk a ha.2 b hb.2 c hc.2 (o4 b hb.1 c hc.1) (o24 a ha.1 c hc.1) (o34 a ha.1 b hb.1)
            (z1 a ha.1) (z2 b hb.1) (z3 c hc.1)
            (hsyz a (hXN.1 (i1 a ha.1)) b (hXN.2.1 (i2 b hb.1)) c (hXN.2.2.1 (i3 c hc.1))
              x4 hx4 (Or.inr (Or.inr (Or.inr ⟨i1 a ha.1, i2 b hb.1, i3 c hc.1⟩))))⟩)
  -- assembly
  have harith := r3_arith (by omega : 1 ≤ S.L) hn0 l1 l2 l3 l4 q21 q31 q41 q12 q32 q42 q13 q23
    q43 q14 q24 q34
  set n : ℕ := n0 + (cdim N.s1 (LinearMap.ker θ.θ1) + cdim N.s2 (LinearMap.ker θ.θ2) +
      cdim N.s3 (LinearMap.ker θ.θ3) + cdim N.s4 (LinearMap.ker θ.θ4)) +
    ((cdim M.s2 M21 + finrank F D341) + (cdim M.s3 M31 + finrank F D241) +
      (cdim M.s4 M41 + finrank F D231) + (cdim M.s1 M12 + finrank F D342) +
      (cdim M.s3 M32 + finrank F D142) + (cdim M.s4 M42 + finrank F D132) +
      (cdim M.s1 M13 + finrank F D243) + (cdim M.s2 M23 + finrank F D143) +
      (cdim M.s4 M43 + finrank F D123) + (cdim M.s1 M14 + finrank F D234) +
      (cdim M.s2 M24 + finrank F D134) + (cdim M.s3 M34 + finrank F D124)) with hn
  set M' : Box4 F X1 X2 X3 X4 :=
    ⟨M12 ⊓ M13 ⊓ M14, M21 ⊓ M23 ⊓ M24, M31 ⊓ M32 ⊓ M34, M41 ⊓ M42 ⊓ M43⟩ with hM'
  have hM'M : M'.le M := ⟨(inf_le_left.trans inf_le_left).trans a12,
    (inf_le_left.trans inf_le_left).trans a21, (inf_le_left.trans inf_le_left).trans a31,
    (inf_le_left.trans inf_le_left).trans a41⟩
  refine ⟨n, M', ⟨N.s1 ⊓ LinearMap.ker θ.θ1, N.s2 ⊓ LinearMap.ker θ.θ2,
      N.s3 ⊓ LinearMap.ker θ.θ3, N.s4 ⊓ LinearMap.ker θ.θ4⟩,
    ⟨D123 ⊔ D124, D132 ⊔ D134, D142 ⊔ D143, D231 ⊔ D234, D241 ⊔ D243, D341 ⊔ D342⟩, T',
    ⟨Box4.le_trans hM'M hMX, ⟨fun x hx => ⟨hXN.1 (i1 x (hM'M.1 hx)), k1 (hM'M.1 hx)⟩,
      fun x hx => ⟨hXN.2.1 (i2 x (hM'M.2.1 hx)), k2 (hM'M.2.1 hx)⟩,
      fun x hx => ⟨hXN.2.2.1 (i3 x (hM'M.2.2.1 hx)), k3 (hM'M.2.2.1 hx)⟩,
      fun x hx => ⟨hXN.2.2.2 (i4 x (hM'M.2.2.2 hx)), k4 (hM'M.2.2.2 hx)⟩⟩,
      ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩⟩, ⟨?_, ?_⟩,
    ⟨inf_le_right, inf_le_right, inf_le_right, inf_le_right⟩,
    ⟨sup_le b123 b124, sup_le b132 b134, sup_le b142 b143, sup_le b231 b234, sup_le b241 b243,
      sup_le b341 b342⟩, ?_, ⟨t2, t3, t4, s23, s24, s34⟩, hE, ?_, ?_, harith⟩
  · have h1 := cd4_chain (K := S.X) hM'M
    have e1 : cdim M.s1 M'.s1 ≤ _ := cdim_inf3_le M.s1 M12 M13 M14
    have e2 : cdim M.s2 M'.s2 ≤ _ := cdim_inf3_le M.s2 M21 M23 M24
    have e3 : cdim M.s3 M'.s3 ≤ _ := cdim_inf3_le M.s3 M31 M32 M34
    have e4 : cdim M.s4 M'.s4 ≤ _ := cdim_inf3_le M.s4 M41 M42 M43
    have h2 : cd4 M M' ≤ (cdim M.s1 M12 + cdim M.s1 M13 + cdim M.s1 M14) +
        (cdim M.s2 M21 + cdim M.s2 M23 + cdim M.s2 M24) +
        (cdim M.s3 M31 + cdim M.s3 M32 + cdim M.s3 M34) +
        (cdim M.s4 M41 + cdim M.s4 M42 + cdim M.s4 M43) := by
      unfold cd4
      omega
    omega
  · unfold cd4
    simp only [cdim_inf_self']
    omega
  · have f1 := finrank_sup_le2 D123 D124
    have f2 := finrank_sup_le2 D132 D134
    have f3 := finrank_sup_le2 D142 D143
    have f4 := finrank_sup_le2 D231 D234
    have f5 := finrank_sup_le2 D241 D243
    have f6 := finrank_sup_le2 D341 D342
    exact ⟨f1.trans (by omega), f2.trans (by omega), f3.trans (by omega), f4.trans (by omega),
      f5.trans (by omega), f6.trans (by omega)⟩
  · exact ⟨fun c hc p hp => Submodule.mem_sup_right (p124 p hp c hc.2),
      fun c hc p hp => Submodule.mem_sup_right (p134 p hp c hc.2),
      fun c hc p hp => Submodule.mem_sup_right (p143 p hp c hc.1.2),
      fun a ha b hb => Submodule.mem_sup_right (p234 b hb a ha.2),
      fun a ha b hb => Submodule.mem_sup_right (p243 b hb a ha.1.2),
      fun a ha b hb => Submodule.mem_sup_right (p342 b hb a ha.1.1)⟩
  · exact ⟨fun c hc p hp => Submodule.mem_sup_left (p123 c hc p hp.2),
      fun c hc p hp => Submodule.mem_sup_left (p132 c hc p hp.1.2),
      fun c hc p hp => Submodule.mem_sup_left (p142 c hc p hp.1.2),
      fun a ha b hb => Submodule.mem_sup_left (p231 a ha b hb.1.1),
      fun a ha b hb => Submodule.mem_sup_left (p241 a ha b hb.1.1),
      fun a ha b hb => Submodule.mem_sup_left (p341 a ha b hb.1.1)⟩

end Main

end RestrictedKAP.PIT.Thm14
