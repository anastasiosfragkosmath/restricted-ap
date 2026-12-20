module

public import RestrictedKAP.PIT.Thm14S3

/-!
# (S3) at arity four: the normal form of (S2) and the view from one slot

Bundled data (`Coef4`, `Tern4`, `Sp6`), the relation `Setup.Rel` (`ΦT + Φθ = E` at a point), the
pattern hypotheses `Setup.IsSyzP`, Step 0 of the proof of Lemma R (`s3_normal`) and the view from
each of the four slots (`slot1_pt`, …, `slot4_pt`).  See `Thm14S3.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

/-- The six coefficient tensors of an element of the binary part of the old ideal. -/
structure Coef4 (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [AddCommGroup X2] [Module F X2] [AddCommGroup X3] [Module F X3] [AddCommGroup X4]
    [Module F X4] where
  τ2 : Ten F X3 X4 X1 X2
  τ3 : Ten F X2 X4 X1 X3
  τ4 : Ten F X2 X3 X1 X4
  σ23 : Ten F X1 X4 X2 X3
  σ24 : Ten F X1 X3 X2 X4
  σ34 : Ten F X1 X2 X3 X4

/-- The four ternary coefficient maps. -/
structure Tern4 (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [AddCommGroup X2] [Module F X2] [AddCommGroup X3] [Module F X3] [AddCommGroup X4]
    [Module F X4] where
  θ1 : X1 →ₗ[F] Tri F X2 X3 X4
  θ2 : X2 →ₗ[F] Tri F X1 X3 X4
  θ3 : X3 →ₗ[F] Tri F X1 X2 X4
  θ4 : X4 →ₗ[F] Tri F X1 X2 X3

/-- Six spaces of binary forms. -/
structure Sp6 (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [AddCommGroup X2] [Module F X2] [AddCommGroup X3] [Module F X3] [AddCommGroup X4]
    [Module F X4] where
  D12 : Submodule F (Bil F X1 X2)
  D13 : Submodule F (Bil F X1 X3)
  D14 : Submodule F (Bil F X1 X4)
  D23 : Submodule F (Bil F X2 X3)
  D24 : Submodule F (Bil F X2 X4)
  D34 : Submodule F (Bil F X3 X4)

section Defs

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

/-- The tensors take their values in the label spaces. -/
def Coef4.In (T : Coef4 F X1 X2 X3 X4) (S : Setup F X1 X2 X3 X4 E2 E3 E4) : Prop :=
  (∀ c p, T.τ2 c p ∈ S.𝒬12) ∧ (∀ c p, T.τ3 c p ∈ S.𝒬13) ∧ (∀ c p, T.τ4 c p ∈ S.𝒬14) ∧
  (∀ a b, T.σ23 a b ∈ S.𝒬23) ∧ (∀ a b, T.σ24 a b ∈ S.𝒬24) ∧ (∀ a b, T.σ34 a b ∈ S.𝒬34)

/-- `T` and `T'` differ by Koszul terms: on each cut the two elements agree identically. -/
def Coef4.Eqv (T T' : Coef4 F X1 X2 X3 X4) : Prop :=
  ∀ x1 x2 x3 x4,
    (T'.τ2 x3 x4 x1 x2 + T'.σ34 x1 x2 x3 x4 = T.τ2 x3 x4 x1 x2 + T.σ34 x1 x2 x3 x4) ∧
    (T'.τ3 x2 x4 x1 x3 + T'.σ24 x1 x3 x2 x4 = T.τ3 x2 x4 x1 x3 + T.σ24 x1 x3 x2 x4) ∧
    (T'.τ4 x2 x3 x1 x4 + T'.σ23 x1 x4 x2 x3 = T.τ4 x2 x3 x1 x4 + T.σ23 x1 x4 x2 x3)

/-- `s^{ab}(x_c, x_d) ∈ D^{ab}` for `x_c` in the box `Bc` and `x_d` in the box `Bp`
(`c < d` the complement of the pair `ab`). -/
def Coef4.On (T : Coef4 F X1 X2 X3 X4) (D : Sp6 F X1 X2 X3 X4) (Bc Bp : Box4 F X1 X2 X3 X4) :
    Prop :=
  (∀ c ∈ Bc.s3, ∀ p ∈ Bp.s4, T.τ2 c p ∈ D.D12) ∧ (∀ c ∈ Bc.s2, ∀ p ∈ Bp.s4, T.τ3 c p ∈ D.D13) ∧
  (∀ c ∈ Bc.s2, ∀ p ∈ Bp.s3, T.τ4 c p ∈ D.D14) ∧ (∀ a ∈ Bc.s1, ∀ b ∈ Bp.s4, T.σ23 a b ∈ D.D23) ∧
  (∀ a ∈ Bc.s1, ∀ b ∈ Bp.s3, T.σ24 a b ∈ D.D24) ∧ (∀ a ∈ Bc.s1, ∀ b ∈ Bp.s2, T.σ34 a b ∈ D.D34)

/-- The six spaces are subspaces of the label spaces. -/
def Sp6.Le (D : Sp6 F X1 X2 X3 X4) (S : Setup F X1 X2 X3 X4 E2 E3 E4) : Prop :=
  D.D12 ≤ S.𝒬12 ∧ D.D13 ≤ S.𝒬13 ∧ D.D14 ≤ S.𝒬14 ∧ D.D23 ≤ S.𝒬23 ∧ D.D24 ≤ S.𝒬24 ∧
    D.D34 ≤ S.𝒬34

/-- The six spaces have dimension `≤ n`. -/
def Sp6.DimLE (D : Sp6 F X1 X2 X3 X4) (n : ℕ) : Prop :=
  finrank F D.D12 ≤ n ∧ finrank F D.D13 ≤ n ∧ finrank F D.D14 ≤ n ∧ finrank F D.D23 ≤ n ∧
    finrank F D.D24 ≤ n ∧ finrank F D.D34 ≤ n

/-- The ternary coefficient maps take their values in the ternary label spaces. -/
def Tern4.In (θ : Tern4 F X1 X2 X3 X4) (𝒯1 : Submodule F (Tri F X2 X3 X4))
    (𝒯2 : Submodule F (Tri F X1 X3 X4)) (𝒯3 : Submodule F (Tri F X1 X2 X4))
    (𝒯4 : Submodule F (Tri F X1 X2 X3)) : Prop :=
  (∀ x, θ.θ1 x ∈ 𝒯1) ∧ (∀ x, θ.θ2 x ∈ 𝒯2) ∧ (∀ x, θ.θ3 x ∈ 𝒯3) ∧ (∀ x, θ.θ4 x ∈ 𝒯4)

/-- The ternary coefficient maps vanish on the box `N`. -/
def Tern4.KerOn (θ : Tern4 F X1 X2 X3 X4) (N : Box4 F X1 X2 X3 X4) : Prop :=
  N.s1 ≤ LinearMap.ker θ.θ1 ∧ N.s2 ≤ LinearMap.ker θ.θ2 ∧ N.s3 ≤ LinearMap.ker θ.θ3 ∧
    N.s4 ≤ LinearMap.ker θ.θ4

/-- `ΦT + Φθ = E` at the point `x`. -/
def Setup.Rel (S : Setup F X1 X2 X3 X4 E2 E3 E4) (T : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) (x1 : X1) (x2 : X2) (x3 : X3) (x4 : X4) : Prop :=
  (T.τ2 x3 x4 x1 x2 + T.σ34 x1 x2 x3 x4) + (T.τ3 x2 x4 x1 x3 + T.σ24 x1 x3 x2 x4) +
      (T.τ4 x2 x3 x1 x4 + T.σ23 x1 x4 x2 x3) +
      (θ.θ1 x1 x2 x3 x4 + θ.θ2 x2 x1 x3 x4 + θ.θ3 x3 x1 x2 x4 + θ.θ4 x4 x1 x2 x3) =
    ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
      ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3

/-- At least three of the four slots. -/
def Pat3 (a b c d : Prop) : Prop := (b ∧ c ∧ d) ∨ (a ∧ c ∧ d) ∨ (a ∧ b ∧ d) ∨ (a ∧ b ∧ c)

/-- At least two of the four slots. -/
def Pat2 (a b c d : Prop) : Prop :=
  (a ∧ b) ∨ (a ∧ c) ∨ (a ∧ d) ∨ (b ∧ c) ∨ (b ∧ d) ∨ (c ∧ d)

/-- **The pattern hypothesis**: `ΦT + Φθ = E` at the points of the box `N` whose pattern (the set
of slots lying in the kernel box `S.X`) satisfies `P`. -/
def Setup.IsSyzP (S : Setup F X1 X2 X3 X4 E2 E3 E4) (N : Box4 F X1 X2 X3 X4)
    (P : Prop → Prop → Prop → Prop → Prop) (T : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) : Prop :=
  ∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
    P (x1 ∈ S.X.s1) (x2 ∈ S.X.s2) (x3 ∈ S.X.s3) (x4 ∈ S.X.s4) → S.Rel T θ x1 x2 x3 x4

/-- **Step 0 (Lemma R for `k = 1`): the normal form of (S2).**  A syzygy on the kernel box `X`
is, up to Koszul terms, given by tensors `T'` which on a sub-box `M` take their values in spaces
of dimension `≤ n`; the ternary coefficients vanish on `M`. -/
theorem s3_normal (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (T : Coef4 F X1 X2 X3 X4) (θ : Tern4 F X1 X2 X3 X4) (hT : T.In S)
    (hθ : θ.In 𝒯1 𝒯2 𝒯3 𝒯4)
    (hsyz : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      S.Rel T θ x1 x2 x3 x4) :
    ∃ (n : ℕ) (M : Box4 F X1 X2 X3 X4) (D : Sp6 F X1 X2 X3 X4) (T' : Coef4 F X1 X2 X3 X4),
      M.le S.X ∧ cd4 S.X M ≤ n ∧ θ.KerOn M ∧ D.Le S ∧ D.DimLE n ∧ T'.In S ∧ T.Eqv T' ∧
      T'.On D M M ∧
      S.L * n ≤ 36923523516958 *
        (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hT
  obtain ⟨n, M, D12, D13, D14, D23, D24, D34, τ2', τ3', τ4', σ23', σ24', σ34', κ2, κ3, κ4,
    ⟨hMX, hcd⟩, hker, hD, hfr, ⟨v2, v3, v4, v23, v24, v34⟩, ⟨⟨k2, k2'⟩, ⟨k3, k3'⟩, ⟨k4, k4'⟩⟩,
    ⟨e2, f2, e3, f3, e4, f4⟩, hn⟩ :=
    bounded_presentation hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 T.τ2 T.τ3 T.τ4 T.σ23 T.σ24 T.σ34
      θ.θ1 θ.θ2 θ.θ3 θ.θ4 hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2
      ⟨a1, a2, a3, a4, a5, a6, fun x1 h1 x2 h2 x3 h3 x4 h4 => hsyz x1 h1 x2 h2 x3 h3 x4 h4⟩
  refine ⟨n, M, ⟨D12, D13, D14, D23, D24, D34⟩,
    ⟨T.τ2 - tr κ2, T.τ3 - tr κ3, T.τ4 - tr κ4, T.σ23 + κ4, T.σ24 + κ3, T.σ34 + κ2⟩,
    hMX, hcd, hker, hD, hfr, ⟨fun c p => ?_, fun c p => ?_, fun c p => ?_, fun a b => ?_,
      fun a b => ?_, fun a b => ?_⟩, fun x1 x2 x3 x4 => ⟨?_, ?_, ?_⟩,
    ⟨fun c hc p hp => ?_, fun c hc p hp => ?_, fun c hc p hp => ?_, fun a ha b hb => ?_,
      fun a ha b hb => ?_, fun a ha b hb => ?_⟩, hn⟩
  · simp only [LinearMap.sub_apply]; exact Submodule.sub_mem _ (a1 c p) (k2' c p)
  · simp only [LinearMap.sub_apply]; exact Submodule.sub_mem _ (a2 c p) (k3' c p)
  · simp only [LinearMap.sub_apply]; exact Submodule.sub_mem _ (a3 c p) (k4' c p)
  · simp only [LinearMap.add_apply]; exact Submodule.add_mem _ (a4 a b) (k4 a b)
  · simp only [LinearMap.add_apply]; exact Submodule.add_mem _ (a5 a b) (k3 a b)
  · simp only [LinearMap.add_apply]; exact Submodule.add_mem _ (a6 a b) (k2 a b)
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, tr_apply]; ring
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, tr_apply]; ring
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, tr_apply]; ring
  · simp only [LinearMap.sub_apply, e2 c hc p hp, add_sub_cancel_right]; exact v2 c p
  · simp only [LinearMap.sub_apply, e3 c hc p hp, add_sub_cancel_right]; exact v3 c p
  · simp only [LinearMap.sub_apply, e4 c hc p hp, add_sub_cancel_right]; exact v4 c p
  · simp only [LinearMap.add_apply, f4 a ha b hb, sub_add_cancel]; exact v23 a b
  · simp only [LinearMap.add_apply, f3 a ha b hb, sub_add_cancel]; exact v24 a b
  · simp only [LinearMap.add_apply, f2 a ha b hb, sub_add_cancel]; exact v34 a b

/-! ### The view from one slot -/

/-- **The view from the slot `1`.** -/
theorem slot1_pt (S : Setup F X1 X2 X3 X4 E2 E3 E4) (T T' : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) (hE : T.Eqv T') (D : Sp6 F X1 X2 X3 X4) (n : ℕ)
    (hD : D.DimLE n) (x1 : X1) :
    ∃ (K2 : Submodule F X2) (K3 : Submodule F X3) (K4 : Submodule F X4),
      (∀ W, cdim W K2 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K3 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K4 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      ∀ x2 ∈ K2, ∀ x3 ∈ K3, ∀ x4 ∈ K4, T'.τ2 x3 x4 ∈ D.D12 → T'.τ3 x2 x4 ∈ D.D13 →
        T'.τ4 x2 x3 ∈ D.D14 → θ.θ2 x2 = 0 → θ.θ3 x3 = 0 → θ.θ4 x4 = 0 →
        S.Rel T θ x1 x2 x3 x4 →
        θ.θ1 x1 x2 x3 x4 + T'.σ23 x1 x4 x2 x3 + T'.σ24 x1 x3 x2 x4 + T'.σ34 x1 x2 x3 x4 = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := hD
  obtain ⟨Ka2, ca2, ha2⟩ := exists_ker_fam S.A2 x1
  obtain ⟨Kd2, cd2, hd2⟩ := exists_ker_left D.D12 x1
  obtain ⟨Ka3, ca3, ha3⟩ := exists_ker_fam S.A3 x1
  obtain ⟨Kd3, cd3, hd3⟩ := exists_ker_left D.D13 x1
  obtain ⟨Ka4, ca4, ha4⟩ := exists_ker_fam S.A4 x1
  obtain ⟨Kd4, cd4', hd4⟩ := exists_ker_left D.D14 x1
  refine ⟨Ka2 ⊓ Kd2, Ka3 ⊓ Kd3, Ka4 ⊓ Kd4, fun W => ?_, fun W => ?_, fun W => ?_,
    fun x2 h2 x3 h3 x4 h4 m2 m3 m4 z2 z3 z4 r => ?_⟩
  · have := cdim_inf_le W Ka2 Kd2; have := ca2 W; have := cd2 W; omega
  · have := cdim_inf_le W Ka3 Kd3; have := ca3 W; have := cd3 W; omega
  · have := cdim_inf_le W Ka4 Kd4; have := ca4 W; have := cd4' W; omega
  · obtain ⟨e2, e3, e4⟩ := hE x1 x2 x3 x4
    have s2 : T'.τ2 x3 x4 x1 x2 = 0 := hd2 x2 h2.2 _ m2
    have s3 : T'.τ3 x2 x4 x1 x3 = 0 := hd3 x3 h3.2 _ m3
    have s4 : T'.τ4 x2 x3 x1 x4 = 0 := hd4 x4 h4.2 _ m4
    have t2 : θ.θ2 x2 x1 x3 x4 = 0 := by rw [z2]; rfl
    have t3 : θ.θ3 x3 x1 x2 x4 = 0 := by rw [z3]; rfl
    have t4 : θ.θ4 x4 x1 x2 x3 = 0 := by rw [z4]; rfl
    have E2z : ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha2 x2 h2.1 e, zero_mul]
    have E3z : ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha3 x3 h3.1 e, zero_mul]
    have E4z : ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha4 x4 h4.1 e, zero_mul]
    unfold Setup.Rel at r
    linear_combination r + e2 + e3 + e4 - s2 - s3 - s4 - t2 - t3 - t4 + E2z + E3z + E4z

/-- **The view from the slot `2`.** -/
theorem slot2_pt (S : Setup F X1 X2 X3 X4 E2 E3 E4) (T T' : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) (hE : T.Eqv T') (D : Sp6 F X1 X2 X3 X4) (n : ℕ)
    (hD : D.DimLE n) (x2 : X2) :
    ∃ (K1 : Submodule F X1) (K3 : Submodule F X3) (K4 : Submodule F X4),
      (∀ W, cdim W K1 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K3 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K4 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      ∀ x1 ∈ K1, ∀ x3 ∈ K3, ∀ x4 ∈ K4, T'.τ2 x3 x4 ∈ D.D12 → T'.σ23 x1 x4 ∈ D.D23 →
        T'.σ24 x1 x3 ∈ D.D24 → θ.θ1 x1 = 0 → θ.θ3 x3 = 0 → θ.θ4 x4 = 0 →
        S.Rel T θ x1 x2 x3 x4 →
        θ.θ2 x2 x1 x3 x4 + T'.τ3 x2 x4 x1 x3 + T'.τ4 x2 x3 x1 x4 + T'.σ34 x1 x2 x3 x4 = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := hD
  obtain ⟨Ka1, ca1, ha1⟩ := exists_ker_fam' S.A2 x2
  obtain ⟨Kd1, cd1, hd1⟩ := exists_ker_right D.D12 x2
  obtain ⟨Ka3, ca3, ha3⟩ := exists_ker_fam S.B4 x2
  obtain ⟨Kd3, cd3, hd3⟩ := exists_ker_left D.D23 x2
  obtain ⟨Ka4, ca4, ha4⟩ := exists_ker_fam S.B3 x2
  obtain ⟨Kd4, cd4', hd4⟩ := exists_ker_left D.D24 x2
  refine ⟨Ka1 ⊓ Kd1, Ka3 ⊓ Kd3, Ka4 ⊓ Kd4, fun W => ?_, fun W => ?_, fun W => ?_,
    fun x1 h1 x3 h3 x4 h4 m1 m3 m4 z1 z3 z4 r => ?_⟩
  · have := cdim_inf_le W Ka1 Kd1; have := ca1 W; have := cd1 W; omega
  · have := cdim_inf_le W Ka3 Kd3; have := ca3 W; have := cd3 W; omega
  · have := cdim_inf_le W Ka4 Kd4; have := ca4 W; have := cd4' W; omega
  · obtain ⟨e2, e3, e4⟩ := hE x1 x2 x3 x4
    have s1 : T'.τ2 x3 x4 x1 x2 = 0 := hd1 x1 h1.2 _ m1
    have s3 : T'.σ23 x1 x4 x2 x3 = 0 := hd3 x3 h3.2 _ m3
    have s4 : T'.σ24 x1 x3 x2 x4 = 0 := hd4 x4 h4.2 _ m4
    have t1 : θ.θ1 x1 x2 x3 x4 = 0 := by rw [z1]; rfl
    have t3 : θ.θ3 x3 x1 x2 x4 = 0 := by rw [z3]; rfl
    have t4 : θ.θ4 x4 x1 x2 x3 = 0 := by rw [z4]; rfl
    have E2z : ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha1 x1 h1.1 e, zero_mul]
    have E3z : ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha4 x4 h4.1 e, mul_zero]
    have E4z : ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha3 x3 h3.1 e, mul_zero]
    unfold Setup.Rel at r
    linear_combination r + e2 + e3 + e4 - s1 - s3 - s4 - t1 - t3 - t4 + E2z + E3z + E4z

/-- **The view from the slot `3`.** -/
theorem slot3_pt (S : Setup F X1 X2 X3 X4 E2 E3 E4) (T T' : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) (hE : T.Eqv T') (D : Sp6 F X1 X2 X3 X4) (n : ℕ)
    (hD : D.DimLE n) (x3 : X3) :
    ∃ (K1 : Submodule F X1) (K2 : Submodule F X2) (K4 : Submodule F X4),
      (∀ W, cdim W K1 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K2 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K4 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      ∀ x1 ∈ K1, ∀ x2 ∈ K2, ∀ x4 ∈ K4, T'.τ3 x2 x4 ∈ D.D13 → T'.σ23 x1 x4 ∈ D.D23 →
        T'.σ34 x1 x2 ∈ D.D34 → θ.θ1 x1 = 0 → θ.θ2 x2 = 0 → θ.θ4 x4 = 0 →
        S.Rel T θ x1 x2 x3 x4 →
        θ.θ3 x3 x1 x2 x4 + T'.τ2 x3 x4 x1 x2 + T'.τ4 x2 x3 x1 x4 + T'.σ24 x1 x3 x2 x4 = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := hD
  obtain ⟨Ka1, ca1, ha1⟩ := exists_ker_fam' S.A3 x3
  obtain ⟨Kd1, cd1, hd1⟩ := exists_ker_right D.D13 x3
  obtain ⟨Ka2, ca2, ha2⟩ := exists_ker_fam' S.B4 x3
  obtain ⟨Kd2, cd2, hd2⟩ := exists_ker_right D.D23 x3
  obtain ⟨Ka4, ca4, ha4⟩ := exists_ker_fam S.B2 x3
  obtain ⟨Kd4, cd4', hd4⟩ := exists_ker_left D.D34 x3
  refine ⟨Ka1 ⊓ Kd1, Ka2 ⊓ Kd2, Ka4 ⊓ Kd4, fun W => ?_, fun W => ?_, fun W => ?_,
    fun x1 h1 x2 h2 x4 h4 m1 m2 m4 z1 z2 z4 r => ?_⟩
  · have := cdim_inf_le W Ka1 Kd1; have := ca1 W; have := cd1 W; omega
  · have := cdim_inf_le W Ka2 Kd2; have := ca2 W; have := cd2 W; omega
  · have := cdim_inf_le W Ka4 Kd4; have := ca4 W; have := cd4' W; omega
  · obtain ⟨e2, e3, e4⟩ := hE x1 x2 x3 x4
    have s1 : T'.τ3 x2 x4 x1 x3 = 0 := hd1 x1 h1.2 _ m1
    have s2 : T'.σ23 x1 x4 x2 x3 = 0 := hd2 x2 h2.2 _ m2
    have s4 : T'.σ34 x1 x2 x3 x4 = 0 := hd4 x4 h4.2 _ m4
    have t1 : θ.θ1 x1 x2 x3 x4 = 0 := by rw [z1]; rfl
    have t2 : θ.θ2 x2 x1 x3 x4 = 0 := by rw [z2]; rfl
    have t4 : θ.θ4 x4 x1 x2 x3 = 0 := by rw [z4]; rfl
    have E2z : ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha4 x4 h4.1 e, mul_zero]
    have E3z : ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha1 x1 h1.1 e, zero_mul]
    have E4z : ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha2 x2 h2.1 e, mul_zero]
    unfold Setup.Rel at r
    linear_combination r + e2 + e3 + e4 - s1 - s2 - s4 - t1 - t2 - t4 + E2z + E3z + E4z

/-- **The view from the slot `4`.** -/
theorem slot4_pt (S : Setup F X1 X2 X3 X4 E2 E3 E4) (T T' : Coef4 F X1 X2 X3 X4)
    (θ : Tern4 F X1 X2 X3 X4) (hE : T.Eqv T') (D : Sp6 F X1 X2 X3 X4) (n : ℕ)
    (hD : D.DimLE n) (x4 : X4) :
    ∃ (K1 : Submodule F X1) (K2 : Submodule F X2) (K3 : Submodule F X3),
      (∀ W, cdim W K1 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K2 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      (∀ W, cdim W K3 ≤ Fintype.card E2 + Fintype.card E3 + Fintype.card E4 + n) ∧
      ∀ x1 ∈ K1, ∀ x2 ∈ K2, ∀ x3 ∈ K3, T'.τ4 x2 x3 ∈ D.D14 → T'.σ24 x1 x3 ∈ D.D24 →
        T'.σ34 x1 x2 ∈ D.D34 → θ.θ1 x1 = 0 → θ.θ2 x2 = 0 → θ.θ3 x3 = 0 →
        S.Rel T θ x1 x2 x3 x4 →
        θ.θ4 x4 x1 x2 x3 + T'.τ2 x3 x4 x1 x2 + T'.τ3 x2 x4 x1 x3 + T'.σ23 x1 x4 x2 x3 = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := hD
  obtain ⟨Ka1, ca1, ha1⟩ := exists_ker_fam' S.A4 x4
  obtain ⟨Kd1, cd1, hd1⟩ := exists_ker_right D.D14 x4
  obtain ⟨Ka2, ca2, ha2⟩ := exists_ker_fam' S.B3 x4
  obtain ⟨Kd2, cd2, hd2⟩ := exists_ker_right D.D24 x4
  obtain ⟨Ka3, ca3, ha3⟩ := exists_ker_fam' S.B2 x4
  obtain ⟨Kd3, cd3, hd3⟩ := exists_ker_right D.D34 x4
  refine ⟨Ka1 ⊓ Kd1, Ka2 ⊓ Kd2, Ka3 ⊓ Kd3, fun W => ?_, fun W => ?_, fun W => ?_,
    fun x1 h1 x2 h2 x3 h3 m1 m2 m3 z1 z2 z3 r => ?_⟩
  · have := cdim_inf_le W Ka1 Kd1; have := ca1 W; have := cd1 W; omega
  · have := cdim_inf_le W Ka2 Kd2; have := ca2 W; have := cd2 W; omega
  · have := cdim_inf_le W Ka3 Kd3; have := ca3 W; have := cd3 W; omega
  · obtain ⟨e2, e3, e4⟩ := hE x1 x2 x3 x4
    have s1 : T'.τ4 x2 x3 x1 x4 = 0 := hd1 x1 h1.2 _ m1
    have s2 : T'.σ24 x1 x3 x2 x4 = 0 := hd2 x2 h2.2 _ m2
    have s3 : T'.σ34 x1 x2 x3 x4 = 0 := hd3 x3 h3.2 _ m3
    have t1 : θ.θ1 x1 x2 x3 x4 = 0 := by rw [z1]; rfl
    have t2 : θ.θ2 x2 x1 x3 x4 = 0 := by rw [z2]; rfl
    have t3 : θ.θ3 x3 x1 x2 x4 = 0 := by rw [z3]; rfl
    have E2z : ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha3 x3 h3.1 e, mul_zero]
    have E3z : ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha2 x2 h2.1 e, mul_zero]
    have E4z : ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [ha1 x1 h1.1 e, zero_mul]
    unfold Setup.Rel at r
    linear_combination r + e2 + e3 + e4 - s1 - s2 - s3 - t1 - t2 - t3 + E2z + E3z + E4z

end Defs

end RestrictedKAP.PIT.Thm14
