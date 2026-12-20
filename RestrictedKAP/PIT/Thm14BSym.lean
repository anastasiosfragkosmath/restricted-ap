module

public import RestrictedKAP.PIT.Thm14BRound

/-!
# (B2) at arity four: all six pairs (symmetry) and the statement `B2Stmt`

`b2_slot1` treats the pairs containing slot `1`.  The other three pairs are obtained by applying
it to the relabelled data: the transposition `(1 2)` (`Setup.swap12`) gives the pairs `23`, `24`,
and the permutation `(1 3)(2 4)` (`Setup.swap1324`) gives the pair `34`.

* `B2Stmt F L₀ C₂`: **(B2) at arity four** as a statement;
* `b2_four : 3 ≤ |F| → B2Stmt F 11808 72216`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Flip

variable {F : Type} [Field F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- Transposition of bilinear forms. -/
def fl : Bil F A B ≃ₗ[F] Bil F B A where
  toFun q := q.flip
  invFun q := q.flip
  map_add' q q' := by ext; simp
  map_smul' r q := by ext; simp
  left_inv q := by ext; simp
  right_inv q := by ext; simp

@[simp] theorem fl_apply (q : Bil F A B) (b : B) (a : A) : fl q b a = q a b := rfl

@[simp] theorem fl_fl (q : Bil F A B) : fl (fl q) = q := by ext; simp

/-- The transposed space of forms. -/
def flS (𝒬 : Submodule F (Bil F A B)) : Submodule F (Bil F B A) := 𝒬.map (fl : _ ≃ₗ[F] _).toLinearMap

theorem fl_mem {𝒬 : Submodule F (Bil F A B)} {q : Bil F A B} (h : q ∈ 𝒬) : fl q ∈ flS 𝒬 :=
  Submodule.mem_map_of_mem h

theorem mem_flS {𝒬 : Submodule F (Bil F A B)} {q : Bil F B A} (h : q ∈ flS 𝒬) : fl q ∈ 𝒬 := by
  obtain ⟨q0, h0, rfl⟩ := h
  simpa using h0

theorem flS_flS (𝒬 : Submodule F (Bil F A B)) : flS (flS 𝒬) = 𝒬 := by
  ext q
  constructor
  · intro h
    have := mem_flS (mem_flS h)
    simpa using this
  · intro h
    have := fl_mem (fl_mem h)
    simpa using this

theorem slopeS_flip {Y1 : Submodule F A} {Y2 : Submodule F B} {L : ℕ}
    {𝒬 : Submodule F (Bil F A B)} (h : SlopeS Y1 Y2 L 𝒬) : SlopeS Y2 Y1 L (flS 𝒬) := by
  intro T hT N2 N1 h2 h1 hv
  have key := h (T.map (fl : _ ≃ₗ[F] _).toLinearMap)
    (by rintro _ ⟨q, hq, rfl⟩; exact mem_flS (hT hq)) N1 N2 h1 h2
    (by rintro _ ⟨q, hq, rfl⟩; exact fun a ha b hb => hv hq b hb a ha)
  have e : finrank F ↥(T.map (fl : Bil F B A ≃ₗ[F] Bil F A B).toLinearMap) = finrank F T :=
    LinearEquiv.finrank_map_eq _ _
  rw [e] at key
  omega

/-- Transposition of the values of a coefficient tensor. -/
def fi (T : Ten F C P A B) : Ten F C P B A := T.compr₂ (fl : _ ≃ₗ[F] _).toLinearMap

@[simp] theorem fi_apply (T : Ten F C P A B) (c : C) (p : P) : fi T c p = fl (T c p) := rfl

theorem fi_apply4 (T : Ten F C P A B) (c : C) (p : P) (b : B) (a : A) :
    fi T c p b a = T c p a b := rfl

theorem pres_mono {𝒬 : Submodule F (Bil F A B)} {𝒬' : Submodule F (Bil F C P)}
    {XC : Submodule F C} {XP : Submodule F P} {τ : Ten F C P A B} {n m : ℕ}
    (h : Pres 𝒬 𝒬' XC XP τ n) (hnm : n ≤ m) : Pres 𝒬 𝒬' XC XP τ m := by
  obtain ⟨Kz, D, BC, BP, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨Kz, D, BC, BP, h1, h2, h3, h4, h5, h6, h7.trans hnm⟩

/-- A presentation on a sub-box is a presentation on the box (the codimension is added). -/
theorem pres_of_subbox {𝒬 : Submodule F (Bil F A B)} {𝒬' : Submodule F (Bil F C P)}
    {XC XC' : Submodule F C} {XP XP' : Submodule F P} {τ : Ten F C P A B} {n : ℕ}
    (hC : XC' ≤ XC) (hP : XP' ≤ XP) (h : Pres 𝒬 𝒬' XC' XP' τ n) :
    Pres 𝒬 𝒬' XC XP τ (n + cdim XC XC' + cdim XP XP') := by
  obtain ⟨Kz, D, BC, BP, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨Kz, D, BC, BP, h1, h2, h3, h4.trans hC, h5.trans hP, h6, ?_⟩
  have a1 := cdim_chain' XC h4
  have a2 := cdim_chain' XP h5
  omega

end Flip

section Sym

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type}

/-- The data relabelled by the transposition `(1 2)`. -/
def Setup.swap12 (S : Setup F X1 X2 X3 X4 E2 E3 E4) : Setup F X2 X1 X3 X4 E2 E4 E3 where
  Y := ⟨S.Y.s2, S.Y.s1, S.Y.s3, S.Y.s4⟩
  X := ⟨S.X.s2, S.X.s1, S.X.s3, S.X.s4⟩
  hXY := ⟨S.hXY.2.1, S.hXY.1, S.hXY.2.2.1, S.hXY.2.2.2⟩
  L := S.L
  𝒬12 := flS S.𝒬12
  𝒬13 := S.𝒬23
  𝒬14 := S.𝒬24
  𝒬23 := S.𝒬13
  𝒬24 := S.𝒬14
  𝒬34 := S.𝒬34
  h12 := slopeS_flip S.h12
  h13 := S.h23
  h14 := S.h24
  h23 := S.h13
  h24 := S.h14
  h34 := S.h34
  A2 := fun e => fl (S.A2 e)
  B2 := S.B2
  A3 := S.B4
  B3 := S.A4
  A4 := S.B3
  B4 := S.A3

/-- The data relabelled by the permutation `(1 3)(2 4)`. -/
def Setup.swap1324 (S : Setup F X1 X2 X3 X4 E2 E3 E4) : Setup F X3 X4 X1 X2 E2 E3 E4 where
  Y := ⟨S.Y.s3, S.Y.s4, S.Y.s1, S.Y.s2⟩
  X := ⟨S.X.s3, S.X.s4, S.X.s1, S.X.s2⟩
  hXY := ⟨S.hXY.2.2.1, S.hXY.2.2.2, S.hXY.1, S.hXY.2.1⟩
  L := S.L
  𝒬12 := S.𝒬34
  𝒬13 := flS S.𝒬13
  𝒬14 := flS S.𝒬23
  𝒬23 := flS S.𝒬14
  𝒬24 := flS S.𝒬24
  𝒬34 := S.𝒬12
  h12 := S.h34
  h13 := slopeS_flip S.h13
  h14 := slopeS_flip S.h23
  h23 := slopeS_flip S.h14
  h24 := slopeS_flip S.h24
  h34 := S.h12
  A2 := S.B2
  B2 := S.A2
  A3 := fun e => fl (S.A3 e)
  B3 := fun e => fl (S.B3 e)
  A4 := fun e => fl (S.B4 e)
  B4 := fun e => fl (S.A4 e)

variable [Fintype E2] [Fintype E3] [Fintype E4]

theorem Setup.IsSyz.swap12 {S : Setup F X1 X2 X3 X4 E2 E3 E4}
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    (h : S.IsSyz τ2 τ3 τ4 σ23 σ24 σ34) :
    S.swap12.IsSyz (fi τ2) σ23 σ24 τ3 τ4 σ34.flip := by
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := h
  refine ⟨fun c p => fl_mem (hτ2 c p), hσ23, hσ24, hτ3, hτ4, fun a b => hσ34 b a, ?_⟩
  intro y2 hy2 y1 hy1 x3 hx3 x4 hx4
  have := hrel y1 hy1 y2 hy2 x3 hx3 x4 hx4
  simp only [Setup.swap12, fi_apply4, LinearMap.flip_apply, fl_apply]
  have e3 : ∑ e, S.B4 e y2 x3 * S.A4 e y1 x4 = ∑ e, S.A4 e y1 x4 * S.B4 e y2 x3 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  have e4 : ∑ e, S.B3 e y2 x4 * S.A3 e y1 x3 = ∑ e, S.A3 e y1 x3 * S.B3 e y2 x4 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [e3, e4]
  linear_combination this

theorem Setup.IsSyz.swap1324 {S : Setup F X1 X2 X3 X4 E2 E3 E4}
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    (h : S.IsSyz τ2 τ3 τ4 σ23 σ24 σ34) :
    S.swap1324.IsSyz σ34 (fi τ3.flip) (fi σ23.flip) (fi τ4.flip) (fi σ24.flip) τ2 := by
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := h
  refine ⟨hσ34, fun c p => fl_mem (hτ3 p c), fun c p => fl_mem (hσ23 p c),
    fun a b => fl_mem (hτ4 b a), fun a b => fl_mem (hσ24 b a), hτ2, ?_⟩
  intro y3 hy3 y4 hy4 y1 hy1 y2 hy2
  have := hrel y1 hy1 y2 hy2 y3 hy3 y4 hy4
  simp only [Setup.swap1324, fi_apply4, LinearMap.flip_apply, fl_apply]
  have e2 : ∑ e, S.B2 e y3 y4 * S.A2 e y1 y2 = ∑ e, S.A2 e y1 y2 * S.B2 e y3 y4 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  have e4 : ∑ e, S.B4 e y2 y3 * S.A4 e y1 y4 = ∑ e, S.A4 e y1 y4 * S.B4 e y2 y3 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [e2, e4]
  linear_combination this

end Sym

/-- **(B2) at arity four** ([PIT26, Thm 1.4] at `d = 4`, `h = 2`), as a statement about the
field `F` with constants `L₀`, `C₂`: for every box `X ≤ Y` of codimension `c`, six spaces of
bilinear forms of strict slope `L ≥ L₀` on `Y` and every syzygy on `X` with `w` binary-binary
error products, each of the six coefficient tensors has a presentation (modulo Koszul terms) of
cost `n` with `L n ≤ C₂ (L w + c)`, i.e. `n ≤ C₂ (w + c / L)`. -/
def B2Stmt (F : Type) [Field F] [Fintype F] (L₀ C₂ : ℕ) : Prop :=
  ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
    [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
    [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
    (E2 E3 E4 : Type) [Fintype E2] [Fintype E3] [Fintype E4]
    (S : Setup F X1 X2 X3 X4 E2 E3 E4), L₀ ≤ S.L →
    ∀ (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
      (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4),
      S.IsSyz τ2 τ3 τ4 σ23 σ24 σ34 →
      ∃ n : ℕ, Pres S.𝒬12 S.𝒬34 S.X.s3 S.X.s4 τ2 n ∧ Pres S.𝒬13 S.𝒬24 S.X.s2 S.X.s4 τ3 n ∧
        Pres S.𝒬14 S.𝒬23 S.X.s2 S.X.s3 τ4 n ∧ Pres S.𝒬23 S.𝒬14 S.X.s1 S.X.s4 σ23 n ∧
        Pres S.𝒬24 S.𝒬13 S.X.s1 S.X.s3 σ24 n ∧ Pres S.𝒬34 S.𝒬12 S.X.s1 S.X.s2 σ34 n ∧
        S.L * n ≤ C₂ * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) +
          cd4 S.Y S.X)

/-- **(B2) at arity four** (every finite field with at least three elements). -/
theorem b2_four {F : Type} [Field F] [Fintype F] (hF : 3 ≤ Fintype.card F) :
    B2Stmt F 11808 72216 := by
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ E2 E3 E4 _ _ _ S hL τ2 τ3 τ4 σ23 σ24 σ34 hsyz
  obtain ⟨n2, n3, n4, p2, p3, p4, hn⟩ := b2_slot1 hF S hL hsyz
  obtain ⟨m2, m3, m4, -, q3, q4, hm⟩ := b2_slot1 hF S.swap12 hL hsyz.swap12
  obtain ⟨k2, k3, k4, r2, -, -, hk⟩ := b2_slot1 hF S.swap1324 hL hsyz.swap1324
  have c1 : cd4 S.swap12.Y S.swap12.X = cd4 S.Y S.X := by
    simp only [Setup.swap12, cd4]; ring
  have c2 : cd4 S.swap1324.Y S.swap1324.X = cd4 S.Y S.X := by
    simp only [Setup.swap1324, cd4]; ring
  have hm' : S.L * (m2 + m3 + m4) ≤
      24072 * (S.L * (Fintype.card E2 + Fintype.card E4 + Fintype.card E3)) +
        11808 * cd4 S.Y S.X := by rw [← c1]; exact hm
  have hk' : S.L * (k2 + k3 + k4) ≤
      24072 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        11808 * cd4 S.Y S.X := by rw [← c2]; exact hk
  have hw' : Fintype.card E2 + Fintype.card E4 + Fintype.card E3 =
      Fintype.card E2 + Fintype.card E3 + Fintype.card E4 := by omega
  rw [hw'] at hm'
  refine ⟨n2 + n3 + n4 + (m2 + m3 + m4) + (k2 + k3 + k4), pres_mono p2 (by omega),
    pres_mono p3 (by omega), pres_mono p4 (by omega), pres_mono q3 (by omega),
    pres_mono q4 (by omega), pres_mono r2 (by omega), ?_⟩
  have e : S.L * (n2 + n3 + n4 + (m2 + m3 + m4) + (k2 + k3 + k4)) =
      S.L * (n2 + n3 + n4) + S.L * (m2 + m3 + m4) + S.L * (k2 + k3 + k4) := by ring
  rw [e]
  generalize S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) = W at hn hm' hk' ⊢
  omega

end RestrictedKAP.PIT.Thm14
