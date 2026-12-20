module

public import RestrictedKAP.PIT.Thm14BCore

/-!
# (B2) at arity four: one round (Steps 0-4) and the minimality bootstrap (Step 5)

* `Setup`: the fixed data (boxes `X ≤ Y`, six label spaces of strict slope `L` on `Y`, the
  binary-binary error products);
* `Setup.IsSyz`: a syzygy `∑_t (Φτ^{1t} + Φσ^{uv}) = ∑_e A_e B_e` on `X`;
* `Pres`: a presentation of a coefficient tensor modulo Koszul terms;
* `round0`, `round`: presentations of total cost `v` of `τ^{12}, τ^{13}, τ^{14}` give
  presentations of cost `m` with `L m ≤ 4012 L w + 1968 (c + v)`;
* `b2_slot1`: (B2) for the three pairs containing slot `1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Pres

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- **A presentation of cost `≤ n`** of the coefficient tensor `τ ∈ 𝒬 ⊗ W` on the box
`X_C × X_P`: modulo a Koszul term `Kz ∈ 𝒬 ⊗ 𝒬'`, `τ` takes its values in a subspace `D ≤ 𝒬` on a
sub-box `B_C × B_P`, with `dim D + codim B ≤ n`. -/
def Pres (𝒬 : Submodule F (Bil F A B)) (𝒬' : Submodule F (Bil F C P)) (XC : Submodule F C)
    (XP : Submodule F P) (τ : Ten F C P A B) (n : ℕ) : Prop :=
  ∃ (Kz : Ten F C P A B) (D : Submodule F (Bil F A B)) (BC : Submodule F C)
    (BP : Submodule F P), (∀ c p, Kz c p ∈ 𝒬) ∧ (∀ a b, tr Kz a b ∈ 𝒬') ∧ D ≤ 𝒬 ∧ BC ≤ XC ∧
    BP ≤ XP ∧ (∀ c ∈ BC, ∀ p ∈ BP, τ c p + Kz c p ∈ D) ∧
    finrank F D + cdim XC BC + cdim XP BP ≤ n

theorem tr_add (T T' : Ten F C P A B) : tr (T + T') = tr T + tr T' := by
  ext a b c p
  simp

theorem tr_zero : tr (0 : Ten F C P A B) = 0 := by
  ext a b c p
  simp

theorem pres_trivial (𝒬 : Submodule F (Bil F A B)) (𝒬' : Submodule F (Bil F C P))
    (XC : Submodule F C) (XP : Submodule F P) (τ : Ten F C P A B) (hτ : ∀ c p, τ c p ∈ 𝒬) :
    Pres 𝒬 𝒬' XC XP τ (finrank F 𝒬) :=
  ⟨0, 𝒬, XC, XP, fun c p => by simp, fun a b => by rw [tr_zero]; simp, le_rfl, le_rfl, le_rfl,
    fun c _ p _ => by simpa using hτ c p, by simp [cdim_self]⟩

theorem pres_shift {𝒬 : Submodule F (Bil F A B)} {𝒬' : Submodule F (Bil F C P)}
    {XC : Submodule F C} {XP : Submodule F P} {τ K0 : Ten F C P A B} {n : ℕ}
    (hK1 : ∀ c p, K0 c p ∈ 𝒬) (hK2 : ∀ a b, tr K0 a b ∈ 𝒬')
    (h : Pres 𝒬 𝒬' XC XP (τ + K0) n) : Pres 𝒬 𝒬' XC XP τ n := by
  obtain ⟨Kz, D, BC, BP, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨K0 + Kz, D, BC, BP, fun c p => ?_, fun a b => ?_, h3, h4, h5, fun c hc p hp => ?_, h7⟩
  · simpa using add_mem (hK1 c p) (h1 c p)
  · rw [tr_add]
    simpa using add_mem (hK2 a b) (h2 a b)
  · have := h6 c hc p hp
    have e : τ c p + (K0 + Kz) c p = (τ + K0) c p + Kz c p := by
      simp only [LinearMap.add_apply]
      abel
    rw [e]
    exact this

/-- The tensor with the error products removed. -/
def efree (τ : Ten F C P A B) {Ee : Type} [Fintype Ee] (Ae : Ee → Bil F A B)
    (Be : Ee → Bil F C P) : Ten F C P A B :=
  τ - ∑ e, (Be e).compr₂ (LinearMap.toSpanSingleton F (Bil F A B) (Ae e))

theorem efree_apply (τ : Ten F C P A B) {Ee : Type} [Fintype Ee] (Ae : Ee → Bil F A B)
    (Be : Ee → Bil F C P) (c : C) (p : P) :
    efree τ Ae Be c p = τ c p - ∑ e, Be e c p • Ae e := by
  simp [efree, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]

theorem efree_apply4 (τ : Ten F C P A B) {Ee : Type} [Fintype Ee] (Ae : Ee → Bil F A B)
    (Be : Ee → Bil F C P) (c : C) (p : P) (a : A) (b : B) :
    efree τ Ae Be c p a b = τ c p a b - ∑ e, Ae e a b * Be e c p := by
  rw [efree_apply]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

theorem efree_mem (τ : Ten F C P A B) {Ee : Type} [Fintype Ee] (Ae : Ee → Bil F A B)
    (Be : Ee → Bil F C P) {D : Submodule F (Bil F A B)} {c : C} {p : P} (h : τ c p ∈ D) :
    efree τ Ae Be c p ∈ D ⊔ Submodule.span F (Set.range Ae) := by
  rw [efree_apply]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left h)
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)))

/-- A tensor is a sum of `dim D` products at the points where it takes its values in `D`. -/
theorem exists_products (τ : Ten F C P A B) (D : Submodule F (Bil F A B)) :
    ∃ (Q : Fin (finrank F D) → Bil F A B) (Pc : Fin (finrank F D) → Bil F C P),
      ∀ c p, τ c p ∈ D → ∀ a b, τ c p a b = ∑ i, Pc i c p * Q i a b := by
  obtain ⟨Q, φ, -, hφ⟩ := exists_coords_sub (M := Bil F A B) D
  refine ⟨Q, fun i => τ.compr₂ (φ i), fun c p h a b => ?_⟩
  have h1 := hφ (τ c p) h
  conv_lhs => rw [h1]
  simp [LinearMap.sum_apply, LinearMap.compr₂_apply]

theorem finrank_sup_inf_le {M : Type} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (Q Sp W : Submodule F M) :
    finrank F ↥((Q ⊔ Sp) ⊓ W) ≤ finrank F ↥(Q ⊓ W) + finrank F Sp := by
  have h1 := finrank_le_of_le_sup (T := (Q ⊔ Sp) ⊓ W) (Q := Q) (P := Sp) inf_le_left
  have h2 : finrank F ↥((Q ⊔ Sp) ⊓ W ⊓ Q) ≤ finrank F ↥(Q ⊓ W) :=
    Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  omega

theorem zeta_le {Y1 K1 : Submodule F A} {Y2 K2 : Submodule F B} {L : ℕ}
    {𝒬 : Submodule F (Bil F A B)} (hsl : SlopeS Y1 Y2 L 𝒬) (hK1 : K1 ≤ Y1) (hK2 : K2 ≤ Y2) :
    L * finrank F ↥(𝒬 ⊓ van K1 K2) ≤ cdim Y1 K1 + cdim Y2 K2 :=
  hsl _ inf_le_left K1 K2 hK1 hK2 inf_le_right

end Pres

theorem absorb1 {L cK S0 : ℕ} (hL : 60 ≤ L) (h : L * cK ≤ L * S0 + 30 * cK) : cK ≤ 2 * S0 := by
  by_contra hc
  push Not at hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  have h1 : k * (2 * S0 + 1) ≤ k * cK := Nat.mul_le_mul_left k hc
  nlinarith

theorem final_arith {L m e ζ cAB ρ w cK α ζs v c : ℕ} (hL : 60 ≤ L)
    (h1 : L * m ≤ L * (4 * e + 3 * ζ) + 3 * (cAB + 3 * ρ)) (he : e ≤ w) (hζ : L * ζ ≤ cK)
    (hcAB : cAB ≤ cK) (hρ : ρ = 12 * (α + w) + 20 * (ζs + w)) (hζs : ζs ≤ cK) (hα : α ≤ v)
    (hcK : cK ≤ 2 * (c + 5 * v + 10 * w)) :
    L * m ≤ 4012 * (L * w) + 1968 * (c + v) := by
  have e1 : L * (4 * e + 3 * ζ) = 4 * (L * e) + 3 * (L * ζ) := by ring
  have e2 : L * e ≤ L * w := Nat.mul_le_mul_left L he
  have e3 : w ≤ L * w := Nat.le_mul_of_pos_left w (by omega)
  rw [e1] at h1
  subst hρ
  omega

section Round

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type}

/-- **The fixed data of (B2) at arity four**: boxes `X ≤ Y`, six spaces of bilinear forms of
strict slope `L` on `Y`, and the two sides of the binary-binary error products of the three
cuts `12|34`, `13|24`, `14|23`. -/
structure Setup (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [FiniteDimensional F X1] [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3] [AddCommGroup X4] [Module F X4]
    [FiniteDimensional F X4] (E2 E3 E4 : Type) where
  Y : Box4 F X1 X2 X3 X4
  X : Box4 F X1 X2 X3 X4
  hXY : X.le Y
  L : ℕ
  𝒬12 : Submodule F (Bil F X1 X2)
  𝒬13 : Submodule F (Bil F X1 X3)
  𝒬14 : Submodule F (Bil F X1 X4)
  𝒬23 : Submodule F (Bil F X2 X3)
  𝒬24 : Submodule F (Bil F X2 X4)
  𝒬34 : Submodule F (Bil F X3 X4)
  h12 : SlopeS Y.s1 Y.s2 L 𝒬12
  h13 : SlopeS Y.s1 Y.s3 L 𝒬13
  h14 : SlopeS Y.s1 Y.s4 L 𝒬14
  h23 : SlopeS Y.s2 Y.s3 L 𝒬23
  h24 : SlopeS Y.s2 Y.s4 L 𝒬24
  h34 : SlopeS Y.s3 Y.s4 L 𝒬34
  A2 : E2 → Bil F X1 X2
  B2 : E2 → Bil F X3 X4
  A3 : E3 → Bil F X1 X3
  B3 : E3 → Bil F X2 X4
  A4 : E4 → Bil F X1 X4
  B4 : E4 → Bil F X2 X3

/-- **A syzygy** of the six label spaces on the box `X`, with the error
`E = ∑ A_e B_e` (binary-binary products on the three cuts):
`∑_t (τ^{1t}(x_u,x_v)(x_1,x_t) + σ^{uv}(x_1,x_t)(x_u,x_v)) = E(x)` for `x ∈ X`. -/
def Setup.IsSyz [Fintype E2] [Fintype E3] [Fintype E4] (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4) : Prop :=
  (∀ c p, τ2 c p ∈ S.𝒬12) ∧ (∀ c p, τ3 c p ∈ S.𝒬13) ∧ (∀ c p, τ4 c p ∈ S.𝒬14) ∧
  (∀ a b, σ23 a b ∈ S.𝒬23) ∧ (∀ a b, σ24 a b ∈ S.𝒬24) ∧ (∀ a b, σ34 a b ∈ S.𝒬34) ∧
  ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
    (τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
      (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3) =
    ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
      ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3

variable [Fintype E2] [Fintype E3] [Fintype E4]

/-- **One round (Steps 0-4), Koszul-free input.**  If `τ^{12}, τ^{13}, τ^{14}` take their values
in spaces `D_t` on boxes `U^t`, of total cost `≤ v`, then each of them has a presentation of
cost `m` with `L m ≤ 4012 L w + 1968 (c + v)`. -/
theorem round0 (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4) (hL : 60 ≤ S.L)
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    (hsyz : S.IsSyz τ2 τ3 τ4 σ23 σ24 σ34)
    (D2 : Submodule F (Bil F X1 X2)) (D3 : Submodule F (Bil F X1 X3))
    (D4 : Submodule F (Bil F X1 X4)) (hD2 : D2 ≤ S.𝒬12) (hD3 : D3 ≤ S.𝒬13) (hD4 : D4 ≤ S.𝒬14)
    (U23 : Submodule F X3) (U24 : Submodule F X4) (U32 : Submodule F X2) (U34 : Submodule F X4)
    (U42 : Submodule F X2) (U43 : Submodule F X3)
    (hv2 : ∀ c ∈ U23, ∀ p ∈ U24, τ2 c p ∈ D2) (hv3 : ∀ c ∈ U32, ∀ p ∈ U34, τ3 c p ∈ D3)
    (hv4 : ∀ c ∈ U42, ∀ p ∈ U43, τ4 c p ∈ D4) (v : ℕ)
    (hv : (finrank F D2 + cdim S.X.s3 U23 + cdim S.X.s4 U24) +
      (finrank F D3 + cdim S.X.s2 U32 + cdim S.X.s4 U34) +
      (finrank F D4 + cdim S.X.s2 U42 + cdim S.X.s3 U43) ≤ v) :
    (∃ n, Pres S.𝒬12 S.𝒬34 S.X.s3 S.X.s4 τ2 n ∧
      S.L * n ≤ 4012 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        1968 * (cd4 S.Y S.X + v)) ∧
    (∃ n, Pres S.𝒬13 S.𝒬24 S.X.s2 S.X.s4 τ3 n ∧
      S.L * n ≤ 4012 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        1968 * (cd4 S.Y S.X + v)) ∧
    (∃ n, Pres S.𝒬14 S.𝒬23 S.X.s2 S.X.s3 τ4 n ∧
      S.L * n ≤ 4012 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        1968 * (cd4 S.Y S.X + v)) := by
  classical
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := hsyz
  have hL0 : 0 < S.L := by omega
  -- the tensors without the error products
  set t2 : Ten F X3 X4 X1 X2 := efree τ2 S.A2 S.B2 with ht2def
  set t3 : Ten F X2 X4 X1 X3 := efree τ3 S.A3 S.B3 with ht3def
  set t4 : Ten F X2 X3 X1 X4 := efree τ4 S.A4 S.B4 with ht4def
  set 𝒜2 : Submodule F (Bil F X1 X2) := Submodule.span F (Set.range S.A2) with h𝒜2
  set 𝒜3 : Submodule F (Bil F X1 X3) := Submodule.span F (Set.range S.A3) with h𝒜3
  set 𝒜4 : Submodule F (Bil F X1 X4) := Submodule.span F (Set.range S.A4) with h𝒜4
  have f𝒜2 : finrank F 𝒜2 ≤ Fintype.card E2 := finrank_range_le_card (R := F) S.A2
  have f𝒜3 : finrank F 𝒜3 ≤ Fintype.card E3 := finrank_range_le_card (R := F) S.A3
  have f𝒜4 : finrank F 𝒜4 ≤ Fintype.card E4 := finrank_range_le_card (R := F) S.A4
  have ht2 : ∀ c p, t2 c p ∈ S.𝒬12 ⊔ 𝒜2 := fun c p => efree_mem τ2 S.A2 S.B2 (hτ2 c p)
  have ht3 : ∀ c p, t3 c p ∈ S.𝒬13 ⊔ 𝒜3 := fun c p => efree_mem τ3 S.A3 S.B3 (hτ3 c p)
  have ht4 : ∀ c p, t4 c p ∈ S.𝒬14 ⊔ 𝒜4 := fun c p => efree_mem τ4 S.A4 S.B4 (hτ4 c p)
  have hrel0 : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      (t2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (t3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
        (t4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3) = 0 := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4
    rw [ht2def, ht3def, ht4def, efree_apply4, efree_apply4, efree_apply4]
    linear_combination hrel x1 hx1 x2 hx2 x3 hx3 x4 hx4
  -- the box of the presentations
  set Xb : Box4 F X1 X2 X3 X4 :=
    ⟨S.X.s1, S.X.s2 ⊓ U32 ⊓ U42, S.X.s3 ⊓ U23 ⊓ U43, S.X.s4 ⊓ U24 ⊓ U34⟩ with hXb
  have hXbX : Xb.le S.X :=
    ⟨le_rfl, inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_left,
      inf_le_left.trans inf_le_left⟩
  have hcdb : cd4 S.X Xb ≤ cdim S.X.s2 U32 + cdim S.X.s2 U42 + cdim S.X.s3 U23 +
      cdim S.X.s3 U43 + cdim S.X.s4 U24 + cdim S.X.s4 U34 := by
    have a1 := cdim_inf_le S.X.s2 (S.X.s2 ⊓ U32) U42
    have a2 := cdim_inf_le S.X.s2 S.X.s2 U32
    have a3 := cdim_inf_le S.X.s3 (S.X.s3 ⊓ U23) U43
    have a4 := cdim_inf_le S.X.s3 S.X.s3 U23
    have a5 := cdim_inf_le S.X.s4 (S.X.s4 ⊓ U24) U34
    have a6 := cdim_inf_le S.X.s4 S.X.s4 U24
    have b1 := cdim_self S.X.s1
    have b2 := cdim_self S.X.s2
    have b3 := cdim_self S.X.s3
    have b4 := cdim_self S.X.s4
    show cdim S.X.s1 S.X.s1 + cdim S.X.s2 (S.X.s2 ⊓ U32 ⊓ U42) +
      cdim S.X.s3 (S.X.s3 ⊓ U23 ⊓ U43) + cdim S.X.s4 (S.X.s4 ⊓ U24 ⊓ U34) ≤ _
    omega
  -- products
  obtain ⟨Q2, P2, hprod2⟩ := exists_products t2 (D2 ⊔ 𝒜2)
  obtain ⟨Q3, P3, hprod3⟩ := exists_products t3 (D3 ⊔ 𝒜3)
  obtain ⟨Q4, P4, hprod4⟩ := exists_products t4 (D4 ⊔ 𝒜4)
  have fD2 : finrank F ↥(D2 ⊔ 𝒜2) ≤ finrank F D2 + Fintype.card E2 :=
    (Submodule.finrank_add_le_finrank_add_finrank D2 𝒜2).trans (by omega)
  have fD3 : finrank F ↥(D3 ⊔ 𝒜3) ≤ finrank F D3 + Fintype.card E3 :=
    (Submodule.finrank_add_le_finrank_add_finrank D3 𝒜3).trans (by omega)
  have fD4 : finrank F ↥(D4 ⊔ 𝒜4) ≤ finrank F D4 + Fintype.card E4 :=
    (Submodule.finrank_add_le_finrank_add_finrank D4 𝒜4).trans (by omega)
  set 𝒫2 : Submodule F (Bil F X3 X4) := Submodule.span F (Set.range P2) with h𝒫2
  set 𝒫3 : Submodule F (Bil F X2 X4) := Submodule.span F (Set.range P3) with h𝒫3
  set 𝒫4 : Submodule F (Bil F X2 X3) := Submodule.span F (Set.range P4) with h𝒫4
  have f𝒫2 : finrank F 𝒫2 ≤ finrank F ↥(D2 ⊔ 𝒜2) := by
    have := finrank_range_le_card (R := F) P2
    rwa [Fintype.card_fin] at this
  have f𝒫3 : finrank F 𝒫3 ≤ finrank F ↥(D3 ⊔ 𝒜3) := by
    have := finrank_range_le_card (R := F) P3
    rwa [Fintype.card_fin] at this
  have f𝒫4 : finrank F 𝒫4 ≤ finrank F ↥(D4 ⊔ 𝒜4) := by
    have := finrank_range_le_card (R := F) P4
    rwa [Fintype.card_fin] at this
  -- regularization
  obtain ⟨K, hKXb, s2, s3, s4, s23, s24, s34, hcdK⟩ := regularize6 5 (S.𝒬12 ⊔ 𝒜2)
    (S.𝒬13 ⊔ 𝒜3) (S.𝒬14 ⊔ 𝒜4) (S.𝒬23 ⊔ 𝒫4) (S.𝒬24 ⊔ 𝒫3) (S.𝒬34 ⊔ 𝒫2) Xb
  have hKX : K.le S.X := Box4.le_trans hKXb hXbX
  have hKY : K.le S.Y := Box4.le_trans hKX S.hXY
  have k2 : ∀ x ∈ K.s2, x ∈ U32 ∧ x ∈ U42 := fun x hx => by
    have h : x ∈ S.X.s2 ⊓ U32 ⊓ U42 := hKXb.2.1 hx
    exact ⟨h.1.2, h.2⟩
  have k3 : ∀ x ∈ K.s3, x ∈ U23 ∧ x ∈ U43 := fun x hx => by
    have h : x ∈ S.X.s3 ⊓ U23 ⊓ U43 := hKXb.2.2.1 hx
    exact ⟨h.1.2, h.2⟩
  have k4 : ∀ x ∈ K.s4, x ∈ U24 ∧ x ∈ U34 := fun x hx => by
    have h : x ∈ S.X.s4 ⊓ U24 ⊓ U34 := hKXb.2.2.2 hx
    exact ⟨h.1.2, h.2⟩
  have hv2' : ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4, t2 x3 x4 ∈ D2 ⊔ 𝒜2 := fun x3 h3 x4 h4 =>
    efree_mem τ2 S.A2 S.B2 (hv2 x3 (k3 x3 h3).1 x4 (k4 x4 h4).1)
  have hv3' : ∀ x2 ∈ K.s2, ∀ x4 ∈ K.s4, t3 x2 x4 ∈ D3 ⊔ 𝒜3 := fun x2 h2 x4 h4 =>
    efree_mem τ3 S.A3 S.B3 (hv3 x2 (k2 x2 h2).1 x4 (k4 x4 h4).2)
  have hv4' : ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, t4 x2 x3 ∈ D4 ⊔ 𝒜4 := fun x2 h2 x3 h3 =>
    efree_mem τ4 S.A4 S.B4 (hv4 x2 (k2 x2 h2).2 x3 (k3 x3 h3).2)
  -- Step 1: the relation splits by cuts on K
  have hsplit := scalar_exact K.s1 K.s2 K.s3 K.s4 (le_refl 5) s34 s24 s23 P2 Q2 P3 Q3 P4 Q4
    (fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
    (fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
    (fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
    σ34 σ24 σ23 (fun a b => Submodule.mem_sup_left (hσ34 a b))
    (fun a b => Submodule.mem_sup_left (hσ24 a b)) (fun a b => Submodule.mem_sup_left (hσ23 a b))
    (fun x1 hx1 x2 hx2 x3 hx3 x4 hx4 => by
      rw [← hprod2 x3 x4 (hv2' x3 hx3 x4 hx4) x1 x2, ← hprod3 x2 x4 (hv3' x2 hx2 x4 hx4) x1 x3,
        ← hprod4 x2 x3 (hv4' x2 hx2 x3 hx3) x1 x4]
      exact hrel0 x1 (hKX.1 hx1) x2 (hKX.2.1 hx2) x3 (hKX.2.2.1 hx3) x4 (hKX.2.2.2 hx4))
  have hc2 : ∀ x1 ∈ K.s1, ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4,
      t2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4 = 0 := fun x1 hx1 x2 hx2 x3 hx3 x4 hx4 => by
    rw [hprod2 x3 x4 (hv2' x3 hx3 x4 hx4) x1 x2]
    exact (hsplit x1 hx1 x2 hx2 x3 hx3 x4 hx4).1
  have hc3 : ∀ x1 ∈ K.s1, ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4,
      t3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4 = 0 := fun x1 hx1 x2 hx2 x3 hx3 x4 hx4 => by
    rw [hprod3 x2 x4 (hv3' x2 hx2 x4 hx4) x1 x3]
    exact (hsplit x1 hx1 x2 hx2 x3 hx3 x4 hx4).2.1
  have hc4 : ∀ x1 ∈ K.s1, ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4,
      t4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3 = 0 := fun x1 hx1 x2 hx2 x3 hx3 x4 hx4 => by
    rw [hprod4 x2 x3 (hv4' x2 hx2 x3 hx3) x1 x4]
    exact (hsplit x1 hx1 x2 hx2 x3 hx3 x4 hx4).2.2
  -- dimensions killed on K
  set ζ12 : ℕ := finrank F ↥(S.𝒬12 ⊓ van K.s1 K.s2) with hζ12
  set ζ13 : ℕ := finrank F ↥(S.𝒬13 ⊓ van K.s1 K.s3) with hζ13
  set ζ14 : ℕ := finrank F ↥(S.𝒬14 ⊓ van K.s1 K.s4) with hζ14
  set ζ23 : ℕ := finrank F ↥(S.𝒬23 ⊓ van K.s2 K.s3) with hζ23
  set ζ24 : ℕ := finrank F ↥(S.𝒬24 ⊓ van K.s2 K.s4) with hζ24
  set ζ34 : ℕ := finrank F ↥(S.𝒬34 ⊓ van K.s3 K.s4) with hζ34
  have z12 : S.L * ζ12 ≤ cdim S.Y.s1 K.s1 + cdim S.Y.s2 K.s2 := zeta_le S.h12 hKY.1 hKY.2.1
  have z13 : S.L * ζ13 ≤ cdim S.Y.s1 K.s1 + cdim S.Y.s3 K.s3 := zeta_le S.h13 hKY.1 hKY.2.2.1
  have z14 : S.L * ζ14 ≤ cdim S.Y.s1 K.s1 + cdim S.Y.s4 K.s4 := zeta_le S.h14 hKY.1 hKY.2.2.2
  have z23 : S.L * ζ23 ≤ cdim S.Y.s2 K.s2 + cdim S.Y.s3 K.s3 := zeta_le S.h23 hKY.2.1 hKY.2.2.1
  have z24 : S.L * ζ24 ≤ cdim S.Y.s2 K.s2 + cdim S.Y.s4 K.s4 := zeta_le S.h24 hKY.2.1 hKY.2.2.2
  have z34 : S.L * ζ34 ≤ cdim S.Y.s3 K.s3 + cdim S.Y.s4 K.s4 :=
    zeta_le S.h34 hKY.2.2.1 hKY.2.2.2
  have hcKdef : cd4 S.Y K = cdim S.Y.s1 K.s1 + cdim S.Y.s2 K.s2 + cdim S.Y.s3 K.s3 +
      cdim S.Y.s4 K.s4 := rfl
  have u2 : finrank F ↥((S.𝒬12 ⊔ 𝒜2) ⊓ van K.s1 K.s2) ≤ ζ12 + Fintype.card E2 :=
    (finrank_sup_inf_le _ _ _).trans (by omega)
  have u3 : finrank F ↥((S.𝒬13 ⊔ 𝒜3) ⊓ van K.s1 K.s3) ≤ ζ13 + Fintype.card E3 :=
    (finrank_sup_inf_le _ _ _).trans (by omega)
  have u4 : finrank F ↥((S.𝒬14 ⊔ 𝒜4) ⊓ van K.s1 K.s4) ≤ ζ14 + Fintype.card E4 :=
    (finrank_sup_inf_le _ _ _).trans (by omega)
  have u23 : finrank F ↥((S.𝒬23 ⊔ 𝒫4) ⊓ van K.s2 K.s3) ≤ ζ23 + (finrank F D4 + Fintype.card E4) :=
    (finrank_sup_inf_le _ _ _).trans (by omega)
  have u24 : finrank F ↥((S.𝒬24 ⊔ 𝒫3) ⊓ van K.s2 K.s4) ≤ ζ24 + (finrank F D3 + Fintype.card E3) :=
    (finrank_sup_inf_le _ _ _).trans (by omega)
  have u34 : finrank F ↥((S.𝒬34 ⊔ 𝒫2) ⊓ van K.s3 K.s4) ≤ ζ34 + (finrank F D2 + Fintype.card E2) :=
    (finrank_sup_inf_le _ _ _).trans (by omega)
  set w : ℕ := Fintype.card E2 + Fintype.card E3 + Fintype.card E4 with hw
  set α : ℕ := finrank F D2 + finrank F D3 + finrank F D4 with hα
  set ζs : ℕ := ζ12 + ζ13 + ζ14 + ζ23 + ζ24 + ζ34 with hζs
  set cK : ℕ := cd4 S.Y K with hcK
  have ch1 : cK ≤ cd4 S.Y Xb + cd4 Xb K := cd4_chain hKXb
  have ch2 : cd4 S.Y Xb ≤ cd4 S.Y S.X + cd4 S.X Xb := cd4_chain hXbX
  set S0 : ℕ := cd4 S.Y S.X + 5 * v + 10 * w with hS0
  have hlin : cK ≤ S0 + 5 * ζs := by omega
  have hLζ : S.L * ζs ≤ 6 * cK := by
    have e : S.L * ζs = S.L * ζ12 + S.L * ζ13 + S.L * ζ14 + S.L * ζ23 + S.L * ζ24 +
        S.L * ζ34 := by rw [hζs]; ring
    omega
  have hcK2 : cK ≤ 2 * S0 := by
    apply absorb1 hL
    have h1 := Nat.mul_le_mul_left S.L hlin
    have e : S.L * (S0 + 5 * ζs) = S.L * S0 + 5 * (S.L * ζs) := by ring
    omega
  have hζcK : ζs ≤ cK := by
    have := Nat.mul_le_mul_right ζs (show 6 ≤ S.L by omega)
    omega
  -- Steps 2, 3
  obtain ⟨sm2, sm3, sm4⟩ := core_small (le_refl 5) S.X K hKX s2 s3 s4
    (s23.mono le_sup_left) (s24.mono le_sup_left) (s34.mono le_sup_left) t2 t3 t4 σ23 σ24 σ34
    ht2 ht3 ht4 hσ23 hσ24 hσ34 hrel0 hc2 hc3 hc4 (D2 ⊔ 𝒜2) (D3 ⊔ 𝒜3) (D4 ⊔ 𝒜4)
    (sup_le_sup_right hD2 _) (sup_le_sup_right hD3 _) (sup_le_sup_right hD4 _) hv2' hv3' hv4'
    (α + w) (ζs + w) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  -- Step 4
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Kz, D, BC, hK1, hK2, hDQ, hBC, hmem, hcost⟩ := cut_endgame hF S.Y.s1 K.s1 S.Y.s2
      K.s2 hKY.1 hKY.2.1 hL0 S.𝒬12 S.h12 S.𝒬34 S.X.s3 K.s3 S.X.s4 K.s4 τ2 hτ2 σ34 hσ34 S.A2 S.B2
      (fun a ha b hb c hc p hp => by
        have := hc2 a ha b hb c hc p hp
        rw [ht2def, efree_apply4] at this
        linear_combination this)
      (12 * (α + w) + 20 * (ζs + w))
      (fun c hc p hp => by
        obtain ⟨N1, N2, n1, n2, hcd, hz⟩ := sm2 c hc p hp
        refine ⟨N1, N2, n1, n2, hcd, fun a ha b hb => ?_⟩
        have := hz a ha b hb
        rw [ht2def, efree_apply4] at this
        linear_combination this)
      ζ34 le_rfl
    refine ⟨finrank F D + cdim S.X.s3 BC, ⟨Kz, D, BC, S.X.s4, hK1, hK2, hDQ, hBC, le_rfl, hmem,
      by rw [cdim_self]; omega⟩, ?_⟩
    exact final_arith hL hcost (by omega) (by omega) (by omega) rfl hζcK (by omega) hcK2
  · obtain ⟨Kz, D, BC, hK1, hK2, hDQ, hBC, hmem, hcost⟩ := cut_endgame hF S.Y.s1 K.s1 S.Y.s3
      K.s3 hKY.1 hKY.2.2.1 hL0 S.𝒬13 S.h13 S.𝒬24 S.X.s2 K.s2 S.X.s4 K.s4 τ3 hτ3 σ24 hσ24 S.A3
      S.B3
      (fun a ha b hb c hc p hp => by
        have := hc3 a ha c hc b hb p hp
        rw [ht3def, efree_apply4] at this
        linear_combination this)
      (12 * (α + w) + 20 * (ζs + w))
      (fun c hc p hp => by
        obtain ⟨N1, N2, n1, n2, hcd, hz⟩ := sm3 c hc p hp
        refine ⟨N1, N2, n1, n2, hcd, fun a ha b hb => ?_⟩
        have := hz a ha b hb
        rw [ht3def, efree_apply4] at this
        linear_combination this)
      ζ24 le_rfl
    refine ⟨finrank F D + cdim S.X.s2 BC, ⟨Kz, D, BC, S.X.s4, hK1, hK2, hDQ, hBC, le_rfl, hmem,
      by rw [cdim_self]; omega⟩, ?_⟩
    exact final_arith hL hcost (by omega) (by omega) (by omega) rfl hζcK (by omega) hcK2
  · obtain ⟨Kz, D, BC, hK1, hK2, hDQ, hBC, hmem, hcost⟩ := cut_endgame hF S.Y.s1 K.s1 S.Y.s4
      K.s4 hKY.1 hKY.2.2.2 hL0 S.𝒬14 S.h14 S.𝒬23 S.X.s2 K.s2 S.X.s3 K.s3 τ4 hτ4 σ23 hσ23 S.A4
      S.B4
      (fun a ha b hb c hc p hp => by
        have := hc4 a ha c hc p hp b hb
        rw [ht4def, efree_apply4] at this
        linear_combination this)
      (12 * (α + w) + 20 * (ζs + w))
      (fun c hc p hp => by
        obtain ⟨N1, N2, n1, n2, hcd, hz⟩ := sm4 c hc p hp
        refine ⟨N1, N2, n1, n2, hcd, fun a ha b hb => ?_⟩
        have := hz a ha b hb
        rw [ht4def, efree_apply4] at this
        linear_combination this)
      ζ23 le_rfl
    refine ⟨finrank F D + cdim S.X.s2 BC, ⟨Kz, D, BC, S.X.s3, hK1, hK2, hDQ, hBC, le_rfl, hmem,
      by rw [cdim_self]; omega⟩, ?_⟩
    exact final_arith hL hcost (by omega) (by omega) (by omega) rfl hζcK (by omega) hcK2

/-- **One round (Steps 0-4).**  Presentations of `τ^{12}, τ^{13}, τ^{14}` of total cost `v` give
presentations of cost `m` with `L m ≤ 4012 L w + 1968 (c + v)`. -/
theorem round (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4) (hL : 60 ≤ S.L)
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    (hsyz : S.IsSyz τ2 τ3 τ4 σ23 σ24 σ34) {n2 n3 n4 : ℕ}
    (p2 : Pres S.𝒬12 S.𝒬34 S.X.s3 S.X.s4 τ2 n2) (p3 : Pres S.𝒬13 S.𝒬24 S.X.s2 S.X.s4 τ3 n3)
    (p4 : Pres S.𝒬14 S.𝒬23 S.X.s2 S.X.s3 τ4 n4) :
    (∃ n, Pres S.𝒬12 S.𝒬34 S.X.s3 S.X.s4 τ2 n ∧
      S.L * n ≤ 4012 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        1968 * (cd4 S.Y S.X + (n2 + n3 + n4))) ∧
    (∃ n, Pres S.𝒬13 S.𝒬24 S.X.s2 S.X.s4 τ3 n ∧
      S.L * n ≤ 4012 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        1968 * (cd4 S.Y S.X + (n2 + n3 + n4))) ∧
    (∃ n, Pres S.𝒬14 S.𝒬23 S.X.s2 S.X.s3 τ4 n ∧
      S.L * n ≤ 4012 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
        1968 * (cd4 S.Y S.X + (n2 + n3 + n4))) := by
  obtain ⟨Kz2, D2, BC2, BP2, a1, a2, a3, a4, a5, a6, a7⟩ := p2
  obtain ⟨Kz3, D3, BC3, BP3, b1, b2, b3, b4, b5, b6, b7⟩ := p3
  obtain ⟨Kz4, D4, BC4, BP4, c1, c2, c3, c4, c5, c6, c7⟩ := p4
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := hsyz
  have hsyz' : S.IsSyz (τ2 + Kz2) (τ3 + Kz3) (τ4 + Kz4) (σ23 - tr Kz4) (σ24 - tr Kz3)
      (σ34 - tr Kz2) := by
    refine ⟨fun c p => add_mem (hτ2 c p) (a1 c p), fun c p => add_mem (hτ3 c p) (b1 c p),
      fun c p => add_mem (hτ4 c p) (c1 c p), fun a b => sub_mem (hσ23 a b) (c2 a b),
      fun a b => sub_mem (hσ24 a b) (b2 a b), fun a b => sub_mem (hσ34 a b) (a2 a b), ?_⟩
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4
    simp only [LinearMap.add_apply, LinearMap.sub_apply, tr_apply]
    linear_combination hrel x1 hx1 x2 hx2 x3 hx3 x4 hx4
  obtain ⟨r2, r3, r4⟩ := round0 hF S hL hsyz' D2 D3 D4 a3 b3 c3 BC2 BP2 BC3 BP3 BC4 BP4
    a6 b6 c6 (n2 + n3 + n4) (by omega)
  obtain ⟨m2, q2, e2⟩ := r2
  obtain ⟨m3, q3, e3⟩ := r3
  obtain ⟨m4, q4, e4⟩ := r4
  exact ⟨⟨m2, pres_shift a1 a2 q2, e2⟩, ⟨m3, pres_shift b1 b2 q3, e3⟩,
    ⟨m4, pres_shift c1 c2 q4, e4⟩⟩

/-- **(B2) at arity four for the three pairs containing slot `1`** (Step 5: minimality
bootstrap).  For `L ≥ 11808`, the three coefficient tensors `τ^{12}, τ^{13}, τ^{14}` of a syzygy
on `X` with `w` error products have presentations of total cost `v`,
`L v ≤ 24072 L w + 11808 c`, i.e. `v ≤ 24072 w + 11808 c / L`. -/
theorem b2_slot1 (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 11808 ≤ S.L)
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    (hsyz : S.IsSyz τ2 τ3 τ4 σ23 σ24 σ34) :
    ∃ n2 n3 n4 : ℕ, Pres S.𝒬12 S.𝒬34 S.X.s3 S.X.s4 τ2 n2 ∧
      Pres S.𝒬13 S.𝒬24 S.X.s2 S.X.s4 τ3 n3 ∧ Pres S.𝒬14 S.𝒬23 S.X.s2 S.X.s3 τ4 n4 ∧
      S.L * (n2 + n3 + n4) ≤
        24072 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
          11808 * cd4 S.Y S.X := by
  classical
  let Pv : ℕ → Prop := fun v => ∃ n2 n3 n4 : ℕ, Pres S.𝒬12 S.𝒬34 S.X.s3 S.X.s4 τ2 n2 ∧
    Pres S.𝒬13 S.𝒬24 S.X.s2 S.X.s4 τ3 n3 ∧ Pres S.𝒬14 S.𝒬23 S.X.s2 S.X.s3 τ4 n4 ∧
    n2 + n3 + n4 = v
  have hex : ∃ v, Pv v := ⟨_, _, _, _, pres_trivial _ _ _ _ τ2 hsyz.1,
    pres_trivial _ _ _ _ τ3 hsyz.2.1, pres_trivial _ _ _ _ τ4 hsyz.2.2.1, rfl⟩
  obtain ⟨n2, n3, n4, p2, p3, p4, hv⟩ := Nat.find_spec hex
  obtain ⟨⟨m2, q2, e2⟩, ⟨m3, q3, e3⟩, ⟨m4, q4, e4⟩⟩ := round hF S (by omega) hsyz p2 p3 p4
  have hmin : Nat.find hex ≤ m2 + m3 + m4 := Nat.find_min' hex ⟨m2, m3, m4, q2, q3, q4, rfl⟩
  refine ⟨n2, n3, n4, p2, p3, p4, ?_⟩
  rw [hv] at e2 e3 e4 ⊢
  set v := Nat.find hex with hvdef
  have h1 : S.L * v ≤ S.L * (m2 + m3 + m4) := Nat.mul_le_mul_left _ hmin
  have h2 : S.L * (m2 + m3 + m4) = S.L * m2 + S.L * m3 + S.L * m4 := by ring
  have h3 : 11808 * v ≤ S.L * v := Nat.mul_le_mul_right v hL
  omega

end Round

end RestrictedKAP.PIT.Thm14
