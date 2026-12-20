module

public import RestrictedKAP.PIT.Thm14BSym

/-!
# (B3) at arity four: the ternary coefficients of a syzygy have small rank

Setting: the data of (B2) (`Setup`), and four spaces `𝒯_v` of trilinear forms on the triples
`v^c` of slope `L` *for the relative slice rank* modulo the lower ideal of the triple (`SlopeT`:
every nonzero subspace `T` contains a form that is not in the lower ideal
`∑ 𝒬^{pair} ⊗ X^*` on any sub-box of codimension `≤ L dim T`).  A syzygy with ternary terms is

  `∑_{st} Φτ^{st} + ∑_v θ_v(x_v)(x_{v^c}) = ∑_e A_e B_e` on `X`,  `θ_v : X_v → 𝒯_v`.

**(B3)** (`B3Stmt`, `b3_of_b2`, `b3_four`): `∑_v rk(θ_v|_X) ≤ C₃ (w + c / L)`.

Proof (`RanCross.lean`, item 1, re-checked): let `M ≤ X` be the box of the kernels of the `θ_v`
(codimension `λ = ∑ λ_v`).  On `M` the ternary terms vanish and (B2) gives presentations of cost
`n`, `L n ≤ C₂ (L w + c + λ)`.  Fix `x₁ ∈ X₁`.  As a form in `(x₂, x₃, x₄) ∈ M`, `θ₁(x₁)` is the sum
of: terms of the pairs inside the triple (lower ideal), Koszul parts of `τ^{1t}` (lower ideal),
the values in `D_t` of the presented `τ^{1t}` and the error products (both vanish on a sub-box
of codimension `≤ 3n + w` *depending on `x₁`*).  So every element of `θ₁(X₁)` is in the lower
ideal on a sub-box of `Y` of codimension `≤ c + λ + 3n + w` (`b3_slot`), and the slope gives
`L λ₁ ≤ c + λ + 3n + w`.  Summing over the four slots (relabelled data: `swap12`, `cyc3`,
`cyc4`) and absorbing (`b3_arith`) gives `L λ ≤ (24 C₂ + 10)(L w + c)` for `L ≥ 12 C₂ + 10`.

Note: the sub-box depends on the element, so the slope of the ternary lists must be the
element-wise slope of [PIT26] (not a common-box slope).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

/-- Trilinear forms. -/
abbrev Tri (F : Type) [Field F] (A B C : Type) [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] [AddCommGroup C] [Module F C] : Type := A →ₗ[F] B →ₗ[F] C →ₗ[F] F

section Tern

variable {F : Type} [Field F]
  {A B C : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]

/-- `t` lies in the lower ideal `𝒬^{AB} ⊗ C^* + 𝒬^{AC} ⊗ B^* + 𝒬^{BC} ⊗ A^*` on the box `N`. -/
def Low3 (𝒬AB : Submodule F (Bil F A B)) (𝒬AC : Submodule F (Bil F A C))
    (𝒬BC : Submodule F (Bil F B C)) (N1 : Submodule F A) (N2 : Submodule F B)
    (N3 : Submodule F C) (t : Tri F A B C) : Prop :=
  ∃ (c3 : C →ₗ[F] Bil F A B) (c2 : B →ₗ[F] Bil F A C) (c1 : A →ₗ[F] Bil F B C),
    (∀ x, c3 x ∈ 𝒬AB) ∧ (∀ x, c2 x ∈ 𝒬AC) ∧ (∀ x, c1 x ∈ 𝒬BC) ∧
    ∀ a ∈ N1, ∀ b ∈ N2, ∀ c ∈ N3, t a b c = c3 c a b + c2 b a c + c1 a b c

/-- **Slope `L` on the box `Y` for the relative slice rank** (the slope of the ternary lists of
[PIT26]): every nonzero subspace `T ≤ 𝒯` contains a form that is not in the lower ideal on any
sub-box of codimension `≤ L dim T`. -/
def SlopeT (Y1 : Submodule F A) (Y2 : Submodule F B) (Y3 : Submodule F C) (L : ℕ)
    (𝒬AB : Submodule F (Bil F A B)) (𝒬AC : Submodule F (Bil F A C))
    (𝒬BC : Submodule F (Bil F B C)) (𝒯 : Submodule F (Tri F A B C)) : Prop :=
  ∀ T : Submodule F (Tri F A B C), T ≤ 𝒯 → 0 < finrank F T → ∃ t ∈ T,
    ∀ (N1 : Submodule F A) (N2 : Submodule F B) (N3 : Submodule F C), N1 ≤ Y1 → N2 ≤ Y2 →
      N3 ≤ Y3 → Low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 t →
        L * finrank F T < cdim Y1 N1 + cdim Y2 N2 + cdim Y3 N3

end Tern

theorem b3_arith {L C₂ lam c w N : ℕ} (hL : 12 * C₂ + 10 ≤ L)
    (h1 : L * lam ≤ 4 * (c + lam) + 3 * N + 4 * w)
    (h2 : L * N ≤ 4 * C₂ * (L * w + (c + lam))) :
    L * lam ≤ (24 * C₂ + 10) * (L * w + c) := by
  have hL0 : 0 < L := by omega
  have hA : L * (L * lam) ≤ L * (5 * c + 5 * lam + (12 * C₂ + 4) * w) := by
    have a1 := Nat.mul_le_mul_left L h1
    have a2 : 12 * C₂ * c ≤ L * c := Nat.mul_le_mul_right c (by omega)
    have a3 : 12 * C₂ * lam ≤ L * lam := Nat.mul_le_mul_right lam (by omega)
    nlinarith
  have hB : L * lam ≤ 5 * c + 5 * lam + (12 * C₂ + 4) * w := Nat.le_of_mul_le_mul_left hA hL0
  have hC : 10 * lam ≤ L * lam := Nat.mul_le_mul_right lam (by omega)
  have hD : w ≤ L * w := Nat.le_mul_of_pos_left w hL0
  have hE : (24 * C₂ + 8) * w ≤ (24 * C₂ + 8) * (L * w) := Nat.mul_le_mul_left _ hD
  nlinarith

section Slot

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type}

/-- The same data with a smaller relation box. -/
def Setup.restrict (S : Setup F X1 X2 X3 X4 E2 E3 E4) (M : Box4 F X1 X2 X3 X4)
    (hM : M.le S.X) : Setup F X1 X2 X3 X4 E2 E3 E4 :=
  { S with X := M, hXY := Box4.le_trans hM S.hXY }

/-- The data relabelled by the cycle `1' = 3, 2' = 1, 3' = 2`. -/
def Setup.cyc3 (S : Setup F X1 X2 X3 X4 E2 E3 E4) : Setup F X3 X1 X2 X4 E3 E4 E2 where
  Y := ⟨S.Y.s3, S.Y.s1, S.Y.s2, S.Y.s4⟩
  X := ⟨S.X.s3, S.X.s1, S.X.s2, S.X.s4⟩
  hXY := ⟨S.hXY.2.2.1, S.hXY.1, S.hXY.2.1, S.hXY.2.2.2⟩
  L := S.L
  𝒬12 := flS S.𝒬13
  𝒬13 := flS S.𝒬23
  𝒬14 := S.𝒬34
  𝒬23 := S.𝒬12
  𝒬24 := S.𝒬14
  𝒬34 := S.𝒬24
  h12 := slopeS_flip S.h13
  h13 := slopeS_flip S.h23
  h14 := S.h34
  h23 := S.h12
  h24 := S.h14
  h34 := S.h24
  A2 := fun e => fl (S.A3 e)
  B2 := S.B3
  A3 := fun e => fl (S.B4 e)
  B3 := S.A4
  A4 := S.B2
  B4 := S.A2

/-- The data relabelled by the cycle `1' = 4, 2' = 1, 3' = 2, 4' = 3`. -/
def Setup.cyc4 (S : Setup F X1 X2 X3 X4 E2 E3 E4) : Setup F X4 X1 X2 X3 E4 E3 E2 where
  Y := ⟨S.Y.s4, S.Y.s1, S.Y.s2, S.Y.s3⟩
  X := ⟨S.X.s4, S.X.s1, S.X.s2, S.X.s3⟩
  hXY := ⟨S.hXY.2.2.2, S.hXY.1, S.hXY.2.1, S.hXY.2.2.1⟩
  L := S.L
  𝒬12 := flS S.𝒬14
  𝒬13 := flS S.𝒬24
  𝒬14 := flS S.𝒬34
  𝒬23 := S.𝒬12
  𝒬24 := S.𝒬13
  𝒬34 := S.𝒬23
  h12 := slopeS_flip S.h14
  h13 := slopeS_flip S.h24
  h14 := slopeS_flip S.h34
  h23 := S.h12
  h24 := S.h13
  h34 := S.h23
  A2 := fun e => fl (S.A4 e)
  B2 := S.B4
  A3 := fun e => fl (S.B3 e)
  B3 := S.A3
  A4 := fun e => fl (S.B2 e)
  B4 := S.A2

variable [Fintype E2] [Fintype E3] [Fintype E4]

/-- **A syzygy with a remainder** `ρ` (for (B3): the ternary terms):
`∑_t (Φτ^{1t} + Φσ^{uv}) + ρ = ∑_e A_e B_e` on `X`. -/
def Setup.IsSyzR (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (ρ : X1 → X2 → X3 → X4 → F) : Prop :=
  (∀ c p, τ2 c p ∈ S.𝒬12) ∧ (∀ c p, τ3 c p ∈ S.𝒬13) ∧ (∀ c p, τ4 c p ∈ S.𝒬14) ∧
  (∀ a b, σ23 a b ∈ S.𝒬23) ∧ (∀ a b, σ24 a b ∈ S.𝒬24) ∧ (∀ a b, σ34 a b ∈ S.𝒬34) ∧
  ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
    (τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
      (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3) + ρ x1 x2 x3 x4 =
    ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
      ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3

theorem Setup.IsSyzR.swap12 {S : Setup F X1 X2 X3 X4 E2 E3 E4}
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    {ρ : X1 → X2 → X3 → X4 → F} (h : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 ρ) :
    S.swap12.IsSyzR (fi τ2) σ23 σ24 τ3 τ4 σ34.flip (fun y2 y1 x3 x4 => ρ y1 y2 x3 x4) := by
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

theorem Setup.IsSyzR.cyc3 {S : Setup F X1 X2 X3 X4 E2 E3 E4}
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    {ρ : X1 → X2 → X3 → X4 → F} (h : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 ρ) :
    S.cyc3.IsSyzR (fi τ3) (fi σ23) σ34 τ2 τ4.flip σ24.flip
      (fun y3 y1 y2 x4 => ρ y1 y2 y3 x4) := by
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := h
  refine ⟨fun c p => fl_mem (hτ3 c p), fun c p => fl_mem (hσ23 c p), hσ34, hτ2,
    fun a b => hτ4 b a, fun a b => hσ24 b a, ?_⟩
  intro y3 hy3 y1 hy1 y2 hy2 x4 hx4
  have := hrel y1 hy1 y2 hy2 y3 hy3 x4 hx4
  simp only [Setup.cyc3, fi_apply4, LinearMap.flip_apply, fl_apply]
  have e3 : ∑ e, S.B4 e y2 y3 * S.A4 e y1 x4 = ∑ e, S.A4 e y1 x4 * S.B4 e y2 y3 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  have e4 : ∑ e, S.B2 e y3 x4 * S.A2 e y1 y2 = ∑ e, S.A2 e y1 y2 * S.B2 e y3 x4 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [e3, e4]
  linear_combination this

theorem Setup.IsSyzR.cyc4 {S : Setup F X1 X2 X3 X4 E2 E3 E4}
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    {ρ : X1 → X2 → X3 → X4 → F} (h : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 ρ) :
    S.cyc4.IsSyzR (fi τ4) (fi σ24) (fi σ34) τ2.flip τ3.flip σ23.flip
      (fun y4 y1 y2 y3 => ρ y1 y2 y3 y4) := by
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := h
  refine ⟨fun c p => fl_mem (hτ4 c p), fun c p => fl_mem (hσ24 c p),
    fun c p => fl_mem (hσ34 c p), fun a b => hτ2 b a, fun a b => hτ3 b a,
    fun a b => hσ23 b a, ?_⟩
  intro y4 hy4 y1 hy1 y2 hy2 y3 hy3
  have := hrel y1 hy1 y2 hy2 y3 hy3 y4 hy4
  simp only [Setup.cyc4, fi_apply4, LinearMap.flip_apply, fl_apply]
  have e3 : ∑ e, S.B3 e y2 y4 * S.A3 e y1 y3 = ∑ e, S.A3 e y1 y3 * S.B3 e y2 y4 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  have e4 : ∑ e, S.B2 e y3 y4 * S.A2 e y1 y2 = ∑ e, S.A2 e y1 y2 * S.B2 e y3 y4 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [e3, e4]
  linear_combination this

/-- A subspace of small codimension on which finitely many forms `A e (x₁, ·)` vanish. -/
theorem exists_ker_fam {A B : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B] {Ee : Type} [Fintype Ee]
    (Ae : Ee → Bil F A B) (x : A) :
    ∃ Z : Submodule F B, (∀ V : Submodule F B, cdim V Z ≤ Fintype.card Ee) ∧
      ∀ c ∈ Z, ∀ e, Ae e x c = 0 := by
  obtain ⟨Z, hZc, hZ⟩ := exists_ker_sub (M := Bil F A B) (Submodule.span F (Set.range Ae))
    (evL x)
  exact ⟨Z, fun V => (hZc V).trans (finrank_range_le_card (R := F) Ae),
    fun c hc e => hZ c hc _ (Submodule.subset_span ⟨e, rfl⟩)⟩

/-- **(B3), one slot.**  A syzygy with remainder `ρ`; `M ≤ X` is a box such that on
`X₁ × M₂ × M₃ × M₄` the remainder is the ternary term `θ(x₁)(x₂,x₃,x₄)`, and `θ` vanishes on `M₁`.
Then, with `n` the cost of (B2) on `M`, `L rk(θ|_{X₁}) ≤ codim(M ≤ Y) + 3n + w`. -/
theorem b3_slot {L₀ C₂ : ℕ} (hB2 : B2Stmt F L₀ C₂) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : L₀ ≤ S.L)
    {τ2 : Ten F X3 X4 X1 X2} {τ3 : Ten F X2 X4 X1 X3} {τ4 : Ten F X2 X3 X1 X4}
    {σ23 : Ten F X1 X4 X2 X3} {σ24 : Ten F X1 X3 X2 X4} {σ34 : Ten F X1 X2 X3 X4}
    {ρ : X1 → X2 → X3 → X4 → F} (hsyz : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 ρ)
    (𝒯 : Submodule F (Tri F X2 X3 X4))
    (hT : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯)
    (θ : X1 →ₗ[F] Tri F X2 X3 X4) (hθ : ∀ x, θ x ∈ 𝒯) (M : Box4 F X1 X2 X3 X4)
    (hM : M.le S.X)
    (hρ : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ M.s2, ∀ x3 ∈ M.s3, ∀ x4 ∈ M.s4,
      ρ x1 x2 x3 x4 = θ x1 x2 x3 x4)
    (hθM : ∀ x1 ∈ M.s1, θ x1 = 0) :
    ∃ n : ℕ, S.L * n ≤ C₂ * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) +
        cd4 S.Y M) ∧
      S.L * cdim S.X.s1 (LinearMap.ker θ) ≤
        cd4 S.Y M + 3 * n + (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) := by
  classical
  obtain ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, hrel⟩ := hsyz
  have hsyzM : (S.restrict M hM).IsSyz τ2 τ3 τ4 σ23 σ24 σ34 := by
    refine ⟨hτ2, hτ3, hτ4, hσ23, hσ24, hσ34, ?_⟩
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4
    have h1 := hrel x1 (hM.1 hx1) x2 (hM.2.1 hx2) x3 (hM.2.2.1 hx3) x4 (hM.2.2.2 hx4)
    have h2 := hρ x1 (hM.1 hx1) x2 hx2 x3 hx3 x4 hx4
    rw [h2, hθM x1 hx1] at h1
    simp only [LinearMap.zero_apply, add_zero] at h1
    exact h1
  obtain ⟨n, p2, p3, p4, -, -, -, hn⟩ := hB2 X1 X2 X3 X4 E2 E3 E4 (S.restrict M hM) hL
    τ2 τ3 τ4 σ23 σ24 σ34 hsyzM
  refine ⟨n, hn, ?_⟩
  rw [cdim_ker]
  rcases Nat.eq_zero_or_pos (finrank F ↥(S.X.s1.map θ)) with h0 | hpos
  · rw [h0]; simp
  obtain ⟨t, htT, hslope⟩ := hT (S.X.s1.map θ) (by rintro _ ⟨x, -, rfl⟩; exact hθ x) hpos
  obtain ⟨x1, hx1, rfl⟩ := htT
  obtain ⟨Kz2, D2, BC2, BP2, a1, a2, a3, a4, a5, a6, a7⟩ := p2
  obtain ⟨Kz3, D3, BC3, BP3, b1, b2, b3, b4, b5, b6, b7⟩ := p3
  obtain ⟨Kz4, D4, BC4, BP4, c1, c2, c3, c4, c5, c6, c7⟩ := p4
  change BC2 ≤ M.s3 at a4; change BP2 ≤ M.s4 at a5
  change BC3 ≤ M.s2 at b4; change BP3 ≤ M.s4 at b5
  change BC4 ≤ M.s2 at c4; change BP4 ≤ M.s3 at c5
  change finrank F D2 + cdim M.s3 BC2 + cdim M.s4 BP2 ≤ n at a7
  change finrank F D3 + cdim M.s2 BC3 + cdim M.s4 BP3 ≤ n at b7
  change finrank F D4 + cdim M.s2 BC4 + cdim M.s3 BP4 ≤ n at c7
  obtain ⟨Z2, hZ2c, hZ2⟩ := exists_ker_sub (M := Bil F X1 X2) D2 (evL x1)
  obtain ⟨Z3, hZ3c, hZ3⟩ := exists_ker_sub (M := Bil F X1 X3) D3 (evL x1)
  obtain ⟨Z4, hZ4c, hZ4⟩ := exists_ker_sub (M := Bil F X1 X4) D4 (evL x1)
  obtain ⟨W2, hW2c, hW2⟩ := exists_ker_fam S.A2 x1
  obtain ⟨W3, hW3c, hW3⟩ := exists_ker_fam S.A3 x1
  obtain ⟨W4, hW4c, hW4⟩ := exists_ker_fam S.A4 x1
  have hY := S.hXY
  have key := hslope (BC3 ⊓ BC4 ⊓ Z2 ⊓ W2) (BC2 ⊓ BP4 ⊓ Z3 ⊓ W3) (BP2 ⊓ BP3 ⊓ Z4 ⊓ W4)
    (fun x hx => hY.2.1 (hM.2.1 (b4 hx.1.1.1))) (fun x hx => hY.2.2.1 (hM.2.2.1 (a4 hx.1.1.1)))
    (fun x hx => hY.2.2.2 (hM.2.2.2 (a5 hx.1.1.1)))
    ⟨tr Kz4 x1 - σ23 x1, tr Kz3 x1 - σ24 x1, tr Kz2 x1 - σ34 x1,
      fun x => sub_mem (c2 x1 x) (hσ23 x1 x), fun x => sub_mem (b2 x1 x) (hσ24 x1 x),
      fun x => sub_mem (a2 x1 x) (hσ34 x1 x), ?_⟩
  · have d2 : cdim S.Y.s2 (BC3 ⊓ BC4 ⊓ Z2 ⊓ W2) ≤ cdim S.Y.s2 M.s2 + cdim M.s2 BC3 +
        cdim M.s2 BC4 + finrank F D2 + Fintype.card E2 := by
      have e1 := cdim_chain' S.Y.s2 (V' := M.s2) (A := BC3 ⊓ BC4 ⊓ Z2 ⊓ W2)
        (fun x hx => b4 hx.1.1.1)
      have e2 := cdim_inf_le M.s2 (BC3 ⊓ BC4 ⊓ Z2) W2
      have e3 := cdim_inf_le M.s2 (BC3 ⊓ BC4) Z2
      have e4 := cdim_inf_le M.s2 BC3 BC4
      have e5 := hZ2c M.s2
      have e6 := hW2c M.s2
      omega
    have d3 : cdim S.Y.s3 (BC2 ⊓ BP4 ⊓ Z3 ⊓ W3) ≤ cdim S.Y.s3 M.s3 + cdim M.s3 BC2 +
        cdim M.s3 BP4 + finrank F D3 + Fintype.card E3 := by
      have e1 := cdim_chain' S.Y.s3 (V' := M.s3) (A := BC2 ⊓ BP4 ⊓ Z3 ⊓ W3)
        (fun x hx => a4 hx.1.1.1)
      have e2 := cdim_inf_le M.s3 (BC2 ⊓ BP4 ⊓ Z3) W3
      have e3 := cdim_inf_le M.s3 (BC2 ⊓ BP4) Z3
      have e4 := cdim_inf_le M.s3 BC2 BP4
      have e5 := hZ3c M.s3
      have e6 := hW3c M.s3
      omega
    have d4 : cdim S.Y.s4 (BP2 ⊓ BP3 ⊓ Z4 ⊓ W4) ≤ cdim S.Y.s4 M.s4 + cdim M.s4 BP2 +
        cdim M.s4 BP3 + finrank F D4 + Fintype.card E4 := by
      have e1 := cdim_chain' S.Y.s4 (V' := M.s4) (A := BP2 ⊓ BP3 ⊓ Z4 ⊓ W4)
        (fun x hx => a5 hx.1.1.1)
      have e2 := cdim_inf_le M.s4 (BP2 ⊓ BP3 ⊓ Z4) W4
      have e3 := cdim_inf_le M.s4 (BP2 ⊓ BP3) Z4
      have e4 := cdim_inf_le M.s4 BP2 BP3
      have e5 := hZ4c M.s4
      have e6 := hW4c M.s4
      omega
    have hcd : cd4 S.Y M = cdim S.Y.s1 M.s1 + cdim S.Y.s2 M.s2 + cdim S.Y.s3 M.s3 +
        cdim S.Y.s4 M.s4 := rfl
    omega
  · rintro x2 ⟨⟨⟨hx2a, hx2b⟩, hx2z⟩, hx2w⟩ x3 ⟨⟨⟨hx3a, hx3b⟩, hx3z⟩, hx3w⟩ x4
      ⟨⟨⟨hx4a, hx4b⟩, hx4z⟩, hx4w⟩
    have h1 := hrel x1 hx1 x2 (hM.2.1 (b4 hx2a)) x3 (hM.2.2.1 (a4 hx3a)) x4
      (hM.2.2.2 (a5 hx4a))
    have h2 := hρ x1 hx1 x2 (b4 hx2a) x3 (a4 hx3a) x4 (a5 hx4a)
    have g2 : τ2 x3 x4 x1 x2 + Kz2 x3 x4 x1 x2 = 0 := hZ2 x2 hx2z _ (a6 x3 hx3a x4 hx4a)
    have g3 : τ3 x2 x4 x1 x3 + Kz3 x2 x4 x1 x3 = 0 := hZ3 x3 hx3z _ (b6 x2 hx2a x4 hx4b)
    have g4 : τ4 x2 x3 x1 x4 + Kz4 x2 x3 x1 x4 = 0 := hZ4 x4 hx4z _ (c6 x2 hx2b x3 hx3b)
    have z2 : ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [hW2 x2 hx2w e, zero_mul]
    have z3 : ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [hW3 x3 hx3w e, zero_mul]
    have z4 : ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [hW4 x4 hx4w e, zero_mul]
    rw [z2, z3, z4, h2] at h1
    simp only [LinearMap.sub_apply, tr_apply]
    linear_combination h1 - g2 - g3 - g4

end Slot

/-- **(B3) at arity four** as a statement about the field `F` with constants `L₁`, `C₃`: for a
syzygy with ternary terms `θ_v : X_v → 𝒯_v` (ternary label spaces of slope `L ≥ L₁` for the
relative slice rank), the ranks `λ_v` of the `θ_v` on `X` satisfy
`L ∑ λ_v ≤ C₃ (L w + c)`, i.e. `∑ λ_v ≤ C₃ (w + c / L)`. -/
def B3Stmt (F : Type) [Field F] [Fintype F] (L₁ C₃ : ℕ) : Prop :=
  ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
    [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
    [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
    (E2 E3 E4 : Type) [Fintype E2] [Fintype E3] [Fintype E4]
    (S : Setup F X1 X2 X3 X4 E2 E3 E4), L₁ ≤ S.L →
    ∀ (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
      (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3)),
      SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1 →
      SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2 →
      SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3 →
      SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4 →
    ∀ (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
      (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
      (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
      (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3),
      (∀ x, θ1 x ∈ 𝒯1) → (∀ x, θ2 x ∈ 𝒯2) → (∀ x, θ3 x ∈ 𝒯3) → (∀ x, θ4 x ∈ 𝒯4) →
      S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 (fun x1 x2 x3 x4 =>
        θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) →
      S.L * (cdim S.X.s1 (LinearMap.ker θ1) + cdim S.X.s2 (LinearMap.ker θ2) +
          cdim S.X.s3 (LinearMap.ker θ3) + cdim S.X.s4 (LinearMap.ker θ4)) ≤
        C₃ * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X)

/-- **(B3) follows from (B2).** -/
theorem b3_of_b2 {F : Type} [Field F] [Fintype F] {L₀ C₂ : ℕ} (hB2 : B2Stmt F L₀ C₂) :
    B3Stmt F (max L₀ (12 * C₂ + 10)) (24 * C₂ + 10) := by
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ E2 E3 E4 _ _ _ S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4
    τ2 τ3 τ4 σ23 σ24 σ34 θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4 hsyz
  have hL0 : L₀ ≤ S.L := (le_max_left _ _).trans hL
  have hL1 : 12 * C₂ + 10 ≤ S.L := (le_max_right _ _).trans hL
  set M : Box4 F X1 X2 X3 X4 := ⟨S.X.s1 ⊓ LinearMap.ker θ1, S.X.s2 ⊓ LinearMap.ker θ2,
    S.X.s3 ⊓ LinearMap.ker θ3, S.X.s4 ⊓ LinearMap.ker θ4⟩ with hMdef
  have hM : M.le S.X := ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
  have k1 : ∀ x ∈ M.s1, θ1 x = 0 := fun x hx => LinearMap.mem_ker.1 hx.2
  have k2 : ∀ x ∈ M.s2, θ2 x = 0 := fun x hx => LinearMap.mem_ker.1 hx.2
  have k3 : ∀ x ∈ M.s3, θ3 x = 0 := fun x hx => LinearMap.mem_ker.1 hx.2
  have k4 : ∀ x ∈ M.s4, θ4 x = 0 := fun x hx => LinearMap.mem_ker.1 hx.2
  have hcdM : cd4 S.Y M ≤ cd4 S.Y S.X + (cdim S.X.s1 (LinearMap.ker θ1) +
      cdim S.X.s2 (LinearMap.ker θ2) + cdim S.X.s3 (LinearMap.ker θ3) +
      cdim S.X.s4 (LinearMap.ker θ4)) := by
    have e1 := cd4_chain (K := S.Y) hM
    have e2 : cd4 S.X M = cdim S.X.s1 (LinearMap.ker θ1) +
      cdim S.X.s2 (LinearMap.ker θ2) + cdim S.X.s3 (LinearMap.ker θ3) +
      cdim S.X.s4 (LinearMap.ker θ4) := by
      simp only [cd4, hMdef, cdim_inf_self']
    omega
  -- slot 1
  obtain ⟨n1, hn1, r1⟩ := b3_slot hB2 S hL0 hsyz 𝒯1 hT1 θ1 hθ1 M hM
    (fun x1 _ x2 hx2 x3 hx3 x4 hx4 => by
      simp [k2 x2 hx2, k3 x3 hx3, k4 x4 hx4]) k1
  -- slot 2
  obtain ⟨n2, hn2, r2⟩ := b3_slot hB2 S.swap12 hL0 hsyz.swap12 𝒯2 hT2 θ2 hθ2
    ⟨M.s2, M.s1, M.s3, M.s4⟩ ⟨hM.2.1, hM.1, hM.2.2.1, hM.2.2.2⟩
    (fun x2 _ x1 hx1 x3 hx3 x4 hx4 => by
      simp [k1 x1 hx1, k3 x3 hx3, k4 x4 hx4]) k2
  -- slot 3
  obtain ⟨n3, hn3, r3⟩ := b3_slot hB2 S.cyc3 hL0 hsyz.cyc3 𝒯3 hT3 θ3 hθ3
    ⟨M.s3, M.s1, M.s2, M.s4⟩ ⟨hM.2.2.1, hM.1, hM.2.1, hM.2.2.2⟩
    (fun x3 _ x1 hx1 x2 hx2 x4 hx4 => by
      simp [k1 x1 hx1, k2 x2 hx2, k4 x4 hx4]) k3
  -- slot 4
  obtain ⟨n4, hn4, r4⟩ := b3_slot hB2 S.cyc4 hL0 hsyz.cyc4 𝒯4 hT4 θ4 hθ4
    ⟨M.s4, M.s1, M.s2, M.s3⟩ ⟨hM.2.2.2, hM.1, hM.2.1, hM.2.2.1⟩
    (fun x4 _ x1 hx1 x2 hx2 x3 hx3 => by
      simp [k1 x1 hx1, k2 x2 hx2, k3 x3 hx3]) k4
  have c2 : cd4 S.swap12.Y ⟨M.s2, M.s1, M.s3, M.s4⟩ = cd4 S.Y M := by
    simp only [Setup.swap12, cd4]; ring
  have c3 : cd4 S.cyc3.Y ⟨M.s3, M.s1, M.s2, M.s4⟩ = cd4 S.Y M := by
    simp only [Setup.cyc3, cd4]; ring
  have c4 : cd4 S.cyc4.Y ⟨M.s4, M.s1, M.s2, M.s3⟩ = cd4 S.Y M := by
    simp only [Setup.cyc4, cd4]; ring
  have hn2' : S.L * n2 ≤ C₂ * (S.L * (Fintype.card E2 + Fintype.card E4 + Fintype.card E3) +
    cd4 S.Y M) := by rw [← c2]; exact hn2
  have hn3' : S.L * n3 ≤ C₂ * (S.L * (Fintype.card E3 + Fintype.card E4 + Fintype.card E2) +
    cd4 S.Y M) := by rw [← c3]; exact hn3
  have hn4' : S.L * n4 ≤ C₂ * (S.L * (Fintype.card E4 + Fintype.card E3 + Fintype.card E2) +
    cd4 S.Y M) := by rw [← c4]; exact hn4
  have r2' : S.L * cdim S.X.s2 (LinearMap.ker θ2) ≤ cd4 S.Y M + 3 * n2 +
    (Fintype.card E2 + Fintype.card E4 + Fintype.card E3) := by rw [← c2]; exact r2
  have r3' : S.L * cdim S.X.s3 (LinearMap.ker θ3) ≤ cd4 S.Y M + 3 * n3 +
    (Fintype.card E3 + Fintype.card E4 + Fintype.card E2) := by rw [← c3]; exact r3
  have r4' : S.L * cdim S.X.s4 (LinearMap.ker θ4) ≤ cd4 S.Y M + 3 * n4 +
    (Fintype.card E4 + Fintype.card E3 + Fintype.card E2) := by rw [← c4]; exact r4
  have w2 : Fintype.card E2 + Fintype.card E4 + Fintype.card E3 =
    Fintype.card E2 + Fintype.card E3 + Fintype.card E4 := by omega
  have w3 : Fintype.card E3 + Fintype.card E4 + Fintype.card E2 =
    Fintype.card E2 + Fintype.card E3 + Fintype.card E4 := by omega
  have w4 : Fintype.card E4 + Fintype.card E3 + Fintype.card E2 =
    Fintype.card E2 + Fintype.card E3 + Fintype.card E4 := by omega
  rw [w2] at hn2' r2'
  rw [w3] at hn3' r3'
  rw [w4] at hn4' r4'
  clear hn2 hn3 hn4 r2 r3 r4 c2 c3 c4 w2 w3 w4
  generalize Fintype.card E2 + Fintype.card E3 + Fintype.card E4 = w at *
  generalize cdim S.X.s1 (LinearMap.ker θ1) = lam1 at *
  generalize cdim S.X.s2 (LinearMap.ker θ2) = lam2 at *
  generalize cdim S.X.s3 (LinearMap.ker θ3) = lam3 at *
  generalize cdim S.X.s4 (LinearMap.ker θ4) = lam4 at *
  generalize cd4 S.Y M = cM at *
  have hmono : C₂ * (S.L * w + cM) ≤
      C₂ * (S.L * w + (cd4 S.Y S.X + (lam1 + lam2 + lam3 + lam4))) :=
    Nat.mul_le_mul_left _ (by omega)
  refine b3_arith (N := n1 + n2 + n3 + n4) hL1 ?_ ?_
  · have e : S.L * (lam1 + lam2 + lam3 + lam4) =
        S.L * lam1 + S.L * lam2 + S.L * lam3 + S.L * lam4 := by ring
    omega
  · have e : S.L * (n1 + n2 + n3 + n4) = S.L * n1 + S.L * n2 + S.L * n3 + S.L * n4 := by ring
    have e' : 4 * C₂ * (S.L * w + (cd4 S.Y S.X + (lam1 + lam2 + lam3 + lam4))) =
        4 * (C₂ * (S.L * w + (cd4 S.Y S.X + (lam1 + lam2 + lam3 + lam4)))) := by ring
    rw [e, e']
    omega

/-- **(B3) at arity four** (every finite field with at least three elements). -/
theorem b3_four {F : Type} [Field F] [Fintype F] (hF : 3 ≤ Fintype.card F) :
    B3Stmt F 866602 1733194 := by
  have h := b3_of_b2 (b2_four hF)
  norm_num at h
  exact h

end RestrictedKAP.PIT.Thm14
