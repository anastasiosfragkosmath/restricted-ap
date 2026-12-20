module

public import RestrictedKAP.PIT.Thm14S4TTri
public import RestrictedKAP.PIT.Thm14S4TReg

/-!
# (S4): the packaged theorem (balanced cuts at arity four)

Everything here is proved (no `sorry`).  This is stage (S4) of the plan of `Thm14B.lean`
(see the docstring of `Thm14S4.lean` for the pen-and-paper proof), in the dual language.

## Data

* `Fixed4`: the fixed list in dual form: a box `Y`, six spaces `𝒬^{st}` of strict slope `L` on
  `Y` (`SlopeS`), four ternary spaces `𝒯_v` of slope `L` for the relative slice rank (`SlopeT`).
* `Table Φ K R`: a canonical table on the labels `Λ`.  For every label `h ∈ K`: a 4-linear form
  `T h` (additive on `K`), a box `U h ≤ Y` of codimension `≤ R` (the kernels of the unary factors
  of the slices), an element `F_h = ∑ Φτ^{st}_h + ∑ Φθ_{v,h}` of the old ideal and, for each of
  the three balanced cuts, a component `C^γ_h = ∑_{i < R} A^γ_{h,i} ⊗ B^γ_{h,i}`, with
  `T h = F_h + ∑_γ C^γ_h` on `U h`.
* `Rep 𝒟^{st} θ N T k₂ k₃ k₄` (the output state): on the box `N`,
  `T = ∑ Φρ^{st} + ∑ Φθ_v + ∑_γ (k_γ products on the cut γ)`, `ρ^{st}` with values in `𝒟^{st}`.

## Results

* `table_tri` (step 1): for `h, a ∈ K` the three triangles `C^γ_{h+a} - C^γ_h - C^γ_a` are, on a
  common box of cost `≤ Ct (1 + R)`, in `𝒬^{st} ⊗ W_{uv} + W_{st} ⊗ 𝒬^{uv}` (`Ct` depends on `p`
  only).  This is the hypothesis `htri` of the compression, for the three cuts.
* `s4_cuts` (steps 2-3): for every `n` there are three lists of `n` anchors in `K` and `r` with
  `(2p - 1)^n r ≤ p^n R` such that every `h ∈ K` has a box `N_h ≤ Y` of codimension
  `≤ R + 3 budget p (Ct (1 + R)) n` with
  `Rep (𝒬^{st} + span of the anchors' supports) θ_h N_h (T h) k₂ k₃ k₄`, `k_γ ≤ r`:
  `T_h = (fixed ideal: old lists and ≤ 6 n R new binary forms)
       + (form vanishing on N_h: moving unaries of dimension O_{p,n}(1 + R))
       + (≤ 3 (p/(2p-1))^n R binary-binary products)`.
* `s4_packaged`: the same after the binary regularization (`regularize_new`): for `6 L' ≤ L` a
  box `Y' ≤ Y` of codimension `≤ 12 L' n R` and spaces `𝒮^{st}` of **strict** slope `L'` on `Y'`
  with `𝒮^{st} ≤ 𝒬^{st} + span(anchors) ≤ 𝒮^{st} + van Y'`, and `Rep 𝒮^{st} θ_h N_h (T h) k₂ k₃ k₄`
  on boxes `N_h ≤ Y'` of codimension `≤ R + 3 budget p (Ct (1 + R)) n` in `Y'`.

Not provided (see the report): the slopes `SlopeT` of the old ternary spaces `𝒯_v` relative to
the *enlarged* binary lists `𝒮^{st}` on `Y'` (this belongs to the unary stages (S5)), and the
element-wise form of the slope of `𝒮^{st}` (here: the common-box form `SlopeS`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S4T
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors
  RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4

section Defs

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- **The fixed list at arity four, dual form**: a box `Y`, six spaces of bilinear forms of
strict slope `L` on `Y`, four spaces of trilinear forms of slope `L` for the relative slice
rank. -/
structure Fixed4 (F : Type) [Field F] (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module F X1]
    [FiniteDimensional F X1] [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
    [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3] [AddCommGroup X4] [Module F X4]
    [FiniteDimensional F X4] where
  Y : Box4 F X1 X2 X3 X4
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
  𝒯1 : Submodule F (Tri F X2 X3 X4)
  𝒯2 : Submodule F (Tri F X1 X3 X4)
  𝒯3 : Submodule F (Tri F X1 X2 X4)
  𝒯4 : Submodule F (Tri F X1 X2 X3)
  hT1 : SlopeT Y.s2 Y.s3 Y.s4 L 𝒬23 𝒬24 𝒬34 𝒯1
  hT2 : SlopeT Y.s1 Y.s3 Y.s4 L 𝒬13 𝒬14 𝒬34 𝒯2
  hT3 : SlopeT Y.s1 Y.s2 Y.s4 L 𝒬12 𝒬14 𝒬24 𝒯3
  hT4 : SlopeT Y.s1 Y.s2 Y.s3 L 𝒬12 𝒬13 𝒬23 𝒯4

/-- The `Setup` of a fixed list, a sub-box and error products. -/
def Fixed4.setup (Φ : Fixed4 F X1 X2 X3 X4) {E2 E3 E4 : Type} (X : Box4 F X1 X2 X3 X4)
    (hXY : X.le Φ.Y) (A2 : E2 → Bil F X1 X2) (B2 : E2 → Bil F X3 X4) (A3 : E3 → Bil F X1 X3)
    (B3 : E3 → Bil F X2 X4) (A4 : E4 → Bil F X1 X4) (B4 : E4 → Bil F X2 X3) :
    Setup F X1 X2 X3 X4 E2 E3 E4 where
  Y := Φ.Y
  X := X
  hXY := hXY
  L := Φ.L
  𝒬12 := Φ.𝒬12
  𝒬13 := Φ.𝒬13
  𝒬14 := Φ.𝒬14
  𝒬23 := Φ.𝒬23
  𝒬24 := Φ.𝒬24
  𝒬34 := Φ.𝒬34
  h12 := Φ.h12
  h13 := Φ.h13
  h14 := Φ.h14
  h23 := Φ.h23
  h24 := Φ.h24
  h34 := Φ.h34
  A2 := A2
  B2 := B2
  A3 := A3
  B3 := B3
  A4 := A4
  B4 := B4

/-- **A canonical table** on the labels `Λ` (see the file docstring). -/
structure Table {Λ : Type} [AddCommGroup Λ] [Module F Λ] (Φ : Fixed4 F X1 X2 X3 X4)
    (K : Submodule F Λ) (R : ℕ) where
  T : Λ → Ten F X1 X2 X3 X4
  hadd : ∀ h ∈ K, ∀ a ∈ K, T (h + a) = T h + T a
  U : Λ → Box4 F X1 X2 X3 X4
  hUY : ∀ h ∈ K, (U h).le Φ.Y
  hUc : ∀ h ∈ K, cd4 Φ.Y (U h) ≤ R
  τ2 : Λ → Ten F X3 X4 X1 X2
  τ3 : Λ → Ten F X2 X4 X1 X3
  τ4 : Λ → Ten F X2 X3 X1 X4
  σ23 : Λ → Ten F X1 X4 X2 X3
  σ24 : Λ → Ten F X1 X3 X2 X4
  σ34 : Λ → Ten F X1 X2 X3 X4
  hτ2 : ∀ h ∈ K, ∀ c d, τ2 h c d ∈ Φ.𝒬12
  hτ3 : ∀ h ∈ K, ∀ c d, τ3 h c d ∈ Φ.𝒬13
  hτ4 : ∀ h ∈ K, ∀ c d, τ4 h c d ∈ Φ.𝒬14
  hσ23 : ∀ h ∈ K, ∀ a b, σ23 h a b ∈ Φ.𝒬23
  hσ24 : ∀ h ∈ K, ∀ a b, σ24 h a b ∈ Φ.𝒬24
  hσ34 : ∀ h ∈ K, ∀ a b, σ34 h a b ∈ Φ.𝒬34
  θ1 : Λ → X1 →ₗ[F] Tri F X2 X3 X4
  θ2 : Λ → X2 →ₗ[F] Tri F X1 X3 X4
  θ3 : Λ → X3 →ₗ[F] Tri F X1 X2 X4
  θ4 : Λ → X4 →ₗ[F] Tri F X1 X2 X3
  hθ1 : ∀ h ∈ K, ∀ x, θ1 h x ∈ Φ.𝒯1
  hθ2 : ∀ h ∈ K, ∀ x, θ2 h x ∈ Φ.𝒯2
  hθ3 : ∀ h ∈ K, ∀ x, θ3 h x ∈ Φ.𝒯3
  hθ4 : ∀ h ∈ K, ∀ x, θ4 h x ∈ Φ.𝒯4
  A2 : Λ → Fin R → Bil F X1 X2
  B2 : Λ → Fin R → Bil F X3 X4
  A3 : Λ → Fin R → Bil F X1 X3
  B3 : Λ → Fin R → Bil F X2 X4
  A4 : Λ → Fin R → Bil F X1 X4
  B4 : Λ → Fin R → Bil F X2 X3
  hrel : ∀ h ∈ K, ∀ x1 ∈ (U h).s1, ∀ x2 ∈ (U h).s2, ∀ x3 ∈ (U h).s3, ∀ x4 ∈ (U h).s4,
    T h x1 x2 x3 x4 =
      (τ2 h x3 x4 x1 x2 + σ34 h x1 x2 x3 x4) + (τ3 h x2 x4 x1 x3 + σ24 h x1 x3 x2 x4) +
        (τ4 h x2 x3 x1 x4 + σ23 h x1 x4 x2 x3) +
      (θ1 h x1 x2 x3 x4 + θ2 h x2 x1 x3 x4 + θ3 h x3 x1 x2 x4 + θ4 h x4 x1 x2 x3) +
      (∑ i, A2 h i x1 x2 * B2 h i x3 x4 + ∑ i, A3 h i x1 x3 * B3 h i x2 x4 +
        ∑ i, A4 h i x1 x4 * B4 h i x2 x3)

/-- **The output state of (S4)**: on the box `N`, `T` is an element of the ideal of the fixed
binary spaces `𝒟^{st}` (coefficients `ρ^{st}`), plus the ternary terms `Φθ_v`, plus `k₂`, `k₃`,
`k₄` binary-binary products on the cuts `12|34`, `13|24`, `14|23`. -/
def Rep (𝒟12 : Submodule F (Bil F X1 X2)) (𝒟13 : Submodule F (Bil F X1 X3))
    (𝒟14 : Submodule F (Bil F X1 X4)) (𝒟23 : Submodule F (Bil F X2 X3))
    (𝒟24 : Submodule F (Bil F X2 X4)) (𝒟34 : Submodule F (Bil F X3 X4))
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (N : Box4 F X1 X2 X3 X4) (T : Ten F X1 X2 X3 X4) (k2 k3 k4 : ℕ) : Prop :=
  ∃ (ρ2 : Ten F X3 X4 X1 X2) (ρ3 : Ten F X2 X4 X1 X3) (ρ4 : Ten F X2 X3 X1 X4)
    (ρ23 : Ten F X1 X4 X2 X3) (ρ24 : Ten F X1 X3 X2 X4) (ρ34 : Ten F X1 X2 X3 X4)
    (A2 : Fin k2 → Bil F X1 X2) (B2 : Fin k2 → Bil F X3 X4)
    (A3 : Fin k3 → Bil F X1 X3) (B3 : Fin k3 → Bil F X2 X4)
    (A4 : Fin k4 → Bil F X1 X4) (B4 : Fin k4 → Bil F X2 X3),
    ((∀ c d, ρ2 c d ∈ 𝒟12) ∧ (∀ c d, ρ3 c d ∈ 𝒟13) ∧ (∀ c d, ρ4 c d ∈ 𝒟14) ∧
      (∀ a b, ρ23 a b ∈ 𝒟23) ∧ (∀ a b, ρ24 a b ∈ 𝒟24) ∧ (∀ a b, ρ34 a b ∈ 𝒟34)) ∧
    ∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
      T x1 x2 x3 x4 =
        (ρ2 x3 x4 x1 x2 + ρ34 x1 x2 x3 x4) + (ρ3 x2 x4 x1 x3 + ρ24 x1 x3 x2 x4) +
          (ρ4 x2 x3 x1 x4 + ρ23 x1 x4 x2 x3) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) +
        (∑ j, A2 j x1 x2 * B2 j x3 x4 + ∑ j, A3 j x1 x3 * B3 j x2 x4 +
          ∑ j, A4 j x1 x4 * B4 j x2 x3)

/-- A tensor with values in `𝒟 ≤ 𝒮 + van N` agrees on `N` with a tensor with values in `𝒮`. -/
theorem retarget {A B C D : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B] [AddCommGroup C] [Module F C]
    [AddCommGroup D] [Module F D] {𝒟 𝒮 : Submodule F (Bil F A B)} {N1 : Submodule F A}
    {N2 : Submodule F B} (h : 𝒟 ≤ 𝒮 ⊔ van N1 N2) (ρ : Ten F C D A B) (hρ : ∀ c d, ρ c d ∈ 𝒟) :
    ∃ ρ' : Ten F C D A B, (∀ c d, ρ' c d ∈ 𝒮) ∧
      ∀ c d, ∀ a ∈ N1, ∀ b ∈ N2, ρ c d a b = ρ' c d a b := by
  obtain ⟨f, hf, hf'⟩ := exists_split 𝒮 (van N1 N2)
  refine ⟨ρ.compr₂ f, fun c d => hf _, fun c d a ha b hb => ?_⟩
  have := hf' _ (h (hρ c d)) a ha b hb
  simp only [LinearMap.sub_apply] at this
  rw [LinearMap.compr₂_apply]
  linear_combination this

/-- The output state passes to a sub-box and to fixed spaces that contain the old ones modulo
forms vanishing on the sub-box. -/
theorem Rep.change {𝒟12 𝒮12 : Submodule F (Bil F X1 X2)} {𝒟13 𝒮13 : Submodule F (Bil F X1 X3)}
    {𝒟14 𝒮14 : Submodule F (Bil F X1 X4)} {𝒟23 𝒮23 : Submodule F (Bil F X2 X3)}
    {𝒟24 𝒮24 : Submodule F (Bil F X2 X4)} {𝒟34 𝒮34 : Submodule F (Bil F X3 X4)}
    {θ1 : X1 →ₗ[F] Tri F X2 X3 X4} {θ2 : X2 →ₗ[F] Tri F X1 X3 X4}
    {θ3 : X3 →ₗ[F] Tri F X1 X2 X4} {θ4 : X4 →ₗ[F] Tri F X1 X2 X3}
    {N N' : Box4 F X1 X2 X3 X4} {T : Ten F X1 X2 X3 X4} {k2 k3 k4 : ℕ}
    (hN : N'.le N)
    (h12 : 𝒟12 ≤ 𝒮12 ⊔ van N'.s1 N'.s2) (h13 : 𝒟13 ≤ 𝒮13 ⊔ van N'.s1 N'.s3)
    (h14 : 𝒟14 ≤ 𝒮14 ⊔ van N'.s1 N'.s4) (h23 : 𝒟23 ≤ 𝒮23 ⊔ van N'.s2 N'.s3)
    (h24 : 𝒟24 ≤ 𝒮24 ⊔ van N'.s2 N'.s4) (h34 : 𝒟34 ≤ 𝒮34 ⊔ van N'.s3 N'.s4)
    (H : Rep 𝒟12 𝒟13 𝒟14 𝒟23 𝒟24 𝒟34 θ1 θ2 θ3 θ4 N T k2 k3 k4) :
    Rep 𝒮12 𝒮13 𝒮14 𝒮23 𝒮24 𝒮34 θ1 θ2 θ3 θ4 N' T k2 k3 k4 := by
  obtain ⟨ρ2, ρ3, ρ4, ρ23, ρ24, ρ34, A2, B2, A3, B3, A4, B4, ⟨m2, m3, m4, m23, m24, m34⟩, hrel⟩ :=
    H
  obtain ⟨ρ2', n2, e2⟩ := retarget h12 ρ2 m2
  obtain ⟨ρ3', n3, e3⟩ := retarget h13 ρ3 m3
  obtain ⟨ρ4', n4, e4⟩ := retarget h14 ρ4 m4
  obtain ⟨ρ23', n23, e23⟩ := retarget h23 ρ23 m23
  obtain ⟨ρ24', n24, e24⟩ := retarget h24 ρ24 m24
  obtain ⟨ρ34', n34, e34⟩ := retarget h34 ρ34 m34
  refine ⟨ρ2', ρ3', ρ4', ρ23', ρ24', ρ34', A2, B2, A3, B3, A4, B4, ⟨n2, n3, n4, n23, n24, n34⟩,
    fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
  rw [hrel x1 (hN.1 h1) x2 (hN.2.1 h2) x3 (hN.2.2.1 h3) x4 (hN.2.2.2 h4),
    e2 x3 x4 x1 h1 x2 h2, e3 x2 x4 x1 h1 x3 h3, e4 x2 x3 x1 h1 x4 h4, e23 x1 x4 x2 h2 x3 h3,
    e24 x1 x3 x2 h2 x4 h4, e34 x1 x2 x3 h3 x4 h4]

theorem tri_mem {A B C D Λ : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D] [AddCommGroup Λ] [Module F Λ]
    {K : Submodule F Λ} {𝒬 : Submodule F (Bil F A B)} (t : Λ → Ten F C D A B)
    (ht : ∀ h ∈ K, ∀ c d, t h c d ∈ 𝒬) {h a : Λ} (hh : h ∈ K) (ha : a ∈ K) (c : C) (d : D) :
    (t h + t a - t (h + a)) c d ∈ 𝒬 := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply]
  exact 𝒬.sub_mem (𝒬.add_mem (ht _ hh c d) (ht _ ha c d)) (ht _ (K.add_mem hh ha) c d)

theorem tri_mem1 {X M Λ : Type} [AddCommGroup X] [Module F X] [AddCommGroup M] [Module F M]
    [AddCommGroup Λ] [Module F Λ] {K : Submodule F Λ} {𝒯 : Submodule F M} (t : Λ → X →ₗ[F] M)
    (ht : ∀ h ∈ K, ∀ x, t h x ∈ 𝒯) {h a : Λ} (hh : h ∈ K) (ha : a ∈ K) (x : X) :
    (t h + t a - t (h + a)) x ∈ 𝒯 := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply]
  exact 𝒯.sub_mem (𝒯.add_mem (ht _ hh x) (ht _ ha x)) (ht _ (K.add_mem hh ha) x)

theorem cdim_inf4_le {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V a b c d : Submodule F E) :
    cdim V (a ⊓ b ⊓ c ⊓ d) ≤ cdim V a + cdim V b + cdim V c + cdim V d :=
  (cdim_inf_le V (a ⊓ b ⊓ c) d).trans (Nat.add_le_add_right (cdim_inf3_le V a b c) _)

end Defs

section Main

variable {p : ℕ} [Fact p.Prime]

/-- **(S4), step 1 for a canonical table**: the triangles of the three cut components are, on
a common box of cost `≤ Ct (1 + R)`, in `𝒬^{st} ⊗ W_{uv} + W_{st} ⊗ 𝒬^{uv}`.  `Ct` depends on `p`
only. -/
theorem table_tri (hp : 3 ≤ p) : ∃ Ct : ℕ,
    ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module (ZMod p) X1] [FiniteDimensional (ZMod p) X1]
      [AddCommGroup X2] [Module (ZMod p) X2] [FiniteDimensional (ZMod p) X2]
      [AddCommGroup X3] [Module (ZMod p) X3] [FiniteDimensional (ZMod p) X3]
      [AddCommGroup X4] [Module (ZMod p) X4] [FiniteDimensional (ZMod p) X4]
      (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ]
      (Φ : Fixed4 (ZMod p) X1 X2 X3 X4) (hL : 866602 ≤ Φ.L) (K : Submodule (ZMod p) Λ) (R : ℕ)
      (𝕋 : Table Φ K R), ∀ h ∈ K, ∀ a ∈ K,
      ∃ N : Box4 (ZMod p) X1 X2 X3 X4, cd4 Φ.Y N ≤ Ct * (1 + R) ∧
        ∃ (τ2' : Ten (ZMod p) X3 X4 X1 X2) (τ3' : Ten (ZMod p) X2 X4 X1 X3)
          (τ4' : Ten (ZMod p) X2 X3 X1 X4) (σ23' : Ten (ZMod p) X1 X4 X2 X3)
          (σ24' : Ten (ZMod p) X1 X3 X2 X4) (σ34' : Ten (ZMod p) X1 X2 X3 X4),
          ((∀ c d, τ2' c d ∈ Φ.𝒬12) ∧ (∀ c d, τ3' c d ∈ Φ.𝒬13) ∧ (∀ c d, τ4' c d ∈ Φ.𝒬14) ∧
            (∀ a b, σ23' a b ∈ Φ.𝒬23) ∧ (∀ a b, σ24' a b ∈ Φ.𝒬24) ∧
            (∀ a b, σ34' a b ∈ Φ.𝒬34)) ∧
          (∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
            ∑ i, 𝕋.A2 (h + a) i x1 x2 * 𝕋.B2 (h + a) i x3 x4 =
              ∑ i, 𝕋.A2 h i x1 x2 * 𝕋.B2 h i x3 x4 + ∑ i, 𝕋.A2 a i x1 x2 * 𝕋.B2 a i x3 x4 +
                τ2' x3 x4 x1 x2 + σ34' x1 x2 x3 x4) ∧
          (∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
            ∑ i, 𝕋.A3 (h + a) i x1 x3 * 𝕋.B3 (h + a) i x2 x4 =
              ∑ i, 𝕋.A3 h i x1 x3 * 𝕋.B3 h i x2 x4 + ∑ i, 𝕋.A3 a i x1 x3 * 𝕋.B3 a i x2 x4 +
                τ3' x2 x4 x1 x3 + σ24' x1 x3 x2 x4) ∧
          (∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
            ∑ i, 𝕋.A4 (h + a) i x1 x4 * 𝕋.B4 (h + a) i x2 x3 =
              ∑ i, 𝕋.A4 h i x1 x4 * 𝕋.B4 h i x2 x3 + ∑ i, 𝕋.A4 a i x1 x4 * 𝕋.B4 a i x2 x3 +
                τ4' x2 x3 x1 x4 + σ23' x1 x4 x2 x3) := by
  classical
  obtain ⟨Cx, hX⟩ := triangle (p := p) hp
  refine ⟨3 + 12 * 36923523516958 + 12 * Cx * (9 + 72 * 36923523516958), ?_⟩
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ Λ _ _ Φ hL K R 𝕋 h hh a ha
  have hha : h + a ∈ K := K.add_mem hh ha
  let X : Box4 (ZMod p) X1 X2 X3 X4 :=
    ⟨(𝕋.U h).s1 ⊓ (𝕋.U a).s1 ⊓ (𝕋.U (h + a)).s1, (𝕋.U h).s2 ⊓ (𝕋.U a).s2 ⊓ (𝕋.U (h + a)).s2,
      (𝕋.U h).s3 ⊓ (𝕋.U a).s3 ⊓ (𝕋.U (h + a)).s3, (𝕋.U h).s4 ⊓ (𝕋.U a).s4 ⊓ (𝕋.U (h + a)).s4⟩
  have hXY : X.le Φ.Y := ⟨inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).1),
    inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).2.1),
    inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).2.2.1),
    inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).2.2.2)⟩
  have hcX : cd4 Φ.Y X ≤ 3 * R := by
    have i1 := cdim_inf3_le Φ.Y.s1 (𝕋.U h).s1 (𝕋.U a).s1 (𝕋.U (h + a)).s1
    have i2 := cdim_inf3_le Φ.Y.s2 (𝕋.U h).s2 (𝕋.U a).s2 (𝕋.U (h + a)).s2
    have i3 := cdim_inf3_le Φ.Y.s3 (𝕋.U h).s3 (𝕋.U a).s3 (𝕋.U (h + a)).s3
    have i4 := cdim_inf3_le Φ.Y.s4 (𝕋.U h).s4 (𝕋.U a).s4 (𝕋.U (h + a)).s4
    have u1 := 𝕋.hUc h hh
    have u2 := 𝕋.hUc a ha
    have u3 := 𝕋.hUc (h + a) hha
    unfold cd4 at u1 u2 u3
    show cdim Φ.Y.s1 ((𝕋.U h).s1 ⊓ (𝕋.U a).s1 ⊓ (𝕋.U (h + a)).s1) +
      cdim Φ.Y.s2 ((𝕋.U h).s2 ⊓ (𝕋.U a).s2 ⊓ (𝕋.U (h + a)).s2) +
      cdim Φ.Y.s3 ((𝕋.U h).s3 ⊓ (𝕋.U a).s3 ⊓ (𝕋.U (h + a)).s3) +
      cdim Φ.Y.s4 ((𝕋.U h).s4 ⊓ (𝕋.U a).s4 ⊓ (𝕋.U (h + a)).s4) ≤ 3 * R
    omega
  let S : Setup (ZMod p) X1 X2 X3 X4 (Fin R ⊕ (Fin R ⊕ Fin R)) (Fin R ⊕ (Fin R ⊕ Fin R))
      (Fin R ⊕ (Fin R ⊕ Fin R)) :=
    Φ.setup X hXY (cA (𝕋.A2 (h + a)) (𝕋.A2 h) (𝕋.A2 a)) (cB (𝕋.B2 (h + a)) (𝕋.B2 h) (𝕋.B2 a))
      (cA (𝕋.A3 (h + a)) (𝕋.A3 h) (𝕋.A3 a)) (cB (𝕋.B3 (h + a)) (𝕋.B3 h) (𝕋.B3 a))
      (cA (𝕋.A4 (h + a)) (𝕋.A4 h) (𝕋.A4 a)) (cB (𝕋.B4 (h + a)) (𝕋.B4 h) (𝕋.B4 a))
  have hsyz : S.IsSyzR (𝕋.τ2 h + 𝕋.τ2 a - 𝕋.τ2 (h + a)) (𝕋.τ3 h + 𝕋.τ3 a - 𝕋.τ3 (h + a))
      (𝕋.τ4 h + 𝕋.τ4 a - 𝕋.τ4 (h + a)) (𝕋.σ23 h + 𝕋.σ23 a - 𝕋.σ23 (h + a))
      (𝕋.σ24 h + 𝕋.σ24 a - 𝕋.σ24 (h + a)) (𝕋.σ34 h + 𝕋.σ34 a - 𝕋.σ34 (h + a))
      (fun x1 x2 x3 x4 =>
        (𝕋.θ1 h + 𝕋.θ1 a - 𝕋.θ1 (h + a)) x1 x2 x3 x4 +
        (𝕋.θ2 h + 𝕋.θ2 a - 𝕋.θ2 (h + a)) x2 x1 x3 x4 +
        (𝕋.θ3 h + 𝕋.θ3 a - 𝕋.θ3 (h + a)) x3 x1 x2 x4 +
        (𝕋.θ4 h + 𝕋.θ4 a - 𝕋.θ4 (h + a)) x4 x1 x2 x3) := by
    refine ⟨tri_mem 𝕋.τ2 𝕋.hτ2 hh ha, tri_mem 𝕋.τ3 𝕋.hτ3 hh ha, tri_mem 𝕋.τ4 𝕋.hτ4 hh ha,
      tri_mem 𝕋.σ23 𝕋.hσ23 hh ha, tri_mem 𝕋.σ24 𝕋.hσ24 hh ha, tri_mem 𝕋.σ34 𝕋.hσ34 hh ha, ?_⟩
    intro x1 h1 x2 h2 x3 h3 x4 h4
    have r1 := 𝕋.hrel h hh x1 h1.1.1 x2 h2.1.1 x3 h3.1.1 x4 h4.1.1
    have r2 := 𝕋.hrel a ha x1 h1.1.2 x2 h2.1.2 x3 h3.1.2 x4 h4.1.2
    have r3 := 𝕋.hrel (h + a) hha x1 h1.2 x2 h2.2 x3 h3.2 x4 h4.2
    have r4 := congrArg (fun T : Ten (ZMod p) X1 X2 X3 X4 => T x1 x2 x3 x4) (𝕋.hadd h hh a ha)
    simp only [LinearMap.add_apply] at r4
    show _ = ∑ e, cA (𝕋.A2 (h + a)) (𝕋.A2 h) (𝕋.A2 a) e x1 x2 *
        cB (𝕋.B2 (h + a)) (𝕋.B2 h) (𝕋.B2 a) e x3 x4 +
      ∑ e, cA (𝕋.A3 (h + a)) (𝕋.A3 h) (𝕋.A3 a) e x1 x3 *
        cB (𝕋.B3 (h + a)) (𝕋.B3 h) (𝕋.B3 a) e x2 x4 +
      ∑ e, cA (𝕋.A4 (h + a)) (𝕋.A4 h) (𝕋.A4 a) e x1 x4 *
        cB (𝕋.B4 (h + a)) (𝕋.B4 h) (𝕋.B4 a) e x2 x3
    rw [cut_sum, cut_sum, cut_sum]
    have c2 : ∑ i, 𝕋.B2 h i x3 x4 * 𝕋.A2 h i x1 x2 = ∑ i, 𝕋.A2 h i x1 x2 * 𝕋.B2 h i x3 x4 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have c3 : ∑ i, 𝕋.B3 h i x2 x4 * 𝕋.A3 h i x1 x3 = ∑ i, 𝕋.A3 h i x1 x3 * 𝕋.B3 h i x2 x4 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have c4 : ∑ i, 𝕋.B4 h i x2 x3 * 𝕋.A4 h i x1 x4 = ∑ i, 𝕋.A4 h i x1 x4 * 𝕋.B4 h i x2 x3 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [c2, c3, c4]
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    linear_combination r3 - r1 - r2 - r4
  obtain ⟨n, N, τ2', τ3', τ4', σ23', σ24', σ34', hNX, hcd, hn, hmem, t2, t3, t4⟩ :=
    hX X1 X2 X3 X4 _ _ _ S hL Φ.𝒯1 Φ.𝒯2 Φ.𝒯3 Φ.𝒯4 Φ.hT1 Φ.hT2 Φ.hT3 Φ.hT4 _ _ _ _ _ _ _ _ _ _
      (tri_mem1 𝕋.θ1 𝕋.hθ1 hh ha) (tri_mem1 𝕋.θ2 𝕋.hθ2 hh ha) (tri_mem1 𝕋.θ3 𝕋.hθ3 hh ha)
      (tri_mem1 𝕋.θ4 𝕋.hθ4 hh ha) hsyz
  have hcard : Fintype.card (Fin R ⊕ (Fin R ⊕ Fin R)) = 3 * R := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at hcd hn
  have hcd' : cd4 X N ≤ n + 12 * Cx * (1 + (3 * R + 3 * R + 3 * R) + 6 * n) := hcd
  have hn' : Φ.L * n ≤ 36923523516958 * (Φ.L * (3 * R + 3 * R + 3 * R) + cd4 Φ.Y X) := hn
  have hL1 : 0 < Φ.L := by omega
  have e1 : 3 * R ≤ Φ.L * (3 * R) := Nat.le_mul_of_pos_left _ hL1
  have e2 : Φ.L * n ≤ Φ.L * (36923523516958 * (12 * R)) := by
    calc Φ.L * n ≤ 36923523516958 * (Φ.L * (3 * R + 3 * R + 3 * R) + cd4 Φ.Y X) := hn'
      _ ≤ 36923523516958 * (Φ.L * (3 * R + 3 * R + 3 * R) + Φ.L * (3 * R)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = Φ.L * (36923523516958 * (12 * R)) := by ring
  have hnR : n ≤ 36923523516958 * (12 * R) := Nat.le_of_mul_le_mul_left e2 hL1
  have e3 : 12 * Cx * (1 + (3 * R + 3 * R + 3 * R) + 6 * n) ≤
      12 * Cx * (1 + 9 * R + 6 * (36923523516958 * (12 * R))) :=
    Nat.mul_le_mul_left _ (by omega)
  have hch : cd4 Φ.Y N ≤ cd4 Φ.Y X + cd4 X N := cd4_chain hNX
  refine ⟨N, ?_, τ2', τ3', τ4', σ23', σ24', σ34', hmem, fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_,
    fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_, fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
  · have e4 : cd4 Φ.Y N ≤ 3 * R + 36923523516958 * (12 * R) +
        12 * Cx * (1 + 9 * R + 6 * (36923523516958 * (12 * R))) := by omega
    refine e4.trans ?_
    nlinarith [Nat.zero_le Cx, Nat.zero_le (Cx * R), Nat.zero_le R]
  · have := t2 x1 h1 x2 h2 x3 h3 x4 h4
    have c2 : ∑ i, 𝕋.B2 h i x3 x4 * 𝕋.A2 h i x1 x2 = ∑ i, 𝕋.A2 h i x1 x2 * 𝕋.B2 h i x3 x4 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    change ∑ e, cA (𝕋.A2 (h + a)) (𝕋.A2 h) (𝕋.A2 a) e x1 x2 *
        cB (𝕋.B2 (h + a)) (𝕋.B2 h) (𝕋.B2 a) e x3 x4 = _ at this
    rw [cut_sum, c2] at this
    linear_combination this
  · have := t3 x1 h1 x2 h2 x3 h3 x4 h4
    have c3 : ∑ i, 𝕋.B3 h i x2 x4 * 𝕋.A3 h i x1 x3 = ∑ i, 𝕋.A3 h i x1 x3 * 𝕋.B3 h i x2 x4 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    change ∑ e, cA (𝕋.A3 (h + a)) (𝕋.A3 h) (𝕋.A3 a) e x1 x3 *
        cB (𝕋.B3 (h + a)) (𝕋.B3 h) (𝕋.B3 a) e x2 x4 = _ at this
    rw [cut_sum, c3] at this
    linear_combination this
  · have := t4 x1 h1 x2 h2 x3 h3 x4 h4
    have c4 : ∑ i, 𝕋.B4 h i x2 x3 * 𝕋.A4 h i x1 x4 = ∑ i, 𝕋.A4 h i x1 x4 * 𝕋.B4 h i x2 x3 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    change ∑ e, cA (𝕋.A4 (h + a)) (𝕋.A4 h) (𝕋.A4 a) e x1 x4 *
        cB (𝕋.B4 (h + a)) (𝕋.B4 h) (𝕋.B4 a) e x2 x3 = _ at this
    rw [cut_sum, c4] at this
    linear_combination this

/-- **(S4): the three balanced cuts, compressed.**  See the file docstring.  `Ct` depends on `p`
only; `budget p t n` is the budget of `Thm14.S4.compression` (`O_{p,n}(t)`). -/
theorem s4_cuts (hp : 3 ≤ p) : ∃ Ct : ℕ,
    ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module (ZMod p) X1] [FiniteDimensional (ZMod p) X1]
      [AddCommGroup X2] [Module (ZMod p) X2] [FiniteDimensional (ZMod p) X2]
      [AddCommGroup X3] [Module (ZMod p) X3] [FiniteDimensional (ZMod p) X3]
      [AddCommGroup X4] [Module (ZMod p) X4] [FiniteDimensional (ZMod p) X4]
      (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (Φ : Fixed4 (ZMod p) X1 X2 X3 X4) (hL : 866602 ≤ Φ.L) (K : Submodule (ZMod p) Λ) (R : ℕ)
      (𝕋 : Table Φ K R) (n : ℕ),
      ∃ l2 l3 l4 : List Λ, (l2.length = n ∧ l3.length = n ∧ l4.length = n) ∧
        ((∀ a ∈ l2, a ∈ K) ∧ (∀ a ∈ l3, a ∈ K) ∧ (∀ a ∈ l4, a ∈ K)) ∧
        ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R ∧
          ∀ h ∈ K, ∃ N : Box4 (ZMod p) X1 X2 X3 X4, N.le Φ.Y ∧
            cd4 Φ.Y N ≤ R + 3 * budget p (Ct * (1 + R)) n ∧
            ∃ k2 k3 k4 : ℕ, (k2 ≤ r ∧ k3 ≤ r ∧ k4 ≤ r) ∧
              Rep (Dsp Φ.𝒬12 𝕋.A2 l2) (Dsp Φ.𝒬13 𝕋.A3 l3) (Dsp Φ.𝒬14 𝕋.A4 l4)
                (Dsp Φ.𝒬23 𝕋.B4 l4) (Dsp Φ.𝒬24 𝕋.B3 l3) (Dsp Φ.𝒬34 𝕋.B2 l2)
                (𝕋.θ1 h) (𝕋.θ2 h) (𝕋.θ3 h) (𝕋.θ4 h) N (𝕋.T h) k2 k3 k4 := by
  classical
  obtain ⟨Ct, htri⟩ := table_tri (p := p) hp
  refine ⟨Ct, ?_⟩
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ Λ _ _ _ Φ hL K R 𝕋 n
  have htri' := htri X1 X2 X3 X4 Λ Φ hL K R 𝕋
  set t : ℕ := Ct * (1 + R) with ht
  -- the cut `12|34`
  obtain ⟨l2, hl2, hl2K, r2, hr2, H2⟩ := cut_compress Φ.Y Φ.𝒬12 Φ.𝒬34 K 𝕋.A2 𝕋.B2 t
    (fun h hh a ha => by
      obtain ⟨N, hN, τ2', τ3', τ4', σ23', σ24', σ34', ⟨m2, m3, m4, m23, m24, m34⟩, c2, c3, c4⟩ :=
        htri' h hh a ha
      exact ⟨N, hN, τ2', σ34', m2, m34, c2⟩) n
  -- the cut `13|24`
  obtain ⟨l3, hl3, hl3K, r3, hr3, H3⟩ := cut_compress (A := X1) (B := X3) (C := X2) (D := X4)
    ⟨Φ.Y.s1, Φ.Y.s3, Φ.Y.s2, Φ.Y.s4⟩ Φ.𝒬13 Φ.𝒬24 K 𝕋.A3 𝕋.B3 t
    (fun h hh a ha => by
      obtain ⟨N, hN, τ2', τ3', τ4', σ23', σ24', σ34', ⟨m2, m3, m4, m23, m24, m34⟩, c2, c3, c4⟩ :=
        htri' h hh a ha
      refine ⟨⟨N.s1, N.s3, N.s2, N.s4⟩, ?_, τ3', σ24', m3, m24,
        fun x1 h1 x3 h3 x2 h2 x4 h4 => c3 x1 h1 x2 h2 x3 h3 x4 h4⟩
      unfold cd4 at hN ⊢
      show cdim Φ.Y.s1 N.s1 + cdim Φ.Y.s3 N.s3 + cdim Φ.Y.s2 N.s2 + cdim Φ.Y.s4 N.s4 ≤ t
      omega) n
  -- the cut `14|23`
  obtain ⟨l4, hl4, hl4K, r4, hr4, H4⟩ := cut_compress (A := X1) (B := X4) (C := X2) (D := X3)
    ⟨Φ.Y.s1, Φ.Y.s4, Φ.Y.s2, Φ.Y.s3⟩ Φ.𝒬14 Φ.𝒬23 K 𝕋.A4 𝕋.B4 t
    (fun h hh a ha => by
      obtain ⟨N, hN, τ2', τ3', τ4', σ23', σ24', σ34', ⟨m2, m3, m4, m23, m24, m34⟩, c2, c3, c4⟩ :=
        htri' h hh a ha
      refine ⟨⟨N.s1, N.s4, N.s2, N.s3⟩, ?_, τ4', σ23', m4, m23,
        fun x1 h1 x4 h4 x2 h2 x3 h3 => c4 x1 h1 x2 h2 x3 h3 x4 h4⟩
      unfold cd4 at hN ⊢
      show cdim Φ.Y.s1 N.s1 + cdim Φ.Y.s4 N.s4 + cdim Φ.Y.s2 N.s2 + cdim Φ.Y.s3 N.s3 ≤ t
      omega) n
  refine ⟨l2, l3, l4, ⟨hl2, hl3, hl4⟩, ⟨hl2K, hl3K, hl4K⟩, max r2 (max r3 r4), ?_, ?_⟩
  · have hm : max r2 (max r3 r4) = r2 ∨ max r2 (max r3 r4) = r3 ∨ max r2 (max r3 r4) = r4 := by
      omega
    rcases hm with e | e | e <;> rw [e] <;> assumption
  intro h hh
  obtain ⟨N2, hN2, k2, hk2, A2', B2', τn2, σn34, mτ2, mσ34, d2⟩ := H2 h hh
  obtain ⟨N3, hN3, k3, hk3, A3', B3', τn3, σn24, mτ3, mσ24, d3⟩ := H3 h hh
  obtain ⟨N4, hN4, k4, hk4, A4', B4', τn4, σn23, mτ4, mσ23, d4⟩ := H4 h hh
  have hN3' : cdim Φ.Y.s1 N3.s1 + cdim Φ.Y.s3 N3.s2 + cdim Φ.Y.s2 N3.s3 + cdim Φ.Y.s4 N3.s4 ≤
      budget p t n := hN3
  have hN4' : cdim Φ.Y.s1 N4.s1 + cdim Φ.Y.s4 N4.s2 + cdim Φ.Y.s2 N4.s3 + cdim Φ.Y.s3 N4.s4 ≤
      budget p t n := hN4
  have hU := 𝕋.hUc h hh
  unfold cd4 at hN2 hU
  refine ⟨⟨(𝕋.U h).s1 ⊓ N2.s1 ⊓ N3.s1 ⊓ N4.s1, (𝕋.U h).s2 ⊓ N2.s2 ⊓ N3.s3 ⊓ N4.s3,
    (𝕋.U h).s3 ⊓ N2.s3 ⊓ N3.s2 ⊓ N4.s4, (𝕋.U h).s4 ⊓ N2.s4 ⊓ N3.s4 ⊓ N4.s2⟩, ?_, ?_, k2, k3, k4,
    ⟨hk2.trans (le_max_left _ _), hk3.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hk4.trans ((le_max_right _ _).trans (le_max_right _ _))⟩, ?_⟩
  · exact ⟨inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).1)),
      inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).2.1)),
      inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).2.2.1)),
      inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (𝕋.hUY h hh).2.2.2))⟩
  · have i1 := cdim_inf4_le Φ.Y.s1 (𝕋.U h).s1 N2.s1 N3.s1 N4.s1
    have i2 := cdim_inf4_le Φ.Y.s2 (𝕋.U h).s2 N2.s2 N3.s3 N4.s3
    have i3 := cdim_inf4_le Φ.Y.s3 (𝕋.U h).s3 N2.s3 N3.s2 N4.s4
    have i4 := cdim_inf4_le Φ.Y.s4 (𝕋.U h).s4 N2.s4 N3.s4 N4.s2
    show cdim Φ.Y.s1 ((𝕋.U h).s1 ⊓ N2.s1 ⊓ N3.s1 ⊓ N4.s1) +
      cdim Φ.Y.s2 ((𝕋.U h).s2 ⊓ N2.s2 ⊓ N3.s3 ⊓ N4.s3) +
      cdim Φ.Y.s3 ((𝕋.U h).s3 ⊓ N2.s3 ⊓ N3.s2 ⊓ N4.s4) +
      cdim Φ.Y.s4 ((𝕋.U h).s4 ⊓ N2.s4 ⊓ N3.s4 ⊓ N4.s2) ≤ R + 3 * budget p t n
    omega
  · refine ⟨𝕋.τ2 h + τn2, 𝕋.τ3 h + τn3, 𝕋.τ4 h + τn4, 𝕋.σ23 h + σn23, 𝕋.σ24 h + σn24,
      𝕋.σ34 h + σn34, A2', B2', A3', B3', A4', B4',
      ⟨fun c d => Submodule.add_mem _ (Dsp_le _ _ _ (𝕋.hτ2 h hh c d)) (mτ2 c d),
        fun c d => Submodule.add_mem _ (Dsp_le _ _ _ (𝕋.hτ3 h hh c d)) (mτ3 c d),
        fun c d => Submodule.add_mem _ (Dsp_le _ _ _ (𝕋.hτ4 h hh c d)) (mτ4 c d),
        fun a b => Submodule.add_mem _ (Dsp_le _ _ _ (𝕋.hσ23 h hh a b)) (mσ23 a b),
        fun a b => Submodule.add_mem _ (Dsp_le _ _ _ (𝕋.hσ24 h hh a b)) (mσ24 a b),
        fun a b => Submodule.add_mem _ (Dsp_le _ _ _ (𝕋.hσ34 h hh a b)) (mσ34 a b)⟩,
      fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_⟩
    have r := 𝕋.hrel h hh x1 h1.1.1.1 x2 h2.1.1.1 x3 h3.1.1.1 x4 h4.1.1.1
    have e2 := d2 x1 h1.1.1.2 x2 h2.1.1.2 x3 h3.1.1.2 x4 h4.1.1.2
    have e3 := d3 x1 h1.1.2 x3 h3.1.2 x2 h2.1.2 x4 h4.1.2
    have e4 := d4 x1 h1.2 x4 h4.2 x2 h2.2 x3 h3.2
    simp only [LinearMap.add_apply]
    linear_combination r + e2 + e3 + e4

/-- **(S4), packaged, with the binary regularization of the new anchor factors.**  See the file
docstring.  For `6 L' ≤ L`: new fixed binary spaces `𝒮^{st}` of strict slope `L'` on a box
`Y' ≤ Y` of codimension `≤ 12 L' n R`, and for every `h ∈ K` a box `N_h ≤ Y'` of codimension
`≤ R + 3 budget p (Ct (1 + R)) n` on which `T h` is in the ideal of `𝒮^{st}` and `𝒯_v` up to
`k₂ + k₃ + k₄ ≤ 3 r` binary-binary products, `(2p - 1)^n r ≤ p^n R`. -/
theorem s4_packaged (hp : 3 ≤ p) : ∃ Ct : ℕ,
    ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module (ZMod p) X1] [FiniteDimensional (ZMod p) X1]
      [AddCommGroup X2] [Module (ZMod p) X2] [FiniteDimensional (ZMod p) X2]
      [AddCommGroup X3] [Module (ZMod p) X3] [FiniteDimensional (ZMod p) X3]
      [AddCommGroup X4] [Module (ZMod p) X4] [FiniteDimensional (ZMod p) X4]
      (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (Φ : Fixed4 (ZMod p) X1 X2 X3 X4) (hL : 866602 ≤ Φ.L) (K : Submodule (ZMod p) Λ) (R : ℕ)
      (𝕋 : Table Φ K R) (n L' : ℕ) (hL' : 6 * L' ≤ Φ.L),
      ∃ (l2 l3 l4 : List Λ) (Y' : Box4 (ZMod p) X1 X2 X3 X4)
        (𝒮12 : Submodule (ZMod p) (Bil (ZMod p) X1 X2))
        (𝒮13 : Submodule (ZMod p) (Bil (ZMod p) X1 X3))
        (𝒮14 : Submodule (ZMod p) (Bil (ZMod p) X1 X4))
        (𝒮23 : Submodule (ZMod p) (Bil (ZMod p) X2 X3))
        (𝒮24 : Submodule (ZMod p) (Bil (ZMod p) X2 X4))
        (𝒮34 : Submodule (ZMod p) (Bil (ZMod p) X3 X4)),
        (l2.length = n ∧ l3.length = n ∧ l4.length = n) ∧
        ((∀ a ∈ l2, a ∈ K) ∧ (∀ a ∈ l3, a ∈ K) ∧ (∀ a ∈ l4, a ∈ K)) ∧
        (Y'.le Φ.Y ∧ cd4 Φ.Y Y' ≤ 12 * (L' * (n * R))) ∧
        (𝒮12 ≤ Dsp Φ.𝒬12 𝕋.A2 l2 ∧ 𝒮13 ≤ Dsp Φ.𝒬13 𝕋.A3 l3 ∧ 𝒮14 ≤ Dsp Φ.𝒬14 𝕋.A4 l4 ∧
          𝒮23 ≤ Dsp Φ.𝒬23 𝕋.B4 l4 ∧ 𝒮24 ≤ Dsp Φ.𝒬24 𝕋.B3 l3 ∧ 𝒮34 ≤ Dsp Φ.𝒬34 𝕋.B2 l2) ∧
        (Dsp Φ.𝒬12 𝕋.A2 l2 ≤ 𝒮12 ⊔ van Y'.s1 Y'.s2 ∧ Dsp Φ.𝒬13 𝕋.A3 l3 ≤ 𝒮13 ⊔ van Y'.s1 Y'.s3 ∧
          Dsp Φ.𝒬14 𝕋.A4 l4 ≤ 𝒮14 ⊔ van Y'.s1 Y'.s4 ∧
          Dsp Φ.𝒬23 𝕋.B4 l4 ≤ 𝒮23 ⊔ van Y'.s2 Y'.s3 ∧
          Dsp Φ.𝒬24 𝕋.B3 l3 ≤ 𝒮24 ⊔ van Y'.s2 Y'.s4 ∧
          Dsp Φ.𝒬34 𝕋.B2 l2 ≤ 𝒮34 ⊔ van Y'.s3 Y'.s4) ∧
        (SlopeS Y'.s1 Y'.s2 L' 𝒮12 ∧ SlopeS Y'.s1 Y'.s3 L' 𝒮13 ∧ SlopeS Y'.s1 Y'.s4 L' 𝒮14 ∧
          SlopeS Y'.s2 Y'.s3 L' 𝒮23 ∧ SlopeS Y'.s2 Y'.s4 L' 𝒮24 ∧ SlopeS Y'.s3 Y'.s4 L' 𝒮34) ∧
        ∃ r : ℕ, (2 * p - 1) ^ n * r ≤ p ^ n * R ∧
          ∀ h ∈ K, ∃ N : Box4 (ZMod p) X1 X2 X3 X4, N.le Y' ∧
            cd4 Y' N ≤ R + 3 * budget p (Ct * (1 + R)) n ∧
            ∃ k2 k3 k4 : ℕ, (k2 ≤ r ∧ k3 ≤ r ∧ k4 ≤ r) ∧
              Rep 𝒮12 𝒮13 𝒮14 𝒮23 𝒮24 𝒮34 (𝕋.θ1 h) (𝕋.θ2 h) (𝕋.θ3 h) (𝕋.θ4 h) N (𝕋.T h)
                k2 k3 k4 := by
  classical
  obtain ⟨Ct, hC⟩ := s4_cuts (p := p) hp
  refine ⟨Ct, ?_⟩
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ Λ _ _ _ Φ hL K R 𝕋 n L' hL'
  obtain ⟨l2, l3, l4, ⟨hl2, hl3, hl4⟩, hlK, r, hr, H⟩ := hC X1 X2 X3 X4 Λ Φ hL K R 𝕋 n
  obtain ⟨Y', 𝒮12, 𝒮13, 𝒮14, 𝒮23, 𝒮24, 𝒮34, hY', hle, ⟨g12, g13, g14, g23, g24, g34⟩, -, hsl,
    hcd, hz⟩ := regularize_new L' Φ.L hL' Φ.Y Φ.Y (Box4.le_refl _) Φ.𝒬12 Φ.𝒬13 Φ.𝒬14 Φ.𝒬23
      Φ.𝒬24 Φ.𝒬34 Φ.h12 Φ.h13 Φ.h14 Φ.h23 Φ.h24 Φ.h34
      (Submodule.span (ZMod p) {q | ∃ a ∈ l2, ∃ i, q = 𝕋.A2 a i})
      (Submodule.span (ZMod p) {q | ∃ a ∈ l3, ∃ i, q = 𝕋.A3 a i})
      (Submodule.span (ZMod p) {q | ∃ a ∈ l4, ∃ i, q = 𝕋.A4 a i})
      (Submodule.span (ZMod p) {q | ∃ a ∈ l4, ∃ i, q = 𝕋.B4 a i})
      (Submodule.span (ZMod p) {q | ∃ a ∈ l3, ∃ i, q = 𝕋.B3 a i})
      (Submodule.span (ZMod p) {q | ∃ a ∈ l2, ∃ i, q = 𝕋.B2 a i})
  refine ⟨l2, l3, l4, Y', 𝒮12, 𝒮13, 𝒮14, 𝒮23, 𝒮24, 𝒮34, ⟨hl2, hl3, hl4⟩, hlK, ⟨hY', ?_⟩, hle,
    ⟨g12, g13, g14, g23, g24, g34⟩, hsl, r, hr, fun h hh => ?_⟩
  · have f1 := finrank_span_anch (F := ZMod p) 𝕋.A2 l2
    have f2 := finrank_span_anch (F := ZMod p) 𝕋.A3 l3
    have f3 := finrank_span_anch (F := ZMod p) 𝕋.A4 l4
    have f4 := finrank_span_anch (F := ZMod p) 𝕋.B4 l4
    have f5 := finrank_span_anch (F := ZMod p) 𝕋.B3 l3
    have f6 := finrank_span_anch (F := ZMod p) 𝕋.B2 l2
    rw [hl2] at f1 f6
    rw [hl3] at f2 f5
    rw [hl4] at f3 f4
    rw [cd4_self, zero_add] at hz
    have h1 := hcd.trans hz
    refine h1.trans ?_
    have h2 := Nat.mul_le_mul_left L' (show _ ≤ 6 * (n * R) from by
      exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add f1 f2)
        f3) f4) f5) f6).trans (by omega))
    have e : 12 * (L' * (n * R)) = 2 * (L' * (6 * (n * R))) := by ring
    rw [e]
    exact Nat.mul_le_mul_left 2 h2
  · obtain ⟨N, hNY, hcN, k2, k3, k4, hk, hrep⟩ := H h hh
    refine ⟨⟨N.s1 ⊓ Y'.s1, N.s2 ⊓ Y'.s2, N.s3 ⊓ Y'.s3, N.s4 ⊓ Y'.s4⟩,
      ⟨inf_le_right, inf_le_right, inf_le_right, inf_le_right⟩, ?_, k2, k3, k4, hk, ?_⟩
    · have m1 := cdim_mono_left hY'.1 N.s1
      have m2 := cdim_mono_left hY'.2.1 N.s2
      have m3 := cdim_mono_left hY'.2.2.1 N.s3
      have m4 := cdim_mono_left hY'.2.2.2 N.s4
      unfold cd4 at hcN
      show cdim Y'.s1 (N.s1 ⊓ Y'.s1) + cdim Y'.s2 (N.s2 ⊓ Y'.s2) + cdim Y'.s3 (N.s3 ⊓ Y'.s3) +
        cdim Y'.s4 (N.s4 ⊓ Y'.s4) ≤ _
      rw [cdim_inf_self, cdim_inf_self, cdim_inf_self, cdim_inf_self]
      omega
    · exact Rep.change (N := N)
        ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
        (g12.trans (sup_le_sup_left (van_anti inf_le_right inf_le_right) _))
        (g13.trans (sup_le_sup_left (van_anti inf_le_right inf_le_right) _))
        (g14.trans (sup_le_sup_left (van_anti inf_le_right inf_le_right) _))
        (g23.trans (sup_le_sup_left (van_anti inf_le_right inf_le_right) _))
        (g24.trans (sup_le_sup_left (van_anti inf_le_right inf_le_right) _))
        (g34.trans (sup_le_sup_left (van_anti inf_le_right inf_le_right) _)) hrep

end Main

end RestrictedKAP.PIT.Thm14.S4T
