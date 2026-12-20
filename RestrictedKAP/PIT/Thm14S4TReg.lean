module

public import RestrictedKAP.PIT.Thm14S4TDict

/-!
# (S4), step 3: the binary regularization of the new anchor factors

After the compression the fixed binary spaces are `𝒬^{st} + 𝒜^{st}` (`𝒜^{st}` spanned by the
supports of the anchors, `dim 𝒜^{st} ≤ n R`).  `regularize_new` (no `sorry`) makes them strong
again on a sub-box, with the machinery of `Thm14BReg.lean` (`regularize6`, i.e. `reg_abstract`):

for `6 L ≤ L₀`, `𝒬^{st}` of strict slope `L₀` on `Y`, `K ≤ Y`, arbitrary `𝒜^{st}`, there are a
sub-box `K' ≤ K` and spaces `𝒮^{st} ≤ 𝒬^{st} + 𝒜^{st}` with

* `𝒬^{st} + 𝒜^{st} ≤ 𝒮^{st} + (forms vanishing on K')`;
* `𝒮^{st}` has **strict** slope `L` on `K'` (`SlopeS`), and no form of `𝒮^{st}` vanishes on `K'`;
* `codim(K' ≤ K) ≤ L z ≤ codim(K ≤ Y) + 2 L m`, where `m = ∑ dim 𝒜^{st}` and `z` is the total
  number of lost directions `∑ dim ((𝒬^{st} + 𝒜^{st}) ∩ van K')`.

The count of the lost old directions uses the old slopes (`zeta_le`), as in Step 0 of (B2):
`L₀ ∑ dim(𝒬^{st} ∩ van K') ≤ 3 codim(K' ≤ Y)`.

`strict_of_slope`: slope modulo vanishing forms (`Slope`) gives strict slope (`SlopeS`) on a
complement of the vanishing forms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S4T
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three
  RestrictedKAP.PIT.Thm14

section Reg

variable {F : Type} [Field F]
  {A B : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]

/-- Slope modulo vanishing forms gives strict slope on a complement of the vanishing forms. -/
theorem strict_of_slope {K1 : Submodule F A} {K2 : Submodule F B} {L : ℕ}
    {𝒟 : Submodule F (Bil F A B)} (h : Slope K1 K2 L 𝒟) :
    ∃ 𝒮 : Submodule F (Bil F A B), 𝒮 ≤ 𝒟 ∧ 𝒟 ≤ 𝒮 ⊔ (𝒟 ⊓ van K1 K2) ∧ 𝒮 ⊓ van K1 K2 = ⊥ ∧
      SlopeS K1 K2 L 𝒮 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (𝒟 ⊓ van K1 K2)
  have hbot : (C ⊓ 𝒟) ⊓ van K1 K2 = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact fun x hx => ⟨⟨hx.1.2, hx.2⟩, hx.1.1⟩
  refine ⟨C ⊓ 𝒟, inf_le_right, fun x hx => ?_, hbot, fun T hT N1 N2 h1 h2 hv => ?_⟩
  · have hx' : x ∈ (𝒟 ⊓ van K1 K2) ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
    have hc𝒟 : c ∈ 𝒟 := by
      have := 𝒟.sub_mem hx hu.1
      simpa using this
    rw [add_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hc, hc𝒟⟩) (Submodule.mem_sup_right hu)
  · have h0 := h T (hT.trans inf_le_right) N1 N2 h1 h2 hv
    have e : van K1 K2 ⊓ T = ⊥ := by
      rw [eq_bot_iff, ← hbot]
      exact fun x hx => ⟨hT hx.2, hx.1⟩
    have h3 := cdim_add (E := Bil F A B) T (van K1 K2)
    rw [e, finrank_bot] at h3
    rw [← h3]
    exact h0

end Reg

section Six

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem reg_arith {L L₀ c cd q12 q13 q14 q23 q24 q34 z12 z13 z14 z23 z24 z34
    m12 m13 m14 m23 m24 m34 a1 a2 a3 a4 : ℕ} (hL : 6 * L ≤ L₀)
    (hcd : cd ≤ L * (z12 + z13 + z14 + z23 + z24 + z34))
    (hY : a1 + a2 + a3 + a4 ≤ c + cd)
    (h12 : z12 ≤ q12 + m12) (h13 : z13 ≤ q13 + m13) (h14 : z14 ≤ q14 + m14)
    (h23 : z23 ≤ q23 + m23) (h24 : z24 ≤ q24 + m24) (h34 : z34 ≤ q34 + m34)
    (s12 : L₀ * q12 ≤ a1 + a2) (s13 : L₀ * q13 ≤ a1 + a3) (s14 : L₀ * q14 ≤ a1 + a4)
    (s23 : L₀ * q23 ≤ a2 + a3) (s24 : L₀ * q24 ≤ a2 + a4) (s34 : L₀ * q34 ≤ a3 + a4) :
    L * (z12 + z13 + z14 + z23 + z24 + z34) ≤
      c + 2 * (L * (m12 + m13 + m14 + m23 + m24 + m34)) := by
  have t12 := Nat.mul_le_mul_right q12 hL
  have t13 := Nat.mul_le_mul_right q13 hL
  have t14 := Nat.mul_le_mul_right q14 hL
  have t23 := Nat.mul_le_mul_right q23 hL
  have t24 := Nat.mul_le_mul_right q24 hL
  have t34 := Nat.mul_le_mul_right q34 hL
  have u12 := Nat.mul_le_mul_left L h12
  have u13 := Nat.mul_le_mul_left L h13
  have u14 := Nat.mul_le_mul_left L h14
  have u23 := Nat.mul_le_mul_left L h23
  have u24 := Nat.mul_le_mul_left L h24
  have u34 := Nat.mul_le_mul_left L h34
  simp only [Nat.mul_add, Nat.mul_assoc] at *
  omega

/-- **(S4), step 3: regularization of the six enlarged binary spaces.**  See the file
docstring. -/
theorem regularize_new (L L₀ : ℕ) (hL : 6 * L ≤ L₀) (Y K : Box4 F X1 X2 X3 X4) (hK : K.le Y)
    (𝒬12 : Submodule F (Bil F X1 X2)) (𝒬13 : Submodule F (Bil F X1 X3))
    (𝒬14 : Submodule F (Bil F X1 X4)) (𝒬23 : Submodule F (Bil F X2 X3))
    (𝒬24 : Submodule F (Bil F X2 X4)) (𝒬34 : Submodule F (Bil F X3 X4))
    (h12 : SlopeS Y.s1 Y.s2 L₀ 𝒬12) (h13 : SlopeS Y.s1 Y.s3 L₀ 𝒬13)
    (h14 : SlopeS Y.s1 Y.s4 L₀ 𝒬14) (h23 : SlopeS Y.s2 Y.s3 L₀ 𝒬23)
    (h24 : SlopeS Y.s2 Y.s4 L₀ 𝒬24) (h34 : SlopeS Y.s3 Y.s4 L₀ 𝒬34)
    (𝒜12 : Submodule F (Bil F X1 X2)) (𝒜13 : Submodule F (Bil F X1 X3))
    (𝒜14 : Submodule F (Bil F X1 X4)) (𝒜23 : Submodule F (Bil F X2 X3))
    (𝒜24 : Submodule F (Bil F X2 X4)) (𝒜34 : Submodule F (Bil F X3 X4)) :
    ∃ (K' : Box4 F X1 X2 X3 X4) (𝒮12 : Submodule F (Bil F X1 X2))
      (𝒮13 : Submodule F (Bil F X1 X3)) (𝒮14 : Submodule F (Bil F X1 X4))
      (𝒮23 : Submodule F (Bil F X2 X3)) (𝒮24 : Submodule F (Bil F X2 X4))
      (𝒮34 : Submodule F (Bil F X3 X4)), K'.le K ∧
      (𝒮12 ≤ 𝒬12 ⊔ 𝒜12 ∧ 𝒮13 ≤ 𝒬13 ⊔ 𝒜13 ∧ 𝒮14 ≤ 𝒬14 ⊔ 𝒜14 ∧ 𝒮23 ≤ 𝒬23 ⊔ 𝒜23 ∧
        𝒮24 ≤ 𝒬24 ⊔ 𝒜24 ∧ 𝒮34 ≤ 𝒬34 ⊔ 𝒜34) ∧
      (𝒬12 ⊔ 𝒜12 ≤ 𝒮12 ⊔ van K'.s1 K'.s2 ∧ 𝒬13 ⊔ 𝒜13 ≤ 𝒮13 ⊔ van K'.s1 K'.s3 ∧
        𝒬14 ⊔ 𝒜14 ≤ 𝒮14 ⊔ van K'.s1 K'.s4 ∧ 𝒬23 ⊔ 𝒜23 ≤ 𝒮23 ⊔ van K'.s2 K'.s3 ∧
        𝒬24 ⊔ 𝒜24 ≤ 𝒮24 ⊔ van K'.s2 K'.s4 ∧ 𝒬34 ⊔ 𝒜34 ≤ 𝒮34 ⊔ van K'.s3 K'.s4) ∧
      (𝒮12 ⊓ van K'.s1 K'.s2 = ⊥ ∧ 𝒮13 ⊓ van K'.s1 K'.s3 = ⊥ ∧ 𝒮14 ⊓ van K'.s1 K'.s4 = ⊥ ∧
        𝒮23 ⊓ van K'.s2 K'.s3 = ⊥ ∧ 𝒮24 ⊓ van K'.s2 K'.s4 = ⊥ ∧ 𝒮34 ⊓ van K'.s3 K'.s4 = ⊥) ∧
      (SlopeS K'.s1 K'.s2 L 𝒮12 ∧ SlopeS K'.s1 K'.s3 L 𝒮13 ∧ SlopeS K'.s1 K'.s4 L 𝒮14 ∧
        SlopeS K'.s2 K'.s3 L 𝒮23 ∧ SlopeS K'.s2 K'.s4 L 𝒮24 ∧ SlopeS K'.s3 K'.s4 L 𝒮34) ∧
      cd4 K K' ≤ L * (finrank F ↥((𝒬12 ⊔ 𝒜12) ⊓ van K'.s1 K'.s2) +
        finrank F ↥((𝒬13 ⊔ 𝒜13) ⊓ van K'.s1 K'.s3) + finrank F ↥((𝒬14 ⊔ 𝒜14) ⊓ van K'.s1 K'.s4) +
        finrank F ↥((𝒬23 ⊔ 𝒜23) ⊓ van K'.s2 K'.s3) + finrank F ↥((𝒬24 ⊔ 𝒜24) ⊓ van K'.s2 K'.s4) +
        finrank F ↥((𝒬34 ⊔ 𝒜34) ⊓ van K'.s3 K'.s4)) ∧
      L * (finrank F ↥((𝒬12 ⊔ 𝒜12) ⊓ van K'.s1 K'.s2) +
        finrank F ↥((𝒬13 ⊔ 𝒜13) ⊓ van K'.s1 K'.s3) + finrank F ↥((𝒬14 ⊔ 𝒜14) ⊓ van K'.s1 K'.s4) +
        finrank F ↥((𝒬23 ⊔ 𝒜23) ⊓ van K'.s2 K'.s3) + finrank F ↥((𝒬24 ⊔ 𝒜24) ⊓ van K'.s2 K'.s4) +
        finrank F ↥((𝒬34 ⊔ 𝒜34) ⊓ van K'.s3 K'.s4)) ≤
        cd4 Y K + 2 * (L * (finrank F 𝒜12 + finrank F 𝒜13 + finrank F 𝒜14 + finrank F 𝒜23 +
          finrank F 𝒜24 + finrank F 𝒜34)) := by
  obtain ⟨K', hle, s12, s13, s14, s23, s24, s34, hcd⟩ := regularize6 L (𝒬12 ⊔ 𝒜12) (𝒬13 ⊔ 𝒜13)
    (𝒬14 ⊔ 𝒜14) (𝒬23 ⊔ 𝒜23) (𝒬24 ⊔ 𝒜24) (𝒬34 ⊔ 𝒜34) K
  obtain ⟨𝒮12, a12, b12, c12, d12⟩ := strict_of_slope s12
  obtain ⟨𝒮13, a13, b13, c13, d13⟩ := strict_of_slope s13
  obtain ⟨𝒮14, a14, b14, c14, d14⟩ := strict_of_slope s14
  obtain ⟨𝒮23, a23, b23, c23, d23⟩ := strict_of_slope s23
  obtain ⟨𝒮24, a24, b24, c24, d24⟩ := strict_of_slope s24
  obtain ⟨𝒮34, a34, b34, c34, d34⟩ := strict_of_slope s34
  have hY : K'.le Y := Box4.le_trans hle hK
  refine ⟨K', 𝒮12, 𝒮13, 𝒮14, 𝒮23, 𝒮24, 𝒮34, hle, ⟨a12, a13, a14, a23, a24, a34⟩,
    ⟨b12.trans (sup_le_sup_left inf_le_right _), b13.trans (sup_le_sup_left inf_le_right _),
      b14.trans (sup_le_sup_left inf_le_right _), b23.trans (sup_le_sup_left inf_le_right _),
      b24.trans (sup_le_sup_left inf_le_right _), b34.trans (sup_le_sup_left inf_le_right _)⟩,
    ⟨c12, c13, c14, c23, c24, c34⟩, ⟨d12, d13, d14, d23, d24, d34⟩, hcd, ?_⟩
  have hch : cd4 Y K' ≤ cd4 Y K + cd4 K K' := cd4_chain hle
  exact reg_arith hL hcd (show cdim Y.s1 K'.s1 + cdim Y.s2 K'.s2 + cdim Y.s3 K'.s3 +
      cdim Y.s4 K'.s4 ≤ _ from hch)
    (finrank_sup_inf_le _ _ _) (finrank_sup_inf_le _ _ _) (finrank_sup_inf_le _ _ _)
    (finrank_sup_inf_le _ _ _) (finrank_sup_inf_le _ _ _) (finrank_sup_inf_le _ _ _)
    (zeta_le h12 hY.1 hY.2.1) (zeta_le h13 hY.1 hY.2.2.1) (zeta_le h14 hY.1 hY.2.2.2)
    (zeta_le h23 hY.2.1 hY.2.2.1) (zeta_le h24 hY.2.1 hY.2.2.2) (zeta_le h34 hY.2.2.1 hY.2.2.2)

end Six

end RestrictedKAP.PIT.Thm14.S4T
