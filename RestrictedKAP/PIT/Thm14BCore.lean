module

public import RestrictedKAP.PIT.Thm14BCut

/-!
# (B2) at arity four: Steps 2 and 3 (the cut defects are small at every point)

`core_small`: on a regularized box `K` on which the relation splits by cuts, every cut defect
`τ(y, y')(x_1, x_t) + σ(x_1, x_t)(y, y')` has rank `≤ 12 a + 20 z` on `K_1 × K_t`, for *all*
points `(y, y')` of the relation box `X`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Ev

variable {F : Type} [Field F] {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B]
  [Module F B]

/-- Evaluation of the second slot. -/
def evR (y : B) : Bil F A B →ₗ[F] A →ₗ[F] F where
  toFun q := q.flip y
  map_add' q q' := by ext a; simp
  map_smul' r q := by ext a; simp

@[simp] theorem evR_apply (y : B) (q : Bil F A B) (a : A) : evR y q a = q a y := rfl

/-- Evaluation of the first slot. -/
def evL (y : A) : Bil F A B →ₗ[F] B →ₗ[F] F where
  toFun q := q y
  map_add' q q' := rfl
  map_smul' r q := rfl

@[simp] theorem evL_apply (y : A) (q : Bil F A B) (b : B) : evL y q b = q y b := rfl

end Ev

section Three

variable {F : Type} [Field F]
  {A B C : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]

/-- The three-slot step with the corrections given as finite sums of products. -/
theorem three_slot_pt {KA : Submodule F A} {KB : Submodule F B} {KC : Submodule F C} {L : ℕ}
    (hL : 5 ≤ L) {𝒰AB : Submodule F (Bil F A B)} {𝒰AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} (hsAB : Slope KA KB L 𝒰AB) (hsAC : Slope KA KC L 𝒰AC)
    (hsBC : Slope KB KC L 𝒬BC) (t1 : C →ₗ[F] Bil F A B) (t2 : B →ₗ[F] Bil F A C)
    (s : A →ₗ[F] Bil F B C) (ht1 : ∀ c, t1 c ∈ 𝒰AB) (ht2 : ∀ b, t2 b ∈ 𝒰AC)
    (hs : ∀ a, s a ∈ 𝒬BC) (D1 : Submodule F (Bil F A B)) (D2 : Submodule F (Bil F A C))
    (hD1 : D1 ≤ 𝒰AB) (hD2 : D2 ≤ 𝒰AC) {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2]
    (ε1 : ι1 → C →ₗ[F] F) (d1 : ι1 → Bil F A B) (hd1 : ∀ i, d1 i ∈ D1) (ε2 : ι2 → B →ₗ[F] F)
    (d2 : ι2 → Bil F A C) (hd2 : ∀ i, d2 i ∈ D2) (NA : Submodule F A) (NB : Submodule F B)
    (NC : Submodule F C)
    (hrel : ∀ a ∈ NA ⊓ KA, ∀ b ∈ NB ⊓ KB, ∀ c ∈ NC ⊓ KC,
      t1 c a b + ∑ i, ε1 i c * d1 i a b + t2 b a c + ∑ i, ε2 i b * d2 i a c + s a b c = 0)
    (n z a0 r : ℕ) (hn : cdim KA NA + cdim KB NB + cdim KC NC ≤ n)
    (hz1 : finrank F ↥(𝒰AB ⊓ van KA KB) ≤ z) (hz2 : finrank F ↥(𝒰AC ⊓ van KA KC) ≤ z)
    (hz3 : finrank F ↥(𝒬BC ⊓ van KB KC) ≤ z) (ha1 : finrank F D1 ≤ a0)
    (ha2 : finrank F D2 ≤ a0) (hr : 2 * n + a0 + z ≤ r) :
    cdim KC (LinearMap.ker t1) ≤ r ∧ cdim KB (LinearMap.ker t2) ≤ r ∧
      cdim KA (LinearMap.ker s) ≤ r := by
  set m1 : C →ₗ[F] Bil F A B := ∑ i, (ε1 i).smulRight (d1 i) with hm1
  set m2 : B →ₗ[F] Bil F A C := ∑ i, (ε2 i).smulRight (d2 i) with hm2
  have a1 : ∀ c, m1 c = ∑ i, ε1 i c • d1 i := fun c => by
    simp [hm1, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have a2 : ∀ b, m2 b = ∑ i, ε2 i b • d2 i := fun b => by
    simp [hm2, LinearMap.sum_apply, LinearMap.smulRight_apply]
  obtain ⟨h1, h2, h3⟩ := three_slot hL hsAB hsAC hsBC t1 t2 s ht1 ht2 hs m1 m2 D1 D2 hD1 hD2
    (fun c => by
      rw [a1]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hd1 i))
    (fun b => by
      rw [a2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hd2 i))
    NA NB NC
    (fun a ha b hb c hc => by
      have := hrel a ha b hb c hc
      rw [a1, a2]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination this)
    n z z z hn hz1 hz2 hz3
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Three

section Core

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- Two kernels inside `K`. -/
theorem cdim_two_ker {E M M' : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M'] (K : Submodule F E)
    (f : E →ₗ[F] M) (g : E →ₗ[F] M') {r : ℕ} (hf : cdim K (LinearMap.ker f) ≤ r)
    (hg : cdim K (LinearMap.ker g) ≤ r) :
    cdim K (K ⊓ LinearMap.ker f ⊓ LinearMap.ker g) ≤ 2 * r := by
  have h1 := cdim_inf_le K (K ⊓ LinearMap.ker f) (LinearMap.ker g)
  have h2 := cdim_inf_le K K (LinearMap.ker f)
  have h3 := cdim_self K
  omega

/-- **Steps 2 and 3 of (B2).**  Setting: the relation `∑_t (τ_t + σ_t) = 0` on the box `X`, a
sub-box `K` on which every cut vanishes separately, the six label spaces have slope `L ≥ 5` on
`K` (modulo vanishing forms), `τ_t` takes its values on `K` in a space `D_t` of dimension `≤ a`,
and at most `z` dimensions of every label space vanish on `K`.  Then every cut defect has rank
`≤ 12 a + 20 z` on `K_1 × K_t` at every point of `X`. -/
theorem core_small {L : ℕ} (hL : 5 ≤ L) (X K : Box4 F X1 X2 X3 X4) (hKX : K.le X)
    {𝒰2 : Submodule F (Bil F X1 X2)} {𝒰3 : Submodule F (Bil F X1 X3)}
    {𝒰4 : Submodule F (Bil F X1 X4)} {𝒬23 : Submodule F (Bil F X2 X3)}
    {𝒬24 : Submodule F (Bil F X2 X4)} {𝒬34 : Submodule F (Bil F X3 X4)}
    (hs2 : Slope K.s1 K.s2 L 𝒰2) (hs3 : Slope K.s1 K.s3 L 𝒰3) (hs4 : Slope K.s1 K.s4 L 𝒰4)
    (hs23 : Slope K.s2 K.s3 L 𝒬23) (hs24 : Slope K.s2 K.s4 L 𝒬24)
    (hs34 : Slope K.s3 K.s4 L 𝒬34)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (hτ2 : ∀ c p, τ2 c p ∈ 𝒰2) (hτ3 : ∀ c p, τ3 c p ∈ 𝒰3) (hτ4 : ∀ c p, τ4 c p ∈ 𝒰4)
    (hσ23 : ∀ a b, σ23 a b ∈ 𝒬23) (hσ24 : ∀ a b, σ24 a b ∈ 𝒬24)
    (hσ34 : ∀ a b, σ34 a b ∈ 𝒬34)
    (hrel : ∀ x1 ∈ X.s1, ∀ x2 ∈ X.s2, ∀ x3 ∈ X.s3, ∀ x4 ∈ X.s4,
      (τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
        (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3) = 0)
    (hc2 : ∀ x1 ∈ K.s1, ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4,
      τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4 = 0)
    (hc3 : ∀ x1 ∈ K.s1, ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4,
      τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4 = 0)
    (hc4 : ∀ x1 ∈ K.s1, ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4,
      τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3 = 0)
    (D2 : Submodule F (Bil F X1 X2)) (D3 : Submodule F (Bil F X1 X3))
    (D4 : Submodule F (Bil F X1 X4)) (hD2 : D2 ≤ 𝒰2) (hD3 : D3 ≤ 𝒰3) (hD4 : D4 ≤ 𝒰4)
    (hv2 : ∀ x3 ∈ K.s3, ∀ x4 ∈ K.s4, τ2 x3 x4 ∈ D2)
    (hv3 : ∀ x2 ∈ K.s2, ∀ x4 ∈ K.s4, τ3 x2 x4 ∈ D3)
    (hv4 : ∀ x2 ∈ K.s2, ∀ x3 ∈ K.s3, τ4 x2 x3 ∈ D4)
    (a z : ℕ) (ha2 : finrank F D2 ≤ a) (ha3 : finrank F D3 ≤ a) (ha4 : finrank F D4 ≤ a)
    (hz2 : finrank F ↥(𝒰2 ⊓ van K.s1 K.s2) ≤ z) (hz3 : finrank F ↥(𝒰3 ⊓ van K.s1 K.s3) ≤ z)
    (hz4 : finrank F ↥(𝒰4 ⊓ van K.s1 K.s4) ≤ z)
    (hz23 : finrank F ↥(𝒬23 ⊓ van K.s2 K.s3) ≤ z)
    (hz24 : finrank F ↥(𝒬24 ⊓ van K.s2 K.s4) ≤ z)
    (hz34 : finrank F ↥(𝒬34 ⊓ van K.s3 K.s4) ≤ z) :
    (∀ y3 ∈ X.s3, ∀ y4 ∈ X.s4, ∃ (N1 : Submodule F X1) (N2 : Submodule F X2), N1 ≤ K.s1 ∧
      N2 ≤ K.s2 ∧ cdim K.s1 N1 + cdim K.s2 N2 ≤ 12 * a + 20 * z ∧
      ∀ x1 ∈ N1, ∀ x2 ∈ N2, τ2 y3 y4 x1 x2 + σ34 x1 x2 y3 y4 = 0) ∧
    (∀ y2 ∈ X.s2, ∀ y4 ∈ X.s4, ∃ (N1 : Submodule F X1) (N3 : Submodule F X3), N1 ≤ K.s1 ∧
      N3 ≤ K.s3 ∧ cdim K.s1 N1 + cdim K.s3 N3 ≤ 12 * a + 20 * z ∧
      ∀ x1 ∈ N1, ∀ x3 ∈ N3, τ3 y2 y4 x1 x3 + σ24 x1 x3 y2 y4 = 0) ∧
    (∀ y2 ∈ X.s2, ∀ y3 ∈ X.s3, ∃ (N1 : Submodule F X1) (N4 : Submodule F X4), N1 ≤ K.s1 ∧
      N4 ≤ K.s4 ∧ cdim K.s1 N1 + cdim K.s4 N4 ≤ 12 * a + 20 * z ∧
      ∀ x1 ∈ N1, ∀ x4 ∈ N4, τ4 y2 y3 x1 x4 + σ23 x1 x4 y2 y3 = 0) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hKX
  -- the three extensions (consequence of Step 1)
  obtain ⟨ι34, _, e34, d34, ν34, he34, hd34, hν34, hx34⟩ :=
    ext_decomp τ2 σ34 𝒬34 hσ34 K.s1 K.s2 K.s3 K.s4
      (fun a ha b hb c hc p hp => hc2 a ha b hb c hc p hp)
  obtain ⟨ι24, _, e24, d24, ν24, he24, hd24, hν24, hx24⟩ :=
    ext_decomp τ3 σ24 𝒬24 hσ24 K.s1 K.s3 K.s2 K.s4
      (fun a ha b hb c hc p hp => hc3 a ha c hc b hb p hp)
  obtain ⟨ι23, _, e23, d23, ν23, he23, hd23, hν23, hx23⟩ :=
    ext_decomp τ4 σ23 𝒬23 hσ23 K.s1 K.s4 K.s2 K.s3
      (fun a ha b hb c hc p hp => hc4 a ha c hc p hp b hb)
  have hd34' : ∀ i, d34 i ∈ D2 := fun i => by
    obtain ⟨c, hc, p, hp, e⟩ := hd34 i
    rw [e]; exact hv2 c hc p hp
  have hd24' : ∀ i, d24 i ∈ D3 := fun i => by
    obtain ⟨c, hc, p, hp, e⟩ := hd24 i
    rw [e]; exact hv3 c hc p hp
  have hd23' : ∀ i, d23 i ∈ D4 := fun i => by
    obtain ⟨c, hc, p, hp, e⟩ := hd23 i
    rw [e]; exact hv4 c hc p hp
  set r : ℕ := 3 * a + 5 * z with hr
  -- Step 2, slot 4 fixed
  have F4 : ∀ y4 ∈ X.s4, cdim K.s3 (LinearMap.ker (τ2.flip y4)) ≤ r ∧
      cdim K.s2 (LinearMap.ker (τ3.flip y4)) ≤ r ∧
      cdim K.s1 (LinearMap.ker (σ23.flip y4)) ≤ r := by
    intro y4 hy4
    obtain ⟨Z1, hZ1c, hZ1⟩ := exists_ker_sub (M := Bil F X1 X4) D4 (evR y4)
    obtain ⟨Z2, hZ2c, hZ2⟩ := exists_ker_sub (M := Bil F X2 X4) (𝒬24 ⊓ van K.s2 K.s4) (evR y4)
    obtain ⟨Z3, hZ3c, hZ3⟩ := exists_ker_sub (M := Bil F X3 X4) (𝒬34 ⊓ van K.s3 K.s4) (evR y4)
    refine three_slot_pt hL hs2 hs3 hs23 (τ2.flip y4) (τ3.flip y4) (σ23.flip y4)
      (fun c => hτ2 _ _) (fun b => hτ3 _ _) (fun a => hσ23 _ _) D2 D3 hD2 hD3
      (fun i => (e34 i).flip y4) d34 hd34' (fun i => (e24 i).flip y4) d24 hd24' Z1 Z2 Z3 ?_
      (a + 2 * z) z a r ?_ hz2 hz3 hz23 ha2 ha3 (by omega)
    · intro x1 hx1 x2 hx2 x3 hx3
      have hr := hrel x1 (h1 hx1.2) x2 (h2 hx2.2) x3 (h3 hx3.2) y4 hy4
      have e1 := hx34 x1 hx1.2 x2 hx2.2 x3 y4
      have e2 := hx24 x1 hx1.2 x3 hx3.2 x2 y4
      have n1 : ν34 x1 x2 x3 y4 = 0 := hZ3 x3 hx3.1 _ (hν34 x1 x2)
      have n2 : ν24 x1 x3 x2 y4 = 0 := hZ2 x2 hx2.1 _ (hν24 x1 x3)
      have n3 : τ4 x2 x3 x1 y4 = 0 := hZ1 x1 hx1.1 _ (hv4 x2 hx2.2 x3 hx3.2)
      simp only [LinearMap.flip_apply]
      linear_combination hr - e1 - e2 - n1 - n2 - n3
    · have := hZ1c K.s1
      have := hZ2c K.s2
      have := hZ3c K.s3
      omega
  -- Step 2, slot 3 fixed
  have F3 : ∀ y3 ∈ X.s3, cdim K.s4 (LinearMap.ker (τ2 y3)) ≤ r ∧
      cdim K.s2 (LinearMap.ker (τ4.flip y3)) ≤ r ∧
      cdim K.s1 (LinearMap.ker (σ24.flip y3)) ≤ r := by
    intro y3 hy3
    obtain ⟨Z1, hZ1c, hZ1⟩ := exists_ker_sub (M := Bil F X1 X3) D3 (evR y3)
    obtain ⟨Z2, hZ2c, hZ2⟩ := exists_ker_sub (M := Bil F X2 X3) (𝒬23 ⊓ van K.s2 K.s3) (evR y3)
    obtain ⟨Z4, hZ4c, hZ4⟩ := exists_ker_sub (M := Bil F X3 X4) (𝒬34 ⊓ van K.s3 K.s4) (evL y3)
    refine three_slot_pt hL hs2 hs4 hs24 (τ2 y3) (τ4.flip y3) (σ24.flip y3)
      (fun c => hτ2 _ _) (fun b => hτ4 _ _) (fun a => hσ24 _ _) D2 D4 hD2 hD4
      (fun i => e34 i y3) d34 hd34' (fun i => (e23 i).flip y3) d23 hd23' Z1 Z2 Z4 ?_
      (a + 2 * z) z a r ?_ hz2 hz4 hz24 ha2 ha4 (by omega)
    · intro x1 hx1 x2 hx2 x4 hx4
      have hr := hrel x1 (h1 hx1.2) x2 (h2 hx2.2) y3 hy3 x4 (h4 hx4.2)
      have e1 := hx34 x1 hx1.2 x2 hx2.2 y3 x4
      have e2 := hx23 x1 hx1.2 x4 hx4.2 x2 y3
      have n1 : ν34 x1 x2 y3 x4 = 0 := hZ4 x4 hx4.1 _ (hν34 x1 x2)
      have n2 : ν23 x1 x4 x2 y3 = 0 := hZ2 x2 hx2.1 _ (hν23 x1 x4)
      have n3 : τ3 x2 x4 x1 y3 = 0 := hZ1 x1 hx1.1 _ (hv3 x2 hx2.2 x4 hx4.2)
      simp only [LinearMap.flip_apply]
      linear_combination hr - e1 - e2 - n1 - n2 - n3
    · have := hZ1c K.s1
      have := hZ2c K.s2
      have := hZ4c K.s4
      omega
  -- Step 2, slot 2 fixed
  have F2 : ∀ y2 ∈ X.s2, cdim K.s4 (LinearMap.ker (τ3 y2)) ≤ r ∧
      cdim K.s3 (LinearMap.ker (τ4 y2)) ≤ r ∧
      cdim K.s1 (LinearMap.ker (σ34.flip y2)) ≤ r := by
    intro y2 hy2
    obtain ⟨Z1, hZ1c, hZ1⟩ := exists_ker_sub (M := Bil F X1 X2) D2 (evR y2)
    obtain ⟨Z3, hZ3c, hZ3⟩ := exists_ker_sub (M := Bil F X2 X3) (𝒬23 ⊓ van K.s2 K.s3) (evL y2)
    obtain ⟨Z4, hZ4c, hZ4⟩ := exists_ker_sub (M := Bil F X2 X4) (𝒬24 ⊓ van K.s2 K.s4) (evL y2)
    refine three_slot_pt hL hs3 hs4 hs34 (τ3 y2) (τ4 y2) (σ34.flip y2)
      (fun c => hτ3 _ _) (fun b => hτ4 _ _) (fun a => hσ34 _ _) D3 D4 hD3 hD4
      (fun i => e24 i y2) d24 hd24' (fun i => e23 i y2) d23 hd23' Z1 Z3 Z4 ?_
      (a + 2 * z) z a r ?_ hz3 hz4 hz34 ha3 ha4 (by omega)
    · intro x1 hx1 x3 hx3 x4 hx4
      have hr := hrel x1 (h1 hx1.2) y2 hy2 x3 (h3 hx3.2) x4 (h4 hx4.2)
      have e1 := hx24 x1 hx1.2 x3 hx3.2 y2 x4
      have e2 := hx23 x1 hx1.2 x4 hx4.2 y2 x3
      have n1 : ν24 x1 x3 y2 x4 = 0 := hZ4 x4 hx4.1 _ (hν24 x1 x3)
      have n2 : ν23 x1 x4 y2 x3 = 0 := hZ3 x3 hx3.1 _ (hν23 x1 x4)
      have n3 : τ2 x3 x4 x1 y2 = 0 := hZ1 x1 hx1.1 _ (hv2 x3 hx3.2 x4 hx4.2)
      simp only [LinearMap.flip_apply]
      linear_combination hr - e1 - e2 - n1 - n2 - n3
    · have := hZ1c K.s1
      have := hZ3c K.s3
      have := hZ4c K.s4
      omega
  -- Step 3
  refine ⟨fun y3 hy3 y4 hy4 => ?_, fun y2 hy2 y4 hy4 => ?_, fun y2 hy2 y3 hy3 => ?_⟩
  · obtain ⟨-, f4b, f4c⟩ := F4 y4 hy4
    obtain ⟨-, f3b, f3c⟩ := F3 y3 hy3
    refine ⟨K.s1 ⊓ LinearMap.ker (σ24.flip y3) ⊓ LinearMap.ker (σ23.flip y4),
      K.s2 ⊓ LinearMap.ker (τ3.flip y4) ⊓ LinearMap.ker (τ4.flip y3),
      inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_left, ?_, ?_⟩
    · have := cdim_two_ker K.s1 _ _ f3c f4c
      have := cdim_two_ker K.s2 _ _ f4b f3b
      omega
    · rintro x1 ⟨⟨hx1, ha⟩, hb⟩ x2 ⟨⟨hx2, hc⟩, hd⟩
      have hr := hrel x1 (h1 hx1) x2 (h2 hx2) y3 hy3 y4 hy4
      have ea : σ24 x1 y3 = 0 := LinearMap.mem_ker.1 ha
      have eb : σ23 x1 y4 = 0 := LinearMap.mem_ker.1 hb
      have ec : τ3 x2 y4 = 0 := LinearMap.mem_ker.1 hc
      have ed : τ4 x2 y3 = 0 := LinearMap.mem_ker.1 hd
      rw [ea, eb, ec, ed] at hr
      simpa using hr
  · obtain ⟨f4a, -, f4c⟩ := F4 y4 hy4
    obtain ⟨-, f2b, f2c⟩ := F2 y2 hy2
    refine ⟨K.s1 ⊓ LinearMap.ker (σ34.flip y2) ⊓ LinearMap.ker (σ23.flip y4),
      K.s3 ⊓ LinearMap.ker (τ2.flip y4) ⊓ LinearMap.ker (τ4 y2),
      inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_left, ?_, ?_⟩
    · have := cdim_two_ker K.s1 _ _ f2c f4c
      have := cdim_two_ker K.s3 _ _ f4a f2b
      omega
    · rintro x1 ⟨⟨hx1, ha⟩, hb⟩ x3 ⟨⟨hx3, hc⟩, hd⟩
      have hr := hrel x1 (h1 hx1) y2 hy2 x3 (h3 hx3) y4 hy4
      have ea : σ34 x1 y2 = 0 := LinearMap.mem_ker.1 ha
      have eb : σ23 x1 y4 = 0 := LinearMap.mem_ker.1 hb
      have ec : τ2 x3 y4 = 0 := LinearMap.mem_ker.1 hc
      have ed : τ4 y2 x3 = 0 := LinearMap.mem_ker.1 hd
      rw [ea, eb, ec, ed] at hr
      simpa using hr
  · obtain ⟨f3a, -, f3c⟩ := F3 y3 hy3
    obtain ⟨f2a, -, f2c⟩ := F2 y2 hy2
    refine ⟨K.s1 ⊓ LinearMap.ker (σ34.flip y2) ⊓ LinearMap.ker (σ24.flip y3),
      K.s4 ⊓ LinearMap.ker (τ2 y3) ⊓ LinearMap.ker (τ3 y2),
      inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_left, ?_, ?_⟩
    · have := cdim_two_ker K.s1 _ _ f2c f3c
      have := cdim_two_ker K.s4 _ _ f3a f2a
      omega
    · rintro x1 ⟨⟨hx1, ha⟩, hb⟩ x4 ⟨⟨hx4, hc⟩, hd⟩
      have hr := hrel x1 (h1 hx1) y2 hy2 y3 hy3 x4 (h4 hx4)
      have ea : σ34 x1 y2 = 0 := LinearMap.mem_ker.1 ha
      have eb : σ24 x1 y3 = 0 := LinearMap.mem_ker.1 hb
      have ec : τ2 y3 x4 = 0 := LinearMap.mem_ker.1 hc
      have ed : τ3 y2 x4 = 0 := LinearMap.mem_ker.1 hd
      rw [ea, eb, ec, ed] at hr
      simpa using hr

end Core

end RestrictedKAP.PIT.Thm14
