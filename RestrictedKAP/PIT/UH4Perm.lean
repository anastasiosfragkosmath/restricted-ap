module

public import RestrictedKAP.PIT.UH4Tri
public import RestrictedKAP.PIT.Thm14S5SlotB
public import RestrictedKAP.PIT.Thm14S5SlotC

/-!
# [U] Propositions 5.1 and 6.1 at `d = 4` for one triangle, the three types of blocks

`stage_clean` (`UH4Tri.lean`) is stated for the type `{12, 34}`.  Here the types `{13, 24}` and
`{14, 23}` are obtained by relabelling the slots: the transposition `(2 3)` (`fix23`, `tern23`,
`ten12`, `fi`, `bx23`) gives `{13, 24}`, and then the transposition `(3 4)` (`fix34`, `bx34`)
applied to the data of `{13, 24}` gives `{14, 23}`.  The cleaning is transported by
`Clean.swap23`, `Clean.swap34`.  No `sorry`.

All results are stated in the original coordinates `X1, X2, X3, X4`, the rows in the natural
orientation `Ten F Xc Xd Xa Xb` (values in `Bil Xa Xb`, coefficients on the complementary slots
`c < d`).  The six old rows `τ2 τ3 τ4 σ23 σ24 σ34` (one for each pair) are the same for the
three types; the distinguished rows `ah aa ab` and the two other moving rows change.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.Thm14.S5

section Transport

variable {F : Type} [Field F]
  {A B C : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]

theorem flS_van_le {N1 : Submodule F A} {N2 : Submodule F B} :
    flS (van N1 N2) ≤ van N2 N1 := by
  intro q hq b hb a ha
  have := mem_flS hq a ha b hb
  simpa using this

theorem finrank_flS (𝒬 : Submodule F (Bil F A B)) : finrank F (flS 𝒬) = finrank F 𝒬 :=
  LinearEquiv.finrank_map_eq _ _

theorem flS_mono {𝒬 𝒬' : Submodule F (Bil F A B)} (h : 𝒬 ≤ 𝒬') : flS 𝒬 ≤ flS 𝒬' :=
  Submodule.map_mono h

theorem flS_f {𝒬 𝒬' : Submodule F (Bil F A B)} {N1 : Submodule F A} {N2 : Submodule F B}
    (h : 𝒬 ≤ 𝒬' ⊔ van N1 N2) : flS 𝒬 ≤ flS 𝒬' ⊔ van N2 N1 := by
  refine (flS_mono h).trans ?_
  unfold flS
  rw [Submodule.map_sup]
  exact sup_le_sup_left flS_van_le _

theorem flS_back {𝒬 𝒬' 𝒩 : Submodule F (Bil F A B)} {N1 : Submodule F A} {N2 : Submodule F B}
    (h : 𝒬' ≤ 𝒬 ⊔ 𝒩 ⊔ van N1 N2) : flS 𝒬' ≤ flS 𝒬 ⊔ flS 𝒩 ⊔ van N2 N1 := by
  refine (flS_mono h).trans ?_
  unfold flS
  rw [Submodule.map_sup, Submodule.map_sup]
  exact sup_le_sup_left flS_van_le _

theorem low3_flip12 {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {N1 : Submodule F A} {N2 : Submodule F B}
    {N3 : Submodule F C} {t : Tri F A B C} (h : Low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 t) :
    Low3 (flS 𝒬AB) 𝒬BC 𝒬AC N2 N1 N3 (flT12 t) := by
  obtain ⟨c3, c2, c1, m3, m2, m1, e⟩ := h
  refine ⟨(fl : Bil F A B ≃ₗ[F] Bil F B A).toLinearMap ∘ₗ c3, c1, c2,
    fun x => fl_mem (m3 x), m1, m2, fun b hb a ha c hc => ?_⟩
  have := e a ha b hb c hc
  change t a b c = _ at this
  change t a b c = (fl (c3 c)) b a + (c1 a) b c + (c2 b) a c
  rw [this]; simp only [fl_apply]; ring

theorem low3_flip23 {𝒬AB : Submodule F (Bil F A B)} {𝒬AC : Submodule F (Bil F A C)}
    {𝒬BC : Submodule F (Bil F B C)} {N1 : Submodule F A} {N2 : Submodule F B}
    {N3 : Submodule F C} {t : Tri F A B C} (h : Low3 𝒬AB 𝒬AC 𝒬BC N1 N2 N3 t) :
    Low3 𝒬AC 𝒬AB (flS 𝒬BC) N1 N3 N2 (flT23 t) := by
  obtain ⟨c3, c2, c1, m3, m2, m1, e⟩ := h
  refine ⟨c2, c3, (fl : Bil F B C ≃ₗ[F] Bil F C B).toLinearMap ∘ₗ c1,
    m2, m3, fun x => fl_mem (m1 x), fun a ha c hc b hb => ?_⟩
  have := e a ha b hb c hc
  change t a b c = _ at this
  change t a b c = (c2 b) a c + (c3 c) a b + (fl (c1 a)) c b
  rw [this]; simp only [fl_apply]; ring

end Transport

section Swap

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

theorem Clean.swap23 {Φ Φ' : Fixed4 F X1 X2 X3 X4} {n : ℕ} (h : Clean Φ Φ' n) :
    Clean (fix23 Φ) (fix23 Φ') n := by
  obtain ⟨𝒩12, 𝒩13, 𝒩14, 𝒩23, 𝒩24, 𝒩34, hc, b12, b13, b14, b23, b24, b34⟩ := h.back
  refine
    { hY := le_bx23 h.hY
      f12 := h.f13, f13 := h.f12, f14 := h.f14, f23 := flS_f h.f23, f24 := h.f34, f34 := h.f24
      back := ⟨𝒩13, 𝒩12, 𝒩14, flS 𝒩23, 𝒩34, 𝒩24, ?_, b13, b12, b14, flS_back b23, b34, b24⟩
      t1 := ?_, t2 := h.t3, t3 := h.t2, t4 := ?_ }
  · have e := cd4_bx23 Φ.Y Φ'.Y
    rw [show cd4 (fix23 Φ).Y (fix23 Φ').Y = cd4 Φ.Y Φ'.Y from e, finrank_flS]
    omega
  · intro t ht
    obtain ⟨t0, h0, rfl⟩ := ht
    obtain ⟨t', ht', hl⟩ := h.t1 t0 h0
    refine ⟨flT12 t', Submodule.mem_map_of_mem ht', ?_⟩
    have key := low3_flip12 hl
    rw [map_sub] at key
    exact key
  · intro t ht
    obtain ⟨t0, h0, rfl⟩ := ht
    obtain ⟨t', ht', hl⟩ := h.t4 t0 h0
    refine ⟨flT23 t', Submodule.mem_map_of_mem ht', ?_⟩
    have key := low3_flip23 hl
    rw [map_sub] at key
    exact key

theorem Clean.swap34 {Φ Φ' : Fixed4 F X1 X2 X3 X4} {n : ℕ} (h : Clean Φ Φ' n) :
    Clean (fix34 Φ) (fix34 Φ') n := by
  obtain ⟨𝒩12, 𝒩13, 𝒩14, 𝒩23, 𝒩24, 𝒩34, hc, b12, b13, b14, b23, b24, b34⟩ := h.back
  refine
    { hY := le_bx34 h.hY
      f12 := h.f12, f13 := h.f14, f14 := h.f13, f23 := h.f24, f24 := h.f23, f34 := flS_f h.f34
      back := ⟨𝒩12, 𝒩14, 𝒩13, 𝒩24, 𝒩23, flS 𝒩34, ?_, b12, b14, b13, b24, b23, flS_back b34⟩
      t1 := ?_, t2 := ?_, t3 := h.t4, t4 := h.t3 }
  · have e := cd4_bx34 Φ.Y Φ'.Y
    rw [show cd4 (fix34 Φ).Y (fix34 Φ').Y = cd4 Φ.Y Φ'.Y from e, finrank_flS]
    omega
  · intro t ht
    obtain ⟨t0, h0, rfl⟩ := ht
    obtain ⟨t', ht', hl⟩ := h.t1 t0 h0
    refine ⟨flT23 t', Submodule.mem_map_of_mem ht', ?_⟩
    have key := low3_flip23 hl
    rw [map_sub] at key
    exact key
  · intro t ht
    obtain ⟨t0, h0, rfl⟩ := ht
    obtain ⟨t', ht', hl⟩ := h.t2 t0 h0
    refine ⟨flT23 t', Submodule.mem_map_of_mem ht', ?_⟩
    have key := low3_flip23 hl
    rw [map_sub] at key
    exact key

end Swap

section Types

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

/-- `stage_clean` for the type `{12, 34}` (alias, same statement). -/
alias stage_clean_1234 := stage_clean

/-- **[U, Propositions 5.1 and 6.1] at `d = 4` for one triangle and the type `{13, 24}`**: the
statement of `stage_clean` with the roles of the slots `2` and `3` exchanged, in the original
coordinates.  The distinguished block pair is `(13, 24)`: `I ⊇ 𝒬^{13}(Φ) + van X`,
`I' ⊇ 𝒬^{24}(Φ) + van X`, the rows `ah aa ab : Ten F X2 X4 X1 X3` have values in `Bil X1 X3`
and the conclusion is `ah = f + f' + ε` on `X.s2 × X.s4`.  The other two moving rows are those of
the types `{12, 34}` (`β2`) and `{14, 23}` (`β4`). -/
theorem stage_clean_1324 (hF : 3 ≤ Fintype.card F) (Φ Φ' : Fixed4 F X1 X2 X3 X4) {n : ℕ}
    (hcl : Clean Φ Φ' n) (hL' : 866602 ≤ Φ'.L)
    (A2 : E2 → Bil F X1 X2) (B2 : E2 → Bil F X3 X4) (A3 : E3 → Bil F X1 X3)
    (B3 : E3 → Bil F X2 X4) (A4 : E4 → Bil F X1 X4) (B4 : E4 → Bil F X2 X3)
    (Uh Ua Ub : Submodule F (Bil F X1 X3)) (Uh' Ua' Ub' : Submodule F (Bil F X2 X4))
    (hU : Uh ⊔ Ua ⊔ Ub ≤ Φ'.𝒬13 ⊔ van Φ'.Y.s1 Φ'.Y.s3)
    (hU' : Uh' ⊔ Ua' ⊔ Ub' ≤ Φ'.𝒬24 ⊔ van Φ'.Y.s2 Φ'.Y.s4)
    (ah aa ab : Ten F X2 X4 X1 X3)
    (hah : ∀ c p, ah c p ∈ Uh) (haa : ∀ c p, aa c p ∈ Ua) (hab : ∀ c p, ab c p ∈ Ub)
    (hah' : ∀ a b, tr ah a b ∈ Uh') (haa' : ∀ a b, tr aa a b ∈ Ua')
    (hab' : ∀ a b, tr ab a b ∈ Ub')
    (β2 : Ten F X3 X4 X1 X2) (β4 : Ten F X2 X3 X1 X4)
    (hβ2 : ∀ c p, β2 c p ∈ Φ'.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2)
    (hβ4 : ∀ c p, β4 c p ∈ Φ'.𝒬14 ⊔ van Φ'.Y.s1 Φ'.Y.s4)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (hτ2 : ∀ c p, τ2 c p ∈ Φ.𝒬12) (hτ3 : ∀ c p, τ3 c p ∈ Φ.𝒬13) (hτ4 : ∀ c p, τ4 c p ∈ Φ.𝒬14)
    (hσ23 : ∀ a b, σ23 a b ∈ Φ.𝒬23) (hσ24 : ∀ a b, σ24 a b ∈ Φ.𝒬24)
    (hσ34 : ∀ a b, σ34 a b ∈ Φ.𝒬34)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ Φ.𝒯1) (hθ2 : ∀ x, θ2 x ∈ Φ.𝒯2) (hθ3 : ∀ x, θ3 x ∈ Φ.𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ Φ.𝒯4)
    (hrel : ∀ x1 ∈ Φ'.Y.s1, ∀ x2 ∈ Φ'.Y.s2, ∀ x3 ∈ Φ'.Y.s3, ∀ x4 ∈ Φ'.Y.s4,
      (ah x2 x4 x1 x3 + aa x2 x4 x1 x3 - ab x2 x4 x1 x3) +
        (β2 x3 x4 x1 x2 + β4 x2 x3 x1 x4) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, A2 e x1 x2 * B2 e x3 x4 + ∑ e, A3 e x1 x3 * B3 e x2 x4 +
        ∑ e, A4 e x1 x4 * B4 e x2 x3) :
    ∃ X : Box4 F X1 X2 X3 X4, X.le Φ'.Y ∧ Φ.L * cd4 Φ'.Y X ≤ 3 * n ∧
      ∀ (I : Submodule F (Bil F X1 X3)) (I' : Submodule F (Bil F X2 X4)),
        Φ.𝒬13 ⊔ van X.s1 X.s3 ≤ I → Φ.𝒬24 ⊔ van X.s2 X.s4 ≤ I' →
        ∃ (f f' ε : Ten F X2 X4 X1 X3) (Dε : Submodule F (Bil F X1 X3)),
          (∀ c p, f c p ∈ I) ∧ (∀ a b, tr f' a b ∈ I' ⊔ Ua') ∧ (∀ c p, ε c p ∈ Dε) ∧
          Φ'.L * (finrank F Dε + finrank F I) ≤ 110770570550875 *
              (Φ'.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 Φ'.Y X) +
            Φ'.L * finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) ∧
          ∀ c ∈ X.s2, ∀ p ∈ X.s4, ah c p = f c p + f' c p + ε c p := by
  obtain ⟨X, hXK, hloss, key⟩ := stage_clean hF (fix23 Φ) (fix23 Φ') hcl.swap23 hL'
    A3 B3 A2 B2 A4 (fun e => fl (B4 e)) Uh Ua Ub Uh' Ua' Ub' hU hU' ah aa ab hah haa hab hah' haa'
    hab' β2 (ten12 β4) hβ2 (fun c p => hβ4 p c) τ3 τ2 (ten12 τ4) (fi σ23) σ34 σ24
    hτ3 hτ2 (fun c p => hτ4 p c) (fun a b => fl_mem (hσ23 a b)) hσ34 hσ24
    (tern23 ⟨θ1, θ2, θ3, θ4⟩).θ1 (tern23 ⟨θ1, θ2, θ3, θ4⟩).θ2 (tern23 ⟨θ1, θ2, θ3, θ4⟩).θ3
    (tern23 ⟨θ1, θ2, θ3, θ4⟩).θ4 (fun x => Submodule.mem_map_of_mem (hθ1 x)) hθ3 hθ2
    (fun x => Submodule.mem_map_of_mem (hθ4 x))
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have h := hrel x1 h1 x3 h3 x2 h2 x4 h4
      simp only [tern23, fi_apply4, ten12_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        flT12_apply, flT23_apply, fl_apply]
      linear_combination h)
  refine ⟨bx23 X, ⟨hXK.1, hXK.2.2.1, hXK.2.1, hXK.2.2.2⟩, ?_, fun I I' hI hI' => ?_⟩
  · have e : cd4 (fix23 Φ').Y X = cd4 Φ'.Y (bx23 X) := cd4_bx23 Φ'.Y (bx23 X)
    rw [e] at hloss
    exact hloss
  · obtain ⟨f, f', ε, Dε, h1, h2, h3, h4, h5⟩ := key I I' hI hI'
    refine ⟨f, f', ε, Dε, h1, h2, h3, ?_, h5⟩
    have e : Fintype.card E3 + Fintype.card E2 + Fintype.card E4 =
      Fintype.card E2 + Fintype.card E3 + Fintype.card E4 := by omega
    have e' : cd4 (fix23 Φ').Y X = cd4 Φ'.Y (bx23 X) := cd4_bx23 Φ'.Y (bx23 X)
    rw [e, e'] at h4
    exact h4


/-- **[U, Propositions 5.1 and 6.1] at `d = 4` for one triangle and the type `{14, 23}`**: the
statement of `stage_clean` for the distinguished block pair `(14, 23)`: `I ⊇ 𝒬^{14}(Φ) + van X`,
`I' ⊇ 𝒬^{23}(Φ) + van X`, the rows `ah aa ab : Ten F X2 X3 X1 X4` have values in `Bil X1 X4`
and the conclusion is `ah = f + f' + ε` on `X.s2 × X.s3`.  The other two moving rows are those of
the types `{12, 34}` (`β2`) and `{13, 24}` (`β3`). -/
theorem stage_clean_1423 (hF : 3 ≤ Fintype.card F) (Φ Φ' : Fixed4 F X1 X2 X3 X4) {n : ℕ}
    (hcl : Clean Φ Φ' n) (hL' : 866602 ≤ Φ'.L)
    (A2 : E2 → Bil F X1 X2) (B2 : E2 → Bil F X3 X4) (A3 : E3 → Bil F X1 X3)
    (B3 : E3 → Bil F X2 X4) (A4 : E4 → Bil F X1 X4) (B4 : E4 → Bil F X2 X3)
    (Uh Ua Ub : Submodule F (Bil F X1 X4)) (Uh' Ua' Ub' : Submodule F (Bil F X2 X3))
    (hU : Uh ⊔ Ua ⊔ Ub ≤ Φ'.𝒬14 ⊔ van Φ'.Y.s1 Φ'.Y.s4)
    (hU' : Uh' ⊔ Ua' ⊔ Ub' ≤ Φ'.𝒬23 ⊔ van Φ'.Y.s2 Φ'.Y.s3)
    (ah aa ab : Ten F X2 X3 X1 X4)
    (hah : ∀ c p, ah c p ∈ Uh) (haa : ∀ c p, aa c p ∈ Ua) (hab : ∀ c p, ab c p ∈ Ub)
    (hah' : ∀ a b, tr ah a b ∈ Uh') (haa' : ∀ a b, tr aa a b ∈ Ua')
    (hab' : ∀ a b, tr ab a b ∈ Ub')
    (β2 : Ten F X3 X4 X1 X2) (β3 : Ten F X2 X4 X1 X3)
    (hβ2 : ∀ c p, β2 c p ∈ Φ'.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2)
    (hβ3 : ∀ c p, β3 c p ∈ Φ'.𝒬13 ⊔ van Φ'.Y.s1 Φ'.Y.s3)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (hτ2 : ∀ c p, τ2 c p ∈ Φ.𝒬12) (hτ3 : ∀ c p, τ3 c p ∈ Φ.𝒬13) (hτ4 : ∀ c p, τ4 c p ∈ Φ.𝒬14)
    (hσ23 : ∀ a b, σ23 a b ∈ Φ.𝒬23) (hσ24 : ∀ a b, σ24 a b ∈ Φ.𝒬24)
    (hσ34 : ∀ a b, σ34 a b ∈ Φ.𝒬34)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ Φ.𝒯1) (hθ2 : ∀ x, θ2 x ∈ Φ.𝒯2) (hθ3 : ∀ x, θ3 x ∈ Φ.𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ Φ.𝒯4)
    (hrel : ∀ x1 ∈ Φ'.Y.s1, ∀ x2 ∈ Φ'.Y.s2, ∀ x3 ∈ Φ'.Y.s3, ∀ x4 ∈ Φ'.Y.s4,
      (ah x2 x3 x1 x4 + aa x2 x3 x1 x4 - ab x2 x3 x1 x4) +
        (β2 x3 x4 x1 x2 + β3 x2 x4 x1 x3) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, A2 e x1 x2 * B2 e x3 x4 + ∑ e, A3 e x1 x3 * B3 e x2 x4 +
        ∑ e, A4 e x1 x4 * B4 e x2 x3) :
    ∃ X : Box4 F X1 X2 X3 X4, X.le Φ'.Y ∧ Φ.L * cd4 Φ'.Y X ≤ 3 * n ∧
      ∀ (I : Submodule F (Bil F X1 X4)) (I' : Submodule F (Bil F X2 X3)),
        Φ.𝒬14 ⊔ van X.s1 X.s4 ≤ I → Φ.𝒬23 ⊔ van X.s2 X.s3 ≤ I' →
        ∃ (f f' ε : Ten F X2 X3 X1 X4) (Dε : Submodule F (Bil F X1 X4)),
          (∀ c p, f c p ∈ I) ∧ (∀ a b, tr f' a b ∈ I' ⊔ Ua') ∧ (∀ c p, ε c p ∈ Dε) ∧
          Φ'.L * (finrank F Dε + finrank F I) ≤ 110770570550875 *
              (Φ'.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 Φ'.Y X) +
            Φ'.L * finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) ∧
          ∀ c ∈ X.s2, ∀ p ∈ X.s3, ah c p = f c p + f' c p + ε c p := by
  obtain ⟨X, hXK, hloss, key⟩ := stage_clean_1324 hF (fix34 Φ) (fix34 Φ') hcl.swap34 hL'
    A2 (fun e => fl (B2 e)) A4 B4 A3 B3 Uh Ua Ub Uh' Ua' Ub' hU hU' ah aa ab hah haa hab hah' haa'
    hab' (ten12 β2) β3 (fun c p => hβ2 p c) hβ3 (ten12 τ2) τ4 τ3 σ24 σ23 (fi σ34)
    (fun c p => hτ2 p c) hτ4 hτ3 hσ24 hσ23 (fun a b => fl_mem (hσ34 a b))
    (tern34 ⟨θ1, θ2, θ3, θ4⟩).θ1 (tern34 ⟨θ1, θ2, θ3, θ4⟩).θ2 (tern34 ⟨θ1, θ2, θ3, θ4⟩).θ3
    (tern34 ⟨θ1, θ2, θ3, θ4⟩).θ4 (fun x => Submodule.mem_map_of_mem (hθ1 x))
    (fun x => Submodule.mem_map_of_mem (hθ2 x)) hθ4 hθ3
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have h := hrel x1 h1 x2 h2 x4 h4 x3 h3
      simp only [tern34, fi_apply4, ten12_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        flT23_apply, fl_apply, LinearMap.flip_apply]
      linear_combination h)
  refine ⟨bx34 X, ⟨hXK.1, hXK.2.1, hXK.2.2.2, hXK.2.2.1⟩, ?_, fun I I' hI hI' => ?_⟩
  · have e : cd4 (fix34 Φ').Y X = cd4 Φ'.Y (bx34 X) := cd4_bx34 Φ'.Y (bx34 X)
    rw [e] at hloss
    exact hloss
  · obtain ⟨f, f', ε, Dε, h1, h2, h3, h4, h5⟩ := key I I' hI hI'
    refine ⟨f, f', ε, Dε, h1, h2, h3, ?_, h5⟩
    have e : Fintype.card E2 + Fintype.card E4 + Fintype.card E3 =
      Fintype.card E2 + Fintype.card E3 + Fintype.card E4 := by omega
    have e' : cd4 (fix34 Φ').Y X = cd4 Φ'.Y (bx34 X) := cd4_bx34 Φ'.Y (bx34 X)
    rw [e, e'] at h4
    exact h4

end Types

end RestrictedKAP.PIT.Thm14.UH4
