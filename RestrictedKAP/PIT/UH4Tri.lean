module

public import RestrictedKAP.PIT.UH4Clean2

/-!
# [U] Propositions 5.1 and 6.1 at `d = 4` for one triangle, from the rows of the old system

[U] = `halving_UH.tex`.  No `sorry`.

`stage_clean` composes the cleaning (`Clean Φ Φ' n`, produced by `clean_fixed`) with
`stage_four_label'` (certificate and native shift).  It is the stage of [U, Proposition 6.1] for
one label `h` and the type `P = {12, 34}`, with all hypotheses on the rows stated for the *old*
fixed list `Φ`:

* `Φ'` is a cleaning of `Φ` of size `n`, of slopes `Φ'.L ≥ 866602` (the fixed threshold `L_*`);
* the moving supports of the triangle on the blocks `12`, `34` lie in the binary spaces of
  `Φ'` modulo the forms vanishing on the box `K = Φ'.Y` (they were appended to the list);
* `hrel`: the triangle `δT = 0` on `K`:  `δα^{12|34} + δα^{13|24} + δα^{14|23} + δF = ∑ errors`,
  with `δF = ∑ Φτ^{st} + ∑ Φθ_v` in the ideal of the **old** list `Φ`, the terms of the two
  other types having their values (on one side) in the binary spaces of `Φ'` modulo `van K`,
  and `w = |E2| + |E3| + |E4|` binary-binary error products.

Conclusion: there is a box `X ≤ K` (it depends on the triangle only) with
`Φ.L codim(X ≤ K) ≤ 3 n` such that for all `I ⊇ 𝒬^{12}(Φ) + van X`, `I' ⊇ 𝒬^{34}(Φ) + van X`:
on `X`, `α_h^P = f + f' + ε` with `f ∈ I ⊗ W_{34}`, `f' ∈ W_{12} ⊗ (I' + U_a^{34})` and `ε` of
rank `ρ`, `L_* (ρ - 𝔤(h, b)) ≤ C (L_* w + codim(X ≤ K))`, i.e.

`ρ ≤ C w + 3 C n / (L_* L) + 𝔤(h, b)`,   `𝔤(h, b) = dim (Ū_h ∩ Ū_b)` modulo `I`.

With `n ≤ 2 W = O(R)` this is the cost bound (15) of [U, Proposition 6.1] at `d = 4`.
The spaces `I`, `I'` are those of the fixed forms of the old list, of the training span and of
the moving ideals `van N` (`train_ideals`).

The lost ternary labels are removed by the box `X` (`rewrite_tern`); there are no lost binary
labels (docstring of `UH4Clean2.lean`).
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

section Tri

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

theorem q_of_fwd {E : Type} [AddCommGroup E] [Module F E] {𝒬 𝒬' V : Submodule F E}
    (h : 𝒬 ≤ 𝒬' ⊔ V) : 𝒬 ≤ 𝒬' ⊓ (𝒬 ⊔ V) ⊔ V := by
  intro x hx
  obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.1 (h hx)
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨hy, ?_⟩) (Submodule.mem_sup_right hv)
  have e : y = (y + v) - v := by abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hv)

theorem loss_arith {L n z1 z2 z3 z4 c1 c2 c3 c4 n12 n13 n14 n23 n24 n34 : ℕ}
    (hn : c1 + c2 + c3 + c4 + (n12 + n13 + n14 + n23 + n24 + n34) ≤ n)
    (h1 : L * z1 ≤ c2 + c3 + c4 + (n23 + n24 + n34))
    (h2 : L * z2 ≤ c1 + c3 + c4 + (n13 + n14 + n34))
    (h3 : L * z3 ≤ c1 + c2 + c4 + (n12 + n14 + n24))
    (h4 : L * z4 ≤ c1 + c2 + c3 + (n12 + n13 + n23)) :
    L * (z1 + z2 + z3 + z4) ≤ 3 * n := by
  have e : L * (z1 + z2 + z3 + z4) = L * z1 + L * z2 + L * z3 + L * z4 := by ring
  omega

/-- **[U, Propositions 5.1 and 6.1] at `d = 4` for one triangle and the type `{12, 34}`**
(see the file docstring). -/
theorem stage_clean (hF : 3 ≤ Fintype.card F) (Φ Φ' : Fixed4 F X1 X2 X3 X4) {n : ℕ}
    (hcl : Clean Φ Φ' n) (hL' : 866602 ≤ Φ'.L)
    (A2 : E2 → Bil F X1 X2) (B2 : E2 → Bil F X3 X4) (A3 : E3 → Bil F X1 X3)
    (B3 : E3 → Bil F X2 X4) (A4 : E4 → Bil F X1 X4) (B4 : E4 → Bil F X2 X3)
    (Uh Ua Ub : Submodule F (Bil F X1 X2)) (Uh' Ua' Ub' : Submodule F (Bil F X3 X4))
    (hU : Uh ⊔ Ua ⊔ Ub ≤ Φ'.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2)
    (hU' : Uh' ⊔ Ua' ⊔ Ub' ≤ Φ'.𝒬34 ⊔ van Φ'.Y.s3 Φ'.Y.s4)
    (ah aa ab : Ten F X3 X4 X1 X2)
    (hah : ∀ c p, ah c p ∈ Uh) (haa : ∀ c p, aa c p ∈ Ua) (hab : ∀ c p, ab c p ∈ Ub)
    (hah' : ∀ a b, tr ah a b ∈ Uh') (haa' : ∀ a b, tr aa a b ∈ Ua')
    (hab' : ∀ a b, tr ab a b ∈ Ub')
    (β3 : Ten F X2 X4 X1 X3) (β4 : Ten F X2 X3 X1 X4)
    (hβ3 : ∀ c p, β3 c p ∈ Φ'.𝒬13 ⊔ van Φ'.Y.s1 Φ'.Y.s3)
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
      (ah x3 x4 x1 x2 + aa x3 x4 x1 x2 - ab x3 x4 x1 x2) +
        (β3 x2 x4 x1 x3 + β4 x2 x3 x1 x4) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, A2 e x1 x2 * B2 e x3 x4 + ∑ e, A3 e x1 x3 * B3 e x2 x4 +
        ∑ e, A4 e x1 x4 * B4 e x2 x3) :
    ∃ X : Box4 F X1 X2 X3 X4, X.le Φ'.Y ∧ Φ.L * cd4 Φ'.Y X ≤ 3 * n ∧
      ∀ (I : Submodule F (Bil F X1 X2)) (I' : Submodule F (Bil F X3 X4)),
        Φ.𝒬12 ⊔ van X.s1 X.s2 ≤ I → Φ.𝒬34 ⊔ van X.s3 X.s4 ≤ I' →
        ∃ (f f' ε : Ten F X3 X4 X1 X2) (Dε : Submodule F (Bil F X1 X2)),
          (∀ c p, f c p ∈ I) ∧ (∀ a b, tr f' a b ∈ I' ⊔ Ua') ∧ (∀ c p, ε c p ∈ Dε) ∧
          Φ'.L * (finrank F Dε + finrank F I) ≤ 110770570550875 *
              (Φ'.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 Φ'.Y X) +
            Φ'.L * finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) ∧
          ∀ c ∈ X.s3, ∀ p ∈ X.s4, ah c p = f c p + f' c p + ε c p := by
  obtain ⟨𝒩12, 𝒩13, 𝒩14, 𝒩23, 𝒩24, 𝒩34, hcount, b12, b13, b14, b23, b24, b34⟩ := hcl.back
  obtain ⟨hK1, hK2, hK3, hK4⟩ := hcl.hY
  obtain ⟨𝒪1, Z1, -, -, sup1, sl1, -, bd1⟩ :=
    clean_tern hK2 hK3 hK4 Φ.hT1 Φ'.hT1 b23 b24 b34 hcl.t1
  obtain ⟨𝒪2, Z2, -, -, sup2, sl2, -, bd2⟩ :=
    clean_tern hK1 hK3 hK4 Φ.hT2 Φ'.hT2 b13 b14 b34 hcl.t2
  obtain ⟨𝒪3, Z3, -, -, sup3, sl3, -, bd3⟩ :=
    clean_tern hK1 hK2 hK4 Φ.hT3 Φ'.hT3 b12 b14 b24 hcl.t3
  obtain ⟨𝒪4, Z4, -, -, sup4, sl4, -, bd4⟩ :=
    clean_tern hK1 hK2 hK3 Φ.hT4 Φ'.hT4 b12 b13 b23 hcl.t4
  obtain ⟨θ1', N1, hθ1', e1, c1⟩ := rewrite_tern sup1 θ1 hθ1
  obtain ⟨θ2', N2, hθ2', e2, c2⟩ := rewrite_tern sup2 θ2 hθ2
  obtain ⟨θ3', N3, hθ3', e3, c3⟩ := rewrite_tern sup3 θ3 hθ3
  obtain ⟨θ4', N4, hθ4', e4, c4⟩ := rewrite_tern sup4 θ4 hθ4
  obtain ⟨X, hXd⟩ : ∃ X : Box4 F X1 X2 X3 X4,
      X = ⟨Φ'.Y.s1 ⊓ N1, Φ'.Y.s2 ⊓ N2, Φ'.Y.s3 ⊓ N3, Φ'.Y.s4 ⊓ N4⟩ := ⟨_, rfl⟩
  have hXK : X.le Φ'.Y := by
    rw [hXd]; exact ⟨inf_le_left, inf_le_left, inf_le_left, inf_le_left⟩
  have hcd : cd4 Φ'.Y X ≤ finrank F Z1 + finrank F Z2 + finrank F Z3 + finrank F Z4 := by
    rw [hXd]
    show cdim Φ'.Y.s1 (Φ'.Y.s1 ⊓ N1) + cdim Φ'.Y.s2 (Φ'.Y.s2 ⊓ N2) +
      cdim Φ'.Y.s3 (Φ'.Y.s3 ⊓ N3) + cdim Φ'.Y.s4 (Φ'.Y.s4 ⊓ N4) ≤ _
    rw [cdim_inf_self', cdim_inf_self', cdim_inf_self', cdim_inf_self']
    have := c1 Φ'.Y.s1
    have := c2 Φ'.Y.s2
    have := c3 Φ'.Y.s3
    have := c4 Φ'.Y.s4
    omega
  have hloss : Φ.L * cd4 Φ'.Y X ≤ 3 * n := by
    have h1 := loss_arith (L := Φ.L) (show cdim Φ.Y.s1 Φ'.Y.s1 + cdim Φ.Y.s2 Φ'.Y.s2 +
      cdim Φ.Y.s3 Φ'.Y.s3 + cdim Φ.Y.s4 Φ'.Y.s4 + _ ≤ n from hcount) bd1 bd2 bd3 bd4
    exact (Nat.mul_le_mul_left _ hcd).trans h1
  refine ⟨X, hXK, hloss, fun I I' hI hI' => ?_⟩
  have hX1 : X.s1 ≤ Φ'.Y.s1 := hXK.1
  have hX2 : X.s2 ≤ Φ'.Y.s2 := hXK.2.1
  have hX3 : X.s3 ≤ Φ'.Y.s3 := hXK.2.2.1
  have hX4 : X.s4 ≤ Φ'.Y.s4 := hXK.2.2.2
  have hN1 : X.s1 ≤ N1 := by rw [hXd]; exact inf_le_right
  have hN2 : X.s2 ≤ N2 := by rw [hXd]; exact inf_le_right
  have hN3 : X.s3 ≤ N3 := by rw [hXd]; exact inf_le_right
  have hN4 : X.s4 ≤ N4 := by rw [hXd]; exact inf_le_right
  obtain ⟨s12, hs12, d12, sp12, -⟩ := exists_mark b12
  obtain ⟨s34, hs34, d34, sp34, -⟩ := exists_mark b34
  let S : Setup F X1 X2 X3 X4 E2 E3 E4 := Φ'.setup X hXK A2 B2 A3 B3 A4 B4
  let m : Mark S :=
    { s12 := s12, q12 := Φ'.𝒬12 ⊓ (Φ.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2)
      s13 := ⊥, q13 := Φ'.𝒬13, s14 := ⊥, q14 := Φ'.𝒬14
      s23 := ⊥, q23 := Φ'.𝒬23, s24 := ⊥, q24 := Φ'.𝒬24
      s34 := s34, q34 := Φ'.𝒬34 ⊓ (Φ.𝒬34 ⊔ van Φ'.Y.s3 Φ'.Y.s4)
      hs12 := hs12, hq12 := inf_le_left, hs13 := bot_le, hq13 := le_rfl
      hs14 := bot_le, hq14 := le_rfl, hs23 := bot_le, hq23 := le_rfl
      hs24 := bot_le, hq24 := le_rfl, hs34 := hs34, hq34 := inf_le_left
      d12 := d12, d13 := bot_inf_eq _, d14 := bot_inf_eq _, d23 := bot_inf_eq _
      d24 := bot_inf_eq _, d34 := d34 }
  obtain ⟨τ2q, τ2V, hτ2q, hτ2V, eτ2⟩ := rewrite_bin (q_of_fwd hcl.f12) τ2 hτ2
  obtain ⟨σ34q, σ34V, hσ34q, hσ34V, eσ34⟩ := rewrite_bin (q_of_fwd hcl.f34) σ34 hσ34
  obtain ⟨τ3q, τ3V, hτ3q, hτ3V, eτ3⟩ := rewrite_bin hcl.f13 τ3 hτ3
  obtain ⟨τ4q, τ4V, hτ4q, hτ4V, eτ4⟩ := rewrite_bin hcl.f14 τ4 hτ4
  obtain ⟨σ23q, σ23V, hσ23q, hσ23V, eσ23⟩ := rewrite_bin hcl.f23 σ23 hσ23
  obtain ⟨σ24q, σ24V, hσ24q, hσ24V, eσ24⟩ := rewrite_bin hcl.f24 σ24 hσ24
  obtain ⟨β3q, β3V, hβ3q, hβ3V, eβ3⟩ := rewrite_bin (le_refl _) β3 hβ3
  obtain ⟨β4q, β4V, hβ4q, hβ4V, eβ4⟩ := rewrite_bin (le_refl _) β4 hβ4
  have hq12I : Φ'.𝒬12 ⊓ (Φ.𝒬12 ⊔ van Φ'.Y.s1 Φ'.Y.s2) ⊔ van X.s1 X.s2 ≤ I :=
    sup_le (inf_le_right.trans ((sup_le_sup_left (van_anti hX1 hX2) _).trans hI))
      (le_sup_right.trans hI)
  have hq34I : Φ'.𝒬34 ⊓ (Φ.𝒬34 ⊔ van Φ'.Y.s3 Φ'.Y.s4) ≤ I' :=
    inf_le_right.trans ((sup_le_sup_left (van_anti hX3 hX4) _).trans hI')
  exact stage_four_label' hF S hL' m 𝒪1 𝒪2 𝒪3 𝒪4 sl1 sl2 sl3 sl4 Uh Ua Ub I Uh' Ua' Ub' I'
    (hU.trans (sup_le (sp12.trans le_sup_left) ((van_anti hX1 hX2).trans le_sup_right)))
    (hU'.trans (sup_le (sp34.trans le_sup_left) ((van_anti hX3 hX4).trans le_sup_right)))
    hq12I hq34I ah aa ab hah haa hab hah' haa' hab'
    τ2q (τ3q + β3q) (τ4q + β4q) σ23q σ24q σ34q hτ2q
    (fun c p => Submodule.add_mem _ (hτ3q c p) (hβ3q c p))
    (fun c p => Submodule.add_mem _ (hτ4q c p) (hβ4q c p)) hσ23q hσ24q hσ34q
    θ1' θ2' θ3' θ4' hθ1' hθ2' hθ3' hθ4'
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => by
      have k1 := hX1 h1
      have k2 := hX2 h2
      have k3 := hX3 h3
      have k4 := hX4 h4
      have h := hrel x1 k1 x2 k2 x3 k3 x4 k4
      have a1 : τ2 x3 x4 x1 x2 = τ2q x3 x4 x1 x2 := by
        rw [eτ2 x3 x4, LinearMap.add_apply, LinearMap.add_apply, hτ2V x3 x4 x1 k1 x2 k2, add_zero]
      have a2 : σ34 x1 x2 x3 x4 = σ34q x1 x2 x3 x4 := by
        rw [eσ34 x1 x2, LinearMap.add_apply, LinearMap.add_apply, hσ34V x1 x2 x3 k3 x4 k4,
          add_zero]
      have a3 : τ3 x2 x4 x1 x3 = τ3q x2 x4 x1 x3 := by
        rw [eτ3 x2 x4, LinearMap.add_apply, LinearMap.add_apply, hτ3V x2 x4 x1 k1 x3 k3, add_zero]
      have a4 : σ24 x1 x3 x2 x4 = σ24q x1 x3 x2 x4 := by
        rw [eσ24 x1 x3, LinearMap.add_apply, LinearMap.add_apply, hσ24V x1 x3 x2 k2 x4 k4,
          add_zero]
      have a5 : τ4 x2 x3 x1 x4 = τ4q x2 x3 x1 x4 := by
        rw [eτ4 x2 x3, LinearMap.add_apply, LinearMap.add_apply, hτ4V x2 x3 x1 k1 x4 k4, add_zero]
      have a6 : σ23 x1 x4 x2 x3 = σ23q x1 x4 x2 x3 := by
        rw [eσ23 x1 x4, LinearMap.add_apply, LinearMap.add_apply, hσ23V x1 x4 x2 k2 x3 k3,
          add_zero]
      have a7 : β3 x2 x4 x1 x3 = β3q x2 x4 x1 x3 := by
        rw [eβ3 x2 x4, LinearMap.add_apply, LinearMap.add_apply, hβ3V x2 x4 x1 k1 x3 k3, add_zero]
      have a8 : β4 x2 x3 x1 x4 = β4q x2 x3 x1 x4 := by
        rw [eβ4 x2 x3, LinearMap.add_apply, LinearMap.add_apply, hβ4V x2 x3 x1 k1 x4 k4, add_zero]
      have t1 : θ1 x1 x2 x3 x4 = θ1' x1 x2 x3 x4 := by rw [e1 x1 (hN1 h1)]
      have t2 : θ2 x2 x1 x3 x4 = θ2' x2 x1 x3 x4 := by rw [e2 x2 (hN2 h2)]
      have t3 : θ3 x3 x1 x2 x4 = θ3' x3 x1 x2 x4 := by rw [e3 x3 (hN3 h3)]
      have t4 : θ4 x4 x1 x2 x3 = θ4' x4 x1 x2 x3 := by rw [e4 x4 (hN4 h4)]
      rw [a1, a2, a3, a4, a5, a6, a7, a8, t1, t2, t3, t4] at h
      simp only [LinearMap.add_apply]
      show _ = ∑ e, A2 e x1 x2 * B2 e x3 x4 + ∑ e, A3 e x1 x3 * B3 e x2 x4 +
        ∑ e, A4 e x1 x4 * B4 e x2 x3
      linear_combination h)

end Tri

end RestrictedKAP.PIT.Thm14.UH4
