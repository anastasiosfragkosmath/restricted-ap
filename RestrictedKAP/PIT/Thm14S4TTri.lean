module

public import RestrictedKAP.PIT.Thm14S4TCross

/-!
# (S4), step 1: the triangle

`triangle` (no `sorry`): let `∑ Φτ^{st} + ∑ Φθ_v = ∑_{e ∈ E₂} A_e B_e + ∑_{e ∈ E₃} A_e B_e +
∑_{e ∈ E₄} A_e B_e` on the box `X` (a syzygy with remainder, `Setup.IsSyzR`; `w = |E₂|+|E₃|+|E₄|`
binary-binary products on the three balanced cuts, strict slope `L ≥ 866602` on `Y`, ternary
slopes `SlopeT`).  Then there are `n` with `L n ≤ C (L w + codim(X ≤ Y))`, a sub-box `N ≤ X` of
codimension `≤ n + 12 Cx (1 + w + 6n)` and tensors `τ'^{st}` with values in `𝒬^{st}` such that on
`N`, **for each of the three cuts separately**,

`∑_{e ∈ E₂} A_e(x₁,x₂) B_e(x₃,x₄) = Φτ'^{12} + Φτ'^{34}`, and similarly for `13|24`, `14|23`.

Proof: `bounded_presentation_sum` gives `M ≤ X` and `τ'` with values in spaces `D^{st}` of
dimension `≤ n`, with `∑_cuts α_cut = 0` on `M`, `α_{12|34} = ∑_{E₂} A_e B_e - Φτ'^{12} - Φτ'^{34}`
a sum of `|E₂| + dim D^{12} + dim D^{34}` products on the cut `12|34`.  So each `α_cut` is on `M`
a sum of products on the two other cuts, and the crossing lemma (`cross12`, applied to the
three orderings of the slots) makes it vanish on a sub-box of `M`.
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

section CutSum

variable {F : Type} [Field F]
  {A B C D : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]

/-- The left factors of the products of a cut: the error products and the two fixed-factor
families (with a sign). -/
def cA {E : Type} {a b : ℕ} (Ae : E → Bil F A B) (Q : Fin a → Bil F A B) (P : Fin b → Bil F A B) :
    E ⊕ (Fin a ⊕ Fin b) → Bil F A B :=
  Sum.elim Ae (Sum.elim (fun i => -Q i) (fun i => -P i))

/-- The right factors of the products of a cut. -/
def cB {E : Type} {a b : ℕ} (Be : E → Bil F C D) (P' : Fin a → Bil F C D)
    (Q' : Fin b → Bil F C D) : E ⊕ (Fin a ⊕ Fin b) → Bil F C D :=
  Sum.elim Be (Sum.elim P' Q')

theorem cut_sum {E : Type} [Fintype E] {a b : ℕ} (Ae : E → Bil F A B) (Q : Fin a → Bil F A B)
    (P : Fin b → Bil F A B) (Be : E → Bil F C D) (P' : Fin a → Bil F C D)
    (Q' : Fin b → Bil F C D) (x : A) (y : B) (z : C) (w : D) :
    ∑ e, cA Ae Q P e x y * cB Be P' Q' e z w =
      ∑ e, Ae e x y * Be e z w - ∑ i, P' i z w * Q i x y - ∑ i, P i x y * Q' i z w := by
  have e1 : ∑ i, Q i x y * P' i z w = ∑ i, P' i z w * Q i x y :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [cA, cB, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
    neg_mul, Finset.sum_neg_distrib, e1]
  ring

theorem cdim_inf3_le {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V a b c : Submodule F E) : cdim V (a ⊓ b ⊓ c) ≤ cdim V a + cdim V b + cdim V c :=
  (cdim_inf_le V (a ⊓ b) c).trans (Nat.add_le_add_right (cdim_inf_le V a b) _)

end CutSum

section Tri

variable {p : ℕ} [Fact p.Prime]

/-- **(S4), step 1: the triangle.**  See the file docstring.  `Cx` depends on `p` only (the
constant of the crossing lemma). -/
theorem triangle (hp : 3 ≤ p) : ∃ Cx : ℕ,
    ∀ (X1 X2 X3 X4 : Type) [AddCommGroup X1] [Module (ZMod p) X1] [FiniteDimensional (ZMod p) X1]
      [AddCommGroup X2] [Module (ZMod p) X2] [FiniteDimensional (ZMod p) X2]
      [AddCommGroup X3] [Module (ZMod p) X3] [FiniteDimensional (ZMod p) X3]
      [AddCommGroup X4] [Module (ZMod p) X4] [FiniteDimensional (ZMod p) X4]
      (E2 E3 E4 : Type) [Fintype E2] [Fintype E3] [Fintype E4]
      (S : Setup (ZMod p) X1 X2 X3 X4 E2 E3 E4) (hL : 866602 ≤ S.L)
      (𝒯1 : Submodule (ZMod p) (Tri (ZMod p) X2 X3 X4))
      (𝒯2 : Submodule (ZMod p) (Tri (ZMod p) X1 X3 X4))
      (𝒯3 : Submodule (ZMod p) (Tri (ZMod p) X1 X2 X4))
      (𝒯4 : Submodule (ZMod p) (Tri (ZMod p) X1 X2 X3))
      (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
      (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
      (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
      (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
      (τ2 : Ten (ZMod p) X3 X4 X1 X2) (τ3 : Ten (ZMod p) X2 X4 X1 X3)
      (τ4 : Ten (ZMod p) X2 X3 X1 X4) (σ23 : Ten (ZMod p) X1 X4 X2 X3)
      (σ24 : Ten (ZMod p) X1 X3 X2 X4) (σ34 : Ten (ZMod p) X1 X2 X3 X4)
      (θ1 : X1 →ₗ[ZMod p] Tri (ZMod p) X2 X3 X4) (θ2 : X2 →ₗ[ZMod p] Tri (ZMod p) X1 X3 X4)
      (θ3 : X3 →ₗ[ZMod p] Tri (ZMod p) X1 X2 X4) (θ4 : X4 →ₗ[ZMod p] Tri (ZMod p) X1 X2 X3)
      (hθ1 : ∀ x, θ1 x ∈ 𝒯1) (hθ2 : ∀ x, θ2 x ∈ 𝒯2) (hθ3 : ∀ x, θ3 x ∈ 𝒯3)
      (hθ4 : ∀ x, θ4 x ∈ 𝒯4)
      (hsyz : S.IsSyzR τ2 τ3 τ4 σ23 σ24 σ34 (fun x1 x2 x3 x4 =>
          θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3)),
      ∃ (n : ℕ) (N : Box4 (ZMod p) X1 X2 X3 X4)
        (τ2' : Ten (ZMod p) X3 X4 X1 X2) (τ3' : Ten (ZMod p) X2 X4 X1 X3)
        (τ4' : Ten (ZMod p) X2 X3 X1 X4) (σ23' : Ten (ZMod p) X1 X4 X2 X3)
        (σ24' : Ten (ZMod p) X1 X3 X2 X4) (σ34' : Ten (ZMod p) X1 X2 X3 X4),
        N.le S.X ∧
        cd4 S.X N ≤ n + 12 * Cx *
          (1 + (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + 6 * n) ∧
        S.L * n ≤ 36923523516958 *
          (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) ∧
        ((∀ c d, τ2' c d ∈ S.𝒬12) ∧ (∀ c d, τ3' c d ∈ S.𝒬13) ∧ (∀ c d, τ4' c d ∈ S.𝒬14) ∧
          (∀ a b, σ23' a b ∈ S.𝒬23) ∧ (∀ a b, σ24' a b ∈ S.𝒬24) ∧ (∀ a b, σ34' a b ∈ S.𝒬34)) ∧
        (∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
          ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 = τ2' x3 x4 x1 x2 + σ34' x1 x2 x3 x4) ∧
        (∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
          ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 = τ3' x2 x4 x1 x3 + σ24' x1 x3 x2 x4) ∧
        (∀ x1 ∈ N.s1, ∀ x2 ∈ N.s2, ∀ x3 ∈ N.s3, ∀ x4 ∈ N.s4,
          ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 = τ4' x2 x3 x1 x4 + σ23' x1 x4 x2 x3) := by
  classical
  obtain ⟨Cx, hX⟩ := cross12 (p := p) hp
  refine ⟨Cx, ?_⟩
  intro X1 X2 X3 X4 _ _ _ _ _ _ _ _ _ _ _ _ E2 E3 E4 _ _ _ S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4
    τ2 τ3 τ4 σ23 σ24 σ34 θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4 hsyz
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  obtain ⟨n, M, D12, D13, D14, D23, D24, D34, τ2', τ3', τ4', σ23', σ24', σ34', ⟨hMX, hcd⟩,
    ⟨hD12, hD13, hD14, hD23, hD24, hD34⟩, ⟨f12, f13, f14, f23, f24, f34⟩,
    ⟨v12, v13, v14, v23, v24, v34⟩, hsum, hn⟩ :=
    bounded_presentation_sum hF S hL 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 τ2 τ3 τ4 σ23 σ24 σ34 θ1 θ2 θ3 θ4
      hθ1 hθ2 hθ3 hθ4 hsyz
  obtain ⟨Q2, P2, h2⟩ := exists_products τ2' D12
  obtain ⟨Q34, P34, h34⟩ := exists_products σ34' D34
  obtain ⟨Q3, P3, h3⟩ := exists_products τ3' D13
  obtain ⟨Q24, P24, h24⟩ := exists_products σ24' D24
  obtain ⟨Q4, P4, h4⟩ := exists_products τ4' D14
  obtain ⟨Q23, P23, h23⟩ := exists_products σ23' D23
  set A2' := cA S.A2 Q2 P34 with hA2'
  set B2' := cB S.B2 P2 Q34 with hB2'
  set A3' := cA S.A3 Q3 P24 with hA3'
  set B3' := cB S.B3 P3 Q24 with hB3'
  set A4' := cA S.A4 Q4 P23 with hA4'
  set B4' := cB S.B4 P4 Q23 with hB4'
  have a2 : ∀ x1 x2 x3 x4, ∑ e, A2' e x1 x2 * B2' e x3 x4 =
      ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 - τ2' x3 x4 x1 x2 - σ34' x1 x2 x3 x4 := by
    intro x1 x2 x3 x4
    rw [hA2', hB2', cut_sum, h2 x3 x4 (v12 x3 x4) x1 x2, h34 x1 x2 (v34 x1 x2) x3 x4]
  have a3 : ∀ x1 x3 x2 x4, ∑ e, A3' e x1 x3 * B3' e x2 x4 =
      ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 - τ3' x2 x4 x1 x3 - σ24' x1 x3 x2 x4 := by
    intro x1 x3 x2 x4
    rw [hA3', hB3', cut_sum, h3 x2 x4 (v13 x2 x4) x1 x3, h24 x1 x3 (v24 x1 x3) x2 x4]
  have a4 : ∀ x1 x4 x2 x3, ∑ e, A4' e x1 x4 * B4' e x2 x3 =
      ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3 - τ4' x2 x3 x1 x4 - σ23' x1 x4 x2 x3 := by
    intro x1 x4 x2 x3
    rw [hA4', hB4', cut_sum, h4 x2 x3 (v14 x2 x3) x1 x4, h23 x1 x4 (v23 x1 x4) x2 x3]
  -- the three crossings
  obtain ⟨N2, hN2, ⟨c21, c22, c23, c24⟩, z2⟩ := hX X1 X2 X3 X4 M _ _ _ A2' B2'
    (fun e => -A3' e) B3' (fun e => -A4' e) B4' (fun x1 h1 x2 h2' x3 h3' x4 h4' => by
      have := hsum x1 h1 x2 h2' x3 h3' x4 h4'
      simp only [LinearMap.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [a2, a3, a4]
      linear_combination -this)
  obtain ⟨N3, hN3, ⟨c31, c32, c33, c34⟩, z3⟩ := hX X1 X3 X2 X4 ⟨M.s1, M.s3, M.s2, M.s4⟩ _ _ _
    A3' B3' (fun e => -A2' e) B2' (fun e => -A4' e) (fun e => (B4' e).flip)
    (fun x1 h1 x3 h3' x2 h2' x4 h4' => by
      have := hsum x1 h1 x2 h2' x3 h3' x4 h4'
      simp only [LinearMap.neg_apply, neg_mul, Finset.sum_neg_distrib, LinearMap.flip_apply]
      rw [a2, a3, a4]
      linear_combination -this)
  obtain ⟨N4, hN4, ⟨c41, c42, c43, c44⟩, z4⟩ := hX X1 X4 X2 X3 ⟨M.s1, M.s4, M.s2, M.s3⟩ _ _ _
    A4' B4' (fun e => -A2' e) (fun e => (B2' e).flip) (fun e => -A3' e) (fun e => (B3' e).flip)
    (fun x1 h1 x4 h4' x2 h2' x3 h3' => by
      have := hsum x1 h1 x2 h2' x3 h3' x4 h4'
      simp only [LinearMap.neg_apply, neg_mul, Finset.sum_neg_distrib, LinearMap.flip_apply]
      rw [a2, a3, a4]
      linear_combination -this)
  have k2 : Fintype.card (E2 ⊕ (Fin (finrank (ZMod p) D12) ⊕ Fin (finrank (ZMod p) D34))) =
      Fintype.card E2 + (finrank (ZMod p) D12 + finrank (ZMod p) D34) := by
    simp [Fintype.card_sum]
  have k3 : Fintype.card (E3 ⊕ (Fin (finrank (ZMod p) D13) ⊕ Fin (finrank (ZMod p) D24))) =
      Fintype.card E3 + (finrank (ZMod p) D13 + finrank (ZMod p) D24) := by
    simp [Fintype.card_sum]
  have k4 : Fintype.card (E4 ⊕ (Fin (finrank (ZMod p) D14) ⊕ Fin (finrank (ZMod p) D23))) =
      Fintype.card E4 + (finrank (ZMod p) D14 + finrank (ZMod p) D23) := by
    simp [Fintype.card_sum]
  rw [k2, k3, k4] at c21 c22 c23 c24 c31 c32 c33 c34 c41 c42 c43 c44
  set w : ℕ := Fintype.card E2 + Fintype.card E3 + Fintype.card E4 with hw
  have hmono : ∀ {m : ℕ}, m ≤ 1 + w + 6 * n → Cx * m ≤ Cx * (1 + w + 6 * n) := fun h =>
    Nat.mul_le_mul_left _ h
  have b2 := hmono (m := 1 + (Fintype.card E2 + (finrank (ZMod p) D12 + finrank (ZMod p) D34)) +
    (Fintype.card E3 + (finrank (ZMod p) D13 + finrank (ZMod p) D24)) +
    (Fintype.card E4 + (finrank (ZMod p) D14 + finrank (ZMod p) D23))) (by omega)
  have b3 := hmono (m := 1 + (Fintype.card E3 + (finrank (ZMod p) D13 + finrank (ZMod p) D24)) +
    (Fintype.card E2 + (finrank (ZMod p) D12 + finrank (ZMod p) D34)) +
    (Fintype.card E4 + (finrank (ZMod p) D14 + finrank (ZMod p) D23))) (by omega)
  have b4 := hmono (m := 1 + (Fintype.card E4 + (finrank (ZMod p) D14 + finrank (ZMod p) D23)) +
    (Fintype.card E2 + (finrank (ZMod p) D12 + finrank (ZMod p) D34)) +
    (Fintype.card E3 + (finrank (ZMod p) D13 + finrank (ZMod p) D24))) (by omega)
  let N : Box4 (ZMod p) X1 X2 X3 X4 := ⟨N2.s1 ⊓ N3.s1 ⊓ N4.s1, N2.s2 ⊓ N3.s3 ⊓ N4.s3,
    N2.s3 ⊓ N3.s2 ⊓ N4.s4, N2.s4 ⊓ N3.s4 ⊓ N4.s2⟩
  have hNM : N.le M := ⟨inf_le_left.trans (inf_le_left.trans hN2.1),
    inf_le_left.trans (inf_le_left.trans hN2.2.1), inf_le_left.trans (inf_le_left.trans hN2.2.2.1),
    inf_le_left.trans (inf_le_left.trans hN2.2.2.2)⟩
  have hcdN : cd4 M N ≤ 12 * (Cx * (1 + w + 6 * n)) := by
    have i1 := cdim_inf3_le M.s1 N2.s1 N3.s1 N4.s1
    have i2 := cdim_inf3_le M.s2 N2.s2 N3.s3 N4.s3
    have i3 := cdim_inf3_le M.s3 N2.s3 N3.s2 N4.s4
    have i4 := cdim_inf3_le M.s4 N2.s4 N3.s4 N4.s2
    show cdim M.s1 (N2.s1 ⊓ N3.s1 ⊓ N4.s1) + cdim M.s2 (N2.s2 ⊓ N3.s3 ⊓ N4.s3) +
      cdim M.s3 (N2.s3 ⊓ N3.s2 ⊓ N4.s4) + cdim M.s4 (N2.s4 ⊓ N3.s4 ⊓ N4.s2) ≤ _
    have c31' : cdim M.s1 N3.s1 ≤ _ := c31
    have c32' : cdim M.s3 N3.s2 ≤ _ := c32
    have c33' : cdim M.s2 N3.s3 ≤ _ := c33
    have c34' : cdim M.s4 N3.s4 ≤ _ := c34
    have c41' : cdim M.s1 N4.s1 ≤ _ := c41
    have c42' : cdim M.s4 N4.s2 ≤ _ := c42
    have c43' : cdim M.s2 N4.s3 ≤ _ := c43
    have c44' : cdim M.s3 N4.s4 ≤ _ := c44
    omega
  refine ⟨n, N, τ2', τ3', τ4', σ23', σ24', σ34', Box4.le_trans hNM hMX, ?_, hn,
    ⟨fun c d => hD12 (v12 c d), fun c d => hD13 (v13 c d), fun c d => hD14 (v14 c d),
      fun a b => hD23 (v23 a b), fun a b => hD24 (v24 a b), fun a b => hD34 (v34 a b)⟩,
    fun x1 h1 x2 h2' x3 h3' x4 h4' => ?_, fun x1 h1 x2 h2' x3 h3' x4 h4' => ?_,
    fun x1 h1 x2 h2' x3 h3' x4 h4' => ?_⟩
  · have := cd4_chain (K := S.X) hNM
    have e : 12 * Cx * (1 + w + 6 * n) = 12 * (Cx * (1 + w + 6 * n)) := by ring
    rw [e]
    omega
  · have := z2 x1 h1.1.1 x2 h2'.1.1 x3 h3'.1.1 x4 h4'.1.1
    rw [a2] at this
    linear_combination this
  · have := z3 x1 h1.1.2 x3 h3'.1.2 x2 h2'.1.2 x4 h4'.1.2
    rw [a3] at this
    linear_combination this
  · have := z4 x1 h1.2 x4 h4'.2 x2 h2'.2 x3 h3'.2
    rw [a4] at this
    linear_combination this

end Tri

end RestrictedKAP.PIT.Thm14.S4T
