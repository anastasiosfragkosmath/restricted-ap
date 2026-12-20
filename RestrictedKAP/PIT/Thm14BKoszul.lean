module

public import RestrictedKAP.PIT.Thm14BThree

/-!
# Arity four: the Koszul parts of a syzygy have small rank (second-order freeness)

(B2) determines the coefficient tensors of a syzygy only modulo Koszul terms
`K ∈ 𝒬^{st} ⊗ 𝒬^{uv}`.  The Koszul terms themselves are controlled by `koszul_rank`:

*if `K^{12|34} + K^{13|24} + K^{14|23} = ∑_e A_e B_e` on `X` with `K^{1t|uv} ∈ 𝒬^{1t} ⊗ 𝒬^{uv}`,
then every `K^{1t|uv}` has rank `r` (as an element of `𝒬^{1t} ⊗ 𝒬^{uv}`) with
`L r ≤ 12 L w + 4 c`* (`L ≥ 60`).

Proof.  Regularize the six spaces to slope `5` on a box `K ≤ X` (`regularize6`; `codim(K ≤ Y) ≤ 2c`).
For fixed `x₁ ∈ X₁` the relation is a three-slot syzygy of the lists `𝒬^{34}, 𝒬^{24}, 𝒬^{23}` on
`K₂ × K₃ × K₄` up to `w` slices, so `x₂ ↦ K^{12|34}(x₁, x₂) ∈ 𝒬^{34}` has rank `≤ 2w` on `K₂` modulo
forms vanishing on `K` (`syz3`).  The matrix-space lemma (`pencil_capture`) gives `A ≤ K₂` and
`W ≤ 𝒬^{34}` with `codim A + dim W ≤ 6w + z` and `K(X₁ × A) ⊆ W`; the row space of `K` restricted
to `X₁ × A` has dimension `≤ dim W`, and the rows vanishing on `X₁ × A` form a space of dimension
`≤ codim / L` by the slope of `𝒬^{12}` (`koszul_core`).

Together with (B2), (B3) this is the input for the *bounded presentation* of a low-rank element
of the old ideal at arity four (see the plan in `Thm14B.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Core

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- The row space of a coefficient tensor. -/
def rowSp (K : Ten F C P A B) : Submodule F (Bil F A B) :=
  Submodule.span F (Set.range fun cp : C × P => K cp.1 cp.2)

theorem mem_rowSp (K : Ten F C P A B) (c : C) (p : P) : K c p ∈ rowSp K :=
  Submodule.subset_span ⟨(c, p), rfl⟩

theorem rowSp_le {K : Ten F C P A B} {𝒬 : Submodule F (Bil F A B)} (h : ∀ c p, K c p ∈ 𝒬) :
    rowSp K ≤ 𝒬 :=
  Submodule.span_le.2 (by rintro _ ⟨cp, rfl⟩; exact h cp.1 cp.2)

/-- **The rank of a Koszul term through its partial ranks.**  `K ∈ 𝒬 ⊗ 𝒬'`; if for every
`a ∈ X_A` the map `b ↦ K(a, b) ∈ 𝒬'` has rank `≤ r` on `K_B` modulo the forms vanishing on
`K_C × K_P`, then the row space of `K` has dimension `≤ 3r + z + codim / L`. -/
theorem koszul_core (hF : 3 ≤ Fintype.card F) (K : Ten F C P A B)
    {𝒬 : Submodule F (Bil F A B)} {𝒬' : Submodule F (Bil F C P)} (hK : ∀ c p, K c p ∈ 𝒬)
    (hK' : ∀ a b, tr K a b ∈ 𝒬') {YA XA : Submodule F A} {YB KB : Submodule F B} {L : ℕ}
    (hsl : SlopeS YA YB L 𝒬) (hXA : XA ≤ YA) (hKB : KB ≤ YB) (KC : Submodule F C)
    (KP : Submodule F P) (r z : ℕ)
    (hr : ∀ a ∈ XA, cdim KB ((van KC KP).comap (tr K a)) ≤ r)
    (hz : finrank F ↥(𝒬' ⊓ van KC KP) ≤ z) :
    L * finrank F (rowSp K) ≤ L * (3 * r + z) + (cdim YA XA + cdim YB KB + 3 * r) := by
  classical
  set V : Submodule F (Bil F C P) := van KC KP with hV
  let e : ↥KB →ₗ[F] ↥XA →ₗ[F] (Bil F C P ⧸ V) :=
    (((tr K).domRestrict₁₂ XA KB).flip).compr₂ V.mkQ
  have he : ∀ (b : ↥KB) (a : ↥XA), e b a = V.mkQ (tr K a.1 b.1) := fun b a => rfl
  obtain ⟨A0, D0, hcost, hmem⟩ := pencil_capture hF e r (by
    intro a
    have h1 : LinearMap.range (e.flip a) = KB.map (V.mkQ ∘ₗ tr K a.1) := by
      ext y
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨b.1, b.2, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, hb⟩, rfl⟩
    rw [h1, ← cdim_ker, LinearMap.ker_comp, Submodule.ker_mkQ]
    exact hr a.1 a.2)
  set A1 : Submodule F B := A0.map KB.subtype with hA1
  have hA1K : A1 ≤ KB := by rintro _ ⟨y, -, rfl⟩; exact y.2
  set W : Submodule F (Bil F C P) := D0.comap V.mkQ ⊓ 𝒬' with hW
  have hWmem : ∀ a ∈ XA, ∀ b ∈ A1, tr K a b ∈ W := by
    rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨hmem b hb ⟨a, ha⟩, hK' a _⟩
  have hWdim : finrank F W ≤ finrank F D0 + z := by
    have h1 := cdim_ker W V.mkQ
    have h2 := cdim_add W (LinearMap.ker V.mkQ)
    rw [Submodule.ker_mkQ] at h1 h2
    have h3 : finrank F ↥(W.map V.mkQ) ≤ finrank F D0 :=
      Submodule.finrank_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1)
    have h4 : finrank F ↥(V ⊓ W) ≤ finrank F ↥(𝒬' ⊓ V) :=
      Submodule.finrank_mono (fun x hx => ⟨hx.2.2, hx.1⟩)
    omega
  -- the rows restricted to `X_A × A₁`
  let res : Bil F A B →ₗ[F] (↥XA →ₗ[F] ↥A1 →ₗ[F] F) :=
    { toFun := fun q => q.domRestrict₁₂ XA A1
      map_add' := fun q q' => rfl
      map_smul' := fun c q => rfl }
  have hres : ∀ (q : Bil F A B) (a : ↥XA) (b : ↥A1), res q a b = q a.1 b.1 := fun q a b => rfl
  obtain ⟨Q, φ, hQ, hcoord⟩ := exists_coords_sub (M := Bil F C P) W
  have hrow : (rowSp K).map res ≤
      Submodule.span F (Set.range fun j => res ((tr K).compr₂ (φ j))) := by
    rw [rowSp, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨cp, rfl⟩, rfl⟩
    have e1 : res (K cp.1 cp.2) = ∑ j, Q j cp.1 cp.2 • res ((tr K).compr₂ (φ j)) := by
      ext a b
      have h1 := hcoord (tr K a.1 b.1) (hWmem a.1 a.2 b.1 b.2)
      have h2 : K cp.1 cp.2 a.1 b.1 = tr K a.1 b.1 cp.1 cp.2 := rfl
      rw [hres, h2]
      conv_lhs => rw [h1]
      simp [LinearMap.sum_apply, hres, LinearMap.compr₂_apply, mul_comm]
    rw [e1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrowdim : finrank F ↥((rowSp K).map res) ≤ finrank F W := by
    have h1 := Submodule.finrank_mono hrow
    have h2 : finrank F ↥(Submodule.span F (Set.range fun j => res ((tr K).compr₂ (φ j)))) ≤
        Fintype.card (Fin (finrank F W)) :=
      finrank_range_le_card (R := F) (fun j => res ((tr K).compr₂ (φ j)))
    rw [Fintype.card_fin] at h2
    omega
  have h1 := cdim_ker (rowSp K) res
  have h2 := cdim_add (rowSp K) (LinearMap.ker res)
  have h3 := hsl (LinearMap.ker res ⊓ rowSp K) (inf_le_right.trans (rowSp_le hK)) XA A1 hXA
    (hA1K.trans hKB) (fun q hq a ha b hb => by
      have := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.1 hq.1) ⟨a, ha⟩) ⟨b, hb⟩
      simpa [hres] using this)
  have h4 := cdim_chain' YB hA1K
  have h5 := cdim_eq_sub hA1K
  have h6 : finrank F A1 = finrank F A0 := Submodule.finrank_map_subtype_eq _ _
  have h7 : finrank F KB = finrank F ↥KB := rfl
  have h8 : finrank F (rowSp K) ≤ finrank F W + finrank F ↥(LinearMap.ker res ⊓ rowSp K) := by
    omega
  have h9 : finrank F W + cdim KB A1 ≤ 3 * r + z := by omega
  have h10 := Nat.mul_le_mul_left L h8
  have h11 : L * finrank F W ≤ L * (3 * r + z) := Nat.mul_le_mul_left L (by omega)
  rw [Nat.mul_add] at h10
  omega

end Core

section Main

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

/-- **The Koszul parts of a syzygy have small rank** (second-order freeness at arity four). -/
theorem koszul_rank (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 60 ≤ S.L) (K2 : Ten F X3 X4 X1 X2) (K3 : Ten F X2 X4 X1 X3) (K4 : Ten F X2 X3 X1 X4)
    (h2 : ∀ c p, K2 c p ∈ S.𝒬12) (h3 : ∀ c p, K3 c p ∈ S.𝒬13) (h4 : ∀ c p, K4 c p ∈ S.𝒬14)
    (h2' : ∀ a b, tr K2 a b ∈ S.𝒬34) (h3' : ∀ a b, tr K3 a b ∈ S.𝒬24)
    (h4' : ∀ a b, tr K4 a b ∈ S.𝒬23)
    (hrel : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      K2 x3 x4 x1 x2 + K3 x2 x4 x1 x3 + K4 x2 x3 x1 x4 =
        ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
          ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3) :
    S.L * finrank F (rowSp K2) ≤
        12 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) + 4 * cd4 S.Y S.X ∧
      S.L * finrank F (rowSp K3) ≤
        12 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) + 4 * cd4 S.Y S.X ∧
      S.L * finrank F (rowSp K4) ≤
        12 * (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4)) +
          4 * cd4 S.Y S.X := by
  classical
  obtain ⟨K, hKX, s12, s13, s14, s23, s24, s34, hcdK⟩ := regularize6 5 S.𝒬12 S.𝒬13 S.𝒬14 S.𝒬23
    S.𝒬24 S.𝒬34 S.X
  have hKY : K.le S.Y := Box4.le_trans hKX S.hXY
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
  set ζs : ℕ := ζ12 + ζ13 + ζ14 + ζ23 + ζ24 + ζ34 with hζs
  set cK : ℕ := cd4 S.Y K with hcK
  have ch1 : cK ≤ cd4 S.Y S.X + cd4 S.X K := cd4_chain hKX
  have hLζ : S.L * ζs ≤ 6 * cK := by
    have e : S.L * ζs = S.L * ζ12 + S.L * ζ13 + S.L * ζ14 + S.L * ζ23 + S.L * ζ24 +
        S.L * ζ34 := by rw [hζs]; ring
    omega
  have hcK2 : cK ≤ 2 * cd4 S.Y S.X := by
    apply absorb1 hL
    have h1 : cK ≤ cd4 S.Y S.X + 5 * ζs := by omega
    have h2 := Nat.mul_le_mul_left S.L h1
    have e : S.L * (cd4 S.Y S.X + 5 * ζs) = S.L * cd4 S.Y S.X + 5 * (S.L * ζs) := by ring
    omega
  set w : ℕ := Fintype.card E2 + Fintype.card E3 + Fintype.card E4 with hw
  -- the three-slot syzygy at a fixed point of slot 1
  have key : ∀ a ∈ S.X.s1,
      cdim K.s2 ((van K.s3 K.s4).comap (tr K2 a)) ≤ 2 * w ∧
      cdim K.s3 ((van K.s2 K.s4).comap (tr K3 a)) ≤ 2 * w ∧
      cdim K.s4 ((van K.s2 K.s3).comap (tr K4 a)) ≤ 2 * w := by
    intro a ha
    obtain ⟨W2, hW2c, hW2⟩ := exists_ker_fam S.A2 a
    obtain ⟨W3, hW3c, hW3⟩ := exists_ker_fam S.A3 a
    obtain ⟨W4, hW4c, hW4⟩ := exists_ker_fam S.A4 a
    have hz := syz3 (le_refl 5) s23 s24 s34 (tr K4 a) (tr K3 a) (tr K2 a)
      (fun x _ => h4' a x) (fun x _ => h3' a x) (fun x _ => h2' a x)
      (W2 ⊓ K.s2) (W3 ⊓ K.s3) (W4 ⊓ K.s4) inf_le_right inf_le_right inf_le_right
      (fun x2 hx2 x3 hx3 x4 hx4 => by
        have h := hrel a ha x2 (hKX.2.1 hx2.2) x3 (hKX.2.2.1 hx3.2) x4 (hKX.2.2.2 hx4.2)
        have e2 : ∑ e, S.A2 e a x2 * S.B2 e x3 x4 = 0 :=
          Finset.sum_eq_zero fun e _ => by rw [hW2 x2 hx2.1 e, zero_mul]
        have e3 : ∑ e, S.A3 e a x3 * S.B3 e x2 x4 = 0 :=
          Finset.sum_eq_zero fun e _ => by rw [hW3 x3 hx3.1 e, zero_mul]
        have e4 : ∑ e, S.A4 e a x4 * S.B4 e x2 x3 = 0 :=
          Finset.sum_eq_zero fun e _ => by rw [hW4 x4 hx4.1 e, zero_mul]
        rw [e2, e3, e4] at h
        simp only [tr_apply]
        linear_combination h)
    rw [cdim_inf_self, cdim_inf_self, cdim_inf_self] at hz
    have a2 := hW2c K.s2
    have a3 := hW3c K.s3
    have a4 := hW4c K.s4
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have r2 := koszul_core hF K2 h2 h2' S.h12 S.hXY.1 hKY.2.1 K.s3 K.s4 (2 * w) ζ34
    (fun a ha => (key a ha).1) le_rfl
  have r3 := koszul_core hF K3 h3 h3' S.h13 S.hXY.1 hKY.2.2.1 K.s2 K.s4 (2 * w) ζ24
    (fun a ha => (key a ha).2.1) le_rfl
  have r4 := koszul_core hF K4 h4 h4' S.h14 S.hXY.1 hKY.2.2.2 K.s2 K.s3 (2 * w) ζ23
    (fun a ha => (key a ha).2.2) le_rfl
  have hcX : cd4 S.Y S.X = cdim S.Y.s1 S.X.s1 + cdim S.Y.s2 S.X.s2 + cdim S.Y.s3 S.X.s3 +
      cdim S.Y.s4 S.X.s4 := rfl
  have hwL : w ≤ S.L * w := Nat.le_mul_of_pos_left w (by omega)
  have e2 : S.L * (3 * (2 * w) + ζ34) = 6 * (S.L * w) + S.L * ζ34 := by ring
  have e3 : S.L * (3 * (2 * w) + ζ24) = 6 * (S.L * w) + S.L * ζ24 := by ring
  have e4 : S.L * (3 * (2 * w) + ζ23) = 6 * (S.L * w) + S.L * ζ23 := by ring
  rw [e2] at r2
  rw [e3] at r3
  rw [e4] at r4
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Main

end RestrictedKAP.PIT.Thm14
