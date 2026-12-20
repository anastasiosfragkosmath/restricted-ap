module

public import RestrictedKAP.PIT.UH4Shift
public import RestrictedKAP.PIT.UH4Train

/-!
# The stage of [U] Proposition 6.1 at `d = 4` for one label, on a cleaned system

[U] = `halving_UH.tex`.  `stage_four_label` composes the certificate
(`syz_four_two`, i.e. [U, Theorem 3.1] at `d = 4`, `m = 2`, which is [U, Proposition 5.1(iii)] on a
cleaned system) with the native shift (`native_shift`, Steps 2-7 of [U, Proposition 6.1]) for the
type `P = {12, 34}`; no `sorry`.  The training of [U, Corollary 6.2] is `train_ideals`
(`UH4Train.lean`).

## What the theorem assumes (the output of the cleaning, [U, Proposition 5.1(i), (ii)])

The hypotheses are exactly the data which [U, Proposition 5.1] obtains from the cleaning (I5)
([G, Definition 7.2, Proposition 7.3]) of the fixed list with the moving supports of the three
rows appended; the cleaning itself is **not formalized**:

* `S`: the cleaned system on the box `S.X ≤ S.Y` (six binary spaces of strict slope `S.L` on
  `S.Y`), `𝒯_v` its ternary spaces (relative slope `S.L`), `E`: the `w` error products of the
  triangle (those of the three rows and the lost labels);
* `m : Mark S`: surviving labels `m.s12, m.s34` (the new labels `𝒩_A`, `𝒩_{A'}`), quotiented
  labels `m.q..` (the old labels, and all labels of the other four pairs);
* `K2 ∈ 𝒩_A ⊗ 𝒩_{A'}`: the tensor `T_P`; `τ, σ, θ`: the `(B_q)`-part of the triangle (the fixed
  ideal, the terms of the other types, the parts `κ` of the target); `hrel`: the triangle on `S.X`;
* `ah, aa, ab`: the terms of type `P` of the rows of `h`, `a`, `b = h + a`, with values in the
  moving supports `U_h^A`, `U_b^A`, resp. (for `aa`) transposed values in `U_a^{A'}`;
* `htri`: `δα^P = T_P + r + r'` on the box, `r ∈ I ⊗ W_{A'}`, `r' ∈ W_A ⊗ I'`, where `I` is the
  ideal `𝔦'` of the shift (it contains the quotiented labels of `A` and the forms vanishing on
  the box) and `I'` the fixed forms on `A'`.

## Conclusion

On the box, `α_h^P = f + f' + ε` with `f ∈ I ⊗ W_{A'}`, `f' ∈ W_A ⊗ (I' + U_a^{A'})` and `ε` of
rank `ρ = dim D_ε` with `L (ρ - 𝔤(h, b)) ≤ C (L w + c)`, `𝔤(h, b) = dim (Ū_h ∩ Ū_b)` in the
quotient by `I`, `c = codim(S.X ≤ S.Y)`.  This is the cost bound of [U, Proposition 6.1] for
`d = 4`: `m'_h ≤ m_h + C_c (w + c / L) + 𝔤(h, b)` (the lost labels are part of `w`).

`stage_four_label'` is the same statement with the certificate data constructed from the rows
(`cert_split`: [U, Proposition 5.1], step (1)): its hypotheses are the cleaned system, the
inclusions `U^A ⊆ surviving + quotiented + vanishing` and the triangle of the three rows.

## Not formalized (so `UH_4` is not obtained on this route in Lean)

* the cleaning itself: the existence, for a triangle of rows, of the cleaned system `S` (strict
  binary slopes and relative ternary slopes `≥ 866602` on a box of codimension `O(R)`, for the
  fixed list with the moving supports appended), of its marking, and of the expansion of the
  fixed-ideal part of the triangle through quotiented labels with `O(R / L)` lost labels
  ([G, Definition 7.2, Proposition 7.3], used in [U, Proposition 5.1]);
* the table-level stage ([U, Corollary 6.2]: the choice of the training labels by `train_ideals`
  for the family of the spaces `van N₁ N₂`, the anchor, the ledger for the new fixed forms), the
  three stages, and [H, Theorem 2.3] from the resulting state.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Stage

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

/-- **[U] Proposition 6.1 at `d = 4` for one label and the type `{12, 34}`, on a cleaned
system** (see the file docstring). -/
theorem stage_four_label (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L) (m : Mark S)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (K2 : Ten F X3 X4 X1 X2) (K3 : Ten F X2 X4 X1 X3) (K4 : Ten F X2 X3 X1 X4)
    (hK2 : ∀ c p, K2 c p ∈ m.s12) (hK3 : ∀ c p, K3 c p ∈ m.s13) (hK4 : ∀ c p, K4 c p ∈ m.s14)
    (hK2' : ∀ a b, tr K2 a b ∈ m.s34) (hK3' : ∀ a b, tr K3 a b ∈ m.s24)
    (hK4' : ∀ a b, tr K4 a b ∈ m.s23)
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (hτ2 : ∀ c p, τ2 c p ∈ m.q12) (hτ3 : ∀ c p, τ3 c p ∈ m.q13) (hτ4 : ∀ c p, τ4 c p ∈ m.q14)
    (hσ23 : ∀ a b, σ23 a b ∈ m.q23) (hσ24 : ∀ a b, σ24 a b ∈ m.q24)
    (hσ34 : ∀ a b, σ34 a b ∈ m.q34)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ 𝒯1) (hθ2 : ∀ x, θ2 x ∈ 𝒯2) (hθ3 : ∀ x, θ3 x ∈ 𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ 𝒯4)
    (hrel : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      (K2 x3 x4 x1 x2 + K3 x2 x4 x1 x3 + K4 x2 x3 x1 x4) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
        ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3)
    (I Uh Ub : Submodule F (Bil F X1 X2)) (I' Ua' : Submodule F (Bil F X3 X4))
    (ah aa ab r r' : Ten F X3 X4 X1 X2)
    (hah : ∀ c p, ah c p ∈ Uh) (hab : ∀ c p, ab c p ∈ Ub) (haa : ∀ a b, tr aa a b ∈ Ua')
    (hr : ∀ c p, r c p ∈ I) (hr' : ∀ a b, tr r' a b ∈ I')
    (htri : ∀ c ∈ S.X.s3, ∀ p ∈ S.X.s4,
      ah c p + aa c p - ab c p = K2 c p + r c p + r' c p) :
    ∃ (f f' ε : Ten F X3 X4 X1 X2) (Dε : Submodule F (Bil F X1 X2)),
      (∀ c p, f c p ∈ I) ∧ (∀ a b, tr f' a b ∈ I' ⊔ Ua') ∧ (∀ c p, ε c p ∈ Dε) ∧
      S.L * (finrank F Dε + finrank F I) ≤ 110770570550875 *
          (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) +
        S.L * finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) ∧
      ∀ c ∈ S.X.s3, ∀ p ∈ S.X.s4, ah c p = f c p + f' c p + ε c p := by
  have hrank := (syz_four_two hF S hL m 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 K2 K3 K4 hK2 hK3 hK4
    hK2' hK3' hK4' τ2 τ3 τ4 σ23 σ24 σ34 hτ2 hτ3 hτ4 hσ23 hσ24 hσ34 θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4
    hrel).1
  obtain ⟨f, f', ε, Dε, h1, h2, h3, h4, h5⟩ := native_shift I Uh Ub (rowSp K2) I' Ua' ah aa ab
    K2 r r' S.X.s3 S.X.s4 hah hab haa (mem_rowSp K2) hr hr' htri
  refine ⟨f, f', ε, Dε, h1, h2, h3, ?_, h5⟩
  have h6 := Nat.mul_le_mul_left S.L h4
  rw [Nat.mul_add (S.L) (finrank F ↥(rowSp K2))] at h6
  omega

end Stage

section Split

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- Linear splitting of a subspace `U ≤ s + q + V` into its three components. -/
theorem exists_split3 {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (s q V U : Submodule F E) (hU : U ≤ s ⊔ q ⊔ V) :
    ∃ ν κ ω : E →ₗ[F] E, (∀ x, ν x ∈ s) ∧ (∀ x, κ x ∈ q) ∧ (∀ x, ω x ∈ V) ∧
      ∀ u ∈ U, u = ν u + κ u + ω u := by
  obtain ⟨Q, φ, hQ, hcoord⟩ := exists_coords_sub (M := E) U
  have hdec : ∀ i, ∃ a ∈ s, ∃ b ∈ q, ∃ c ∈ V, Q i = a + b + c := by
    intro i
    obtain ⟨ab, hab, c, hc, e⟩ := Submodule.mem_sup.1 (hU (hQ i))
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
    exact ⟨a, ha, b, hb, c, hc, e.symm⟩
  choose a ha b hb c hc e using hdec
  refine ⟨∑ i, (φ i).smulRight (a i), ∑ i, (φ i).smulRight (b i), ∑ i, (φ i).smulRight (c i),
    fun x => ?_, fun x => ?_, fun x => ?_, fun u hu => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i)
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hc i)
  · conv_lhs => rw [hcoord u hu]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e i, smul_add, smul_add]

/-- **The target of the certificate** ([U, Proposition 5.1], step (1), at `d = 4`): a tensor
`t ∈ U ⊗ U'` whose supports lie in `s + q + V`, `s' + q' + V'` (surviving labels, quotiented
labels, forms vanishing on the box) is `K + r_q + r_V + r' + v` with `K ∈ s ⊗ s'`,
`r_q ∈ q ⊗ W'`, `r_V ∈ V ⊗ W'`, `r' ∈ W ⊗ q'`, `v ∈ W ⊗ V'`. -/
theorem cert_split (s q V U : Submodule F (Bil F A B)) (s' q' V' U' : Submodule F (Bil F C P))
    (hU : U ≤ s ⊔ q ⊔ V) (hU' : U' ≤ s' ⊔ q' ⊔ V') (t : Ten F C P A B)
    (ht : ∀ c p, t c p ∈ U) (ht' : ∀ a b, tr t a b ∈ U') :
    ∃ K rq rV r' v : Ten F C P A B, (∀ c p, K c p ∈ s) ∧ (∀ a b, tr K a b ∈ s') ∧
      (∀ c p, rq c p ∈ q) ∧ (∀ c p, rV c p ∈ V) ∧ (∀ a b, tr r' a b ∈ q') ∧
      (∀ a b, tr v a b ∈ V') ∧ t = K + rq + rV + r' + v := by
  obtain ⟨ν, κ, ω, hν, hκ, hω, hsum⟩ := exists_split3 s q V U hU
  obtain ⟨ν', κ', ω', hν', hκ', hω', hsum'⟩ := exists_split3 s' q' V' U' hU'
  set t1 : Ten F C P A B := t.compr₂ ν with ht1
  have ht1s : ∀ c p, t1 c p ∈ s := fun c p => hν _
  have ht1' : ∀ a b, tr t1 a b ∈ U' := fun a b => by
    rw [ht1, tr_compr₂]
    exact contr_mem_all t ht' _
  have hmem : ∀ (N : Bil F C P →ₗ[F] Bil F C P) (c : C) (p : P),
      tr ((tr t1).compr₂ N) c p ∈ s := fun N c p => by
    rw [tr_compr₂]
    exact contr_mem_all (tr t1) (fun c p => by rw [tr_tr]; exact ht1s c p) _
  refine ⟨tr ((tr t1).compr₂ ν'), t.compr₂ κ, t.compr₂ ω, tr ((tr t1).compr₂ κ'),
    tr ((tr t1).compr₂ ω'), hmem ν', fun a b => ?_, fun c p => hκ _, fun c p => hω _,
    fun a b => ?_, fun a b => ?_, ?_⟩
  · rw [tr_tr]; exact hν' _
  · rw [tr_tr]; exact hκ' _
  · rw [tr_tr]; exact hω' _
  · ext c p a b
    have h1 := congrArg (fun q : Bil F A B => q a b) (hsum (t c p) (ht c p))
    have h2 := congrArg (fun q : Bil F C P => q c p) (hsum' (tr t1 a b) (ht1' a b))
    simp only [LinearMap.add_apply, tr_apply] at h1 h2
    simp only [LinearMap.add_apply, tr_apply, LinearMap.compr₂_apply]
    have h3 : t1 c p a b = ν (t c p) a b := rfl
    rw [h3] at h2
    rw [h1, h2]
    ring

end Split

section Stage'

variable {F : Type} [Field F] [Fintype F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  {E2 E3 E4 : Type} [Fintype E2] [Fintype E3] [Fintype E4]

/-- **[U] Proposition 6.1 at `d = 4` for one label and the type `{12, 34}`, from the rows and a
cleaned system.**  As `stage_four_label`, but the certificate data `K2, r, r'` are constructed:
the hypotheses are the cleaned system `S` with its marking, the inclusions of the moving supports
of the triangle in `surviving + quotiented + vanishing` (`hU`, `hU'`; [U, Proposition 5.1(ii)]),
and the triangle itself (`hrel`): `δα^P` plus the `(B_q)`-part (`τ, σ, θ`: the fixed ideal and the
terms of the other two types) equals the error products on the box `S.X`.  `I` is any space
containing the quotiented labels of `12` and the forms vanishing on the box (in the stage: these,
and the training span), `I'` any space containing the quotiented labels of `34`. -/
theorem stage_four_label' (hF : 3 ≤ Fintype.card F) (S : Setup F X1 X2 X3 X4 E2 E3 E4)
    (hL : 866602 ≤ S.L) (m : Mark S)
    (𝒯1 : Submodule F (Tri F X2 X3 X4)) (𝒯2 : Submodule F (Tri F X1 X3 X4))
    (𝒯3 : Submodule F (Tri F X1 X2 X4)) (𝒯4 : Submodule F (Tri F X1 X2 X3))
    (hT1 : SlopeT S.Y.s2 S.Y.s3 S.Y.s4 S.L S.𝒬23 S.𝒬24 S.𝒬34 𝒯1)
    (hT2 : SlopeT S.Y.s1 S.Y.s3 S.Y.s4 S.L S.𝒬13 S.𝒬14 S.𝒬34 𝒯2)
    (hT3 : SlopeT S.Y.s1 S.Y.s2 S.Y.s4 S.L S.𝒬12 S.𝒬14 S.𝒬24 𝒯3)
    (hT4 : SlopeT S.Y.s1 S.Y.s2 S.Y.s3 S.L S.𝒬12 S.𝒬13 S.𝒬23 𝒯4)
    (Uh Ua Ub I : Submodule F (Bil F X1 X2)) (Uh' Ua' Ub' I' : Submodule F (Bil F X3 X4))
    (hU : Uh ⊔ Ua ⊔ Ub ≤ m.s12 ⊔ m.q12 ⊔ van S.X.s1 S.X.s2)
    (hU' : Uh' ⊔ Ua' ⊔ Ub' ≤ m.s34 ⊔ m.q34 ⊔ van S.X.s3 S.X.s4)
    (hI : m.q12 ⊔ van S.X.s1 S.X.s2 ≤ I) (hI' : m.q34 ≤ I')
    (ah aa ab : Ten F X3 X4 X1 X2)
    (hah : ∀ c p, ah c p ∈ Uh) (haa : ∀ c p, aa c p ∈ Ua) (hab : ∀ c p, ab c p ∈ Ub)
    (hah' : ∀ a b, tr ah a b ∈ Uh') (haa' : ∀ a b, tr aa a b ∈ Ua')
    (hab' : ∀ a b, tr ab a b ∈ Ub')
    (τ2 : Ten F X3 X4 X1 X2) (τ3 : Ten F X2 X4 X1 X3) (τ4 : Ten F X2 X3 X1 X4)
    (σ23 : Ten F X1 X4 X2 X3) (σ24 : Ten F X1 X3 X2 X4) (σ34 : Ten F X1 X2 X3 X4)
    (hτ2 : ∀ c p, τ2 c p ∈ m.q12) (hτ3 : ∀ c p, τ3 c p ∈ m.q13) (hτ4 : ∀ c p, τ4 c p ∈ m.q14)
    (hσ23 : ∀ a b, σ23 a b ∈ m.q23) (hσ24 : ∀ a b, σ24 a b ∈ m.q24)
    (hσ34 : ∀ a b, σ34 a b ∈ m.q34)
    (θ1 : X1 →ₗ[F] Tri F X2 X3 X4) (θ2 : X2 →ₗ[F] Tri F X1 X3 X4)
    (θ3 : X3 →ₗ[F] Tri F X1 X2 X4) (θ4 : X4 →ₗ[F] Tri F X1 X2 X3)
    (hθ1 : ∀ x, θ1 x ∈ 𝒯1) (hθ2 : ∀ x, θ2 x ∈ 𝒯2) (hθ3 : ∀ x, θ3 x ∈ 𝒯3)
    (hθ4 : ∀ x, θ4 x ∈ 𝒯4)
    (hrel : ∀ x1 ∈ S.X.s1, ∀ x2 ∈ S.X.s2, ∀ x3 ∈ S.X.s3, ∀ x4 ∈ S.X.s4,
      (ah x3 x4 x1 x2 + aa x3 x4 x1 x2 - ab x3 x4 x1 x2) +
        ((τ2 x3 x4 x1 x2 + σ34 x1 x2 x3 x4) + (τ3 x2 x4 x1 x3 + σ24 x1 x3 x2 x4) +
          (τ4 x2 x3 x1 x4 + σ23 x1 x4 x2 x3)) +
        (θ1 x1 x2 x3 x4 + θ2 x2 x1 x3 x4 + θ3 x3 x1 x2 x4 + θ4 x4 x1 x2 x3) =
      ∑ e, S.A2 e x1 x2 * S.B2 e x3 x4 + ∑ e, S.A3 e x1 x3 * S.B3 e x2 x4 +
        ∑ e, S.A4 e x1 x4 * S.B4 e x2 x3) :
    ∃ (f f' ε : Ten F X3 X4 X1 X2) (Dε : Submodule F (Bil F X1 X2)),
      (∀ c p, f c p ∈ I) ∧ (∀ a b, tr f' a b ∈ I' ⊔ Ua') ∧ (∀ c p, ε c p ∈ Dε) ∧
      S.L * (finrank F Dε + finrank F I) ≤ 110770570550875 *
          (S.L * (Fintype.card E2 + Fintype.card E3 + Fintype.card E4) + cd4 S.Y S.X) +
        S.L * finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) ∧
      ∀ c ∈ S.X.s3, ∀ p ∈ S.X.s4, ah c p = f c p + f' c p + ε c p := by
  obtain ⟨K, rq, rV, r', v, hK, hK', hrq, hrV, hr', hv, hdec⟩ :=
    cert_split m.s12 m.q12 (van S.X.s1 S.X.s2) (Uh ⊔ Ua ⊔ Ub) m.s34 m.q34 (van S.X.s3 S.X.s4)
      (Uh' ⊔ Ua' ⊔ Ub') hU hU' (ah + aa - ab)
      (fun c p => Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left (hah c p)))
        (Submodule.mem_sup_left (Submodule.mem_sup_right (haa c p))))
        (Submodule.mem_sup_right (hab c p)))
      (fun a b => by
        have e : tr (ah + aa - ab) a b = tr ah a b + tr aa a b - tr ab a b := rfl
        rw [e]
        exact Submodule.sub_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left (hah' a b)))
          (Submodule.mem_sup_left (Submodule.mem_sup_right (haa' a b))))
          (Submodule.mem_sup_right (hab' a b)))
  have hpt : ∀ (x1 : X1) (x2 : X2) (x3 : X3) (x4 : X4),
      ah x3 x4 x1 x2 + aa x3 x4 x1 x2 - ab x3 x4 x1 x2 =
        K x3 x4 x1 x2 + rq x3 x4 x1 x2 + rV x3 x4 x1 x2 + r' x3 x4 x1 x2 + v x3 x4 x1 x2 :=
    fun x1 x2 x3 x4 => by
      have := congrArg (fun T : Ten F X3 X4 X1 X2 => T x3 x4 x1 x2) hdec
      simpa only [LinearMap.add_apply, LinearMap.sub_apply] using this
  refine stage_four_label hF S hL m 𝒯1 𝒯2 𝒯3 𝒯4 hT1 hT2 hT3 hT4 K 0 0 hK
    (fun c p => by simp) (fun c p => by simp) hK' (fun a b => by simp [tr_zero])
    (fun a b => by simp [tr_zero]) (τ2 + rq) τ3 τ4 σ23 σ24 (σ34 + tr r')
    (fun c p => Submodule.add_mem _ (hτ2 c p) (hrq c p)) hτ3 hτ4 hσ23 hσ24
    (fun a b => Submodule.add_mem _ (hσ34 a b) (hr' a b)) θ1 θ2 θ3 θ4 hθ1 hθ2 hθ3 hθ4
    (fun x1 h1 x2 h2 x3 h3 x4 h4 => ?_) I Uh Ub I' Ua' ah aa ab (rq + rV) r' hah hab haa'
    (fun c p => hI (Submodule.add_mem _ (Submodule.mem_sup_left (hrq c p))
      (Submodule.mem_sup_right (hrV c p))))
    (fun a b => hI' (hr' a b)) (fun c hc p hp => ?_)
  · have h := hrel x1 h1 x2 h2 x3 h3 x4 h4
    have e := hpt x1 x2 x3 x4
    have z1 : rV x3 x4 x1 x2 = 0 := hrV x3 x4 x1 h1 x2 h2
    have z2 : v x3 x4 x1 x2 = 0 := hv x1 x2 x3 h3 x4 h4
    simp only [LinearMap.add_apply, LinearMap.zero_apply, tr_apply]
    rw [z1, z2] at e
    linear_combination h - e
  · ext a b
    have e := hpt a b c p
    have z2 : v c p a b = 0 := hv a b c hc p hp
    simp only [LinearMap.add_apply, LinearMap.sub_apply]
    rw [z2] at e
    linear_combination e

end Stage'

end RestrictedKAP.PIT.Thm14
