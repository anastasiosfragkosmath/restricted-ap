module

public import RestrictedKAP.PIT.UH4Syz

/-!
# The native shift of [U] Proposition 6.1 at `d = 4` (two-block type `{A, A'}`)

[U] = `halving_UH.tex`.  For a type `P = {A, A'}` with `A ⊔ A' = [4]`, `|A| = |A'| = 2`, the stage
of [U, Proposition 6.1] shifts in the *native space* `W_A` of the forms on the block `A`
(no compression, no crossing lemma).  This file proves the linear algebra of that stage for one
label (Steps 2-7 of the proof of [U, Proposition 6.1]); no `sorry`.

The forms on `A` are `Bil F A B`, the forms on `A'` are `Bil F C P`; a moving term
`α ∈ U^A ⊗ U^{A'}` is a coefficient tensor `Ten F C P A B` with values in `U^A` whose transpose
has values in `U^{A'}`.

* `exists_native_shift` ([U, (17)], Step 2): for subspaces `I` (the ideal `𝔦'`: fixed forms on
  `A`, the training span, the forms vanishing on the box), `U_h`, `U_b` of a finite-dimensional
  space there are endomorphisms `M`, `ξ` and `Ξ ≤ U_h` with `M(I) = 0`, `M(U_b) = 0`,
  `M(V) ⊆ U_h`, `ξ(V) ⊆ Ξ`, `u - M u - ξ u ∈ I` for `u ∈ U_h`, and
  `dim Ξ + dim I ≤ dim ((U_h + I) ∩ (U_b + I))`, i.e. `dim Ξ ≤ 𝔤(h, b) = dim (Ū_h ∩ Ū_b)` in
  the quotient by `I`.
* `native_shift` (Steps 3-7): if on the box the triangle of the terms of type `P` is
  `α_h + α_a - α_b = e + r + r'` with `e` of rank `≤ n` (the certificate, [U, Proposition 5.1],
  `SyzStmt p 4 2`), `r ∈ I ⊗ W_{A'}` and `r' ∈ W_A ⊗ I'` (`I'`: the fixed forms on `A'`), then on
  the box `α_h = f + f' + ε` with `f ∈ I ⊗ W_{A'}`, `f' ∈ W_A ⊗ (I' + U_a^{A'})` (the anchor forms
  are the forms of `U_a^{A'}`) and `ε` of rank `≤ n + 𝔤(h, b)`: the term of type `P` is removed
  at the cost of `n + 𝔤(h, b)` products on the cut `A | A'`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps.Three

section Lin

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A projection onto `C` which kills a subspace `G₀` independent of `C`. -/
theorem exists_proj_along {C G0 : Submodule F V} (h : C ⊓ G0 = ⊥) :
    ∃ π : V →ₗ[F] V, (∀ x, π x ∈ C) ∧ (∀ x ∈ C, π x = x) ∧ ∀ x ∈ G0, π x = 0 := by
  obtain ⟨G1, hG1⟩ := Submodule.exists_isCompl (C ⊔ G0)
  have hc : IsCompl C (G0 ⊔ G1) := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [eq_bot_iff]
      rintro x ⟨hxC, hxG⟩
      obtain ⟨g0, hg0, g1, hg1, rfl⟩ := Submodule.mem_sup.1 hxG
      have h1 : g1 ∈ (C ⊔ G0) ⊓ G1 := by
        refine ⟨?_, hg1⟩
        have : g1 = (g0 + g1) - g0 := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxC) (Submodule.mem_sup_right hg0)
      rw [hG1.inf_eq_bot] at h1
      have h2 : g1 = 0 := (Submodule.mem_bot F).1 h1
      have h3 : g0 ∈ C ⊓ G0 := ⟨by simpa [h2] using hxC, hg0⟩
      rw [h] at h3
      have h4 : g0 = 0 := (Submodule.mem_bot F).1 h3
      simp [h2, h4]
    · rw [← sup_assoc]
      exact hG1.sup_eq_top
  refine ⟨C.subtype ∘ₗ Submodule.linearProjOfIsCompl C (G0 ⊔ G1) hc, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact (Submodule.linearProjOfIsCompl C (G0 ⊔ G1) hc x).2
  · have := Submodule.linearProjOfIsCompl_apply_left hc ⟨x, hx⟩
    exact congrArg Subtype.val this
  · have : Submodule.linearProjOfIsCompl C (G0 ⊔ G1) hc x = 0 :=
      (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hc).2 (Submodule.mem_sup_left hx)
    simp [this]

/-- **The shift map of the native space** ([U, (17)]). -/
theorem exists_native_shift (I Uh Ub : Submodule F V) :
    ∃ (M ξ : V →ₗ[F] V) (Ξ : Submodule F V), Ξ ≤ Uh ∧ (∀ x ∈ I, M x = 0) ∧
      (∀ x ∈ Ub, M x = 0) ∧ (∀ x, M x ∈ Uh) ∧ (∀ x, ξ x ∈ Ξ) ∧
      (∀ u ∈ Uh, u - M u - ξ u ∈ I) ∧
      finrank F Ξ + finrank F I ≤ finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) := by
  set J : Submodule F V := (Uh ⊔ I) ⊓ (Ub ⊔ I) with hJ
  have hIJ : I ≤ J := le_inf le_sup_right le_sup_right
  -- `Uh = (J ⊓ Uh) ⊕ C`
  obtain ⟨C, hCle, hCsup, hCinf⟩ : ∃ C : Submodule F V, C ≤ Uh ∧ Uh ≤ (J ⊓ Uh) ⊔ C ∧
      C ⊓ (J ⊓ Uh) = ⊥ := by
    obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl (J ⊓ Uh)
    refine ⟨C0 ⊓ Uh, inf_le_right, fun u hu => ?_, ?_⟩
    · have : u ∈ (J ⊓ Uh) ⊔ C0 := by rw [hC0.sup_eq_top]; trivial
      obtain ⟨j, hj, c, hc, rfl⟩ := Submodule.mem_sup.1 this
      refine Submodule.add_mem _ (Submodule.mem_sup_left hj) (Submodule.mem_sup_right ⟨hc, ?_⟩)
      have : c = (j + c) - j := by abel
      rw [this]
      exact Submodule.sub_mem _ hu hj.2
    · rw [eq_bot_iff, ← hC0.inf_eq_bot]
      exact fun x hx => ⟨hx.2, hx.1.1⟩
  -- `J ⊓ Uh = (I ⊓ (J ⊓ Uh)) ⊕ Ξ`
  obtain ⟨Ξ, hΞle, hΞsup, hΞinf⟩ : ∃ Ξ : Submodule F V, Ξ ≤ J ⊓ Uh ∧
      J ⊓ Uh ≤ (I ⊓ (J ⊓ Uh)) ⊔ Ξ ∧ Ξ ⊓ I = ⊥ := by
    obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl (I ⊓ (J ⊓ Uh))
    refine ⟨C0 ⊓ (J ⊓ Uh), inf_le_right, fun u hu => ?_, ?_⟩
    · have : u ∈ (I ⊓ (J ⊓ Uh)) ⊔ C0 := by rw [hC0.sup_eq_top]; trivial
      obtain ⟨j, hj, c, hc, rfl⟩ := Submodule.mem_sup.1 this
      refine Submodule.add_mem _ (Submodule.mem_sup_left hj) (Submodule.mem_sup_right ⟨hc, ?_⟩)
      have : c = (j + c) - j := by abel
      rw [this]
      exact Submodule.sub_mem _ hu hj.2
    · rw [eq_bot_iff, ← hC0.inf_eq_bot]
      exact fun x hx => ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩
  have hCG : C ⊓ (Ub ⊔ I) = ⊥ := by
    rw [eq_bot_iff, ← hCinf]
    intro x hx
    exact ⟨hx.1, ⟨⟨Submodule.mem_sup_left (hCle hx.1), hx.2⟩, hCle hx.1⟩⟩
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_proj_along hCG
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_proj_along hΞinf
  have hJM : ∀ j ∈ J, M j = 0 := fun j hj => hM3 j hj.2
  have key : ∀ u ∈ Uh, u - M u ∈ J ⊓ Uh ∧ u - M u - π (u - M u) ∈ I := by
    intro u hu
    obtain ⟨j, hj, c, hc, rfl⟩ := Submodule.mem_sup.1 (hCsup hu)
    have e1 : j + c - M (j + c) = j := by
      rw [map_add, hJM j hj.1, hM2 c hc]; abel
    rw [e1]
    refine ⟨hj, ?_⟩
    obtain ⟨i, hi, x, hx, rfl⟩ := Submodule.mem_sup.1 (hΞsup hj)
    have e2 : i + x - π (i + x) = i := by
      rw [map_add, hπ3 i hi.1, hπ2 x hx]; abel
    rw [e2]
    exact hi.1
  refine ⟨M, π ∘ₗ (LinearMap.id - M), Ξ, hΞle.trans inf_le_right, fun x hx => hM3 x
    (Submodule.mem_sup_right hx), fun x hx => hM3 x (Submodule.mem_sup_left hx),
    fun x => hCle (hM1 x), fun x => hπ1 _, fun u hu => ?_, ?_⟩
  · simpa using (key u hu).2
  · have h1 : J ≤ I ⊔ Ξ := by
      intro x hx
      obtain ⟨u, hu, i, hi, rfl⟩ := Submodule.mem_sup.1 hx.1
      have hu' : u ∈ J ⊓ Uh := by
        refine ⟨?_, hu⟩
        have : u = (u + i) - i := by abel
        rw [this]
        exact Submodule.sub_mem _ hx (hIJ hi)
      obtain ⟨i', hi', x', hx', rfl⟩ := Submodule.mem_sup.1 (hΞsup hu')
      have : i' + x' + i = (i' + i) + x' := by abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (I.add_mem hi'.1 hi))
        (Submodule.mem_sup_right hx')
    have h2 : I ⊔ Ξ ≤ J := sup_le hIJ (hΞle.trans inf_le_left)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq I Ξ
    rw [inf_comm, hΞinf, finrank_bot] at h3
    have h4 := Submodule.finrank_mono h2
    omega

end Lin

section Shift

variable {F : Type} [Field F] [Fintype F]
  {A B C P : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]
  [AddCommGroup C] [Module F C] [FiniteDimensional F C]
  [AddCommGroup P] [Module F P] [FiniteDimensional F P]

/-- The transpose of `M ∘ t` is a contraction of `t`. -/
theorem tr_compr₂ (t : Ten F C P A B) (M : Bil F A B →ₗ[F] Bil F A B) (a : A) (b : B) :
    tr (t.compr₂ M) a b = contr t (evf a b ∘ₗ M) := rfl

/-- **The native shift for one label** ([U, Proposition 6.1], Steps 3-7, at `d = 4`).
`I`: the ideal `𝔦'` on the block `A` (fixed forms, training span, forms vanishing on the box);
`I'`: the fixed forms on `A'`; `Ua'`: the anchor forms `U_a^{A'}`; `ah, aa, ab`: the terms of type
`{A, A'}` of the rows of `h`, `a`, `b = h + a`; `e + r + r'`: the certificate of the triangle on
the box `K₃ × K₄`, `e` with values in a space `D` (rank `≤ dim D`). -/
theorem native_shift (I Uh Ub D : Submodule F (Bil F A B)) (I' Ua' : Submodule F (Bil F C P))
    (ah aa ab e r r' : Ten F C P A B) (K3 : Submodule F C) (K4 : Submodule F P)
    (hah : ∀ c p, ah c p ∈ Uh) (hab : ∀ c p, ab c p ∈ Ub) (haa : ∀ a b, tr aa a b ∈ Ua')
    (he : ∀ c p, e c p ∈ D) (hr : ∀ c p, r c p ∈ I) (hr' : ∀ a b, tr r' a b ∈ I')
    (htri : ∀ c ∈ K3, ∀ p ∈ K4, ah c p + aa c p - ab c p = e c p + r c p + r' c p) :
    ∃ (f f' ε : Ten F C P A B) (Dε : Submodule F (Bil F A B)),
      (∀ c p, f c p ∈ I) ∧ (∀ a b, tr f' a b ∈ I' ⊔ Ua') ∧ (∀ c p, ε c p ∈ Dε) ∧
      finrank F Dε + finrank F I ≤ finrank F D + finrank F ↥((Uh ⊔ I) ⊓ (Ub ⊔ I)) ∧
      ∀ c ∈ K3, ∀ p ∈ K4, ah c p = f c p + f' c p + ε c p := by
  obtain ⟨M, ξ, Ξ, hΞ, hMI, hMb, hMh, hξ, hres, hdim⟩ := exists_native_shift I Uh Ub
  refine ⟨ah.compr₂ (LinearMap.id - M - ξ), r'.compr₂ M - aa.compr₂ M,
    ah.compr₂ ξ + e.compr₂ M, Ξ ⊔ D.map M, fun c p => ?_, fun a b => ?_, fun c p => ?_, ?_,
    fun c hc p hp => ?_⟩
  · simpa [LinearMap.compr₂_apply] using hres _ (hah c p)
  · have h1 : tr (r'.compr₂ M - aa.compr₂ M) a b =
        contr r' (evf a b ∘ₗ M) - contr aa (evf a b ∘ₗ M) := rfl
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (contr_mem_all r' hr' _))
      (Submodule.mem_sup_right (contr_mem_all aa haa _))
  · simp only [LinearMap.add_apply, LinearMap.compr₂_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hξ _))
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (he c p)))
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank Ξ (D.map M)
    have h2 : finrank F ↥(D.map M) ≤ finrank F D := Submodule.finrank_map_le M D
    omega
  · have h1 : ah c p = e c p + r c p + r' c p - aa c p + ab c p := by
      rw [← htri c hc p hp]; abel
    have h2 : M (ah c p) = M (e c p) + M (r' c p) - M (aa c p) := by
      rw [h1]
      simp only [map_add, map_sub, hMI _ (hr c p), hMb _ (hab c p)]
      abel
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compr₂_apply,
      LinearMap.id_apply]
    rw [h2]
    abel

end Shift

end RestrictedKAP.PIT.Thm14
