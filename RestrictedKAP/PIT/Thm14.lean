module

public import RestrictedKAP.PIT.RanCross

/-!
# (B2) at arity four: quantitative freeness of strong binary lists ([PIT26, Thm 1.4] at `d = 4`)

Target: blocker (B2) of `RanCross.lean` (the syzygies of a strong old list at `d = 4`).

## Status (read this first)

* **Pen and paper:** the docstring below is a complete proof of (B2) at `d = 4` (statement
  `(B2)` below), written for this file.  It follows the strategy of [PIT26, §3.2-§3.3] (append the
  sides of a shortest presentation, regularize, use exactness of the enlarged *scalar* list,
  absorb), but replaces the polynomial-coordinate bookkeeping of §3.3 by evaluations on boxes
  and one use of the matrix-space lemma.  It answers point 3 ("what is open") of `RanCross.lean`:
  the bootstrap closes when it is run on the *tuple rank* `v` of a shortest presentation and
  not on the label rank `N`.
* **Lean (no `sorry`):** only the linear-algebra steps are formalized:
  `syzygy_exact` (Step 1: exactness of the scalar lists, Lemma Z with `c = 0`),
  `syzygy_slices` (the tool of Steps 2, 3: Lemma Z with slice errors),
  `pencil_capture`, `finrank_le_of_le_sup`, `endgame`, `endgame_rank` (Step 4, the endgame, in
  abstract form).  **(B2) itself is not formalized**: the regularization of Step 0, the rank
  bounds of Steps 2-3 on four slots and the assembly (Step 5) are proved on paper only.

## Statement

`Y = Y₁ × ⋯ × Y₄` is a box; `𝒬^{st}` (six pairs) are spaces of bilinear forms on `Y_s × Y_t` of
*slope `L` on `Y`*: every `t`-dimensional subspace, `t > 0`, contains a form of rank `> L t`.
`X ≤ Y` is a box of total codimension `c`.  `{s,t} ⊔ {u,v} = [4]` throughout; `W_{uv}` is the
space of bilinear forms on `X_u × X_v`, `Φ(Q ⊗ P) = Q · P`.  For `τ ∈ 𝒬^{st} ⊗ W_{uv}` a
*presentation of cost `a + b`* is a subspace `𝒟 ≤ 𝒬^{st}`, `dim 𝒟 = a`, and a box
`B_u × B_v ≤ X_u × X_v` of codimension `b` with `τ ∈ 𝒬^{st} ⊗ 𝒬^{uv} + 𝒟 ⊗ W_{uv}` on `B`
(tuple rank `≤ a + b` modulo Koszul terms: `a` products label | `x_u x_v`, `b` slices; conversely
tuple rank `r` gives a presentation of cost `r`).

**(B2).**  *There are absolute constants `L₀`, `C₂` (for `p ≥ 3`) such that for `L ≥ L₀`: if
`τ^{st} ∈ 𝒬^{st} ⊗ W_{uv}` (six pairs) and `∑_{st} Φτ^{st} = E` on `X` with `pr E ≤ w`, then every
`τ^{st}` has a presentation of cost `≤ C₂ (w + c/L)`.*

Remarks.  (a) Ternary terms `Φτ^{v^c}`, `τ^{v^c} ∈ 𝒯^{v^c} ⊗ X_v^*`, are removed by restricting slot
`v` to the kernel of the coefficients (`c` grows by `∑ rk τ^{v^c}`), and (B3) follows from (B2) as
in `RanCross.lean`.  (b) Labels are counted as forms on `X`; formal labels of `𝒬^{st}` dying on `X`
span a space of dimension `< c/L` (slope), which adds `c/L` to the cost.  (c) It suffices to treat
the three pairs containing slot `1` (then use the other slots as distinguished slot).

## Proof

Put `H = {12, 13, 14}` (marked pairs) and call the pairs `uv ⊆ {2,3,4}` scalar.  Moving a Koszul
term `Φκ`, `κ ∈ 𝒬^{1t} ⊗ 𝒬^{uv}`, from `τ^{1t}` to `τ^{uv}` does not change the relation, so we may
write it as

  (★)  `∑_t Φτ^{1t} + ∑_{uv} Φσ^{uv} = E` on `X`,  `σ^{uv} ∈ 𝒬^{uv} ⊗ W_{1t}` arbitrary,

where `τ^{1t} = ∑_{a ∈ A_t} Q_a ⊗ P_a` on a box `B^{1t}`, `Q_a` a basis of `𝒟^{1t}`,
`P_a ∈ W_{uv}`.  Let `α = ∑ |A_t|`, `β = ∑ codim B^{1t}`, `v = α + β`, and choose the presentations
so that `v` is minimal.  Write `E = ∑ (unary)·(ternary) + ∑_e A_e B_e`, with `A_e` on a pair
`1t` and `B_e` on `uv` (`≤ w` terms in all).  Fix `L* = 5`.

**Step 0 (regularization).**  `X¹ ≤ X`: intersect with the boxes `B^{1t}` and the kernels of the
unary factors of `E`; `codim(X¹ ≤ X) ≤ β + w`.  For scalar pairs put
`𝒮^{uv} = 𝒬^{uv} + span(P_a) + span(B_e)`, for marked pairs `𝒮^{1t} = 𝒬^{1t}`.  While some
`t`-dimensional space of forms of some `𝒮^{st}` restricted to the current box has all ranks
`≤ L* t`, pass to a sub-box of codimension `≤ 3 L* t` on which it vanishes
(`matrix_space_vanishes_on_restrictions`).  The result is a box `K ≤ X¹` such that every
`𝒮^{st}|_K` has slope `L*` on `K`, with `codim(K ≤ X¹) ≤ 3 L* t_tot`, `t_tot` the total drop of
dimension.  Let `z_{st} = dim {Q ∈ 𝒬^{st} : Q|_K = 0}` and `c_K = codim(K ≤ Y)`.  The old slope
gives `L z_{st} ≤ c_K`, and `t_tot ≤ ∑ z_{st} + α + w`; hence for `L ≥ 36 L*`
`c_K ≤ 2c + 32 (v + w)` and `z_{st} ≤ c_K / L =: z`.  Slots `3, 4` are also considered in
`X^E_3, X^E_4` (the kernels in `X_3, X_4` of the unary factors of `E`).

**Step 1 (exactness of the scalar lists; `syzygy_exact`).**  On `K` the slices and the
unary terms of `E` vanish and (★) reads `∑_{uv} Φ(τ̃^{uv}) = 0`,
`τ̃^{uv} = ∑_{a ∈ A_t} P_a ⊗ Q_a + σ^{uv} - ∑_e B_e ⊗ A_e ∈ 𝒮^{uv}|_K ⊗ W_{1t}(K)`.
For every fixed `x₁` this is a syzygy of the three scalar lists (slope `L* > 2` on `K`), so by
Lemma Z with `c = 0`, `τ̃^{uv} = 0`:

  (†)  `σ^{uv}|_K = -Ψ^{uv}`,  `Ψ^{uv} := ∑_a P_a ⊗ Q_a - ∑_e B_e ⊗ A_e
        ∈ 𝒬^{uv}|_K ⊗ (𝒟^{1t} + 𝒜^{1t})|_K`,  `𝒜^{1t} = span(A_e)`.

(An element of `𝒬^{uv}|_K ⊗ W ∩ W' ⊗ V` lies in `𝒬^{uv}|_K ⊗ V`.)  *Consequence:* if `K'` is `K`
with slots `u`, `v` (one or both) enlarged to `X^E`, and `s` is a linear section of the restriction
`𝒬^{uv}|_{K'} → 𝒬^{uv}|_K` (kernel of dimension `≤ z`), then on `K'`
`σ^{uv} = -(s ⊗ 1)Ψ^{uv} + ∑_{k ≤ z} n_k ⊗ P_k`, `n_k` in that kernel, `P_k ∈ W_{1t}(K)` arbitrary.

**Step 2 (three-slot relations).**  Fix `y' ∈ X^E_4` and read (★) at `x_4 = y'` on `K_1 × K_2 × K_3`.
By Step 1 the cut `12|34` contributes an element of `Φ(𝒬^{12}|_K ⊗ K_3^*)` (namely `τ^{12}(·, y')`
minus a term of rank `≤ α`), plus `≤ 2w + z` slices with a unary factor in slot 3; the cut `13|24`
likewise an element of `Φ(𝒬^{13}|_K ⊗ K_2^*)` plus `≤ 2w + z` slot-2 slices; the cut `14|23`
contributes `Φ(σ^{23}(·, y'))`, `σ^{23}(·,y') ∈ 𝒬^{23}|_K ⊗ K_1^*`, plus `≤ α + w` slot-1 slices
(`∑_a Q_a(x_1, y') P_a(x_2, x_3)` and the terms of `E`).  So we have a syzygy of the lists
`𝒬^{12}|_K, 𝒬^{13}|_K, 𝒬^{23}|_K` (slope `L* = 5` on `K`) up to `n ≤ 5w + 2z + α` slices, and
`syzygy_slices` bounds the three ranks by `2n`.  In particular the slice part
`T_{y'} ∈ 𝒬^{13} ⊗ K_2^*` of `τ^{13}(·, y')` has rank `≤ 2n + 2α` over `𝒬^{13}|_K`, and
`σ^{23}(·, y')` has rank `≤ 2n`.  The same holds with the roles of the slots `2, 3, 4` permuted
(e.g. `x_3 = y ∈ X^E_3` on `K_1 × K_2 × K_4`).

**Step 3 (the other cuts are small at every point).**  Let `y ∈ X^E_3`, `y' ∈ X^E_4` and read (★) at
`(x_3, x_4) = (y, y')` on `K_1 × K_2`:  `e(y, y') = -Ω^{13|24}(y, y') - Ω^{14|23}(y, y')`, where
`e := τ^{12} + (σ^{34})^T - ∑_e A_e ⊗ B_e` (cut `12|34`) and `Ω` are the analogous sums for the
other cuts.  As a bilinear form in `(x_1, x_2)`, `Ω^{13|24}(y, y')` consists of
`∑_a Q_a(x_1, y) P_a(x_2, y')` (rank `≤ α`), the slice part `T_{y'}(x_1, y; x_2)` (rank
`≤ 2n + 2α + z` by Step 2, `z` for the labels of `𝒬^{13}` dying on `K`), the terms of `E` (rank
`≤ w`) and `σ^{24}(x_2, y'; x_1, y)`.  By the consequence of Step 1 (slot 4 enlarged in the first factor)
`σ^{24} = (s ⊗ 1)(σ^{24}|_{x_4 ∈ K_4}) + ∑_{k ≤ z} n_k ⊗ P_k`, so the latter has rank
`≤ z + rk σ^{24}(·; ·, y)`, and `σ^{24}(·; ·, y) ∈ 𝒬^{24}|_K ⊗ K_1^*` has rank `≤ 2n` by Step 2
at `x_3 = y`.  Altogether
`rk e(y, y') ≤ ρ := 18 α + 46 w + 20 z` on `K_1 × K_2`, for all `(y, y') ∈ X^E_3 × X^E_4`.

**Step 4 (endgame; `endgame_rank`).**  By Step 1, `(σ^{34})^T ∈ U ⊗ 𝒬^{34}`, where
`U = 𝒬^{12}|_K + 𝒫`, `𝒫 = 𝒜^{12}|_K + span(P_k)`, `dim 𝒫 ≤ w + z`; so `e` is a bilinear map
`X^E_3 × X^E_4 → U`.  A subspace of `𝒬^{12}|_K` of dimension `t > 0` contains a form of rank
`> L t - c_K` on `K`, so a subspace of `U` all of whose elements have rank `≤ ρ` has dimension
`≤ ρ₁ := w + z + (ρ + c_K)/L` (`finrank_le_of_le_sup`).  Hence every partial map `e(·, y')` has
rank `≤ ρ₁`, and the matrix-space lemma (`pencil_capture`) gives `A ≤ X^E_3` and `D ≤ U` with
`codim A + dim D ≤ 3ρ₁` and `e(A × X^E_4) ⊆ D`.  Apply a projection `π : U → 𝒬^{12}|_K` to
`τ^{12} = e - (σ^{34})^T + ∑ A_e ⊗ B_e`: `π(σ^{34})^T ∈ 𝒬^{12}|_K ⊗ 𝒬^{34}` is Koszul, so on
`A × X^E_4`, `τ^{12} ∈ 𝒬^{12} ⊗ 𝒬^{34} + (π D + span π A_e) ⊗ W_{34}`.  Lifting the labels from `K`
to `X` (`+z`) and the box from `X^E` to `X` (`+w`), `τ^{12}` has a presentation of cost
`≤ 3ρ₁ + 2w + z`.  The same holds for `τ^{13}`, `τ^{14}`.

**Step 5 (absorption).**  By minimality
`v ≤ 9ρ₁ + 6w + 3z ≤ 15 w + (21 c_K + 9ρ)/L ≤ 15 w + C₀ (c + v + w)/L` with an absolute `C₀`
(Steps 0, 3).  For `L ≥ 2C₀`: `v ≤ 32 w + 2C₀ c / L`.  ∎

## Assessment of [PIT26, §3] (quantitative Theorem 1.4)

* *Does Theorem 1.4 imply (B2)?*  Yes.  With the list "unaries cutting out `Y`, bases of the
  `𝒬^{st}`" (and the ternary generators), `j` the distinguished slot and `h = 2` after removing the
  ternary terms (`h = 3` gives (B3) directly), the statement `square_free_coordinates_estimate` of
  `Coordinates.lean` is (B2): `TupleRelRankLE` modulo the scalar ideal on the complementary pair
  is a presentation in the sense above.
* *Is the paper's proof rigorous?*  Not as written.  The strategy (shortest presentation, append
  the scalar sides, clean, compare coefficients, `z ≤ aσ(c₀+v+w+z)`, `v ≤ b(w+z)`, absorb) is
  sound, and at `d = 4`, `h = 2` the proof above is a rigorous instance of it.  But §3.2-§3.3 are
  a sketch: "cleaning" and its thresholds are not defined, the coefficient comparison (2) rests
  on free coordinates of an enlarged list containing new unaries and non-reduced forms (the
  "least unary order" argument is only indicated), and the reinsertion "one virtual variable at
  a time" calls the relative pencil theorem and the full charts at lower arity, whose own proofs
  (§4, §5) are sketches.  No counterexample to Theorem 1.4 was found; at `d = 4`, `h = 2` it is
  true by the proof above.  For general `(n, h)` the two new difficulties are scalar generators
  of degree `≥ 3` (their slope is a relative partition rank, not a rank on a box, so Step 0 and
  Lemma Z need `Det`/relative capture at lower arity) and complements with `≥ 3` slots (Step 3
  becomes an induction on the slots, the paper's "virtual slots").

## Exact remaining statement

(B2) as stated above (Steps 0, 2, 3, 5 on four slots), then (B3) and the stages of
[PIT26, §4.3] at `d = 4` (`Cross.MeanStmtFour p` in `RanCrossEight.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14
open Module RestrictedKAP.PIT.CommonFactors

section Endgame

variable {F : Type} [Field F] [Fintype F]
  {X3 X4 U : Type} [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- Step 4a: a subspace of `𝒬 + 𝒫` is not much larger than its part in `𝒬`. -/
theorem finrank_le_of_le_sup {Q P T : Submodule F U} (hT : T ≤ Q ⊔ P) :
    finrank F T ≤ finrank F ↥(T ⊓ Q) + finrank F P := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq T Q
  have h2 : finrank F ↥(T ⊔ Q) ≤ finrank F ↥(Q ⊔ P) :=
    Submodule.finrank_mono (sup_le hT le_sup_left)
  have h3 := Submodule.finrank_add_le_finrank_add_finrank Q P
  omega

/-- Step 4b (pencil capture, from the matrix-space lemma `pk_vanish_abs`): a bilinear map
`e : X₃ × X₄ → U` all of whose partial maps `e(·, y')` have rank `≤ R` maps `A × X₄` into `D`,
with `codim A + dim D ≤ 3R`. -/
theorem pencil_capture (hF : 3 ≤ Fintype.card F) (e : X3 →ₗ[F] X4 →ₗ[F] U) (R : ℕ)
    (hR : ∀ y' : X4, finrank F (LinearMap.range (e.flip y')) ≤ R) :
    ∃ (A : Submodule F X3) (D : Submodule F U),
      finrank F X3 + finrank F D ≤ finrank F A + 3 * R ∧ ∀ y ∈ A, ∀ y', e y y' ∈ D := by
  classical
  have : Finite X4 := Module.finite_of_finite F
  set β : X4 → X3 →ₗ[F] Module.Dual F U →ₗ[F] F :=
    fun y' => (Module.Dual.eval F U) ∘ₗ (e.flip y') with hβ
  have hβa : ∀ y' y φ, β y' y φ = φ (e y y') := fun y' y φ => rfl
  obtain ⟨A, B, hcost, hvan⟩ := pk_vanish_abs (F := F) hF R (L := X3) (R := Module.Dual F U)
    (Lab := X4) β
    (by
      intro a x c
      refine ⟨c • a + x, ?_⟩
      ext y φ
      simp [hβa])
    (by
      intro y'
      have : LinearMap.range (β y') = (LinearMap.range (e.flip y')).map (Module.Dual.eval F U) := by
        rw [hβ, LinearMap.range_comp]
      rw [this]
      exact (Submodule.finrank_map_le _ _).trans (hR y'))
  refine ⟨A, B.dualCoannihilator, ?_, fun y hy y' => ?_⟩
  · have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq B
    have h2 : finrank F (Module.Dual F U) = finrank F U := Subspace.dual_finrank_eq
    omega
  · rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    exact hvan y' y hy φ hφ

/-- **Step 4 of the proof of (B2) (endgame), abstract form.**  `U` is the space of bilinear forms
on the slots `1, 2`, `Q ≤ U` the label space of that pair, `P ≤ U` a small space, `Sm` the set of
"small" (low-rank) forms, and no subspace of `Q` consisting of small forms has dimension `> m`
(slope).  `τ` is the coefficient tuple (a bilinear map of the slots `3, 4` into `Q`), `ψ j` are the
generators of the complementary pair, and `b k`, `a k` are the two sides of the error products.
If `τ + ∑ ψ_j u_j + ∑ b_k a_k` is small at every point, then on `A × X₄`, modulo Koszul terms
`∑ ψ_j κ_j` (`κ_j ∈ Q`), the tuple takes its values in a subspace `D ≤ Q`, with
`codim A + dim D ≤ 3 (dim P + m) + #errors`. -/
theorem endgame (hF : 3 ≤ Fintype.card F) (Q P : Submodule F U) (Sm : Set U) (m : ℕ)
    (hQ : ∀ T : Submodule F U, T ≤ Q → (∀ u ∈ T, u ∈ Sm) → finrank F T ≤ m)
    {J E : Type} [Fintype J] [Fintype E]
    (τ : X3 →ₗ[F] X4 →ₗ[F] U) (hτ : ∀ y y', τ y y' ∈ Q)
    (ψ : J → X3 →ₗ[F] X4 →ₗ[F] F) (u : J → U) (hu : ∀ j, u j ∈ Q ⊔ P)
    (b : E → X3 →ₗ[F] X4 →ₗ[F] F) (a : E → U) (ha : ∀ k, a k ∈ Q ⊔ P)
    (hsm : ∀ y y', τ y y' + ∑ j, ψ j y y' • u j + ∑ k, b k y y' • a k ∈ Sm) :
    ∃ (A : Submodule F X3) (D : Submodule F U) (κ : J → U), D ≤ Q ∧ (∀ j, κ j ∈ Q) ∧
      finrank F X3 + finrank F D ≤ finrank F A + 3 * (finrank F P + m) + Fintype.card E ∧
      ∀ y ∈ A, ∀ y', τ y y' + ∑ j, ψ j y y' • κ j ∈ D := by
  classical
  set e : X3 →ₗ[F] X4 →ₗ[F] U :=
    τ + ∑ j, (ψ j).compr₂ (LinearMap.toSpanSingleton F U (u j)) +
      ∑ k, (b k).compr₂ (LinearMap.toSpanSingleton F U (a k)) with he
  have hea : ∀ y y', e y y' = τ y y' + ∑ j, ψ j y y' • u j + ∑ k, b k y y' • a k := by
    intro y y'
    simp [he, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]
  have hmemQP : ∀ y y', e y y' ∈ Q ⊔ P := by
    intro y y'
    rw [hea]
    refine add_mem (add_mem (Submodule.mem_sup_left (hτ y y')) ?_) ?_
    · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (ha k)
  have hR : ∀ y' : X4, finrank F (LinearMap.range (e.flip y')) ≤ finrank F P + m := by
    intro y'
    have h1 : LinearMap.range (e.flip y') ≤ Q ⊔ P := by
      rintro _ ⟨y, rfl⟩
      exact hmemQP y y'
    have h2 := finrank_le_of_le_sup h1
    have h3 := hQ (LinearMap.range (e.flip y') ⊓ Q) inf_le_right (by
      rintro _ ⟨⟨y, rfl⟩, -⟩
      have := hsm y y'
      rw [← hea] at this
      exact this)
    omega
  obtain ⟨A, D0, hcost, hD0⟩ := pencil_capture hF e _ hR
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Q.subtype (Submodule.ker_subtype Q)
  set π : U →ₗ[F] U := Q.subtype ∘ₗ g with hπ
  have hπQ : ∀ x, π x ∈ Q := fun x => (g x).2
  have hπid : ∀ x ∈ Q, π x = x := fun x hx => by
    have := congrArg (fun f => f ⟨x, hx⟩) hg
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      LinearMap.id_coe, id_eq] at this
    simp [hπ, this]
  refine ⟨A, D0.map π ⊔ Submodule.span F (Set.range fun k => π (a k)), fun j => π (u j), ?_,
    fun j => hπQ _, ?_, fun y hy y' => ?_⟩
  · refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact hπQ x
    · rintro _ ⟨k, rfl⟩
      exact hπQ _
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (D0.map π)
      (Submodule.span F (Set.range fun k => π (a k)))
    have h2 : finrank F ↥(D0.map π) ≤ finrank F D0 := Submodule.finrank_map_le _ _
    have h3 : finrank F ↥(Submodule.span F (Set.range fun k => π (a k))) ≤ Fintype.card E :=
      finrank_range_le_card (R := F) (fun k => π (a k))
    omega
  · have h1 : π (e y y') = τ y y' + ∑ j, ψ j y y' • π (u j) + ∑ k, b k y y' • π (a k) := by
      rw [hea]
      simp only [map_add, map_sum, map_smul]
      rw [hπid _ (hτ y y')]
    have h2 : τ y y' + ∑ j, ψ j y y' • π (u j) = π (e y y') - ∑ k, b k y y' • π (a k) := by
      rw [h1]; abel
    rw [h2]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem (hD0 y hy y'))) ?_
    exact Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- **Step 4 of the proof of (B2), rank form.**  `rk` is a rank function on `U` (for (B2): `U` is
the space of bilinear forms on `K₁ × K₂` and `rk` the matrix rank), "small" means `rk ≤ ρ`, and
`Q` has slope `L` with defect `c`: every subspace `T ≤ Q`, `T ≠ 0`, contains an element of rank
`> L dim T - c`. -/
theorem endgame_rank (hF : 3 ≤ Fintype.card F) (rk : U → ℕ) (Q P : Submodule F U) (L c ρ : ℕ)
    (hL : 0 < L)
    (hslope : ∀ T : Submodule F U, T ≤ Q → 0 < finrank F T →
      ∃ u ∈ T, L * finrank F T < rk u + c)
    {J E : Type} [Fintype J] [Fintype E]
    (τ : X3 →ₗ[F] X4 →ₗ[F] U) (hτ : ∀ y y', τ y y' ∈ Q)
    (ψ : J → X3 →ₗ[F] X4 →ₗ[F] F) (u : J → U) (hu : ∀ j, u j ∈ Q ⊔ P)
    (b : E → X3 →ₗ[F] X4 →ₗ[F] F) (a : E → U) (ha : ∀ k, a k ∈ Q ⊔ P)
    (hsm : ∀ y y', rk (τ y y' + ∑ j, ψ j y y' • u j + ∑ k, b k y y' • a k) ≤ ρ) :
    ∃ (A : Submodule F X3) (D : Submodule F U) (κ : J → U), D ≤ Q ∧ (∀ j, κ j ∈ Q) ∧
      finrank F X3 + finrank F D ≤
        finrank F A + 3 * (finrank F P + (ρ + c) / L) + Fintype.card E ∧
      ∀ y ∈ A, ∀ y', τ y y' + ∑ j, ψ j y y' • κ j ∈ D := by
  have hQ : ∀ T : Submodule F U, T ≤ Q → (∀ u ∈ T, u ∈ {u : U | rk u ≤ ρ}) →
      finrank F T ≤ (ρ + c) / L := by
    intro T hT hsmT
    rcases Nat.eq_zero_or_pos (finrank F T) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨u, huT, hlt⟩ := hslope T hT hpos
      have h1 : rk u ≤ ρ := hsmT u huT
      rw [Nat.le_div_iff_mul_le hL, mul_comm]
      omega
  exact endgame hF Q P {u : U | rk u ≤ ρ} ((ρ + c) / L) hQ τ hτ ψ u hu b a ha
    (fun y y' => hsm y y')

end Endgame

section Exact

open RestrictedKAP.PIT.RanSteps.Three

variable {F : Type*} [Field F] {G : Fin 3 → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]
  [∀ i, FiniteDimensional F (G i)] {ι : Type*} [Fintype ι]

/-- **Step 1 of the proof of (B2) (exactness for the scalar lists).**  Binary label spaces of
slope `L > 2` on a box `Y` have no syzygy on `Y`: if `Φτ` vanishes on `Y`, every coefficient map
vanishes on `Y`.  (Lemma Z of `RanThree.lean` with `c = 0`.)  Applied to the three scalar pairs
with the distinguished slot as a parameter, this is the identity (†) of the module docstring. -/
theorem syzygy_exact (S : Sys F G ι) {𝒬 : Fin 3 → Submodule F (ι → F)}
    (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u) {Y : Box F G} {L : ℝ} (hs : S.Slope 𝒬 Y L) (hL : 2 < L)
    (τ : ∀ u, G u →ₗ[F] (ι → F)) (hτ : ∀ u y, τ u y ∈ 𝒬 u)
    (hv : ∀ x, InBox Y x → S.Phi τ x = 0) : ∀ u, ∀ y ∈ Y u, τ u y = 0 := by
  classical
  have hb : ∀ u, L * finrank F ↥((Y u).map (τ u)) ≤ ∑ j, if j = u then (0 : ℝ) else
      ((cdim (Y j) (Y j) : ℝ) + finrank F ↥((Y j ⊓ Y j).map (τ j))) := fun u =>
    S.pair_bound h𝒬 hs τ hτ u (Y u) Y (fun x hxu hx => hv x (fun j => by
      by_cases hj : j = u
      · subst hj; exact hxu
      · exact (hx j hj).2.1))
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have e : ∀ j, (finrank F ↥((Y j ⊓ Y j).map (τ j)) : ℝ) = finrank F ↥((Y j).map (τ j)) :=
    fun j => by rw [inf_idem]
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, cdim_of_le le_rfl,
    Nat.cast_zero, zero_add,
    show ((1 : Fin 3) = 0) = False from by simp, show ((2 : Fin 3) = 0) = False from by simp,
    show ((0 : Fin 3) = 1) = False from by simp, show ((2 : Fin 3) = 1) = False from by simp,
    show ((0 : Fin 3) = 2) = False from by simp, show ((1 : Fin 3) = 2) = False from by simp,
    ite_false, add_zero] at h0 h1 h2
  have hn : ∀ u, (0 : ℝ) ≤ finrank F ↥((Y u).map (τ u)) := fun u => Nat.cast_nonneg _
  have n0 := hn 0; have n1 := hn 1; have n2 := hn 2
  have hz : ∀ u, finrank F ↥((Y u).map (τ u)) = 0 := by
    have hsum : (finrank F ↥((Y 0).map (τ 0)) : ℝ) + finrank F ↥((Y 1).map (τ 1)) +
        finrank F ↥((Y 2).map (τ 2)) ≤ 0 := by
      refine le_of_not_gt fun hcon => ?_
      have := mul_pos (by linarith : (0 : ℝ) < L - 2) hcon
      nlinarith
    intro u
    have : (finrank F ↥((Y u).map (τ u)) : ℝ) ≤ 0 := by
      fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        linarith
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
  intro u y hy
  have hbot : (Y u).map (τ u) = ⊥ := Submodule.finrank_eq_zero.1 (hz u)
  have : τ u y ∈ (Y u).map (τ u) := Submodule.mem_map_of_mem hy
  rw [hbot] at this
  exact (Submodule.mem_bot F).1 this

/-- **Lemma Z with slice errors** (the tool of Steps 2 and 3 of the proof of (B2)).  If `Φτ`
vanishes on a sub-box `N` of `Y` (i.e. `Φτ` is a sum of `cd Y N` slices on `Y`) and the slope
on `Y` is `≥ 5`, the ranks on `Y` of the three coefficient maps add up to at most
`2 cd Y N`. -/
theorem syzygy_slices (S : Sys F G ι) {𝒬 : Fin 3 → Submodule F (ι → F)}
    (h𝒬 : ∀ u, 𝒬 u ≤ S.supp u) {Y : Box F G} {L : ℝ} (hs : S.Slope 𝒬 Y L) (hL : 5 ≤ L)
    (τ : ∀ u, G u →ₗ[F] (ι → F)) (hτ : ∀ u y, τ u y ∈ 𝒬 u) (N : Box F G)
    (hv : ∀ x, InBox N x → InBox Y x → S.Phi τ x = 0) :
    ∑ u, (finrank F ↥((Y u).map (τ u)) : ℝ) ≤ 2 * cd Y N := by
  classical
  have hb : ∀ u, L * finrank F ↥((N u ⊓ Y u).map (τ u)) ≤ ∑ j, if j = u then (0 : ℝ) else
      ((cdim (Y j) (N j) : ℝ) + finrank F ↥((N j ⊓ Y j).map (τ j))) := fun u =>
    S.pair_bound h𝒬 hs τ hτ u (N u ⊓ Y u) N (fun x hxu hx => hv x
      (fun j => by
        by_cases hj : j = u
        · subst hj; exact hxu.1
        · exact (hx j hj).1)
      (fun j => by
        by_cases hj : j = u
        · subst hj; exact hxu.2
        · exact (hx j hj).2.1))
  have hr : ∀ u, (finrank F ↥((Y u).map (τ u)) : ℝ) ≤
      cdim (Y u) (N u) + finrank F ↥((N u ⊓ Y u).map (τ u)) := fun u => by
    have h1 := cdim_ker (Y u) (τ u)
    have h2 := cdim_anti (Y u) (inf_le_right : N u ⊓ LinearMap.ker (τ u) ≤ LinearMap.ker (τ u))
    have h3 := cdim_inf_ker (Y u) (N u) (τ u)
    exact_mod_cast (by omega : finrank F ↥((Y u).map (τ u)) ≤
      cdim (Y u) (N u) + finrank F ↥((N u ⊓ Y u).map (τ u)))
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true,
    show ((1 : Fin 3) = 0) = False from by simp, show ((2 : Fin 3) = 0) = False from by simp,
    show ((0 : Fin 3) = 1) = False from by simp, show ((2 : Fin 3) = 1) = False from by simp,
    show ((0 : Fin 3) = 2) = False from by simp, show ((1 : Fin 3) = 2) = False from by simp,
    ite_false, zero_add, add_zero] at h0 h1 h2
  unfold cd
  simp only [Fin.sum_univ_three]
  push_cast
  have n0 : (0 : ℝ) ≤ finrank F ↥((N 0 ⊓ Y 0).map (τ 0)) := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ finrank F ↥((N 1 ⊓ Y 1).map (τ 1)) := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ finrank F ↥((N 2 ⊓ Y 2).map (τ 2)) := Nat.cast_nonneg _
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (by linarith :
    (0 : ℝ) ≤ (finrank F ↥((N 0 ⊓ Y 0).map (τ 0)) : ℝ) + finrank F ↥((N 1 ⊓ Y 1).map (τ 1)) +
      finrank F ↥((N 2 ⊓ Y 2).map (τ 2)))
  have c0 : (0 : ℝ) ≤ cdim (Y 0) (N 0) := Nat.cast_nonneg _
  have c1 : (0 : ℝ) ≤ cdim (Y 1) (N 1) := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ cdim (Y 2) (N 2) := Nat.cast_nonneg _
  nlinarith

end Exact

end RestrictedKAP.PIT.Thm14
