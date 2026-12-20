module

public import RestrictedKAP.PIT.RanRaw

/-!
# The halving at arity three: a rigorous pen-and-paper proof, and its linear-algebra core

Target: `Raw.RawStmt p 3` (hence `Raw.Combined p 3` by `Raw.combined_three_of_raw`), through the
mean form `MeanStmt p` below (`Raw.rawHalving_of_mean`).

**Status.** The docstring below is a complete proof of `MeanStmt p` (`p ≥ 3`) written for this
file; it replaces [PIT26, §4.2-§4.3] at `d = 3` and uses *neither* Theorem 1.4 *nor* `Ran_2`,
only the deterministic matrix-space lemma `matrix_space_vanishes_on_restrictions` (§2).  It is
**not formalized as a whole**: what is proved in Lean here (no `sorry`) is its linear-algebra
core, namely Lemma Z (`coeff_space_bound`, `syzygy_sum`, `finrank_range_add_le_of_vanish`), the
training lemma (`training`, `imDim_add`) and the shift-removal projection (`exists_shift_kill`),
plus the wrappers `rawStmt_three_of_mean`, `combined_three_of_mean`.  The remaining Lean statement
is exactly `MeanStmt p`.

## Notation

`X₁, X₂, X₃` are the slots, `W_I` the forms on `I`.  At `d = 3` every partition product is a
*slice* `u ⊗ M` (`u` unary, `M` binary on the other two slots), so partition rank is slice rank.
*Fixed data* `(Z, 𝒬)`: spaces `Z^s ≤ X_s^*` of unary forms and label spaces `𝒬^{st}` of binary
forms; `I(Z, 𝒬) = ∑_s Z^s ⊗ W_{s^c} + ∑ Φ(𝒬^{st} ⊗ X_v^*)`, where `Φ(Q ⊗ m) = Q · m`.
`Y = ker Z` (a product of subspaces).  `𝒬` *has slope `L` on `Y`* if every `t`-dimensional space
of labels of one pair, `t > 0`, contains a label whose form has matrix rank `> L t` on `Y`
(this is `HasSlope` for the pairs: relative rank on a pair modulo unaries is the rank of the
restriction).  The old list is `(Z₀, 𝒬₀)`, of slope `L ≥ L₀` on `Y₀`.  `K` is a subspace of labels
with relative slice rank of `T_h` modulo `I(Z₀, 𝒬₀)` at most `R₀ = ⌊ρ⌋` for all `h ∈ K`.

## Lemma Z (syzygies of a strong list; replaces Theorem 1.4 at `d = 3`)

*Let `𝒬` have slope `L > 2` on `Y`, let `Y' ≤ Y` be a product of subspaces of total codimension
`c`, and let `τ^{12} ∈ 𝒬^{12} ⊗ Y'_3^*`, `τ^{13} ∈ 𝒬^{13} ⊗ Y'_2^*`, `τ^{23} ∈ 𝒬^{23} ⊗ Y'_1^*`
with `Φτ^{12} + Φτ^{13} + Φτ^{23} = 0` on `Y'`.  Then
`rk τ^{12} + rk τ^{13} + rk τ^{23} ≤ 3c / (L - 2)`.*

Proof.  Write `τ^{12} = ∑_{i ≤ μ} Q_i ⊗ m_i`, `τ^{13} = ∑_{i ≤ ν} Q'_i ⊗ n_i`,
`τ^{23} = ∑_{i ≤ λ} Q''_i ⊗ ℓ_i` with independent families.  On
`Y'_1 × (Y'_2 ∩ ker n) × (Y'_3 ∩ ker m)` the first two terms vanish, so `∑ ℓ_i Q''_i = 0` there;
the `ℓ_i` being independent on `Y'_1`, every combination of the `Q''_i` vanishes on
`(Y'_2 ∩ ker n) × (Y'_3 ∩ ker m)` and so has rank `≤ c + μ + ν` on `Y`.  The slope on the
`λ`-dimensional span of the `Q''_i` gives `L λ ≤ c + μ + ν` (`coeff_space_bound`); symmetrically
`L μ ≤ c + λ + ν`, `L ν ≤ c + λ + μ`; add (`syzygy_sum`).  ∎

## Lemma R (restriction to prescribed unary supports)

*Let `𝒬` have slope `L > 2` on `Y`; all tensors are restricted to a product `Y¹ ≤ Y` of
codimension `c₀`.  Let `S ⊆ {1,2,3}` be nonempty, `U^s ≤ (Y¹_s)^*` (`s ∈ S`), `V^t ≤ (Y¹_t)^*`
(`t ∉ S`), all of dimension `≤ R'`, and
`D ∈ (⊗_{s ∈ S} U^s) ⊗ W_{S^c}`, `D = G₀ + E + F`, `G₀ ∈ I(V)`, `E` of slice rank `≤ w`,
`F ∈ Φ(𝒬 ⊗ ·)`.  Then `D = G + E' + F'` with `G ∈ (⊗_{s∈S} U^s) ⊗ I_{S^c}(V)`,
`E'` of slice rank `≤ C (w + (R' + c₀)/L)` (`C` absolute), and `F' ∈ X_s^* ⊗ 𝒬^{S^c}` if
`S = {s}`, `F' = 0` if `|S| ≥ 2`.*

Proof.  Let `e^s` be the unary factors of `E` and `Y' = ∏_s ker(U^s or V^s) ∩ ker e^s`, of
codimension `≤ c₀ + 3R' + w` in `Y`.  On `Y'`, `D, G₀, E` vanish, so `F = Φτ^{12}+Φτ^{13}+Φτ^{23}`
is a syzygy on `Y'`, and by Lemma Z each `τ^{st}` restricted to `Y'_v` has rank
`≤ 3(c₀+3R'+w)/(L-2)`.  Lifting a rank decomposition, `τ^{st} = τ_a + τ_b` with `rk τ_a` at most
that and `τ_b ∈ 𝒬^{st} ⊗ (U^v or V^v) + 𝒬^{st} ⊗ e^v`; `Φτ_a` and the `e^v` part are slices.
So `F^{st} ∈ (slices) + I(V^v)` if `v ∉ S`, and `F^{st} ∈ (slices) + Φ(σ^{st})`,
`σ^{st} ∈ 𝒬^{st} ⊗ U^v`, if `v ∈ S`.  Thus `D = G₁ + E₁ + ∑_{v ∈ S} Φσ^{v^c} `, `G₁ ∈ I(V)`,
`rk E₁ = w₁ ≤ 4w + 3·3(c₀+3R'+w)/(L-2)`.
* `S = {s}`: the only `σ` is on the pair `S^c`; this is `F'`.
* `|S| ≥ 2`: fix `v ∈ S`, the pair `{a, b} = v^c`, and let `e₁` be the unaries of `E₁`.  Restrict
  `σ := σ^{ab}` to `ker e₁^v`: `σ = σ_a + σ_b`, `σ_b ∈ 𝒬^{ab} ⊗ e₁^v` (slices), and
  `σ_a = ∑_{i ≤ ν̄} Q_i ⊗ u_i` with the `u_i ∈ U^v` independent on `ker e₁^v`.  For a coefficient
  vector `γ` choose `x_v ∈ ker e₁^v` with `u_i(x_v) = γ_i`.  On
  `(ker e₁^a ∩ ker V^a) × {x_v} × (ker e₁^b ∩ ker V^b)` the identity reads
  `∑ γ_i Q_i = D(·, x_v, ·) - (the other Φσ's)(·, x_v, ·)`.  Here `D(·,x_v,·)` has a slot in `S`
  with support `U`, so rank `≤ R'`; each other `Φσ^{v'^c}` (`v' ∈ S`, `v' ≠ v`) is
  `∑_{u ∈ U^{v'}} u ⊗ Q_u`, of rank `≤ R'` in the two free slots.  Hence every combination of the
  `Q_i` has rank `≤ 3R' + (c₀ + R' + w₁)` on `Y`, and the slope gives `L ν̄ ≤ c₀ + 4R' + w₁`.
  So `Φσ^{ab}` is a sum of `≤ ν̄ + w₁` slices.
Finally apply to `D = G₁ + E' (+ F')` the projections `π_s : (Y¹_s)^* → U^s`, `s ∈ S`
(identity on `U^s`): `D` is fixed, slices go to slices, `π(G₁) ∈ (⊗_S U^s) ⊗ I_{S^c}(V)`,
and for `S = {s}` `π_s F' ∈ X_s^* ⊗ 𝒬^{S^c}`.  ∎

## The stage (shift removal), for `k = 1, 2, 3`

State before stage `k`: fixed `(Z, 𝒬)` and for every label `h` a *presentation*
`T_h = ∑_{|S| = k} A^S_h + E_h + F_h`, `A^S_h ∈ (⊗_{s∈S} U^{S,s}_h) ⊗ W_{S^c}`,
`dim U^{S,s}_h ≤ R`, `E_h` of slice rank `r_h`, `F_h ∈ I(Z, 𝒬)`, where the presentation of `h` is
a function of `h` and of the labels of the transcript so far (it is defined for every `h ∈ Λ` for
which the construction applies; it applies to every `h ∈ K`).  Put `e = 𝔼_{h∈K} r_h`.  Initially
`k = 1`, `E_h = 0`, `R = R₀`: the presentation is a fixed choice of a relative decomposition.

Fix `S`, a slot `i ∈ S`, and for `k ≥ 2` another slot `i' ∈ S`.
1. *Triangle.*  For `h, a ∈ K` linearity of `T` gives
   `D := A^S_h + A^S_a - A^S_{h+a} = -∑_{S' ≠ S} D^{S'} - E_tri - F_tri`; `D^{S'} ∈ I(V^t)` for a
   slot `t ∈ S' ∖ S`, with `V^t` the sum of the three supports; `rk E_tri ≤ w = r_h+r_a+r_{h+a}`.
   Lemma R on `Y = ker Z`: `D = G + E' + F'`, `rk E' ≤ C(w + (R + c₀)/L)`.
2. *Training* (`training`, `imDim_add`).  With `U_h := U^{S,i}_h` modulo `Z^i`, there are at most
   `⌈1/β⌉` labels of `K` whose supports span `Z'` with
   `𝔼_{h,h'∈K} dim(Ū_h ∩ Ū_{h'}) ≤ β R` (bars: modulo `Z^i + Z'`).  As `(h, h+a)` is uniform on
   `K²`, Markov gives an anchor `a ∈ K` with `𝔼_h dim(Ū_h ∩ Ū_{h+a}) ≤ 3βR` and `r_a ≤ 3e`.
3. *Fixed additions.*  `Z'` in slot `i`; for `k ≥ 2` the support `U^{S,i'}_a` in slot `i'`; for
   `k = 1` the `≤ R` binary forms `M_j` of a decomposition `A^S_a = ∑ u_j ⊗ M_j` (pair `S^c`).
   In all cases `(P ⊗ id) A^S_a` is in the enlarged fixed ideal for every `P` acting on slot `i`.
4. *Shift removal* (`exists_shift_kill`).  Let `P` on `X_i^*/(Z^i+Z')` kill `Ū_{h+a}` and be the
   identity on a complement `C` of `Ū_h ∩ Ū_{h+a}` in `Ū_h`.  Apply `P ⊗ id` to step 1:
   `P A_h + P A_a - 0 = P G + P E' + P F'`.  `P F'` is in the fixed ideal (`F'` has its fixed
   factor off slot `i`), `P E'` has slice rank `≤ rk E'`, and
   `A_h - P A_h ∈ (1-P)(Ū_h ∩ Ū_{h+a}) ⊗ W` has slice rank `≤ dim(Ū_h ∩ Ū_{h+a})`.  Hence
   `A^S_h = P G + (slices: C(w + (R+c₀)/L) + dim(Ū_h ∩ Ū_{h+a})) + (enlarged fixed ideal)`,
   and `P G ∈ ∑_{t ∉ S} (⊗_{s ∈ S} U'^s) ⊗ V^t ⊗ W`, supports of dimension `≤ 3R·(number of S')`:
   components of the types `S ∪ {t}`.  For `k = 3` there is no `t`: `P G = 0`.
Doing this for all `S` of size `k` on the same pre-stage table and uniting the fixed lists gives
the state for `k + 1` with `R_{k+1} ≤ 18 R_k`, fixed additions `≤ 3(⌈1/β⌉ + 2) R_k`, and
`e_{k+1} ≤ e_k + 3 (5C e_k + C (R_k + c₀)/L + 3 β R_k)`.     (H)
The new presentation of `h` depends only on `h`, the anchors and the old table, so it is decodable.

## Regularization (after stage 1 only; the one place new binary factors exist)

Stage 1 uses `𝒬₀` (slope `L` on `Y₀`, `c₀ = 0`).  After it the fixed binaries are `𝒬₀ ⊕ 𝒞`,
`dim 𝒞 ≤ 3R₀`.  While some `t`-dimensional label space (`t > 0`) has all ranks `≤ L* t` on `ker Z`,
add `≤ 3 L* t` unaries killing it (`matrix_space_vanishes_on_restrictions`) and pass to a
complement of labels.  The ideal only grows, and the result has slope `L*` on the final `ker Z`.
If `t_tot` directions were dropped in all, the dropped old labels of a pair form a space of
dimension `t_I,0` with `∑_I t_I,0 ≥ t_tot - dim 𝒞`, all vanishing on the final `ker Z`, so by the
old slope `L t_I,0 ≤ c₁ + 3 L* t_tot` (`c₁` = unaries added in stage 1); for `L ≥ 18 L*` this gives
`t_tot ≤ 6c₁/L + 2 dim 𝒞 = O(R₀)`.  Stages 2, 3 use the regularized `𝒬` with slope `L*` and
`c₀ = O_β(R₀)` (the unaries of stage 2).  No strength of the output list is needed.

## Conclusion

After stage 3, `T_h = E_h + F_h` with `F_h ∈ I(Z_fin, 𝒬_reg) ⊆` the ideal of the old list followed
by a basis of `Z_fin / Z₀` and of `𝒞`: `O_{β,L*}(R₀)` new factors, decoded from `≤ 9(⌈1/β⌉+1)`
labels of `K`.  By (H), `𝔼_{h ∈ K} r_h ≤ C' (β + 1/L + (1 + 1/β)/L*) R₀`; choose `β`, then `L*`,
then `L₀ ≥ 18 L*` so that this is `≤ R₀/4`.  This is `RawHalvingMean p 3 L₀ C₀ N`.  ∎
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open RestrictedKAP.PIT RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw Module

/-! ### Lemma Z -/

section LemmaZ

variable {F : Type*} [Field F] {A B C : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B]
  [Module F B] [AddCommGroup C] [Module F C] [FiniteDimensional F A] [FiniteDimensional F B]

/-- A bilinear form vanishing on `Y_A × Y_B` has rank at most `codim Y_A + codim Y_B`. -/
theorem finrank_range_add_le_of_vanish (β : A →ₗ[F] B →ₗ[F] F) (YA : Submodule F A)
    (YB : Submodule F B) (h : ∀ a ∈ YA, ∀ b ∈ YB, β a b = 0) :
    finrank F (LinearMap.range β) + finrank F YA + finrank F YB ≤ finrank F A + finrank F B := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl YA
  have h1 : LinearMap.range β = YA.map β ⊔ D.map β := by
    rw [← Submodule.map_sup, hD.sup_eq_top, Submodule.map_top]
  have h2 : YA.map β ≤ YB.dualAnnihilator := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun b hb => h a ha b hb
  have h3 : finrank F ↥(YA.map β) ≤ finrank F ↥YB.dualAnnihilator := Submodule.finrank_mono h2
  have h4 : finrank F ↥YB + finrank F ↥YB.dualAnnihilator = finrank F B :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq YB
  have h5 := Submodule.finrank_add_eq_of_isCompl hD
  have h6 := Submodule.finrank_add_le_finrank_add_finrank (YA.map β) (D.map β)
  have h7 := Submodule.finrank_map_le β D
  rw [h1]
  omega

/-- **Lemma Z, one pair.**  Let the binary forms `Q j` have slope `L`.  If the coefficient map
`ℓ` of a relation makes `∑_j ℓ(x)_j Q_j` vanish on `Y_A × Y_B` for every `x ∈ Y_C`, then the
coefficient space `ℓ(Y_C)` has dimension `≤ (codim Y_A + codim Y_B) / L`. -/
theorem coeff_space_bound {m : ℕ} (Q : Fin m → A →ₗ[F] B →ₗ[F] F) (L : ℝ)
    (hslope : ∀ W : Submodule F (Fin m → F), 0 < finrank F W →
      ∃ c ∈ W, L * finrank F W < finrank F (LinearMap.range (∑ j, c j • Q j)))
    (ℓ : C →ₗ[F] (Fin m → F)) (YC : Submodule F C) (YA : Submodule F A) (YB : Submodule F B)
    (h : ∀ x ∈ YC, ∀ a ∈ YA, ∀ b ∈ YB, ∑ j, ℓ x j * Q j a b = 0) :
    L * finrank F (YC.map ℓ) + finrank F YA + finrank F YB ≤ finrank F A + finrank F B := by
  rcases Nat.eq_zero_or_pos (finrank F (YC.map ℓ)) with h0 | hpos
  · rw [h0]
    have h1 : (finrank F YA : ℝ) ≤ finrank F A := by exact_mod_cast Submodule.finrank_le YA
    have h2 : (finrank F YB : ℝ) ≤ finrank F B := by exact_mod_cast Submodule.finrank_le YB
    simp only [Nat.cast_zero, mul_zero, zero_add]
    linarith
  · obtain ⟨c, ⟨x, hx, rfl⟩, hc⟩ := hslope _ hpos
    have h1 := finrank_range_add_le_of_vanish (∑ j, ℓ x j • Q j) YA YB (fun a ha b hb => by
      simpa [LinearMap.sum_apply, LinearMap.smul_apply] using h x hx a ha b hb)
    have h2 : (finrank F (LinearMap.range (∑ j, ℓ x j • Q j)) : ℝ) + finrank F YA + finrank F YB ≤
        finrank F A + finrank F B := by exact_mod_cast h1
    linarith

/-- **Lemma Z, the summation.** -/
theorem syzygy_sum {L c lam mu nu : ℝ} (h1 : L * lam ≤ c + mu + nu) (h2 : L * mu ≤ c + lam + nu)
    (h3 : L * nu ≤ c + lam + mu) : (L - 2) * (lam + mu + nu) ≤ 3 * c := by
  linarith

end LemmaZ

/-! ### Training and shift removal -/

section Training

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The dimension of the image of `U` modulo `Z`. -/
def imDim (U Z : Submodule F V) : ℕ := finrank F ↥(U ⊔ Z) - finrank F Z

/-- Adjoining `U'` to the training span lowers the image dimension of `U` by the dimension of the
intersection of the images of `U` and `U'` modulo `Z`. -/
theorem imDim_add (U U' Z : Submodule F V) :
    imDim U Z + finrank F Z =
      imDim U (Z ⊔ U') + finrank F ↥((U ⊔ Z) ⊓ (U' ⊔ Z)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ Z) (U' ⊔ Z)
  have e : (U ⊔ Z) ⊔ (U' ⊔ Z) = U ⊔ (Z ⊔ U') := by
    rw [sup_comm U' Z, ← sup_assoc, sup_assoc U Z Z, sup_idem, sup_assoc]
  have e' : U' ⊔ Z = Z ⊔ U' := sup_comm _ _
  rw [e, e'] at h1
  have h2 : finrank F Z ≤ finrank F ↥(U ⊔ Z) := Submodule.finrank_mono le_sup_right
  have h3 : finrank F ↥(Z ⊔ U') ≤ finrank F ↥(U ⊔ (Z ⊔ U')) := Submodule.finrank_mono le_sup_right
  unfold imDim
  rw [e']
  omega

theorem imDim_bot_le (U : Submodule F V) : imDim U ⊥ ≤ finrank F U := by
  unfold imDim
  rw [sup_bot_eq]
  omega

/-- **Training** ([PIT26, §4.3], plain form used at `d = 3`): for supports `U i` of dimension
`≤ R` there is a training span `Z`, generated by at most `⌈1/β⌉` of them, modulo which adjoining
a second sample lowers the image of a first sample by at most `β R` in the mean. -/
theorem training {ι : Type*} [Fintype ι] [DecidableEq ι] (U : ι → Submodule F V) (R : ℕ)
    (hR : ∀ i, finrank F (U i) ≤ R) (β : ℝ) (hβ : 0 < β) :
    ∃ s : Finset ι, s.card ≤ ⌈1 / β⌉₊ ∧
      ∑ i, ∑ j, ((imDim (U i) (⨆ k ∈ s, U k) : ℝ) - imDim (U i) ((⨆ k ∈ s, U k) ⊔ U j)) ≤
        β * R * (Fintype.card ι : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : ∀ n : ℕ, ∀ s : Finset ι,
      ∑ i, (imDim (U i) (⨆ k ∈ s, U k) : ℝ) ≤ n * (β * R * N) →
      ∃ s' : Finset ι, s'.card ≤ s.card + n ∧
        ∑ i, ∑ j, ((imDim (U i) (⨆ k ∈ s', U k) : ℝ) - imDim (U i) ((⨆ k ∈ s', U k) ⊔ U j)) ≤
          β * R * N ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine ⟨s, le_rfl, ?_⟩
      have h0 : ∀ i, (imDim (U i) (⨆ k ∈ s, U k) : ℝ) = 0 := by
        have hs' : ∑ i, (imDim (U i) (⨆ k ∈ s, U k) : ℝ) ≤ 0 := by simpa using hs
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.cast_nonneg _)).1
          (le_antisymm hs' (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _))
        exact fun i => this i (Finset.mem_univ i)
      have : ∑ i, ∑ j, ((imDim (U i) (⨆ k ∈ s, U k) : ℝ) -
          imDim (U i) ((⨆ k ∈ s, U k) ⊔ U j)) ≤ 0 :=
        Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => by
          rw [h0 i]
          have : (0 : ℝ) ≤ imDim (U i) ((⨆ k ∈ s, U k) ⊔ U j) := Nat.cast_nonneg _
          linarith
      have h2 : 0 ≤ β * R * N ^ 2 := by positivity
      linarith
    | succ n ih =>
      intro s hs
      by_cases hgood : ∑ i, ∑ j, ((imDim (U i) (⨆ k ∈ s, U k) : ℝ) -
          imDim (U i) ((⨆ k ∈ s, U k) ⊔ U j)) ≤ β * R * N ^ 2
      · exact ⟨s, by omega, hgood⟩
      · obtain ⟨j, hj⟩ : ∃ j, β * R * N < ∑ i, ((imDim (U i) (⨆ k ∈ s, U k) : ℝ) -
            imDim (U i) ((⨆ k ∈ s, U k) ⊔ U j)) := by
          by_contra hno
          push Not at hno
          apply hgood
          rw [Finset.sum_comm]
          calc ∑ j, ∑ i, ((imDim (U i) (⨆ k ∈ s, U k) : ℝ) -
                imDim (U i) ((⨆ k ∈ s, U k) ⊔ U j))
              ≤ ∑ _j : ι, β * R * N := Finset.sum_le_sum fun j _ => hno j
            _ = β * R * N ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
              ring
        rw [Finset.sum_sub_distrib] at hj
        have e : (⨆ k ∈ insert j s, U k) = (⨆ k ∈ s, U k) ⊔ U j := by
          rw [Finset.iSup_insert, sup_comm]
        obtain ⟨s', hc, hs'⟩ := ih (insert j s) (by
          rw [e]
          push_cast at hs
          linarith)
        refine ⟨s', ?_, hs'⟩
        have := Finset.card_insert_le j s
        omega
  obtain ⟨s', hc, hs'⟩ := key ⌈1 / β⌉₊ ∅ (by
    have h1 : ∑ i, (imDim (U i) (⨆ k ∈ (∅ : Finset ι), U k) : ℝ) ≤ ∑ _i : ι, (R : ℝ) :=
      Finset.sum_le_sum fun i _ => by
        have h := (imDim_bot_le (U i)).trans (hR i)
        simp only [Finset.notMem_empty, iSup_false, iSup_bot]
        exact_mod_cast h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at h1
    have h2 : 1 / β ≤ (⌈1 / β⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : 1 ≤ (⌈1 / β⌉₊ : ℝ) * β := by
      rw [div_le_iff₀ hβ] at h2
      exact h2
    have h4 : 0 ≤ (R : ℝ) * N := mul_nonneg hR0 hN0
    nlinarith)
  exact ⟨s', by simpa using hc, hs'⟩

/-- **Shift removal**: a linear map killing the shifted support `W` and fixing a complement `C` of
`U ⊓ W` in the current support `U`. -/
theorem exists_shift_kill (U W : Submodule F V) :
    ∃ (P : V →ₗ[F] V) (C : Submodule F V), C ≤ U ∧ C ⊔ (U ⊓ W) = U ∧
      finrank F C + finrank F ↥(U ⊓ W) = finrank F U ∧ (∀ w ∈ W, P w = 0) ∧ ∀ c ∈ C, P c = c := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (U ⊓ W)
  set C : Submodule F V := C₀ ⊓ U with hC
  have hsup : C ⊔ (U ⊓ W) = U := by
    rw [hC, sup_comm, ← sup_inf_assoc_of_le C₀ (inf_le_left : U ⊓ W ≤ U), hC₀.sup_eq_top,
      top_inf_eq]
  have hinf : C ⊓ (U ⊓ W) = ⊥ := by
    rw [hC, inf_assoc, inf_comm U (U ⊓ W), inf_assoc, inf_comm W U, ← inf_assoc U U, inf_idem,
      inf_comm C₀, hC₀.inf_eq_bot]
  have hdisj : Disjoint C W := by
    rw [disjoint_iff, eq_bot_iff, ← hinf]
    exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  obtain ⟨C', hCC', hcompl⟩ := hdisj.exists_isCompl
  refine ⟨C'.subtype ∘ₗ Submodule.projectionOnto C' W hcompl, C, inf_le_right, hsup, ?_,
    fun w hw => ?_, fun c hc => ?_⟩
  · have := Submodule.finrank_sup_add_finrank_inf_eq C (U ⊓ W)
    rw [hsup, hinf, finrank_bot] at this
    omega
  · have : Submodule.projectionOnto C' W hcompl w = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hcompl).2 hw
    simp [this]
  · have := Submodule.projectionOnto_apply_left hcompl ⟨c, hCC' hc⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
    exact congrArg Subtype.val this

end Training

/-! ### The remaining statement and its consequences -/

/-- **The remaining statement at arity three** (proved on paper in the docstring of this file):
the mean form of the raw halving. -/
def MeanStmt (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean p 3 L₀ C₀ N

theorem rawStmt_three_of_mean {p : ℕ} [Fact p.Prime] (h : MeanStmt p) : RawStmt p 3 := by
  obtain ⟨L₀, C₀, N, hC₀, hN, hm⟩ := h
  exact ⟨L₀, C₀, N, hC₀, hN, rawHalving_of_mean hm⟩

/-- `Ran_3` and the ledger-form relative capture at arity three from the mean halving. -/
theorem combined_three_of_mean (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (h : MeanStmt p) :
    Combined p 3 :=
  combined_three_of_raw p hp (rawStmt_three_of_mean h)

end RestrictedKAP.PIT.RanSteps.Three
