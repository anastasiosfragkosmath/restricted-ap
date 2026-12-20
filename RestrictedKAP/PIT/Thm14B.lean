module

public import RestrictedKAP.PIT.Thm14BKoszul

/-!
# (B2), (B3) at arity four: statements, status, and the plan of the stages at `d = 4`

## What is proved (no `sorry`; axioms `propext, Classical.choice, Quot.sound`)

Language (`Thm14BDefs`): `Bil F A B` (bilinear forms on two slots), `Ten F C P A B` (coefficient
tensors: bilinear maps of the slots `C, P` into the forms on `A, B`), boxes `Box4`, `cd4`,
strict common-box slope `SlopeS` (implied by the element-wise slope of [PIT26]:
`slopeS_of_elem`), slope modulo vanishing forms `Slope`.

* `Setup` (`Thm14BRound`): boxes `X ≤ Y`, six spaces `𝒬^{st}` of strict slope `L` on `Y`, and
  the two sides of `w = |E₂| + |E₃| + |E₄|` binary-binary error products.
  `Setup.IsSyz`: `∑_t (Φτ^{1t} + Φσ^{uv}) = ∑_e A_e B_e` on `X`.
  `Pres 𝒬 𝒬' X_C X_P τ n`: `τ + Kz ∈ D` on a sub-box `B_C × B_P`, `Kz ∈ 𝒬 ⊗ 𝒬'` (Koszul),
  `D ≤ 𝒬`, `dim D + codim B ≤ n`.
* **(B2)**: `B2Stmt F L₀ C₂` (`Thm14BSym`) and `b2_four : 3 ≤ |F| → B2Stmt F 11808 72216`:
  each of the six coefficient tensors of a syzygy has a presentation of cost `n`,
  `L n ≤ C₂ (L w + c)`, `c = cd4 Y X`.  (`b2_slot1`: the pairs through slot `1`, by the minimality
  bootstrap; the other pairs by relabelling, `Setup.swap12`, `Setup.swap1324`.)
* **(B3)**: `B3Stmt F L₁ C₃` (`Thm14BThree`), `b3_of_b2`, `b3_four : B3Stmt F 866602 1733194`:
  for ternary label spaces of slope `L` for the relative slice rank (`SlopeT`, element-wise),
  the ranks on `X` of the ternary coefficients `θ_v : X_v → 𝒯_v` of a syzygy add up to
  `λ`, `L λ ≤ C₃ (L w + c)`.
* **Koszul parts** (`Thm14BKoszul.koszul_rank`): if `∑_cuts K^{1t|uv} = ∑_e A_e B_e` on `X` with
  `K^{1t|uv} ∈ 𝒬^{1t} ⊗ 𝒬^{uv}`, every `K^{1t|uv}` has rank `r`, `L r ≤ 12 L w + 4c`.

Unary factors of the error and unary generators are handled by the box `X` (restrict to their
kernels; `pres_of_subbox` lifts a presentation, adding the codimension to the cost).

## The paper proof of (B2) (docstring of `Thm14.lean`): result of the re-check

No error was found in Steps 0-5.  The formal proof follows them with these changes.

* Step 0 (`regularize6`, `reg_abstract`): the slope used on the regularized box is the
  *common-box slope modulo vanishing forms* (`Slope`): a failing space is killed on a sub-box of
  codimension `< L* t` by definition, so the matrix-space lemma is not needed there (factor `1`
  instead of `3`); it is needed only in `slope_small` (Step 4) and `pencil_capture`.
* Steps 1-3 (`scalar_exact`, `ext_decomp`, `core_small`): the error products are moved into the
  marked tensors (`efree τ = τ - ∑ B_e ⊗ A_e`, valued in `𝒬^{1t} + span A_e`), so the *marked*
  spaces `𝒬^{1t} + span A_e` are regularized too (the paper regularizes `𝒬^{1t}` only and treats
  `A_e B_e(·, y')` as slices); the cut defects then vanish identically on `K`, and Step 3 gives
  rank `≤ 12 (α + w) + 20 (ζ + w)` at *every* point of `X_u × X_v` (no boxes `X^E`).
* Step 4 (`cut_endgame`): as in the paper (`endgame`, `pencil_capture`); cost
  `L m ≤ L (4w + 3ζ) + 3 (c_K + 3ρ)`.
* Step 5 (`round`, `b2_slot1`): minimality is used on the total cost of presentations *modulo
  Koszul terms*; a round is applied to the syzygy shifted by the Koszul terms
  (`τ + Kz`, `σ - tr Kz`).  One round: `L m ≤ 4012 L w + 1968 (c + v)`; `L ≥ 11808` closes.

(B3): the argument of `RanCross.lean` (item 1) is correct, with one precision: the sub-box on
which `θ₁(x₁)` is in the lower ideal depends on `x₁` (kernels of `D_t(x₁, ·)` and `A_e(x₁, ·)`), so
the ternary slope has to be the element-wise one (`SlopeT`), which is the slope of [PIT26].

## Plan of the stages at `d = 4` (towards `Cross.MeanStmtFour p`); NOT carried out

Target: `Raw.RawHalvingMean p 4 L₀ C₀ N`.  Model: `RanThree2*.lean` (`abs_core` and the
translation layer).  The plan below is a plan, not a proof: (S1), (S3), (S5), (S6) are the
arity-four analogues of proved arity-three statements; (S2) is derived on paper from the
theorems above; (S4) has no arity-three analogue and was not checked beyond [PIT26, §4.1].

Dual data.  Fixed list: a box `Y` (kernels of the fixed unaries), `𝒬^{st}` (six), `𝒯_v`
(four), `I = ∑ Φ(𝒬^{st} ⊗ W_{uv}) + ∑ Φ(𝒯_v ⊗ X_v^*)`.  A *table* gives for every label `h` a
sub-box `N_h ≤ Y`, error products `A_e B_e` (`m_h` of them, binary-binary) and coefficients with
`T_h = (element of I) + ∑_e A_e B_e` on `N_h`; the relative rank is `≤ cd Y N_h + m_h`.  Unlike
`d = 3`, a product need not be a slice: the types of moving supports are the unary types
`S ⊆ [4]` (supports `U^{S,s}_h ≤ X_s^*`) and the three balanced cuts (supports
`𝒜_h ≤ W_{st}`, `ℬ_h ≤ W_{uv}`, i.e. flattening rank `≤ R` on the cut).

* **(S1) Translation in** (as `RanThree2In`, `RanThree2Slope`, `RanThree2Tab`): `StrongList p L`
  at `d = 4` gives a `Setup` (with `SlopeS`, from `HasSlope` on pairs) and `SlopeT` on the four
  triples (from `HasSlope` on triples and `ideal_of_box` on a triple); `RelRankLE ⌊ρ⌋` gives the
  initial table.
* **(S2) Bounded presentation** (replaces "the full-arity presentation at the end of §3.3").
  If `F = ∑ Φτ^{st} + ∑ Φθ_v` equals `∑_{e ≤ w} A_e B_e` on `X`, then on a sub-box `X' ≤ X` of
  codimension `≤ n`, `F = ∑ Φτ'^{st} + ∑ Φθ_v` with `τ'^{st} ∈ D^{st} ⊗ W_{uv}`, `dim D^{st} ≤ n`,
  `dim θ_v(X'_v) ≤ n`, `L n ≤ C (L w + c)`: `F` is a sum of `O(n)` products with one factor a fixed
  generator, up to `n` slices.  Derivation (paper only): `X'` = kernels of `θ_v` (`b3_four`)
  and the boxes of the six presentations (`b2_four`); `τ' = τ + Kz`; the sum of the Koszul terms
  over the three cuts equals `∑ Φτ' - F`, a sum of `O(n + w)` binary-binary products on `X'`, so
  each has rank `O(n + w)` (`koszul_rank`).
* **(S3) Lemma R at arity four** (as `RanThree.lean`, Lemma R): for `D` with unary supports on
  `S ≠ ∅`, `D = G₀ + E + F` (`G₀` in the ideal of moving unary supports, `E` of partition rank
  `w`, `F ∈ I`): on the kernel box `D, G₀` and the slices of `E` vanish, `F` is a syzygy with the
  binary-binary products of `E` as error, and (S2) gives `D = G + E' + F'`, `rk E' ≤
  C (w + (R' + c₀)/L)`, `F'` with its fixed factor off the slots of `S` (for `|S| ≥ 2` the terms
  `σ ∈ 𝒬^{st} ⊗ U ⊗ X^*`, `𝒯_v ⊗ U^v` are removed with the slopes, as at `d = 3`).
  Here it is essential that `D`, `G₀` cost `c/L` and not `w`.
* **(S4) Balanced cuts** ([PIT26, §4.1], "bounded-plane argument").  For a cut `st|uv` and the
  cut components `B_h` of a canonical table: by (S2) the triangle `B_h + B_a - B_{h+a}` is, modulo
  `𝒬^{st} ⊗ W_{uv} + W_{st} ⊗ 𝒬^{uv}`, of flattening rank `O(R)` on the cut and a sum of `O(R)`
  products on other cuts, hence vanishes on a box of codimension `O(R)` (`crossing_four_box`).
  The compression of [PIT26] (anchors on planes `⟨a, h⟩`, generic rank) should then give
  `O_ε(R)` fixed binary factors on each side, moving unary deletions `O_ε(R)` and residual error
  `ε R` on average.  Open points: the supports are binary, so they cannot be killed on a box, and
  the cost of a triangle enters as `w = O(R)` and not as `c/L`; the gain has to come from the
  compression (factor `p / (2(p-1))` per round), which is not formalized anywhere in this
  project.
* **(S5) Unary stages `k = 1, …, 4`** (as `RanThree2One`, `RanThree2Stage`, `RanThree2Abs`):
  triangle, (S3), training (`Three.training`), shift removal (`exists_shift_kill`).  Stage 1
  creates new *ternary* fixed factors (the forms `M_j` of the anchors); regularizing them needs
  the relative capture at arity three (`Raw.LCapStmt p 3`, proved) and creates new binary and
  unary factors; the binary lists are then regularized as in `regularize6`.  The count of lost
  old directions uses the old slopes as in Step 0 of (B2).
* **(S6) Translation out** (as `RanThree2Out`, `RanThree2`): decoded new factors, `ProperFactors`,
  relative ranks, the transcript `(Fin N → Λ) × Fin N` and the constants.

## Exact remaining statement

`RestrictedKAP.PIT.RanSteps.Cross.MeanStmtFour p` for primes `p ≥ 5` (needed for `p ≥ 8` only),
i.e. `∃ L₀ C₀ N, 0 < C₀ ∧ N ≤ C₀ ∧ Raw.RawHalvingMean p 4 L₀ C₀ N`.  Proved implications:
`MeanStmtFour p ⟹ Raw.Combined p 4 ⟹ RanUpTo p 4 ⟹` Theorem 1.2 for `k ≤ 8`
(`RanCrossEight.main_bounds_eight_of_mean`).  (B2), (B3) and the Koszul bound are no longer
hypotheses: they are `b2_four`, `b3_four`, `koszul_rank`.
-/
