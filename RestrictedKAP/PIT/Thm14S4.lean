module

public import RestrictedKAP.PIT.Thm14S2
public import RestrictedKAP.PIT.Thm14S4Compress

/-!
# Arity four, stages (S2) and (S4): what is proved, the paper proof of (S4), what remains

This file contains no declarations; it records the state of the plan (S1)-(S6) of `Thm14B.lean`
towards `RanSteps.Cross.MeanStmtFour p` (which is **not** proved).

## Proved in Lean (no `sorry`; axioms `propext, Classical.choice, Quot.sound`)

* **(S2)** `Thm14.bounded_presentation`, `bounded_presentation_sum` (`Thm14S2.lean`): a syzygy
  `∑ Φτ^{st} + ∑ Φθ_v = ∑_{e ≤ w} A_e B_e` on a box `X` (codimension `c` in `Y`) is, on a sub-box
  `M` of codimension `≤ n`, equal modulo Koszul syzygies to a presentation with `θ = 0` and
  `τ'^{st}` valued in spaces `D^{st} ≤ 𝒬^{st}` of dimension `≤ n`, `L n ≤ C (L w + c)`,
  `C = 36923523516958`, `L ≥ 866602`, every finite field with `≥ 3` elements.
* **(S4), linear algebra** `Thm14.S4.pencil_bound` (`Thm14S4Pencil.lean`): if `s A + B` has rank
  `≤ r` for all `s ∈ 𝔽_q`, then `B` has rank `≤ r - (1 - 1/q) rk A` on the kernels of `A`.
  Also `rkOn_le_of_decomp`, `exists_decomp` (rank `↔` sums of products).
* **(S4), compression** `Thm14.S4.round`, `compression`, `compression_decomp`
  (`Thm14S4Compress.lean`): the bounded-plane compression in an abstract form (tables of bilinear
  forms, boxes with costs, triangles exact on boxes of cost `≤ t`): after `n` anchors the robust
  rank is `≤ (p/(2p-1))^n R` at budget `O_{p,n}(t)`.

## (S4): the pen-and-paper proof (complete; the abstract part is the Lean proof above)

Fixed data as in `Thm14B.lean`: box `Y`, six `𝒬^{st}` (strict slope `L` on `Y`), four `𝒯_v`
(`SlopeT`), old ideal `I`.  Canonical table: for every label `h` with relative rank `≤ R` a fixed
decomposition `T_h = F_h + (slices) + ∑_γ C^γ_h`, `F_h ∈ I`, with at most `R` products in all;
`C^γ_h = ∑_{i ≤ R} A_i ⊗ B_i` is the component on the balanced cut `γ = st|uv`
(`A_i ∈ W_{st}`, `B_i ∈ W_{uv}`).  Fix `γ = 12|34`.

1. *Triangle.*  Let `h, a, h + a ∈ K`.  As `T` is additive,
   `-(F_h + F_a - F_{h+a}) = (≤ 3R slices) + ∑_γ δC^γ`, `δC^γ = C^γ_h + C^γ_a - C^γ_{h+a}`.
   Let `X ≤ Y` be the kernel box of the unary factors of the slices (`c ≤ 3R`).  On `X` this is a
   syzygy with remainder (`Setup.IsSyzR`) with `w ≤ 3R` error products.  By
   `bounded_presentation_sum` there are `M ≤ X` of codimension `≤ n = O(R)` and `τ'^{st}` with
   values in `D^{st} ≤ 𝒬^{st}`, `dim D^{st} ≤ n`, with `∑_γ δC^γ = ∑ Φτ'^{st}` on `M`.  Hence on `M`
   `α := δC^{12|34} - Φτ'^{12} - Φτ'^{34} = (Φτ'^{13} + Φτ'^{24} + Φτ'^{14} + Φτ'^{23}) -
   δC^{13|24} - δC^{14|23}`.
   The left side has flattening rank `≤ 3R + 2n` on `12|34`; the right side is a sum of
   `≤ 3R + 4n` products on the other two cuts.  By the crossing lemma (`crossing_four_box`, applied
   to the spaces `M_i`) `α` vanishes on a box `N ≤ M`, every side of codimension `O(1 + R)`.
   So on `N`: `δC^{12|34} = Φτ'^{12} + Φτ'^{34} ∈ 𝒬^{12} ⊗ W_{34} + W_{12} ⊗ 𝒬^{34}`.
2. *Dictionary.*  `P = X_1 ⊗ X_2`, `Q = X_3 ⊗ X_4`; a 4-linear form is a bilinear form on
   `P × Q`; `PB N = N_1 ⊗ N_2`, `QB N = N_3 ⊗ N_4`, `cost N = codim(N ≤ Y)`;
   `P₀ = ann 𝒬^{12}`, `Q₀ = ann 𝒬^{34}`; `Pa a = ann(span A_i)`, `Qa a = ann(span B_i)` for the
   decomposition of `C_a`.  Step 1 is the hypothesis `htri` (`t = O(1 + R)`), and
   `G_a(x, ·) = 0` for `x ∈ Pa a` is `hsupP`.  For subspaces `P' ≤ P`, `Q' ≤ Q`, "rank `≤ s` on
   `(PB N ∩ P') × (QB N ∩ Q')`" means (`exists_decomp`; a form vanishing on `P'' × Q''` lies in
   `ann P'' ⊗ Q^* + P^* ⊗ ann Q''`, and `ann(PB N ∩ ann 𝒟) = 𝒟 + (forms vanishing on N_1 × N_2)`):
   `C = ∑_{i ≤ s} A_i ⊗ B_i + (element of 𝒟_I ⊗ W_{34} + W_{12} ⊗ 𝒟_J) + (form vanishing on N)`.
3. *Compression* (`compression_decomp`).  After `n` anchors `a_1, …, a_n ∈ K`, with
   `𝒟_I = 𝒬^{12} + ∑_j span A(a_j)`, `𝒟_J = 𝒬^{34} + ∑_j span B(a_j)` (at most `2nR` new fixed
   binary forms), every `h ∈ K` has a box `N_h` of codimension `≤ budget p t n = O_{p,n}(1 + R)`
   with `C_h = (≤ (p/(2p-1))^n R products) + (𝒟_I ⊗ W_{34} + W_{12} ⊗ 𝒟_J) + (form vanishing on
   N_h)`; a form vanishing on `N_h` is in the ideal of the `≤ budget` unaries cutting `N_h`
   (`Cross.ideal_of_box`).  Doing this for the three cuts on the same canonical table:
   `T_h = (fixed ideal: old lists and ≤ 6nR new binary forms)
        + (ideal of moving unary supports of dimension O_{p,n}(1 + R))
        + (error: ≤ 3 (p/(2p-1))^n R binary-binary products)`,
   which is the input state of the unary stages (S5); the transcript is the `3n` anchors.

Remarks.  (a) Unlike the sketch of [PIT26, §4.1] no generic rank over a function field is used:
only the `p` affine points of the pencil (`pencil_bound`), which gives the factor `p/(2p - 1)`
per round instead of `p/(2(p - 1))`.  (b) The "open points" of the plan in `Thm14B.lean` are not
obstructions: the compression needs no smallness of the triangle cost (`t = O(R)` only enters the
budget of moving unary deletions), and binary supports are never killed on a box: they are
adjoined as fixed factors (anchors).  (c) The argument is deterministic (no averaging over `K`).

## Not done

* (S1), (S6): translation between `StrongList`/`RelRankLE`/`RawHalvingMean` and the dual
  language at arity four (as `RanThree2In`, `RanThree2Slope`, `RanThree2Tab`, `RanThree2Out`).
* The instantiation of step 1-2 above in Lean (tensor-product dictionary and the call of
  `crossing_four_box`); the regularization of the new binary fixed factors (`regularize6`).
* (S3) Lemma R at arity four and (S5) the unary stages.  Checked on paper only as follows, *not*
  to the standard of a proof.  In Lemma R, lifting the output of (S2) from the kernel box gives
  `D = G₁ + E₁ + ∑_{v ∈ S} (terms U^v ⊗ 𝒯_v and U^u ⊗ Φ(𝒬^{st} ⊗ X_v^*), u ∈ S)`.  The terms whose
  fixed factor is off the slots of `S` are harmless.  For the others (`|S| ≥ 2`) fix `x_v`,
  `v ∈ S`: the ternary coefficients are then in the lower ideal up to `O(R')` slices, so `SlopeT`
  bounds their rank by `O((R' + c₀ + w)/L)`; the remaining binary coefficients form a syzygy on
  the triple `v^c` with `O(R')` slices, Lemma Z (`syz3` with the strict slope) bounds the rank of
  each coefficient map by `O((R' + c₀ + w)/L)` for each `x_v`, and the matrix-space lemma
  (`pencil_capture`, as in `koszul_core`) turns "each slice has small rank" into a small number of
  partition products.  At `d = 3` this two-level step does not exist.  Stage 1 creates new
  *ternary* fixed factors (the forms `M_j` of the anchors; they cannot be replaced by unary
  factors in the same slot, because the training bound `𝔼 dim(Ū_h ∩ Ū_{h+a})` is not stable
  under the quotient by the anchor's own support), and their regularization needs the relative
  capture at arity three (`Raw.LCapStmt p 3`, proved) in ledger form.

## Exact remaining statement

`RestrictedKAP.PIT.RanSteps.Cross.MeanStmtFour p` (for primes `p ≥ 8`), i.e.
`∃ L₀ C₀ N, 0 < C₀ ∧ N ≤ C₀ ∧ Raw.RawHalvingMean p 4 L₀ C₀ N`.
-/
