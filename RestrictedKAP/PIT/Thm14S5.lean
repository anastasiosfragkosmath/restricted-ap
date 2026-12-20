module

public import RestrictedKAP.PIT.Thm14S16Main
public import RestrictedKAP.PIT.Thm14S4TMain
public import RestrictedKAP.PIT.Thm14S3Two

/-!
# (S5) at arity four: the unary stages.  Pen-and-paper proof, and the generic lemmas

Stage (S5) of the plan of `Thm14B.lean` towards `RanSteps.Cross.MeanStmtFour p`, together with
the glue around it.  This file contains

* the complete pen-and-paper proof of `Stage4` (in the variant `StageS`, see §0 and §7), written
  before any formalization, in the dual language of `Thm14S3.lean` / `RanThree2Stage.lean`;
* the generic lemmas of that proof which do not depend on the tensor language: the box-lifting
  lemma `exists_lift` / `exists_lift4` (item (b) of the task), the dual shift identity
  `shift_core` (valid for every number of slots and every monotone pattern family), and the
  combinatorics of the pattern families (`Fam.*`).

Further files: `Thm14S5Stage.lean` (`StageS`, `meanStmtFour_of_stageS`, `regOK_four`),
`Thm14S5Row.lean`, `Thm14S5Shift.lean`, `Thm14S5Shift2.lean`, `Thm14S5Shift1.lean` (the tensor
consumption of Lemma R in a shift, types 3, 2, 1, at the slot `1`).  What is *not* formalized is
listed in §8; nothing is assumed silently.

## 0. Summary of the changes with respect to the plan

1. **Ternary regularization.**  The plan asked for a regularization of the ternary spaces in
   tensor form (`SlopeT` relative to the enlarged binary lists) with `LCapStmt p 3`.  This is
   not needed in that form: the project already contains the *list-level* regularization ledger
   `Raw.RegOK p 4 L ω` (`regularize'`, from `SupCap p 4`, i.e. from `LCapStmt p 2` and
   `LCapStmt p 3`, both proved), and the translation `slopes4_of_strong`, `exists_tab4` between
   lists and the tensor language.  So the fixed data of every stage is an honest *list*
   `(J, φ)` which is strong at a working threshold `L`; after a stage that creates non-unary
   fixed factors the list `(J, φ) ++ new` is replaced by `RegOK` of it (§4).  The price is the
   count of the generators of the final list which are not old generators; it is paid once, at
   the end, by Lemma N (§5), which uses the slopes of the *original* list at the list level.
2. **The stage hypothesis.**  `Stage4` (of `Thm14S16Main.lean`) assumes only the tensor slopes
   `Slopes4 J₀ φ₀ L₀`.  Lemma N uses `HasSlope` (the list-level slope) of the original list.
   The statement proved on paper is therefore `StageS` (= `Stage4` with `StrongList p L₀ J₀ φ₀`
   in place of `Slopes4`); it implies `MeanStmtFour p` in the same way
   (`meanStmtFour_of_stageS`, proved).  We do not claim `Stage4` itself.
3. **No simultaneous shifts.**  The stages `k = 1, …, 4` of [PIT26, §4.3] treat all sets `S` of
   size `k` "on the same pre-training table" and then unite.  In the dual language uniting the
   outcomes of shifts in different slots needs a division by `k` and, more seriously, the
   anchor of the slot `i` cuts the other slots, which is not compatible with the training
   bound of those slots (the training bound of [PIT26] is not stable under further fixed
   deletions; the sketch of [PIT26, L979-L983] does not address this).  Both problems disappear
   if the shifts are made *one slot at a time, each on the table produced by the previous one*,
   with pattern families that are not symmetric (§2).  Nine shifts are used:
   four of type 1 (Lemma R for `k = 1`, i.e. (S2)), three of type 2 (`lemmaR_pat3`), two of
   type 3 (`lemmaR_pat2_sum`).  The matching between the conclusion of `lemmaR_pat3` and the
   shift, which `Thm14S3.lean` left "by design", is checked in §2 (it works, with the box-lifting
   lemma, for the families `𝒰₅, 𝒰₆, 𝒰₇` below and not for arbitrary families).
4. No mathematical error was found in (S3), (S4).  Only `3 ≤ p` is used (no division).

## 1. The state

*Fixed data.*  A list `𝔏 = (J, φ)` of proper factors on the four slots, strong at a threshold
`L ≥ 866602` (so `Slopes4 J φ ⌊L⌋`); `Y = yBox 𝔏`, `𝒬^{ab} = qS 𝔏 a b`, `𝒯_v = tS 𝔏 …`; a
*fixed box* `X₀ ≤ Y` (the kernels of fixed unaries which are not in the list); a monotone family
`𝒰` of subsets of `[4]` (the patterns).

*Rows.*  For a label `h`: boxes `N_h` (free box), `K_h` (kernel box) with
`cdim (X₀)_j (K_h)_j ≤ R` for every slot, coefficient tensors `Φ_h = (τ_h^{ab}, θ_{h,v})` with
values in `𝒬^{ab}`, `𝒯_v`, and `m_h` binary-binary products `E_h` (on the three cuts) with

  (ROW)  `T_h(x) = Φ_h(x) + E_h(x)` for all `x ∈ N_h ⊓ X₀` whose pattern
         `P(x) = {j : x_j ∈ (K_h)_j}` belongs to `𝒰`.

`D_h := T_h - Φ_h - E_h` is a 4-linear form on the whole space, vanishing at the points of (ROW).
The cost of a row is `r(h) = cd(X₀, N_h) + m_h`; `R` is the uniform cap of the kernel boxes.

The initial state is `Tab4` (pattern family `{[4]}`, `N_h = ⊤`, `K_h` the kernels of the slices,
`r(h) = e₂ + e₃ + e₄ ≤ R₀`, `R = R₀`).  The final state has `𝒰 = ` all subsets: (ROW) then reads
`T_h = Φ_h + E_h` on `N_h ⊓ X₀`, which is `Out4.van` after §5.

## 2. One shift (the triangle, Lemma R, the shift removal)

Let `i` be a slot, `a` an anchor, `b = h + a`, and suppose `h, a, b` have rows.  Put
`N = N_h ⊓ N_a ⊓ N_b ⊓ X₀`, `K = K_h ⊓ K_a ⊓ K_b`, `X = N ⊓ K`,
`Φ^Δ = Φ_h + Φ_a - Φ_b`, `E^Δ = E_h + E_a - E_b` (`w = m_h + m_a + m_b` products).  As `T` is
additive, `D_h + D_a - D_b = -(Φ^Δ + E^Δ)` identically, and by monotonicity

  (TRI)  `Φ^Δ = -E^Δ` at the points of `N` whose `K`-pattern is in `𝒰`.

**The dual shift identity** (`shift_core`).  Let `V ≤ N_i` be a subspace and `M` an endomorphism
of the slot `i` with `M y ∈ (K_b)_i ⊓ V` and `y - M y ∈ (K_h)_i ⊓ V` for `y` in the subspace
`W = ((K_h)_i ⊓ V) ⊔ ((K_b)_i ⊓ V)` (`exists_shift`).  Let `x` be a point with `x_j ∈ N_j`
(`j ≠ i`), `x_i ∈ W`, and write `x^z` for `x` with `x_i` replaced by `z = M x_i`.  If the set
`{i} ∪ {j : x_j ∈ (K_h ⊓ K_b)_j}` is in `𝒰`, then

  `D_h(x) = D_h(x^{x_i - z}) + D_h(x^z) = D_h(x^z) = -Φ^Δ(x^z) - E^Δ(x^z) - D_a(x^z)`,

because `x^{x_i - z}` has `K_h`-pattern `⊇ {i} ∪ P` and `x^z` has `K_b`-pattern `⊇ {i} ∪ P`
(so `D_h(x^{x_i - z}) = 0 = D_b(x^z)`).  Moreover `M` vanishes on `(K_h)_i ⊓ V`, so all terms
containing `M x_i` vanish when `i` is in the pattern of `x`.

The three types of shifts differ in the treatment of `D_a(x^z)` and of `Φ^Δ(x^z)`.
In all of them the new row of `h` is

  `K'_h = K_h ⊓ K_b` (type 1: `K_h ⊓ K_a ⊓ K_b`),   `N'_h = (N₁ ⊓ X₀')` with the slot `i` replaced by `W`,
  `Φ'_h = Φ_h - (the part of Φ^Δ(M x_i, ·) which stays in the fixed ideal)`,
  `E'_h = E_h - E^Δ(M x_i, ·) - (the part of Φ^Δ(M x_i, ·) which is a sum of products)`.

`E^Δ(M x_i, ·)` is again a sum of `w` binary-binary products (a factor is composed with `M`).

**Type 3** (`𝒰 ⊇ Pat2`; new family `𝒰'` with `𝒰'(P) → 𝒰(P ∪ {i})`).  The new fixed box `X₀'`
is `X₀` cut by the training kernels in the slot `i` and by `(K_a)_j` in the slots `j ≠ i`; then
`x^z` has `K_a`-pattern `⊇ [4] ∖ {i} ∈ 𝒰` and `D_a(x^z) = 0`.  (TRI) contains the hypothesis of
`lemmaR_pat2_sum` (with `S.X = X`, free box `N`): on a box `N'' ≤ N` of codimension `≤ n`,
`Φ^Δ = ΦT₁` with `T₁` valued in spaces `D^{ab}` of dimension `≤ n`.  Take `N₁ = N''`,
`V = (N'' ⊓ X₀')_i`.  Then `Φ^Δ(x^z) = ΦT₁(x^z)` is a sum of `6n` binary-binary products
(`T₁^{ab}(x_c, x_d)(x_a, x_b) = ∑_{j ≤ n} q_j(x_a, x_b) ψ_j(x_c, x_d)`, one argument composed with
`M`).  So `Φ'_h = Φ_h`, `m'_h = 2 m_h + m_a + m_b + 6n`.

**Type 2** (`𝒰 ⊇ Pat3`; `𝒰'(P) → 𝒰(P ∪ {i})`, and (BT): if `𝒰'(P)` and `i ∉ P`, then for
every `b ≠ i` one of the two slots of `[4] ∖ {i, b}` is in `P`).  `X₀'` as in type 3, so
`D_a(x^z) = 0`.  `lemmaR_pat3` gives `M° ≤ X`, `M° ≤ N' ≤ N`, `D^{ab}`, `T'` with `ΦT' = ΦT^Δ`
identically, `θ^Δ = 0` on `N'`, and `T'^{ab}(x_c, x_d) ∈ D^{ab}` if one of `x_c, x_d` is in `M°`
and the other in `N'`; all codimensions and dimensions `≤ n`.
*Box lifting* (`exists_lift4`): there is `N₁` with `M° ≤ N₁ ≤ N'`, `N₁ ⊓ K ≤ M°`,
`cd(N', N₁) ≤ cd(N' ⊓ K, M°) ≤ cd(X, M°) ≤ n`.  Take `V = (N₁ ⊓ X₀')_i`.  For a point `x` of
the new box with `𝒰'(P)`, `i ∉ P`: the ternary terms of `Φ^Δ(x^z)` vanish (`x^z ∈ N'`); a
term `T'^{ab}(x_c, x_d)(x_a, x_b)` with `i ∈ {c, d}` is `T'^{ab}` composed with `M` in a
coefficient slot, with values in `𝒬^{ab}`: it goes to `Φ'_h`; a term with `a = i` has
`{c, d} = [4] ∖ {i, b}`, by (BT) one of `x_c, x_d` is in `K' ⊓ N₁ ⊓ (K_a) ≤ K ⊓ N₁ ≤ M°`, so
`T'^{ib}(x_c, x_d) ∈ D^{ib}` and the term equals `(π_D ∘ T'^{ib})(x_c, x_d)(M x_i, x_b)`
(`π_D` a projection onto `D^{ib}`), a sum of `n` products.  The right-hand sides are 4-linear
on the whole space and contain `M x_i`, so the identity also holds when `i ∈ P` (then
`P ∈ 𝒰`, `D_h(x) = 0`, `M x_i = 0`).  `m'_h = 2 m_h + m_a + m_b + 3n`.

**Type 1** (`[4] ∈ 𝒰`; `𝒰' = (𝒰 ∩ {P ∋ i}) ∪ {P ⊇ [4] ∖ {i}}`).  Here `X₀'` is `X₀` cut by
the training kernels in the slot `i` only, and `K'_h = K_h ⊓ K_a ⊓ K_b`.  (TRI) on `X` is the
hypothesis of `s3_normal`: `M° ≤ X`, `D^{ab}`, `T'`, `θ^Δ = 0` on `M°`, `T'^{ab}(M° × M°) ⊆
D^{ab}`.  Box lifting with `N' = N`.  For a point `x` with `P = [4] ∖ {i}` (the other points of
`𝒰'` have `i ∈ P`), the three slots `j ≠ i` are in `K ⊓ N₁ ≤ M°`.  Hence in `Φ^Δ(x^z)`:
`θ^Δ_v = 0` for `v ≠ i`; `θ^Δ_i(M x_i)` stays (fixed factor `𝒯_i` off the slot `i`);
`T'^{ab}` with `i ∈ {c, d}` stays; `T'^{ib}(x_c, x_d) ∈ D^{ib}` gives `n` products (three times).
The anchor: let `W_a = (N_a ⊓ X₀)_i`, and let `e : F^R → W_a`, `ℓ : G_i → F^R` be coordinates
of `W_a` modulo `(K_a)_i` (`v - e ℓ v ∈ (K_a)_i ⊓ W_a` for `v ∈ W_a`).  As the three slots
`j ≠ i` of `x^z` are in `K_a`, `D_a(x^z) = ∑_{k < R} ℓ_k(M x_i) c_k(x_j, j ≠ i)`,
`c_k = D_a(e_k, ·) = (T_a - Φ_a - E_a)(e_k, ·)`.
The `R` trilinear forms `c_k` on the slots `≠ i` are **new ternary fixed factors**; the term is
`θ(x_i)(x_j, j ≠ i)` with `θ = ∑_k (ℓ_k ∘ M) c_k` valued in `𝒯_i + span(c_k)`.  The new list is
`𝔏 ++ (c_k)_k`; it is regularized after the shift (§4).  `m'_h = 2 m_h + m_a + m_b + 3n`.

**Cost of a shift.**  In all types `L n ≤ C_R (L w + cd(Y, X))`, `C_R = 7130043161695288268`,
`cd(Y, X) ≤ cd(Y, X₀) + cd(X₀, N_h) + cd(X₀, N_a) + cd(X₀, N_b) + 12 R`,
`cd(X₀', N'_h) ≤ 2 (cd(X₀, N_h) + cd(X₀, N_a) + cd(X₀, N_b) + 2n) + g(h, b)`,
`g(h, b) = cdim V₀ (((K_h)_i ⊓ V₀) ⊔ ((K_b)_i ⊓ V₀))`, `V₀ = (X₀')_i` (for subspaces `V ≤ V₀`,
`cdim V ((A ⊓ V) ⊔ (B ⊓ V)) ≤ cdim V₀ ((A ⊓ V₀) ⊔ (B ⊓ V₀)) + cdim V₀ V`).  Hence, with
`r' = cd(X₀', N'_h) + m'_h`,

  `r'(h) ≤ (4 + 10 C_R)(r(h) + r(a) + r(b)) + 10 C_R (cd(Y, X₀) + 12 R)/L + g(h, h + a)`.

**Averaging** (`train_tuple`, `exists_anchor` of `RanThree2Stage.lean`, unchanged).  For every
`β > 0` there are `⌈1/β⌉ + 1` training labels `t_k ∈ 𝒦` with
`∑_{h, h'} g(h, h') ≤ β R |𝒦|²` for `V₀ = (X₀)_i ⊓ ⨅_k (K_{t_k})_i`, and then an anchor `a ∈ 𝒦`
with `∑_h (r(a) + r(h + a) + g(h, h + a)) ≤ 2 ∑_h r(h) + β R |𝒦|`.  So

  (H)  `mean r' ≤ 3 (4 + 10 C_R) mean r + β R + 10 C_R (cd(Y, X₀) + 12 R)/L`,
       `R' = 3R`,  `cd(Y, X₀') ≤ cd(Y, X₀) + (⌈1/β⌉ + 4) R`.

In the types 2, 3 the anchor cuts only the slots `j ≠ i` and the training only the slot `i`, and
a shift is made on the table produced by the previous shift, so no training bound is used after
a later cut of its slot.

**The families.**  Patterns are subsets of `{1, 2, 3, 4}`; `↑S` is the family of supersets.

  type 1, slots 1, 2, 3, 4:  `𝒰₀ = {[4]}`, `𝒰₁ = ↑234`, `𝒰₂ = 𝒰₁ ∪ ↑134`, `𝒰₃ = 𝒰₂ ∪ ↑124`,
                              `𝒰₄ = 𝒰₃ ∪ ↑123 = Pat3`;
  type 2, slots 1, 2, 3:     `𝒰₅ = ↑23 ∪ ↑24 ∪ ↑34`, `𝒰₆ = 𝒰₅ ∪ ↑13 ∪ ↑14`, `𝒰₇ = Pat2`;
  type 3, slots 1, 2:        `𝒰₈ = ↑2 ∪ ↑3 ∪ ↑4`, `𝒰₉ = ` all subsets.

The conditions `𝒰'(P) → 𝒰(P ∪ {i})` and (BT) are verified in `Fam.*` below (e.g. for `𝒰₆`,
slot 2: `P ⊇ 13`: `P ∪ 2 ⊇ 23`; (BT): `b = 1`: `34 ∩ P ∋ 3`, `b = 3`: `14 ∩ P ∋ 1`,
`b = 4`: `13 ∩ P`).  Note that the order matters and that `lemmaR_pat3` would *not* be enough
for the symmetric step `Pat3 → Pat2` with one slot and the family `↑23 ∪ ↑24 ∪ ↑34` replaced by
`Pat2`: for `P = 12`, slot 1 in the pattern needs no shift, but `P = 13`, slot 2, `b = 3` needs
`1 ∈ P` or `4 ∈ P`, which is why `↑12` is added last.

## 3. (S4) as the first step

From `Tab4` and `Slopes4 J₀ φ₀ ⌊L₀⌋`: `Fixed4` with `Y = yBox`, and a `Table Φ 𝒦 R₀` with
`T h` the 4-linear map of the pencil, `U h = K ⊓ Y`, the products padded by zeros to `R₀`.
`s4_cuts` (not `s4_packaged`: the binary regularization is done by the list ledger) gives `3n`
anchors and, for `h ∈ 𝒦`, a box `N_h ≤ Y` with `cd(Y, N_h) ≤ R₁ := R₀ + 3 budget p (Ct (1 + R₀)) n`
and `Rep (𝒬^{st} + span(anchors' factors)) θ_h N_h (T h) k₂ k₃ k₄`, `k_γ ≤ r`,
`(2p - 1)^n r ≤ p^n R₀`.  With the list `𝔏' = 𝔏₀ ++ (6 n R₀ binary forms of the anchors)`
(`qS 𝔏' a b ≥ qS 𝔏₀ a b ⊔ span`) this is a state with family `𝒰₀ = {[4]}`, `K_h := N_h`,
free boxes `⊤`, `r(h) = k₂ + k₃ + k₄ ≤ 3 (p/(2p - 1))^n R₀`, cap `R₁`.  Then §4.

## 4. Regularization between the stages (replaces the ternary regularization)

Let `(𝔏, X₀, rows)` be a state except that `𝔏` is only a list of proper factors.  By
`RegOK p 4 L ω` (`regOK_four`: for `L ≥ L_s`, `ω ≥ A_s L + 1`) there is a list `𝔏'` strong at `L`
with `GenLE (gens 𝔏) (gens 𝔏')` and `wlen ω 𝔏' ≤ wlen ω 𝔏`.

*Transfer.*  `Φ_h` (a 4-linear form on the whole space) lies in the ideal of `𝔏` (`InIdealOf`:
a tensor with values in `qS 𝔏 a b`, the range of `evB`, is `∑_j ψ_j ⊗ φ_j` over the generators
with `J j = {a, b}`), hence in the ideal of `𝔏'` (`GenLE`), hence by `exists_tab4` with rank `0`
it is given on `yBox 𝔏'` by coefficient tensors with values in `qS 𝔏' a b`, `tS 𝔏'`.  So the
rows are rows for `𝔏'` on the fixed box `X₀ ⊓ yBox 𝔏'`, with the same `N_h, K_h, E_h`; the costs
`cd(X₀, N_h)`, the caps and `cd(Y, X₀)` do not increase (`cdim_mono_left`).

The ledger is applied after (S4) and after each of the four shifts of type 1 (five times).
Total weight added: `W = 6 n R₀ ω + (R₁ + 3 R₁ + 9 R₁ + 27 R₁) ω²`.

## 5. Lemma N (few new generators) and the output

**Lemma N.**  Let `𝔏₀` be strong at `L₀ ≥ 12 ω²` (`ω ≥ 1`) on four slots, and let `𝔏'` be a
list with independent unaries, `GenLE (gens 𝔏₀) (gens 𝔏')` and `wlen ω 𝔏' ≤ wlen ω 𝔏₀ + W`.
Then there is a set `𝒩` of generators of `𝔏'` with `|𝒩| ≤ 2W` and
`GenLE (gens 𝔏') (gens 𝔏₀ ∪ 𝒩)`.

*Proof.*  For a grade `I` let `q_I`, `q'_I` be the numbers of generators of grade `I`.
`idl (gens 𝔏') I = span{g' : grade I} + Low_I`, `Low_I = span{g' ψ : grade of g' ⊊ I}`.
Let `Z_I` be the space of labels `c` (supported on the old generators of grade `I`) with
`∑ c_j φ_j ∈ Low_I`, `z_I = dim Z_I`.  The old generators of grade `I` span a space of dimension
`q_I - z_I` modulo `Low_I`, inside the span of `q'_I` vectors; choose a set `𝒩_I` of at most
`q'_I - q_I + z_I` generators of `𝔏'` of grade `I` completing it.  By induction on `|I|`, every
generator of `𝔏'` of grade `I` is in `idl (gens 𝔏₀ ∪ 𝒩) I` (for `|I| = 1`: `Low_I = 0`,
`z_I = 0` as the unaries of `𝔏₀` are independent).  For `c ∈ Z_I`, `∑ c_j φ_j ∈ Low_I` is then
in the ideal on `I` of the old generators of grades `⊊ I` plus `∑_{g ∈ 𝒩, grade ⊊ I} g ψ_g`,
i.e. it has relative rank `≤ ν_I := |{g ∈ 𝒩 : grade ⊊ I}|` on `I`; by `HasSlope 𝔏₀ I L₀`
applied to `Z_I`, `L₀ z_I < ν_I` if `z_I > 0`.  Finally
`∑_I ω^{|I|-1} |𝒩_I| ≤ W + ∑_I ω^{|I|-1} z_I ≤ W + (1/L₀) ∑_{I'} |𝒩_{I'}| ∑_{I ⊋ I'} ω^{|I|-1}
 ≤ W + (6 ω² / L₀) ∑_{I'} ω^{|I'|-1} |𝒩_{I'}|`, so the sum is `≤ 2W`.  ∎

*Output.*  Final state: list `𝔏_f`, fixed box `X_f ≤ yBox 𝔏_f`, `𝒰 = ` all.  `Out4`: `Yf = X_f`
(`yBox 𝔏_f = yBox 𝔏₀ ⊓` kernels of the unaries of `𝒩`, so
`fcd(yBox 𝔏₀, X_f) ≤ |𝒩_unary| + cd(yBox 𝔏_f, X_f)`), the new factors are the non-unary
elements of `𝒩`, `N h = N_h ⊓ X_f`, `m h = m_h`, `E = E_h` (a binary-binary product is a
partition product), and `Φ_h ∈ InIdealOf 𝔏_f ⊆` ideal of `𝔏₀ ++ 𝒩`, the terms with a unary of
`𝒩` vanishing on `X_f`.

## 6. Constants

`C = 3 (4 + 10 C_R)`.  Nine shifts, `R_j = 3^j R₁`, `R₁ = R₀ + 3 budget p (Ct (1 + R₀)) n
≤ B_n R₀` for `R₀ ≥ 1` (`R₀ = 0`: every `T h` with a row is in the ideal on `yBox`; the decoder
is trivial).  Choose `n` with `3 C⁹ (p/(2p - 1))^n ≤ 1/12`; then `β` with
`∑_{j < 9} C^{9-j} β 3^j B_n ≤ 1/12`; then, with `c_j = cd(Y, X₀)` before the shift `j`
(`c_j ≤ ∑_{i < j} (⌈1/β⌉ + 4) R_i`; the ledger does not increase it), `L ≥ max(866602, L_s)`
with `∑_j C^{9-j} 10 C_R (c_j + 12 R_j)/L ≤ R₀/12`; `ω = A_s L + 1`; `L₀ = 12 ω²`.  By (H) the
final mean of `r` is `≤ R₀/4`; the fixed cost is `≤ 2W + c_9 ≤ C₁ R₀`; the transcript consists
of the `3n` anchors of (S4) and `9 (⌈1/β⌉ + 2)` training labels and anchors.  The decoder is
defined from the transcript alone: every step (the table of (S4), the shifted tables, the
regularized lists, the transferred rows) is chosen by `Classical.choice` from data which depend
on the previous table and the labels of the transcript only, as in `RanThree2Abs.abs_core`.

## 7. Statement obtained

`StageS p L₀ C₁ N₁` for `3 ≤ p` and the constants of §6, hence `MeanStmtFour p`
(`meanStmtFour_of_stageS`) and Theorem 1.2 for `k ≤ 8` (`main_bounds_eight_of_mean`).

## 8. What is formalized, and what is open

Proved in Lean (no `sorry`):

* this file: the box lifting (`exists_lift`, `exists_lift4`), the dual shift identity
  (`shift_core`), the families (`Fam.*`);
* `Thm14S5Stage.lean`: `StageS`, `StageS → MeanStmtFour` (`meanStmtFour_of_stageS`), the list
  ledger `regOK_four`;
* `Thm14S5Row.lean`: rows (`Holds`), binary-binary errors (`BB`), `shift_id1`;
* **one shift for one label, at the slot `1`, in each of the three types of §2**, with the cost
  bounds of §2: `shift3_slot1` (`Thm14S5Shift.lean`, from `lemmaR_pat2_sum`), `shift2_slot1`
  (`Thm14S5Shift2.lean`, from `lemmaR_pat3` and the box lifting; this is the matching which
  `Thm14S3.lean` left open, with the condition (BT)), `shift1_slot1` (`Thm14S5Shift1.lean`, from
  `s3_normal` and the box lifting) together with the anchor expansion `anchor_row` /
  `anchor_coords` (the new ternary factors `c_k`, at most `cdim (X₀)₁ (K_a)₁` of them, depending
  on the row of the anchor only).

Open (not formalized; `StageS` is **not** proved in Lean):

1. the shifts at the slots `2, 3, 4`: transport of `shift{1,2,3}_slot1` along a transposition of
   the slots (of `Fixed4`, `Coef4`, `Tern4`, `BB`, `Holds`), or a restatement of (S3);
2. the table-level shift: the training tuple and the anchor (`train_tuple`, `exists_anchor`),
   giving (H) of §2 for the means, for each of the nine shifts;
3. §3: the state after (S4) from `s4_cuts`;
4. §4: the transfer of the rows to the regularized list (`InIdealOf`, `exists_tab4` with rank 0),
   including the new ternary factors of the shifts of type 1;
5. §5: Lemma N and the output `Out4`;
6. §6: the constants and the decoder.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.S5
open Module RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14

/-! ### Box lifting -/

section Lift

variable {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- **Box lifting, one slot** (item (b)): if `M ≤ N ⊓ K`, there is `N₁` with `M ≤ N₁ ≤ N`,
`N₁ ⊓ K ≤ M` and `codim(N₁ ≤ N) = codim(M ≤ N ⊓ K)`. -/
theorem exists_lift (N K M : Submodule F E) (hM : M ≤ N ⊓ K) :
    ∃ N₁ : Submodule F E, M ≤ N₁ ∧ N₁ ≤ N ∧ N₁ ⊓ K ≤ M ∧ cdim N N₁ ≤ cdim (N ⊓ K) M := by
  obtain ⟨D₀, hD₀⟩ := Submodule.exists_isCompl (N ⊓ K)
  set D : Submodule F E := D₀ ⊓ N with hD
  have hDN : D ≤ N := inf_le_right
  have hMN : M ≤ N := hM.trans inf_le_left
  have hXD : (N ⊓ K) ⊓ D = ⊥ := by
    rw [hD, ← inf_assoc, hD₀.inf_eq_bot, bot_inf_eq]
  have hsup : (N ⊓ K) ⊔ D = N := by
    rw [hD, ← sup_inf_assoc_of_le D₀ (inf_le_left : N ⊓ K ≤ N), hD₀.sup_eq_top, top_inf_eq]
  have hMD : M ⊓ D = ⊥ := by
    rw [eq_bot_iff, ← hXD]
    exact inf_le_inf_right _ hM
  refine ⟨M ⊔ D, le_sup_left, sup_le hMN hDN, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    obtain ⟨m, hm, d, hd, rfl⟩ := Submodule.mem_sup.1 hx1
    have hdK : d ∈ K := by
      have := K.sub_mem hx2 (hM hm).2
      simpa using this
    have hd0 : d ∈ (N ⊓ K) ⊓ D := ⟨⟨hDN hd, hdK⟩, hd⟩
    rw [hXD, Submodule.mem_bot] at hd0
    rw [hd0, add_zero]
    exact hm
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq M D
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (N ⊓ K) D
    rw [hMD, finrank_bot] at h1
    rw [hXD, finrank_bot, hsup] at h2
    have h3 : (M ⊔ D) ⊓ N = M ⊔ D := inf_eq_left.2 (sup_le hMN hDN)
    have h4 : M ⊓ (N ⊓ K) = M := inf_eq_left.2 hM
    unfold cdim
    rw [h3, h4]
    omega

end Lift

section Lift4

variable {F : Type} [Field F]
  {X1 X2 X3 X4 : Type} [AddCommGroup X1] [Module F X1] [FiniteDimensional F X1]
  [AddCommGroup X2] [Module F X2] [FiniteDimensional F X2]
  [AddCommGroup X3] [Module F X3] [FiniteDimensional F X3]
  [AddCommGroup X4] [Module F X4] [FiniteDimensional F X4]

/-- The slot-wise intersection of two boxes. -/
def binf (N K : Box4 F X1 X2 X3 X4) : Box4 F X1 X2 X3 X4 :=
  ⟨N.s1 ⊓ K.s1, N.s2 ⊓ K.s2, N.s3 ⊓ K.s3, N.s4 ⊓ K.s4⟩

/-- **Box lifting** (item (b)): for `M ≤ N ⊓ K` there is `N₁` with `M ≤ N₁ ≤ N`,
`N₁ ⊓ K ≤ M` and `cd4 N N₁ ≤ cd4 (N ⊓ K) M`.  (The consumer of `lemmaR_pat3` uses it with the
box `N'` of the lemma as `N`: a slot of a point of `N₁` which lies in the kernel box `K` lies in
`M`.) -/
theorem exists_lift4 (N K M : Box4 F X1 X2 X3 X4) (hM : M.le (binf N K)) :
    ∃ N₁ : Box4 F X1 X2 X3 X4, M.le N₁ ∧ N₁.le N ∧ (binf N₁ K).le M ∧
      cd4 N N₁ ≤ cd4 (binf N K) M := by
  obtain ⟨A1, a1, b1, c1, d1⟩ := exists_lift N.s1 K.s1 M.s1 hM.1
  obtain ⟨A2, a2, b2, c2, d2⟩ := exists_lift N.s2 K.s2 M.s2 hM.2.1
  obtain ⟨A3, a3, b3, c3, d3⟩ := exists_lift N.s3 K.s3 M.s3 hM.2.2.1
  obtain ⟨A4, a4, b4, c4, d4⟩ := exists_lift N.s4 K.s4 M.s4 hM.2.2.2
  refine ⟨⟨A1, A2, A3, A4⟩, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, ?_⟩
  show cdim N.s1 A1 + cdim N.s2 A2 + cdim N.s3 A3 + cdim N.s4 A4 ≤
    cdim (N.s1 ⊓ K.s1) M.s1 + cdim (N.s2 ⊓ K.s2) M.s2 + cdim (N.s3 ⊓ K.s3) M.s3 +
      cdim (N.s4 ⊓ K.s4) M.s4
  omega

end Lift4

/-! ### The dual shift identity -/

section Shift

variable {F : Type} [Field F] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module F (G i)]

/-- **The dual shift identity** (§2 of the file docstring; any number of slots, any monotone
pattern family `𝒰`).  `Dh, Da, Db` are the defects of the rows of `h`, `a`, `b = h + a`
(`Dh + Da - Db = Gf`, `Gf = -(Φ^Δ + E^Δ)`); `Dh` vanishes at the points of the box `Nh` whose
`Kh`-pattern is in `𝒰`, and similarly `Db`.  If `x` is a point with `x_j ∈ Nh_j ⊓ Nb_j`
(`j ≠ i`), the slot `i` splits as `x_i = (x_i - z) + z` with `x_i - z ∈ Kh_i ⊓ Nh_i`,
`z ∈ Kb_i ⊓ Nb_i`, and the pattern `{i} ∪ {j : x_j ∈ Kh_j ⊓ Kb_j}` is in `𝒰`, then
`Dh x = Gf x^z - Da x^z`. -/
theorem shift_core (i : ι) (𝒰 : (ι → Prop) → Prop)
    (hmono : ∀ P Q : ι → Prop, (∀ j, P j → Q j) → 𝒰 P → 𝒰 Q)
    (Dh Da Db Gf : (∀ j, G j) → F)
    (hlin : ∀ x, IsLinearMap F (fun y => Dh (Function.update x i y)))
    (htri : ∀ x, Dh x + Da x - Db x = Gf x)
    (Nh Nb Kh Kb : ∀ j, Submodule F (G j))
    (vh : ∀ x, (∀ j, x j ∈ Nh j) → 𝒰 (fun j => x j ∈ Kh j) → Dh x = 0)
    (vb : ∀ x, (∀ j, x j ∈ Nb j) → 𝒰 (fun j => x j ∈ Kb j) → Db x = 0)
    (x : ∀ j, G j) (z : G i)
    (hx : ∀ j, j ≠ i → x j ∈ Nh j ⊓ Nb j)
    (hy : x i - z ∈ Kh i ⊓ Nh i) (hz : z ∈ Kb i ⊓ Nb i)
    (hP : 𝒰 (fun j => j = i ∨ x j ∈ Kh j ⊓ Kb j)) :
    Dh x = Gf (Function.update x i z) - Da (Function.update x i z) := by
  have e1 : Dh x = Dh (Function.update x i (x i - z)) + Dh (Function.update x i z) := by
    have h := (hlin x).map_add (x i - z) z
    rw [sub_add_cancel, Function.update_eq_self] at h
    exact h
  have e2 : Dh (Function.update x i (x i - z)) = 0 := by
    refine vh _ (fun j => ?_) (hmono _ _ (fun j hj => ?_) hP)
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact hy.2
      · rw [Function.update_of_ne hj]; exact (hx j hj).1
    · rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self]; exact hy.1
      · rw [Function.update_of_ne hji]
        rcases hj with hj | hj
        · exact absurd hj hji
        · exact hj.1
  have e3 : Db (Function.update x i z) = 0 := by
    refine vb _ (fun j => ?_) (hmono _ _ (fun j hj => ?_) hP)
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact hz.2
      · rw [Function.update_of_ne hj]; exact (hx j hj).2
    · rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self]; exact hz.1
      · rw [Function.update_of_ne hji]
        rcases hj with hj | hj
        · exact absurd hj hji
        · exact hj.2
  have e4 := htri (Function.update x i z)
  rw [e3] at e4
  rw [e1, e2]
  linear_combination e4

/-- The shift identity when the anchor is killed by the fixed box (types 2 and 3): if moreover
`Da` vanishes at `x^z` (its `Ka`-pattern contains all slots `≠ i`), then `Dh x = Gf x^z`. -/
theorem shift_core' (i : ι) (𝒰 : (ι → Prop) → Prop)
    (hmono : ∀ P Q : ι → Prop, (∀ j, P j → Q j) → 𝒰 P → 𝒰 Q)
    (h𝒰i : 𝒰 (fun j => j ≠ i))
    (Dh Da Db Gf : (∀ j, G j) → F)
    (hlin : ∀ x, IsLinearMap F (fun y => Dh (Function.update x i y)))
    (htri : ∀ x, Dh x + Da x - Db x = Gf x)
    (Nh Na Nb Kh Ka Kb : ∀ j, Submodule F (G j))
    (vh : ∀ x, (∀ j, x j ∈ Nh j) → 𝒰 (fun j => x j ∈ Kh j) → Dh x = 0)
    (va : ∀ x, (∀ j, x j ∈ Na j) → 𝒰 (fun j => x j ∈ Ka j) → Da x = 0)
    (vb : ∀ x, (∀ j, x j ∈ Nb j) → 𝒰 (fun j => x j ∈ Kb j) → Db x = 0)
    (x : ∀ j, G j) (z : G i)
    (hx : ∀ j, j ≠ i → x j ∈ Nh j ⊓ Nb j) (hxa : ∀ j, j ≠ i → x j ∈ Na j ⊓ Ka j)
    (hy : x i - z ∈ Kh i ⊓ Nh i) (hz : z ∈ Kb i ⊓ Nb i) (hza : z ∈ Na i)
    (hP : 𝒰 (fun j => j = i ∨ x j ∈ Kh j ⊓ Kb j)) :
    Dh x = Gf (Function.update x i z) := by
  have h := shift_core i 𝒰 hmono Dh Da Db Gf hlin htri Nh Nb Kh Kb vh vb x z hx hy hz hP
  have e : Da (Function.update x i z) = 0 := by
    refine va _ (fun j => ?_) (hmono _ _ (fun j hj => ?_) h𝒰i)
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact hza
      · rw [Function.update_of_ne hj]; exact (hxa j hj).1
    · rw [Function.update_of_ne hj]; exact (hxa j hj).2
  rw [h, e, sub_zero]

end Shift

/-! ### The pattern families

Patterns are four propositions `a b c d` ("the slot `1, 2, 3, 4` is in the kernel box").
`P ∪ {i}` is the pattern with the `i`-th proposition replaced by `True`. -/

namespace Fam

/-- `𝒰₀ = {[4]}`. -/
def U0 (a b c d : Prop) : Prop := a ∧ b ∧ c ∧ d
/-- `𝒰₁ = ↑234`. -/
def U1 (a b c d : Prop) : Prop := b ∧ c ∧ d
/-- `𝒰₂ = ↑234 ∪ ↑134`. -/
def U2 (a b c d : Prop) : Prop := (b ∧ c ∧ d) ∨ (a ∧ c ∧ d)
/-- `𝒰₃ = ↑234 ∪ ↑134 ∪ ↑124`. -/
def U3 (a b c d : Prop) : Prop := (b ∧ c ∧ d) ∨ (a ∧ c ∧ d) ∨ (a ∧ b ∧ d)
/-- `𝒰₅ = ↑23 ∪ ↑24 ∪ ↑34`. -/
def U5 (a b c d : Prop) : Prop := (b ∧ c) ∨ (b ∧ d) ∨ (c ∧ d)
/-- `𝒰₆ = 𝒰₅ ∪ ↑13 ∪ ↑14`. -/
def U6 (a b c d : Prop) : Prop := (b ∧ c) ∨ (b ∧ d) ∨ (c ∧ d) ∨ (a ∧ c) ∨ (a ∧ d)
/-- `𝒰₈ = ↑2 ∪ ↑3 ∪ ↑4`. -/
def U8 (a b c d : Prop) : Prop := b ∨ c ∨ d

variable {a b c d : Prop}

/-! Type 1: the new pattern either contains the slot `i` and is an old pattern, or contains the
three other slots; with the slot `i` added it is `[4]`. -/

theorem t1_slot1 (h : U1 a b c d) : U0 True b c d := ⟨trivial, h⟩
theorem t1_slot2 (h : U2 a b c d) : (b ∧ U1 a b c d) ∨ (a ∧ c ∧ d) := by unfold U2 U1 at *; tauto
theorem t1_slot2' (h : U2 a b c d) : U1 a True c d := by unfold U2 U1 at *; tauto
theorem t1_slot3 (h : U3 a b c d) : (c ∧ U2 a b c d) ∨ (a ∧ b ∧ d) := by unfold U3 U2 at *; tauto
theorem t1_slot3' (h : U3 a b c d) : U2 a b True d := by unfold U3 U2 at *; tauto
theorem t1_slot4 (h : Pat3 a b c d) : (d ∧ U3 a b c d) ∨ (a ∧ b ∧ c) := by
  unfold Pat3 U3 at *; tauto
theorem t1_slot4' (h : Pat3 a b c d) : U3 a b c True := by unfold Pat3 U3 at *; tauto

/-! Type 2: `𝒰'(P) → 𝒰(P ∪ {i})` and (BT). -/

theorem t2_slot1 (h : U5 a b c d) : Pat3 True b c d := by unfold U5 Pat3 at *; tauto
/-- (BT) at the slot `1`: for `b' = 2, 3, 4` one of the two other slots is in the pattern. -/
theorem t2_slot1_bt (h : U5 a b c d) : (c ∨ d) ∧ (b ∨ d) ∧ (b ∨ c) := by unfold U5 at *; tauto
theorem t2_slot2 (h : U6 a b c d) : U5 a True c d := by unfold U6 U5 at *; tauto
/-- (BT) at the slot `2` (needed only when the slot `2` is not in the pattern). -/
theorem t2_slot2_bt (h : U6 a b c d) (hb : ¬ b) : (c ∨ d) ∧ (a ∨ d) ∧ (a ∨ c) := by
  unfold U6 at *; tauto
/-- When the slot `2` is in the pattern, the pattern is an old one. -/
theorem t2_slot2_in (h : U6 a b c d) (hb : b) : U5 a b c d := by unfold U6 U5 at *; tauto
theorem t2_slot3 (h : Pat2 a b c d) : U6 a b True d := by unfold Pat2 U6 at *; tauto
/-- (BT) at the slot `3`. -/
theorem t2_slot3_bt (h : Pat2 a b c d) (hc : ¬ c) : (b ∨ d) ∧ (a ∨ d) ∧ (a ∨ b) := by
  unfold Pat2 at *; tauto
theorem t2_slot3_in (h : Pat2 a b c d) (hc : c) : U6 a b c d := by unfold Pat2 U6 at *; tauto
theorem t2_slot1_in (h : U5 a b c d) (ha : a) : Pat3 a b c d := by unfold U5 Pat3 at *; tauto

/-! Type 3. -/

theorem t3_slot1 (h : U8 a b c d) : Pat2 True b c d := by unfold U8 Pat2 at *; tauto
theorem t3_slot1_in (h : U8 a b c d) (ha : a) : Pat2 a b c d := by unfold U8 Pat2 at *; tauto
theorem t3_slot2 : U8 a True c d := Or.inl trivial

/-! The families contain what the three forms of Lemma R need. -/

theorem pat3_le_U5 (h : Pat3 a b c d) : U5 a b c d := by unfold Pat3 U5 at *; tauto
theorem pat3_le_U6 (h : Pat3 a b c d) : U6 a b c d := by unfold Pat3 U6 at *; tauto
theorem pat2_le_U8 (h : Pat2 a b c d) : U8 a b c d := by unfold Pat2 U8 at *; tauto
theorem U0_le_U1 (h : U0 a b c d) : U1 a b c d := h.2
theorem U0_le_U2 (h : U0 a b c d) : U2 a b c d := Or.inl h.2
theorem U0_le_U3 (h : U0 a b c d) : U3 a b c d := Or.inl h.2

end Fam

end RestrictedKAP.PIT.Thm14.S5
