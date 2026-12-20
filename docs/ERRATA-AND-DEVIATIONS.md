# Errata and deviations

This record lists every place where the Lean statements and proofs of this repository differ from
the paper and its revision. An **erratum** is a defect in the paper itself; a **deviation** is a deliberate
difference that is not a defect of the paper: scope, Lean conventions, encodings, and arguments
supplied here for steps the paper uses without proof. Following a conservative policy, a gap counts
as an erratum only when a printed assertion is false; a missing argument for a true step is listed
as a deviation. Entries are counted, not occurrences.

The source is the manuscript of Burgin, Fragkos, Kruzel, Lacey and Stokolosa, version of December 3,
2026, which is not included in this repository. Locations are given by the LaTeX labels and line
numbers of its LaTeX source, SHA-256 `567eda51ec60a06aa6e36e464204bfa9df055414f91417ebc43dc4e644300810`.

No erratum affects the main results. The ten compared theorems (`RestrictedAP.restricted_three_ap_bound`,
`RestrictedAP.restricted_kap_bound_quasipoly`, `RestrictedAP.restricted_four_ap_bound_polynomial`,
`RestrictedAP.restricted_kap_bound_tower`, `RestrictedAP.local_cube_inequality`,
`RestrictedAP.polynomial_constant_partition`, `RestrictedAP.small_alphabet_obstruction`, and the
unconditional versions `RestrictedAP.restricted_kap_bound_quasipoly_unconditional`,
`RestrictedAP.restricted_four_ap_bound_polynomial_unconditional`,
`RestrictedAP.restricted_kap_bound_tower_unconditional`) depend only on `propext`,
`Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
|---|---|---|
| *Quantitative bounds for restricted $`k`$-term progressions* | 0 | 13 |
| the same, revision of December 17, 2026 | 0 | 1 |
| hexagon 2612.01742 ([PIT26]), Theorems 1.1 and 1.3 | not assessed | 2 |

The three compared theorems of the revision (`RestrictedAP.restricted_kap_bound_polynomial_unconditional`,
`RestrictedAP.polynomial_inverse_theorem`, `RestrictedAP.common_physical_factors_det`) also depend
only on `propext`, `Classical.choice` and `Quot.sound`; their deviations, 14 to 16, are listed in
[the section on the revision](#the-revision-of-december-17-2026-and-pit26).

## Quantitative bounds for restricted $`k`$-term progressions

### Errata

None.

### Deviations

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | Theorems 1.1, 1.2 | scope | `restricted_three_ap_bound`, `restricted_kap_bound_quasipoly` |
| 2 | Theorem 1.2; Remark 7.2 | scope | `restricted_kap_bound_quasipoly`, `restricted_four_ap_bound_polynomial`, `restricted_kap_bound_tower` |
| 3 | Remark 7.2; results table | interpretation | `restricted_four_ap_bound_polynomial`, `restricted_kap_bound_tower` |
| 4 | Section 5 preamble; Corollary 3.5 | convention | `HasInverseBound` |
| 5 | Section 1.2; Lemma 2.1 | convention | `gowersNorm` |
| 6 | Definition 4.1; Theorem 4.5 | encoding | `IsCombDirections`, `affineCombMap`, `polynomial_constant_partition` |
| 7 | Section 7.1 | proof supplement | `restricted_four_ap_bound_polynomial` |
| 8 | Corollary 3.5; Proposition 5.1, Steps 2-3 | proof supplement | none (internal) |
| 9 | Propositions 6.1-6.6 | proof supplement | none (internal) |
| 10 | Section 1, definition of $`r_{p,k}(n)`$; Propositions 6.3, 6.5, 6.6 | proof supplement | none (internal) |
| 11 | eq. (parameters); Lemmas 2.2, 2.3, 2.6 | proof supplement | none (internal) |
| 12 | Proposition 8.2 | interpretation | `small_alphabet_obstruction` |
| 13 | Theorem 1.2; Remark 7.2 | scope | `restricted_kap_bound_quasipoly_unconditional`, `restricted_four_ap_bound_polynomial_unconditional`, `restricted_kap_bound_tower_unconditional` |

1. **Theorems 1.1 and 1.2 (`thm:main-k3`, `thm:main-general`), lines 104-123.** Scope. The paper
   calls the constants effective. The Lean statements assert only that the constants exist;
   effectivity is not formalized. No other effect on the statements.

2. **Theorem 1.2 (lines 112-123) and Remark 7.2 (lines 2202-2211).** Scope. These results depend on
   inverse theorems of other papers (Milićević, Theorem 2, lines 1968-1975; Gowers–Green–Manners–Tao,
   Corollary 1.2, lines 1951-1963; Gowers–Milićević, Theorem 8, lines 2129-2144), which the paper
   uses only through their conclusions (lines 125-135). Each is an explicit hypothesis `hinv` of the
   conditional Lean theorem, and none is assumed as an axiom (the unconditional versions of
   deviation 13 use the formalizations of the first two in the `RestrictedAPInverse` modules). Theorem 1.2's constant
   `C_{p,s}` of the inverse theorem is any real number in the hypothesis (enlarging it only weakens
   the hypothesis). The alternative routes of the proof of Theorem 1.2 for `k = 5` (through
   Lemma 7.1) and `k = 4` (lines 2188-2199) are not formalized: the Lean theorem takes the general
   quasipolynomial bound as its hypothesis.

3. **Remark 7.2, lines 2202-2211, and the results table, lines 137-155.** Interpretation. The
   remark states the two further bounds without a range of `n`; the Lean theorems state them for
   all sufficiently large `n`, the convention the paper sets for the table ("bounds are stated for
   sufficiently large dimension `n`", lines 138-139). Each is a separate theorem whose hypothesis is
   the inverse theorem named in the corresponding table row.

4. **Inverse bounds, lines 922-929 and 1377-1386.** Convention. `HasInverseBound p s I` is the
   dimension-independent inverse clause: for every `m ≥ 1`, every 1-bounded `h` on `𝔽_p^m` with
   `‖h‖_{U^s} > t` and `0 < t ≤ 1` correlates at least `I(t)` with `e_p(-P)` for a polynomial `P`
   over `𝔽_p` of total degree at most `s - 1`. The paper's further requirements on `I`
   (nondecreasing, `I(t) ≤ t`) are premises of the results that use it, not part of the
   definition; `I(t) ≤ t` on `(0,1)` follows from the clause itself
   (`RestrictedAP.HasInverseBound.le_self` in
   [`../RestrictedAP/InverseGlue/Basic.lean`](../RestrictedAP/InverseGlue/Basic.lean)). The strict
   inequality `‖h‖ > t` and `m ≥ 1` make the hypotheses of the conditional theorems weaker than the
   external theorems' printed forms.

5. **Gowers norm, lines 194-207, and Lemma 2.1, lines 239-274.** Convention. `gowersNorm s f` is
   defined as the `2^s`-th root of the complex modulus of the defining average. By Lemma 2.1 the
   average is a nonnegative real number for `s ≥ 1`, so this is the paper's norm; this is proved as
   `RestrictedAP.gowersCubeAvg_eq_ofReal` in
   [`../RestrictedAP/Basic/GowersNorm.lean`](../RestrictedAP/Basic/GowersNorm.lean). The value at
   `s = 0` is outside the paper and unused.

6. **Definition 4.1 (`def:comb`, lines 995-1011) and Theorem 4.5 (`thm:partition`, lines 1224-1248).**
   Encoding. An affine combinatorial embedding is given by its base point `a` and its directions `v`
   with the predicate `IsCombDirections v` (each `v_j ∈ {0,1}^n` nonzero, disjoint supports) and the
   map `affineCombMap a v t = a + Σ t_j v_j`. A partition of `𝔽_p^n` is a type-indexed family of such
   maps with every point in exactly one image. The explicit constants `c_{p,R,d}` and `N_{p,R,d}` are
   the printed ones.

7. **Section 7.1, lines 1958-1963.** Proof supplement. The paper normalizes the
   Gowers–Green–Manners–Tao bound to `I(t) = c_p min{t,1/2}^{B_p}` and states that `I(t) ≤ t` "once
   `c_p ≤ 2^{-B_p+1}`". This uses `B_p ≥ 1`, which the paper leaves implicit. It holds for the exponent
   of any valid inverse bound of this form, and `B_p` may in any case be enlarged. The Lean theorem `restricted_four_ap_bound_polynomial` keeps the
   printed range `B ≥ 0`: for `0 ≤ B < 1` its hypothesis cannot hold (every inverse bound satisfies
   `I(t) ≤ t`), so the statement holds trivially there. See `RestrictedAP.one_le_of_hasInverseBound_powMin`
   in [`../RestrictedAP/InverseGlue/Concrete.lean`](../RestrictedAP/InverseGlue/Concrete.lean).

8. **Corollary 3.5 (lines 922-984) and Proposition 5.1, Steps 2-3 (lines 1457-1525).** Proof
   supplement. The inverse clause and the partition hypothesis are stated on `𝔽_p^m` and applied to
   coordinate faces `𝔽_p^S`; the identification of `𝔽_p^S` with `𝔽_p^{|S|}` (Gowers norms,
   polynomial degrees, correlations and affine combinatorial subspaces correspond) is proved here,
   e.g. `RestrictedAP.gowersNorm_faceRestrict` in
   [`../RestrictedAP/Transfer/Carrier.lean`](../RestrictedAP/Transfer/Carrier.lean). No effect on
   the stated theorems.

9. **Propositions 6.1-6.6, lines 1587-1928.** Proof supplement. Propositions 6.1 and 6.2 conclude
   "for sufficiently large `n`", and Propositions 6.3, 6.5 and 6.6 apply them with
   `α = r_{p,k}(n)`, which depends on `n`. The proofs show, without stating it, that the threshold on
   `n` and the constants are independent of `α`; the Lean versions state this uniformity explicitly
   (the constants and the threshold precede `n` and `α`), e.g.
   `RestrictedAP.polynomial_density_bound_of_kappa_eq_one` in
   [`../RestrictedAP/Conversion/Polynomial.lean`](../RestrictedAP/Conversion/Polynomial.lean). The
   steps "after enlarging constants" are carried out explicitly, e.g. the shift lemma
   `RestrictedAP.mul_exp_iterate_le` in
   [`../RestrictedAP/Conversion/Iterates.lean`](../RestrictedAP/Conversion/Iterates.lean) for
   Proposition 6.6. No effect on the stated theorems.

10. **Definition of `r_{p,k}(n)`, lines 100-102, and the applications at `α = r_{p,k}(n)` in
    Propositions 6.3, 6.5, 6.6.** Proof supplement. The paper uses that the maximal density is
    attained by a restricted-AP-free set and is positive; both are proved here
    (`RestrictedAP.exists_isRestrictedAPFree_eq_restrictedAPDensity` and
    `RestrictedAP.restrictedAPDensity_pos` in
    [`../RestrictedAP/Density/Basic.lean`](../RestrictedAP/Density/Basic.lean)). The distinctness of
    the points of a nontrivial restricted progression, which the paper proves at lines 96-99, is
    formalized there as `RestrictedAP.progression_point_injective`. No effect on the stated theorems.

11. **Parameters (eq. `parameters`, lines 218-226) and Lemmas 2.2, 2.3, 2.6.** Proof supplement.
    Elementary facts used without proof are proved here: `0 < q_p ≤ 1` and `0 < θ_{p,k} < 1`
    (`RestrictedAP.qP_pos`, `RestrictedAP.qP_le_one`, `RestrictedAP.thetaPK_mem_Ioo` in
    [`../RestrictedAP/Prob/Parameters.lean`](../RestrictedAP/Prob/Parameters.lean)); the character
    properties of `e_p`, by identifying it with Mathlib's standard additive character
    (`RestrictedAP.ep_eq_stdAddChar` in
    [`../RestrictedAP/Fourier/Basic.lean`](../RestrictedAP/Fourier/Basic.lean)); and the numerical
    bound on `log 2` in Lemma 2.6, from Mathlib's `Real.log_two_lt_d9`. No effect on the stated
    theorems.

12. **Proposition 8.2 (`prop:small-alphabet-obstruction`), lines 2299-2302.** Interpretation. The
    paper concludes that no analogue of the local cube inequality, with any fixed positive retention
    and any fixed Gowers order, can hold for all inputs over a smaller alphabet. The third conjunct
    of `RestrictedAP.small_alphabet_obstruction` reads an analogue as the inequality
    `‖Λ_D(f)‖^e ≤ 𝔼_S 𝔼_z ‖(f_i)_{S,z}‖_{U^r}^{2^r}` for all `n`, all 1-bounded `f` and every index
    `i`, with retention `θ ∈ (0,1]`, order `r ≥ 2` and any power `e > 0`, and states that it fails.
    Comparisons with a multiplicative constant are also excluded, by the second conjunct
    (correlation `1` for every `n`, face mass tending to `0`). No other effect on the statement.

13. **Theorem 1.2 and Remark 7.2 without the inverse hypotheses.** Scope. Three further theorems
   state these bounds without the hypothesis `hinv`. The inverse theorems they need are proved in
   the `RestrictedAPInverse` modules of this repository: Milićević, Theorem 2, as
   `RestrictedAPInverse.uk_inverse_quasipoly`, and Gowers–Green–Manners–Tao, Corollary 1.2, as
   `RestrictedAPInverse.u3_inverse_odd`. In `restricted_kap_bound_quasipoly_unconditional` the
   exponent `A ≥ 1` is existentially quantified, since the paper's `A` is the unspecified exponent
   of Milićević's theorem. In `restricted_four_ap_bound_polynomial_unconditional` the exponent is
   `B_p = B₀ p³` for one absolute `B₀ > 0` chosen before `p`, the form `B_p = O(p³)` of
   lines 1951-1957. `restricted_kap_bound_tower_unconditional` states the fallback bound for every
   fixed height `h ≥ 1` (Remark 7.2 uses the height `h_{k-1}` of the Gowers–Milićević theorem) and
   is derived from the unconditional Theorem 1.2 bound, which is eventually stronger; the
   Gowers–Milićević theorem is not used. The conditional theorems are unchanged.

## The revision of December 17, 2026 and [PIT26]

The revision of December 17, 2026 of the manuscript (LaTeX source SHA-256
`7690e1bbb24fd81c44af51d2c882a1b0ec5a18c29a9d6b4dccb2a4616bd80d2b`) and hexagon 2612.01742v1 ([PIT26],
*Polynomial inverse theorems for the Gowers norms over prime fields of high characteristic*) are not
included in this repository; line numbers refer to their LaTeX sources. As for the
`RestrictedAPInverse` modules, departures of the `RestrictedKAP` proofs from the printed arguments
of [PIT26] are described in the comments at the declarations concerned, and possible errors noticed
in [PIT26] have not been independently verified, so none is listed here.

14. **Revised Theorem 1.2 (`thm:main`, lines 111-131), rows `4 ≤ k ≤ p`.** Convention.
    `restricted_kap_bound_polynomial_unconditional` asserts that some `B ≥ 0` and `C` give
    `r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}` with `K = k (2^{k-1} + B)` for all sufficiently large
    `n`. The paper's `B` is the exponent `C_{p,k-1}` of [PIT26], Theorem 1.1, which [PIT26] does not
    make explicit; in Lean it is existentially quantified, and it is the exponent that
    `polynomial_inverse_theorem` produces at `s = k - 1`. The table's row `k = 4` (input `GGMT`,
    `C_{p,3} = B_p`) is the case `k = 4` of the same theorem: at `s = 3` the exponent of [PIT26] is
    that of the `U^3` inverse theorem `RestrictedAPInverse.u3_inverse_odd`. The row `k = 3` is
    `restricted_three_ap_bound`, unchanged; `RestrictedKAP.main_bounds` states all rows together.

15. **[PIT26], Theorem 1.1 (`main`, lines 57-67).** Convention. The constants are `0 < c ≤ 1` and
    `C ≥ 0` instead of `c_{p,s}, C_{p,s} > 0`; the two forms are equivalent for `0 < δ ≤ 1`, since
    `c` can be decreased and `C` increased. A classical polynomial of total degree at most `s - 1`
    is an `MvPolynomial (Fin n) (ZMod p)` of total degree at most `s - 1`, evaluated at `x`, as
    lines 68-69 describe ("represented by an ordinary polynomial in `n` coordinates"); every `n ≥ 0`
    is allowed, as printed.

16. **[PIT26], Theorem 1.3 (`pencil`, lines 130-139).** Scope and convention. Only the first
    conclusion, `Det_d`, is a compared theorem (`common_physical_factors_det`). The second, `Ran_d`,
    is proved as `RestrictedKAP.PIT.common_physical_factors_ran`, but its statement uses a
    distribution on subspaces (`RestrictedKAP.PIT.RandomSubspace`) that has not been frozen. The
    linear map `T : Λ → W_{[d]}` is a function `T` from a finite `𝔽_p`-space `Λ` to the forms on
    `∏ᵢ Gᵢ` (finite `𝔽_p`-spaces `Gᵢ`) that is additive in `a`, each `T_a` being additive in every
    coordinate (`IsCoordForm p univ`); over `𝔽_p` additivity is linearity. `O_{p,d}(·)` is a
    constant `C > 0` depending only on `p` and `d`, chosen before the spaces; "forms on nonempty
    proper subsets" are forms `φ_j` on supports `J_j` with `J_j ≠ ∅` and `J_j ≠ [d]`; "the ideal
    contains the whole image" is `InFormIdeal p J φ (T a)` for every `a`, the multidegree-`(1,…,1)`
    span `(B)_{[d]}` of lines 114-117. `partitionRank` is the least `r` with a decomposition into at
    most `r` partition products (`0` if there is none, which cannot happen for `d ≥ 2`).

## Differences in the proof route

- Corollary 3.5 is not formalized as a separate statement: Proposition 5.1 repeats its averaging
  argument, as the paper does ("As in Corollary 3.5", lines 1465-1466).
- Lemma 2.5 (Cauchy–Schwarz for cubes) is proved by peeling one coordinate with Lemma 2.4 and a
  weighted Jensen inequality, instead of the paper's induction on the statements `Q_r`.
- Step 3 of Proposition 8.2 shows that a nonconstant label has a norm deficit with an iterated
  difference operator instead of the Fourier transform on `𝔽_p`.
- Lemma 3.2 is proved in a slightly stronger form: only the direction laws in the other slots need
  to be nonnegative.
- Propositions 6.1-6.6 are proved for an abstract set of achievable (dimension, density) pairs and
  applied to restricted-AP-free sets through Proposition 5.1.

## Outside the scope of the formalization

Proposition 8.1 (`prop:no-integer-embedding`), Lemma 7.1 (`lem:external-classicality`), the
alternative routes of the proof of Theorem 1.2 for `k = 4` and `k = 5`, and the remarks are not
formalized; no compared theorem depends on them.

## Sources used only as references

Gowers–Milićević, arXiv:2002.11667v4, Theorem 8, and Milićević, arXiv:2410.08966v2 (only for the
unformalized `k = 5` route). Theorem 8 enters only through the hypothesis `hinv` of
`restricted_kap_bound_tower`, in the form printed in the paper (lines 2129-2144); it is not
formalized, and its statement was not compared with the preprint.

Gowers–Green–Manners–Tao, *Marton's conjecture in abelian groups with bounded torsion*
(arXiv:2404.02244v2), Corollary 1.2, and Milićević, arXiv:2609.33733v2, Theorem 2, enter the
conditional theorems only through `hinv`, in the forms printed in the paper (lines 1951-1963,
1968-1975). They are formalized, against the pinned preprints, in the `RestrictedAPInverse` modules of this
repository, and the unconditional theorems of deviation 13 use those formalizations. This record
covers the paper only: departures of `RestrictedAPInverse` from its sources are described in the
comments at the declarations concerned, and possible errors noticed in those sources have not yet
been independently verified, so none is listed here.
