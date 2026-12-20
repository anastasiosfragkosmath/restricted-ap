# Lean verification for *Quantitative bounds for restricted $`k`$-term progressions*

A Lean 4 + Mathlib formalization of the main results of Alex Burgin, Anastasios Fragkos, David
Kruzel, Michael Lacey and Amelia Stokolosa, *Quantitative bounds for restricted $`k`$-term
progressions*, manuscript, version of December 3, 2026. The manuscript is not included in this
repository. Line numbers cited in the Lean files and the documentation refer to its LaTeX source,
whose SHA-256 is `567eda51ec60a06aa6e36e464204bfa9df055414f91417ebc43dc4e644300810`.

The repository also formalizes the paper's revision of December 17, 2026, whose Theorem 1.2 improves
the bounds for $`4 \le k \le p`$ to $`C(\log\log n)^{-c}`$, together with the result it now uses:
the polynomial $`U^s`$ inverse theorem over $`\mathbb{F}_p`$ for $`p > s - 1`$ of hexagon 2612.01742
([PIT26]). See [The revision of December 17, 2026](#the-revision-of-december-17-2026).

## Main results

Let $`p`$ be a prime and $`3 \le k \le p`$. A *restricted $`k`$-term progression* in
$`\mathbb{F}_p^n`$ is a progression

```math
x,\ x+d,\ \ldots,\ x+(k-1)d \qquad \text{with } d \in \lbrace 0, 1, \ldots, k-1 \rbrace^n \setminus \lbrace 0 \rbrace,
```

and $`r_{p,k}(n)`$ is the largest density of a subset of $`\mathbb{F}_p^n`$ containing no such
progression. The following results have been formally verified in Lean.

**Theorem 1.1.** For every prime $`p \ge 3`$ there is a constant $`C_p`$ such that

```math
r_{p,3}(n) \le C_p\,(\log n)^{-1/17} \qquad \text{for all } n \ge 2.
```

**Theorem 1.2.** Let $`4 \le k \le p`$. If the quasipolynomial $`U^{k-1}`$ inverse theorem holds
with exponent $`A \ge 1`$, there are constants $`C, c \gt 0`$ such that, for all sufficiently
large $`n`$,

```math
r_{p,k}(n) \le C \exp\bigl[-c\,(\log\log\log n)^{1/A}\bigr].
```

**The $`k = 4`$ row of the paper's results table** (Remark 7.2). If a polynomial $`U^3`$ inverse
theorem holds with exponent $`B`$, there is a constant $`C`$ such that, for all sufficiently
large $`n`$,

```math
r_{p,4}(n) \le C\,(\log\log n)^{-1/(31+4B)}.
```

**The fixed-height row of the table** (Remark 7.2). Let $`4 \le k \le p`$. If a $`U^{k-1}`$
inverse theorem with a tower of height $`h`$ holds, there are constants $`C`$ and $`c \gt 0`$
such that, for all sufficiently large $`n`$,

```math
r_{p,k}(n) \le C\,\bigl(\log^{(h+2)} n\bigr)^{-c},
```

where $`\log^{(m)}`$ is the $`m`$-fold iterated logarithm.

**Theorem 3.1** (the local cube inequality). Let $`s = k-1`$. For all
$`f_0, \ldots, f_s : \mathbb{F}_p^n \to \mathbb{C}`$ bounded by $`1`$ and every index
$`i \in \lbrace 0, \ldots, s \rbrace`$,

```math
\bigl|\Lambda_{k,n}(f_0, \ldots, f_s)\bigr|^{2^s}
  \le \mathbb{E}_{S \sim \mathrm{Bern}(\theta_{p,k})}\,
      \mathbb{E}_{z \in \mathbb{F}_p^{\bar S}}\,
      \bigl\|(f_i)_{S,z}\bigr\|_{U^s(\mathbb{F}_p^S)}^{2^s},
```

where $`\Lambda_{k,n}`$ is the restricted progression average, the random set $`S`$ contains each
coordinate independently with probability $`\theta_{p,k}`$, and $`(f_i)_{S,z}`$ is the
restriction of $`f_i`$ to the coordinate face with free coordinates $`S`$ and the remaining
coordinates fixed to $`z`$.

**Theorem 4.5** (the simultaneous polynomial-constant partition). Let $`R, d \ge 1`$, and let
$`c_{p,R,d}`$ and $`N_{p,R,d}`$ be the paper's explicit constants and thresholds. For every
$`n \ge N_{p,R,d}`$, any $`R`$ polynomials over $`\mathbb{F}_p`$ in $`n`$ variables of degree at
most $`d`$ are all constant on each part of one partition of $`\mathbb{F}_p^n`$ into affine
combinatorial subspaces of dimension at least $`c_{p,R,d}\, n^{1/d!}`$, and

```math
c_{p,R,d} \gt \frac{1}{8(pR)^2}.
```

**Proposition 8.2.** For a nonempty step alphabet with fewer than $`k`$ elements, no analogue of
the local cube inequality holds.

Theorem 1.1 uses no external input: its inverse theorem, the elementary Fourier inverse for the
$`U^2`$ norm, is proved here. Theorem 1.2 and the two table rows depend on inverse theorems proved
in other papers (Milićević; Gowers–Green–Manners–Tao; Gowers–Milićević). In the three conditional
Lean theorems above, as in the paper, these enter only through their conclusions: each is an
explicit hypothesis `hinv` of the Lean theorem, and none is assumed as an axiom.

**The revision of December 17, 2026.** The following results have also been formally verified in
Lean, without hypotheses; see [`docs/REVISION-2026-12-17.md`](docs/REVISION-2026-12-17.md).

- **Theorem 1.2 of the revision**, rows $`4 \le k \le p`$
  (`RestrictedAP.restricted_kap_bound_polynomial_unconditional`): there are $`B \ge 0`$ and $`C`$
  such that, for all sufficiently large $`n`$,
  ```math
  r_{p,k}(n) \le C\,(\log\log n)^{-1/(K-1)}, \qquad K = k\,(2^{k-1} + B),
  ```
  where $`B`$ is the exponent of the polynomial $`U^{k-1}`$ inverse theorem below. The row
  $`k = 3`$ is Theorem 1.1 above; `RestrictedKAP.main_bounds` states all rows together.
- **[PIT26], Theorem 1.1** (`RestrictedAP.polynomial_inverse_theorem`): for $`s \ge 3`$ and a prime
  $`p > s - 1`$ there are $`0 \lt c \le 1`$ and $`C \ge 0`$ such that every
  $`f : \mathbb{F}_p^n \to \mathbb{C}`$ bounded by $`1`$ with $`\|f\|_{U^s} \ge \delta`$,
  $`0 \lt \delta \le 1`$, satisfies $`|\mathbb{E}_x f(x) e_p(-P(x))| \ge c\,\delta^C`$ for some
  classical polynomial $`P`$ of total degree at most $`s - 1`$, uniformly in $`n`$.
- **[PIT26], Theorem 1.3, part $`\mathrm{Det}_d`$** (`RestrictedAP.common_physical_factors_det`):
  for $`p \ge 5`$ and $`2 \le d \lt p`$, the $`d`$-linear forms $`T_a`$ of a linear family lie in the
  ideal of $`O_{p,d}(\mathbb{E}_a \operatorname{pr} T_a)`$ fixed forms on nonempty proper subsets of
  the coordinates.

The induction of [PIT26] starts from the $`U^3`$ inverse theorem of Gowers–Green–Manners–Tao, proved
in the `RestrictedAPInverse` modules. These results are in the `RestrictedKAP` modules of this
repository and depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Unconditional versions.** The three bounds are also proved without hypotheses, as three further
Lean theorems; the conditional versions remain in the library unchanged.

- `RestrictedAP.restricted_kap_bound_quasipoly_unconditional`: for a prime $`p`$ and
  $`4 \le k \le p`$ there are $`A \ge 1`$ and $`C, c \gt 0`$ with
  $`r_{p,k}(n) \le C \exp[-c\,(\log\log\log n)^{1/A}]`$ for all sufficiently large $`n`$. The
  exponent $`A`$ is that of Milićević's quasipolynomial $`U^{k-1}`$ inverse theorem.
- `RestrictedAP.restricted_four_ap_bound_polynomial_unconditional`: there is an absolute
  $`B_0 \gt 0`$ such that for every prime $`p \ge 5`$ there is a constant $`C`$ with
  $`r_{p,4}(n) \le C\,(\log\log n)^{-1/(31+4B_0p^3)}`$ for all sufficiently large $`n`$. This uses
  the $`U^3`$ inverse theorem of Gowers–Green–Manners–Tao over $`\mathbb{F}_p`$, with exponent
  $`B = B_0 p^3`$.
- `RestrictedAP.restricted_kap_bound_tower_unconditional`: for a prime $`p`$,
  $`4 \le k \le p`$ and $`h \ge 1`$ there are constants $`C`$ and $`c \gt 0`$ with
  $`r_{p,k}(n) \le C\,(\log^{(h+2)} n)^{-c}`$ for all sufficiently large $`n`$. It is derived from
  the unconditional Theorem 1.2 bound, so the Gowers–Milićević tower inverse theorem is not needed.

The inverse theorems behind the first two are proved in the `RestrictedAPInverse` modules of
this repository (Milićević's Theorem 2 as `RestrictedAPInverse.uk_inverse_quasipoly` and
Gowers–Green–Manners–Tao's Corollary 1.2 as `RestrictedAPInverse.u3_inverse_odd`); see
[The inverse-theorem modules](#the-inverse-theorem-modules).
All three unconditional theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

`lake build` compiles the formalization with the pinned toolchain. The source-policy checks
prohibit placeholders and proof-bypass mechanisms in every Lean file of the repository, except the
thirteen intentional placeholders of `Challenge.lean`. The explicit axiom audit reports only Lean's
standard axioms `propext`, `Classical.choice` and `Quot.sound` for the audited declarations.

The seven original results, the three unconditional theorems and the three results of the revision
are configured for Comparator
([`comparator.json`](comparator.json)), which compares the statements in
[`Challenge.lean`](Challenge.lean) with the proofs made available through
[`Solution.lean`](Solution.lean). `Challenge.lean` is a statement specification that imports
Mathlib only and has thirteen intentional placeholders.

This repository reports local Lean verification: the included proofs are checked by Lean's kernel
with the pinned toolchain. The [verification report](verification-report.md) records the scope and
reproducible evidence for that claim, and on which commit the checks were run.

## Main Lean declarations

The review-facing statements, with the definitions they use, are in
[`Challenge.lean`](Challenge.lean). The seven original compared theorems are:

- `RestrictedAP.restricted_three_ap_bound` (Theorem 1.1, `thm:main-k3`)
- `RestrictedAP.restricted_kap_bound_quasipoly` (Theorem 1.2, `thm:main-general`)
- `RestrictedAP.restricted_four_ap_bound_polynomial` (results table, $`k = 4`$ row; Remark 7.2)
- `RestrictedAP.restricted_kap_bound_tower` (results table, fixed-height row; Remark 7.2)
- `RestrictedAP.local_cube_inequality` (Theorem 3.1, `thm:general-local-cube`)
- `RestrictedAP.polynomial_constant_partition` (Theorem 4.5, `thm:partition`)
- `RestrictedAP.small_alphabet_obstruction` (Proposition 8.2, `prop:small-alphabet-obstruction`)

and the three unconditional theorems `RestrictedAP.restricted_kap_bound_quasipoly_unconditional`,
`RestrictedAP.restricted_four_ap_bound_polynomial_unconditional` and
`RestrictedAP.restricted_kap_bound_tower_unconditional`, stated after the seven in `Challenge.lean`,
followed by the three results of the revision of December 17, 2026:

- `RestrictedAP.restricted_kap_bound_polynomial_unconditional` (Theorem 1.2 of the revision, `thm:main`, rows $`4 \le k \le p`$)
- `RestrictedAP.polynomial_inverse_theorem` ([PIT26], Theorem 1.1)
- `RestrictedAP.common_physical_factors_det` ([PIT26], Theorem 1.3, part $`\mathrm{Det}_d`$)

The two headline bounds read:

```lean
theorem restricted_three_ap_bound (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)
```

```lean
theorem restricted_kap_bound_quasipoly (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (A C₀ : ℝ) (hA : 1 ≤ A)
    (hinv : HasInverseBound p (k - 1) fun t => Real.exp (-(C₀ * Real.log (2 / t) ^ A))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A)))
```

and the three unconditional bounds read:

```lean
theorem restricted_kap_bound_quasipoly_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.exp (-(c * Real.log (Real.log (Real.log (n : ℝ))) ^ (1 / A)))
```

```lean
theorem restricted_four_ap_bound_polynomial_unconditional :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p 4 n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-1 / (31 + 4 * (B₀ * (p : ℝ) ^ 3)))
```

```lean
theorem restricted_kap_bound_tower_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 4 ≤ k)
    (hkp : k ≤ p) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤ C * (Real.log^[h + 2] (n : ℝ)) ^ (-c)
```

`Solution.lean` states the thirteen theorems with the same statements and proves each by its proof in
[`RestrictedAP/Proof/`](RestrictedAP/Proof). The same statements, and every definition they use, are
in [`RestrictedAP/Frozen/`](RestrictedAP/Frozen), in the exact form the author approved before any
proof used them (the statements of the revision await that approval): each theorem in a file of
its own, and the twenty-two definitions together in
[`RestrictedAP/Frozen/Definitions.lean`](RestrictedAP/Frozen/Definitions.lean), whose imports and
definition text are those of `Challenge.lean` byte for byte. One module for the definitions makes
them elaborate to exactly the terms of `Challenge.lean`, which Comparator requires: Lean shares
auxiliary proofs between the declarations of one file.

The development also proves the paper's supporting results: the Fourier toolbox and the elementary
$`U^2`$ inverse theorem (`RestrictedAP.hasInverseBound_two`), Cauchy–Schwarz for cubes
(`RestrictedAP.box_cs`), the binomial mixture and Chernoff bounds, Lemmas 3.2–3.3 and 4.2–4.4, the
density-increment transfer of Proposition 5.1 (`RestrictedAP.density_increment_of_localCube_free`)
and the iteration and conversion arguments of Propositions 6.1–6.6. The
[semantic audit](semantic-audit.md) documents the precise correspondence and the Lean-level
formulation details.

## The inverse-theorem modules

The directory [`RestrictedAPInverse/`](RestrictedAPInverse) holds the inverse theorems: Lean modules
developed as a separate project by the same author and built with the rest of this repository as
one library, `RestrictedAP`. It proves the two external inverse
theorems that the unconditional theorems use, together with the results of other papers that their
proofs rely on:

- `RestrictedAPInverse.u3_inverse_odd`: the $`U^3`$ inverse theorem over $`\mathbb{F}_p`$ for odd
  primes $`p`$ with absolute constants (Gowers–Green–Manners–Tao, Corollary 1.2, via its Appendix C
  and Green–Tao), from the proof of Marton's conjecture for bounded torsion in
  [PFR](https://github.com/teorth/pfr) (`torsion_PFR`);
- `RestrictedAPInverse.uk_inverse_quasipoly`: the quasipolynomial $`U^k`$ inverse theorem for
  $`1 \le k \le p`$ (Milićević, Theorem 2), through the structure theorem for Freiman
  multihomomorphisms, the extension theorem for multilinear maps, the bound for partition rank in
  terms of analytic rank, and a robust Bogolyubov–Ruzsa lemma.

Its main statements are in [`RestrictedAPInverse/Frozen/`](RestrictedAPInverse/Frozen), in the exact
form the author approved before any proof used them. They are not part of the Comparator
configuration, which compares the thirteen results of the paper and of its revision; the kernel checks of `Solution` include
them, since the unconditional theorems depend on them. Line references in its comments, such as
`arXiv:2609.33733v2/multihom2.tex L265`, are line numbers in the LaTeX sources of these pinned arXiv
versions:

| Key | Paper | arXiv |
|---|---|---|
| GGMT2 | Gowers–Green–Manners–Tao, *Marton's conjecture in abelian groups with bounded torsion* | [2404.02244v2](https://arxiv.org/abs/2404.02244v2) |
| Mil26 | Milićević, *A quasipolynomial inverse theorem for the* $`U^k(\mathbb{F}_p^n)`$ *norm in the high characteristic* | [2609.33733v2](https://arxiv.org/abs/2609.33733v2) |
| GM | Gowers–Milićević, *An inverse theorem for Freiman multi-homomorphisms* | [2002.11667v4](https://arxiv.org/abs/2002.11667v4) |
| GT | Green–Tao, *An inverse theorem for the Gowers* $`U^3(G)`$ *norm* | [math/0503014v4](https://arxiv.org/abs/math/0503014v4) |
| QPU4 | Milićević, *Quasipolynomial inverse theorem for the* $`U^4(\mathbb{F}_p^n)`$ *norm* | [2410.08966v2](https://arxiv.org/abs/2410.08966v2) |
| QPU4genab | Milićević, *General inverse theory for the* $`U^4`$ *norm* | [2601.01682](https://arxiv.org/abs/2601.01682) |
| MultilinearExtensions | Gowers–Milićević, *A note on extensions of multilinear maps defined on multilinear varieties* | [1906.04807v1](https://arxiv.org/abs/1906.04807v1) |
| LukaLowCodim | Milićević, *Low-codimensional subvarieties inside dense multilinear varieties* | [2512.14529v1](https://arxiv.org/abs/2512.14529v1) |
| SchSis | Schoen–Sisask, *Roth's theorem for four variables and additive structures in sums of sparse sets* | [1408.2568v1](https://arxiv.org/abs/1408.2568v1) |
| Janzer2 | Janzer, *Polynomial bound for the partition rank vs the analytic rank of tensors* | [1902.11207v3](https://arxiv.org/abs/1902.11207v3) |
| LukaRank | Milićević, *Polynomial bound for partition rank in terms of analytic rank* | [1902.09830v2](https://arxiv.org/abs/1902.09830v2) |
| CrootSisask | Croot–Sisask, *A probabilistic technique for finding almost-periods of convolutions* | [1003.2978v2](https://arxiv.org/abs/1003.2978v2) |

Where a proof in `RestrictedAPInverse` departs from the printed argument, the comment at the
declaration says how; possible errors noticed in these papers have not yet been independently
verified and are not listed in the [errata record](docs/ERRATA-AND-DEVIATIONS.md).

## The revision of December 17, 2026

The directory [`RestrictedKAP/`](RestrictedKAP) formalizes the revision of December 17, 2026 of the
paper (LaTeX source SHA-256 `7690e1bbb24fd81c44af51d2c882a1b0ec5a18c29a9d6b4dccb2a4616bd80d2b`; not
included) and the polynomial inverse theorem of hexagon 2612.01742 ([PIT26], *Polynomial inverse
theorems for the Gowers norms over prime fields of high characteristic*; not included). It proves
Theorem 1.1 of [PIT26] by induction on $`s`$, from the $`U^3`$ inverse theorem
`RestrictedAPInverse.u3_inverse_odd`, through its Proposition 1.2 and the tensor estimates of its
Theorems 1.3 and 1.4 (the Chen–Ye comparison of analytic and partition rank, the matrix stability of
its appendices, and the ledger halving at every arity), and derives the revised Theorem 1.2 from it
with the dyadic iteration of `RestrictedAP/Iteration/Refined.lean`. The modules were developed as a
separate Lake project on top of commit `96ad8c6` of this repository and were added here as
module-system files with their statements unchanged. The
[revision notes](docs/REVISION-2026-12-17.md) give the layout and the details.

## Build and verify

The toolchain is Lean `v4.37.0-rc1` (a release candidate) with Mathlib at commit `b5247b0`
(`b5247b08f113aa4b0a7e8d7eff83846c3a7c672b`). Install the toolchain selected by `lean-toolchain`
(via [elan](https://github.com/leanprover/elan)).

Dependencies are pinned in the committed `lake-manifest.json`; obtain the cache and then build:

```sh
lake exe cache get
lake build
python3 -B scripts/test_proof_policy.py
python3 -B scripts/check_proof_policy.py
```

The cache command downloads Mathlib's prebuilt files and makes the initial build much faster.
`lake build` compiles all 828 Lean files of this repository. Do not run `lake update`
merely to verify this checkout: it is a maintainer operation that changes the dependency lockfile.
The last command scans every Lean file, checks that `Challenge.lean`, `Solution.lean` and
`RestrictedAP/Frozen/` state the same thirteen theorems, that `RestrictedAP/Frozen/Definitions.lean`
repeats the imports and the twenty-two definitions of `Challenge.lean` byte for byte, and checks the
transitive axioms of the audited declarations.

To inspect the axiom report of the compared theorems directly, compile a file containing

```lean
import Solution

#print axioms RestrictedAP.restricted_three_ap_bound
#print axioms RestrictedAP.restricted_kap_bound_quasipoly
#print axioms RestrictedAP.restricted_kap_bound_quasipoly_unconditional
```

with `lake env lean <file>`. Each declaration depends only on `propext`, `Classical.choice` and
`Quot.sound`.

To run Comparator locally with Lake's built-in `comparator` command, which reads
[`comparator.json`](comparator.json) (Linux, with `bubblewrap` installed and `nanoda_bin`, which
ships with the toolchain, on the `PATH`):

```sh
lake comparator
```

Elsewhere, `lake comparator --inadvisably-no-sandbox` runs the same checks without the sandbox,
which is only advisable for code you trust. The [verification report](verification-report.md)
records which runs of that command were made and on which commit.

## Errata and deviations

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) records every place where the Lean
statements and proofs differ from the paper and its revision: 0 errata and 16 deviations (the errata
of [PIT26] are not assessed). The main ones:

- the paper's constants are called effective; the Lean statements assert only their existence;
- the external inverse theorems of Theorem 1.2 and the two table rows are explicit hypotheses of
  the conditional theorems. The conditional fixed-height bound assumes the Gowers–Milićević tower
  inverse estimate, which is not proved here. The unconditional Theorem 1.2 and four-term bound
  use the inverse theorems of Milićević and of Gowers–Green–Manners–Tao, proved in the
  `RestrictedAPInverse` modules of this repository. The unconditional fixed-height bound follows
  from the stronger unconditional quasipolynomial bound of Theorem 1.2, not from a tower inverse
  theorem;
- several steps the paper uses without proof are proved here, for example the transport of the
  inverse and partition hypotheses to coordinate faces, the uniformity of the thresholds in
  Propositions 6.1–6.2 in the density, and the positivity and attainment of $`r_{p,k}(n)`$.

## Navigation

- [Paper-facing theorem statements and definitions](Challenge.lean)
- [Frozen statements and definitions of the development](RestrictedAP/Frozen)
- [Frozen statements of the inverse theorems](RestrictedAPInverse/Frozen)
- [Local verification report](verification-report.md)
- [Semantic comparison with the paper](semantic-audit.md)
- [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)

## License

The Lean source code (the modules `RestrictedAP.*` and `RestrictedAPInverse.*`) and repository
documentation are licensed under [Apache-2.0](LICENSE). The dependencies Mathlib and PFR keep
their own licences. The manuscript formalized here is not part of this repository (see the citation
above); its copyright stays with its authors.

## Acknowledgement

The proofs were written by AI agents (Claude Opus and Claude Sonnet, in Claude Code) under the
direction of Anastasios Fragkos, who approved every main statement and definition in its exact Lean
form before any proof used it (the inverse theorems included). Statements were compared with their sources by
independent reviewing agents, and every claimed result is checked by Lean; details are in
[`formalization.yaml`](formalization.yaml).

The `RestrictedKAP` modules (the revision of December 17, 2026 and [PIT26]) were written by AI
agents (Claude, in Claude Code) under the direction of Michael Lacey, as a separate Lake project on
top of this repository, and added here with their statements unchanged. Their three compared
statements and the four definitions these use are proposed for Anastasios Fragkos's approval.

The organization and verification workflow of this formalization come from the agent skills of
LeanAutoformalizationSkills by Scott Armstrong:

> LeanAutoformalizationSkills by Scott Armstrong,
> <https://github.com/scottnarmstrong/LeanAutoformalizationSkills>, licensed under
> [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The agents followed these skills throughout, among them `lean-orchestrator`, `lean-statement-audit`,
`build-proof-dependency-graph`, `lean-project-architecture` and `lean-public-release`: exact Lean
statements approved by the author and frozen before any proof work, a source-level dependency graph
of the paper, bounded proof tasks, independent audits of every statement and proof assembly, and the
release checks. The copies used were those of revision
[`1837b95`](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/tree/1837b95b3d5a9fd8d311367603902ad7fe261adf)
of the collection, unchanged. The skills themselves are not included in this repository.

The formalization builds on [Mathlib](https://github.com/leanprover-community/mathlib4).
