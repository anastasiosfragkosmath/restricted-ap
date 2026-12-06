# Lean verification for *Quantitative bounds for restricted $`k`$-term progressions*

A Lean 4 + Mathlib formalization of the main results of Alex Burgin, Anastasios Fragkos, David
Kruzel, Michael Lacey and Amelia Stokolosa, *Quantitative bounds for restricted $`k`$-term
progressions* ([`sources/restricted_kap_bounds.tex`](sources/restricted_kap_bounds.tex)).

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
in other papers (Milićević; Gowers–Green–Manners–Tao; Gowers–Milićević). As in the paper, these
enter only through their conclusions: each is an explicit hypothesis `hinv` of the corresponding
Lean theorem. None is proved here, and none is assumed as an axiom.

`lake build` compiles the formalization with the pinned toolchain. The source-policy checks
prohibit placeholders and proof-bypass mechanisms in every Lean file of the repository, except the
seven intentional placeholders of `Challenge.lean`. The explicit axiom audit reports only Lean's
standard axioms `propext`, `Classical.choice` and `Quot.sound` for the audited declarations.

The seven results are configured for Comparator ([`comparator.json`](comparator.json)), which
compares the statements in [`Challenge.lean`](Challenge.lean) with the proofs made available through
[`Solution.lean`](Solution.lean). `Challenge.lean` is a statement specification that imports
Mathlib only and has seven intentional placeholders.

This repository reports local Lean verification: the included proofs are checked by Lean's kernel
with the pinned toolchain. The [verification report](verification-report.md) records the scope and
reproducible evidence for that claim, and on which commit the checks were run.

## Main Lean declarations

The review-facing statements, with the definitions they use, are in
[`Challenge.lean`](Challenge.lean). The seven compared theorems are:

- `RestrictedAP.restricted_three_ap_bound` (Theorem 1.1, `thm:main-k3`)
- `RestrictedAP.restricted_kap_bound_quasipoly` (Theorem 1.2, `thm:main-general`)
- `RestrictedAP.restricted_four_ap_bound_polynomial` (results table, $`k = 4`$ row; Remark 7.2)
- `RestrictedAP.restricted_kap_bound_tower` (results table, fixed-height row; Remark 7.2)
- `RestrictedAP.local_cube_inequality` (Theorem 3.1, `thm:general-local-cube`)
- `RestrictedAP.polynomial_constant_partition` (Theorem 4.5, `thm:partition`)
- `RestrictedAP.small_alphabet_obstruction` (Proposition 8.2, `prop:small-alphabet-obstruction`)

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

`Solution.lean` states the seven theorems with the same statements and proves each by its proof in
[`RestrictedAP/Proof/`](RestrictedAP/Proof). The same statements, and every definition they use, are
in [`RestrictedAP/Frozen/`](RestrictedAP/Frozen), in the exact form the author approved before any
proof used them: each theorem in a file of its own, and the eighteen definitions together in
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

## Build and verify

Install the Lean toolchain selected by `lean-toolchain` (via
[elan](https://github.com/leanprover/elan)). Dependencies are pinned in the committed
`lake-manifest.json`; obtain the cache and then build:

```sh
lake exe cache get
lake build
python3 -B scripts/test_proof_policy.py
python3 -B scripts/check_proof_policy.py
```

The cache command downloads Mathlib's prebuilt files and makes the initial build much faster.
`lake build` compiles all 76 Lean files of this repository. Do not run `lake update`
merely to verify this checkout: it is a maintainer operation that changes the dependency lockfile.
The last command scans every Lean file, checks that `Challenge.lean`, `Solution.lean` and
`RestrictedAP/Frozen/` state the same seven theorems, that `RestrictedAP/Frozen/Definitions.lean`
repeats the imports and the eighteen definitions of `Challenge.lean` byte for byte, and checks the
transitive axioms of the audited declarations.

To inspect the axiom report of the compared theorems directly, compile a file containing

```lean
import Solution

#print axioms RestrictedAP.restricted_three_ap_bound
#print axioms RestrictedAP.restricted_kap_bound_quasipoly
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
which is only advisable for code you trust. A local run of that command accepted this repository;
the [verification report](verification-report.md) records it.

## Errata and deviations

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) records every place where the Lean
statements and proofs differ from the paper: 0 errata and 12 deviations. The main ones:

- the paper's constants are called effective; the Lean statements assert only their existence;
- the external inverse theorems of Theorem 1.2 and the two table rows are explicit hypotheses;
- several steps the paper uses without proof are proved here, for example the transport of the
  inverse and partition hypotheses to coordinate faces, the uniformity of the thresholds in
  Propositions 6.1–6.2 in the density, and the positivity and attainment of $`r_{p,k}(n)`$.

## Navigation

- [Paper-facing theorem statements and definitions](Challenge.lean)
- [Frozen statements and definitions of the development](RestrictedAP/Frozen)
- [Local verification report](verification-report.md)
- [Semantic comparison with the paper](semantic-audit.md)
- [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)

## License

The Lean source code and repository documentation are licensed under [Apache-2.0](LICENSE). The
manuscript in [`sources/`](sources) is included for reference; it is not covered by the Apache-2.0
licence, and its copyright stays with its authors.

## Acknowledgement

The proofs were written by AI agents (Claude Opus and Claude Sonnet, in Claude Code) under the
direction of Anastasios Fragkos, who approved every main statement and definition in its exact Lean
form before any proof used it. Statements were compared with the paper by independent reviewing
agents, and every claimed result is checked by Lean; details are in
[`formalization.yaml`](formalization.yaml).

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
