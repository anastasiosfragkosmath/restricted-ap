# Verification boundary and reproducible checks

This file records local checks, including a local Comparator run; it does not claim a registry
verification. Verification evidence applies to the exact commit that was checked.

## Local Lean checks

With the pinned `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`) and the committed `lake-manifest.json` (Mathlib,
commit `b5247b08f113aa4b0a7e8d7eff83846c3a7c672b`), run:

```sh
lake exe cache get
lake build
python3 -B scripts/test_proof_policy.py
python3 -B scripts/check_proof_policy.py
```

The first command downloads Mathlib's prebuilt files. `lake build` compiles all 828 Lean files of
this repository: the library `RestrictedAP` (the modules `RestrictedAP.*`, the inverse theorems
`RestrictedAPInverse.*` on which the three unconditional theorems depend, and the modules
`RestrictedKAP.*` of the revision of December 17, 2026 and of hexagon 2612.01742), `Challenge` and
`Solution`. Every declaration is
checked by the Lean kernel when its module is compiled. The only `sorry` warnings are the
thirteen intentional placeholders of `Challenge.lean`.

`scripts/test_proof_policy.py` tests the rejection behaviour of the policy checker.
`scripts/check_proof_policy.py`:

- scans every Lean file of the repository, with comments and string literals masked, for `sorry`,
  `admit`, the `stop` tactic, `axiom`, `opaque`, `unsafe` code, `implemented_by`, `extern`,
  `native_decide`, `#eval`, `#exit`, macros, elaborators, initializers and kernel-bypassing options,
  and checks that every Lean file is a module;
- checks that the thirteen placeholders of `Challenge.lean` are the bodies of the thirteen compared theorems
  and that `Challenge.lean` and `Solution.lean` contain only the expected commands;
- checks that `Challenge.lean`, `Solution.lean` and `RestrictedAP/Frozen/` state the same thirteen
  theorems, character for character, that `RestrictedAP/Frozen/Definitions.lean` has the imports of
  `Challenge.lean` and repeats its twenty-two definitions byte for byte (docstrings included) and
  nothing else, that `RestrictedAP/Frozen/` holds only that module and the thirteen theorem files,
  that `Solution.lean` and the frozen files prove each theorem by its proof in
  `RestrictedAP/Proof/`, and that
  [`comparator.json`](comparator.json) names exactly these theorems and the standard axioms;
- prints `#print axioms` for the thirteen theorems of `Solution.lean` and for 26 declarations of the
  library (the thirteen frozen theorems, the main supporting results and `RestrictedKAP.main_bounds`) and requires each to depend only
  on `propext`, `Classical.choice` and `Quot.sound`.

`Solution.lean` states the theorems under the same names as `Challenge.lean`. Its imports bring
Mathlib's `Field (ZMod p)` instance into scope, which `Challenge.lean` does not import; the line
`attribute [-instance] ZMod.instField` in `Solution.lean` removes it there, so that the statements
elaborate to the same terms as in `Challenge.lean`. During development the fully elaborated types
(`set_option pp.all true`) of the ten original theorems in `Challenge.lean`, `Solution.lean` and
`RestrictedAP/Frozen/` were compared and found identical, with a script that is not included here.
That comparison ignored the names of auxiliary proofs, and so missed that three definitions
(`gowersNorm`, `tauK`, `partitionConst`) referred to a different auxiliary proof of `Nat.AtLeastTwo 2`
when each definition was in a file of its own; Comparator rejected that layout, and the definitions
were then merged into `RestrictedAP/Frozen/Definitions.lean`. The reproducible check of this equality
is `lake comparator` (below), which compares the exported terms exactly, including every definition
they use.

To check the axioms of the compared theorems by hand, compile a file containing

```lean
import Solution

#print axioms RestrictedAP.restricted_three_ap_bound
#print axioms RestrictedAP.restricted_kap_bound_quasipoly
#print axioms RestrictedAP.restricted_four_ap_bound_polynomial
#print axioms RestrictedAP.restricted_kap_bound_tower
#print axioms RestrictedAP.local_cube_inequality
#print axioms RestrictedAP.polynomial_constant_partition
#print axioms RestrictedAP.small_alphabet_obstruction
#print axioms RestrictedAP.restricted_kap_bound_quasipoly_unconditional
#print axioms RestrictedAP.restricted_four_ap_bound_polynomial_unconditional
#print axioms RestrictedAP.restricted_kap_bound_tower_unconditional
#print axioms RestrictedAP.restricted_kap_bound_polynomial_unconditional
#print axioms RestrictedAP.polynomial_inverse_theorem
#print axioms RestrictedAP.common_physical_factors_det
```

with `lake env lean <file>`.

Recorded local checks (2026-12-07, on a MacBook Pro (M4 Pro, 24 GB) running macOS):

- a build of this tree with empty project build files, its Mathlib dependencies provisioned from a
  local copy of the pinned packages instead of `lake exe cache get`, completed with 9,527 jobs; the only
  `sorry` warnings were the ten of `Challenge.lean`;
- `scripts/test_proof_policy.py` passed its 20 tests;
- `scripts/check_proof_policy.py` passed the source, statement and configuration checks, and each audited
  declaration reported exactly `propext`, `Classical.choice` and `Quot.sound`;
- `lake env leanchecker --fresh Solution`, which replays every declaration of the import closure of
  `Solution` (Mathlib included) in Lean's kernel, exited with status 0;
- `lake comparator --inadvisably-no-sandbox` (below) printed `Your solution is okay!`: the ten
  theorems of `Solution.lean` have exactly the statements of `Challenge.lean`, every constant they
  depend on is identical in both exports, only the permitted axioms are used, and NanoDa and Lean's
  kernel accept the solution export. With `--paranoid`, which adds every checker bundled with the
  toolchain, `leanchecker-paranoid`, lean4lean, con-leche and con-ron accepted it as well (the
  builds of these checkers bundled with the pinned toolchain; a configuration copy with
  `enable_nanoda` off was used for this run, since `--paranoid` runs NanoDa itself).

Recorded local checks for the addition of the revision of December 17, 2026 (2026-12-20, in a Linux
cloud container with 4 cores, on the branch that adds the `RestrictedKAP` modules):

- `lake exe cache get` followed by `lake build` completed with 10,125 jobs; the only `sorry`
  warnings were the thirteen of `Challenge.lean`;
- `scripts/test_proof_policy.py` passed its 20 tests;
- `scripts/check_proof_policy.py` passed the source, statement and configuration checks for the
  828 Lean files, and each of the 13 theorems of `Solution.lean` and the 26 audited declarations of
  the library reported exactly `propext`, `Classical.choice` and `Quot.sound`;
- `lake comparator --inadvisably-no-sandbox`, with `nanoda_bin` of the pinned toolchain on the
  `PATH`, printed `Your solution is okay!`: NanoDa and Lean's kernel accepted the export of the
  thirteen theorems. `leanchecker --fresh` and the `--paranoid` checkers were not run for this
  addition;
- separately, the original non-module `RestrictedKAP` project, built against commit `96ad8c6`,
  completed with 9,759 jobs; it served as the reference for the import environment of each
  module (see [`docs/REVISION-2026-12-17.md`](docs/REVISION-2026-12-17.md)).

## Comparator and NanoDa

[`comparator.json`](comparator.json) configures Comparator for the challenge module `Challenge` and the
solution module `Solution`, the thirteen compared theorems, the permitted axioms `propext`, `Quot.sound`
and `Classical.choice`, and NanoDa (`enable_nanoda: true`). Lake has a built-in `comparator` command
that reads `comparator.json` by default. On Linux, with `bubblewrap` installed (it needs unprivileged
user namespaces or a setuid install) and `nanoda_bin`, which ships with the toolchain, on the `PATH`,
run:

```sh
lake comparator
```

It builds and exports the project inside the sandbox, and checks that the theorems of `Solution.lean`
prove exactly the statements of `Challenge.lean`, that every constant those statements depend on
(the definitions included) is the same term in both exports, that only the permitted axioms are used,
and that the Lean kernel and NanoDa accept the solution. The sandbox needs Linux; elsewhere,
`lake comparator --inadvisably-no-sandbox` runs the same checks without it, which is only advisable
for code one trusts. That is how the run recorded above was made, on macOS. Palomar runs Comparator
itself, in its own sandbox and with a second independent kernel; no Palomar verification is claimed
here.

The external inverse theorems used by Theorem 1.2 and by the two table rows are hypotheses of the
conditional theorems. The three unconditional theorems use Milićević's Theorem 2 and
Gowers–Green–Manners–Tao's Corollary 1.2 as proved in the `RestrictedAPInverse` modules
of this repository; the kernel checks above (the build, the replay of the import closure of
`Solution` and Comparator's export) include those modules and their dependency PFR. See the [semantic audit](semantic-audit.md) and
the [errata and deviations](docs/ERRATA-AND-DEVIATIONS.md).
