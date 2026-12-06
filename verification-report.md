# Verification boundary and reproducible checks

This file records local checks, including a local Comparator run; it does not claim a registry
verification. Verification evidence applies to the exact commit that was checked.

## Local Lean checks

With the pinned `lean-toolchain` (`leanprover/lean4:v4.35.0`) and the committed `lake-manifest.json` (Mathlib,
commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), run:

```sh
lake exe cache get
lake build
python3 -B scripts/test_proof_policy.py
python3 -B scripts/check_proof_policy.py
```

The first command downloads Mathlib's prebuilt files. `lake build` compiles all 76 Lean files of
this repository: the library `RestrictedAP`, `Challenge` and `Solution`. Every declaration is checked by
the Lean kernel when its module is compiled. The only `sorry` warnings are the seven intentional
placeholders of `Challenge.lean`.

`scripts/test_proof_policy.py` tests the rejection behaviour of the policy checker.
`scripts/check_proof_policy.py`:

- scans every Lean file of the repository, with comments and string literals masked, for `sorry`,
  `admit`, the `stop` tactic, `axiom`, `opaque`, `unsafe` code, `implemented_by`, `extern`,
  `native_decide`, `#eval`, `#exit`, macros, elaborators, initializers and kernel-bypassing options,
  and checks that every Lean file is a module;
- checks that the seven placeholders of `Challenge.lean` are the bodies of the seven compared theorems
  and that `Challenge.lean` and `Solution.lean` contain only the expected commands;
- checks that `Challenge.lean`, `Solution.lean` and `RestrictedAP/Frozen/` state the same seven
  theorems, character for character, that `RestrictedAP/Frozen/Definitions.lean` has the imports of
  `Challenge.lean` and repeats its eighteen definitions byte for byte (docstrings included) and
  nothing else, that `RestrictedAP/Frozen/` holds only that module and the seven theorem files,
  that `Solution.lean` and the frozen files prove each theorem by its proof in
  `RestrictedAP/Proof/`, and that
  [`comparator.json`](comparator.json) names exactly these theorems and the standard axioms;
- prints `#print axioms` for the seven theorems of `Solution.lean` and for 19 declarations of the
  library (the seven frozen theorems and the main supporting results) and requires each to depend only
  on `propext`, `Classical.choice` and `Quot.sound`.

`Solution.lean` states the theorems under the same names as `Challenge.lean`. Its imports bring
Mathlib's `Field (ZMod p)` instance into scope, which `Challenge.lean` does not import; the line
`attribute [-instance] ZMod.instField` in `Solution.lean` removes it there, so that the statements
elaborate to the same terms as in `Challenge.lean`. During development the fully elaborated types
(`set_option pp.all true`) of the seven theorems in `Challenge.lean`, `Solution.lean` and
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
```

with `lake env lean <file>`.

Recorded local checks (2026-12-06, on a MacBook Pro (M4 Pro, 24 GB) running macOS):

- a build of this tree with empty project build files, its Mathlib dependencies provisioned from a
  local copy of the pinned packages instead of `lake exe cache get`, completed with 9,125 jobs; the only
  `sorry` warnings were the seven of `Challenge.lean`;
- `scripts/test_proof_policy.py` passed its 20 tests;
- `scripts/check_proof_policy.py` passed the source, statement and configuration checks, and each audited
  declaration reported exactly `propext`, `Classical.choice` and `Quot.sound`;
- `lake env leanchecker --fresh Solution`, which replays every declaration of the import closure of
  `Solution` (Mathlib included) in Lean's kernel, exited with status 0;
- `lake comparator --inadvisably-no-sandbox` (below) printed `Your solution is okay!`: the seven
  theorems of `Solution.lean` have exactly the statements of `Challenge.lean`, every constant they
  depend on is identical in both exports, only the permitted axioms are used, and NanoDa and Lean's
  kernel accept the solution export. With `--paranoid`, which adds every checker bundled with the
  toolchain, `leanchecker-paranoid`, lean4lean, con-leche and con-ron accepted it as well (the
  v4.35.0 builds of these checkers; Palomar's own runs use con-ron and con-leche from Lean
  4.37.0-rc2 for this toolchain).

## Comparator and NanoDa

[`comparator.json`](comparator.json) configures Comparator for the challenge module `Challenge` and the
solution module `Solution`, the seven compared theorems, the permitted axioms `propext`, `Quot.sound`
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

The external inverse theorems used by Theorem 1.2 and by the two table rows are hypotheses of those
theorems, not proved results; see the [semantic audit](semantic-audit.md) and the
[errata and deviations](docs/ERRATA-AND-DEVIATIONS.md).
