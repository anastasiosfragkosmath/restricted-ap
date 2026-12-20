module

public import RestrictedKAP.PIT.Defs

/-!
# The two tensor estimates of [PIT26, §1.1]

* **Theorem 1.3 (Common physical factors), part `Det_d`.** Stated below.
* **Theorem 1.3, part `Ran_d`** (random subspaces of a pencil of bounded rank): not yet stated.
* **The relative form of Theorem 1.3** (capture relative to a fixed ideal, with the cost
  accounting of [PIT26, §4]): not yet stated.
* **Theorem 1.4 (Square-free polynomial coordinates)**: not yet stated. It needs "slopes",
  "free coordinates" and relative partition rank modulo a list of proper subgrades; these
  definitions should be fixed with the author before the statement is frozen.
* **Proposition 5.1 (Simultaneous interpolation)**, **Proposition 6.1**: not yet stated.

See `STATUS.md` for the plan.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT

-- `common_physical_factors_det` moved to `RestrictedKAP/PIT/DetProved1.lean`.

end RestrictedKAP.PIT
