module

public import RestrictedKAP.PIT.Induction

/-!
# [PIT26, Theorem 1.1]: the polynomial `U^s` inverse theorem over `𝔽_p`, `p > s - 1`

Proved here by induction on `s` from the base case `inverseHolds_three` (GGMT) and the step
`inverseHolds_succ` (Proposition 1.2). All remaining gaps are in those lemmas.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT

-- `polynomial_inverse_theorem` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end RestrictedKAP.PIT
