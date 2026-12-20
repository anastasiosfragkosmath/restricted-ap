module

public import RestrictedKAP.PIT.RanRaw

/-!
# Theorem 1.3 (Ran), final form

`RanSteps.Raw.ledger_halving` and `common_physical_factors_ran` now live in
`RanFinalProved.lean`, downstream of the general-arity proof `ledger_halving_proved`
(`GenAll.lean`), and are sorry-free.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.RanSteps.Raw

-- `ledger_halving` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end RestrictedKAP.PIT.RanSteps.Raw

namespace RestrictedKAP.PIT.CommonFactors

-- `common_physical_factors_ran` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end RestrictedKAP.PIT.CommonFactors
