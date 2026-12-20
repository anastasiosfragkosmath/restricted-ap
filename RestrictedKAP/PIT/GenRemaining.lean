module

public import RestrictedKAP.PIT.GenFinal
public import RestrictedKAP.PIT.GenUInit
public import RestrictedKAP.PIT.GenUOut
public import RestrictedKAP.PIT.GenHOut
public import RestrictedKAP.PIT.GenHInit
public import RestrictedKAP.PIT.GenHStage
public import RestrictedKAP.PIT.GenUStageTable

/-!
# What remains for `ledger_halving` (and the full `main_bounds`)

Four of the six components of `HalvingComponents p d` are proved for every `d`
(`uInitStmt`, `uOutStmt`, `hInitStmt`, `hOutStmt`); the halving stage follows from the
peeling statement (`hStageStmt_of_peel`) and the unary-reduction stage from the certificate
statement (`uStageStmt_of_cert`). So everything reduces to `UCertStmt p d` and `PeelStmt p d`
at arities `5 ≤ d < p`, given `Combined p q` for `q < d`.
-/

@[expose] public section

namespace RestrictedKAP.PIT.Gen

open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger

theorem halvingComponents_of_cert_peel {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hcert : UCertStmt p d) (hpe : PeelStmt p d) : HalvingComponents p d :=
  ⟨uInitStmt p d, uStageStmt_of_cert hcert, uOutStmt p d, hInitStmt p d,
    hStageStmt_of_peel p d hd hpe, hOutStmt p d⟩

theorem ledger_halving_of_cert_peel (p : ℕ) [Fact p.Prime]
    (h : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) →
      UCertStmt p d ∧ PeelStmt p d) :
    LedgerHalvingStmt p :=
  ledger_halving_of_components p fun d h5 hdp hlow =>
    halvingComponents_of_cert_peel (by omega) (h d h5 hdp hlow).1 (h d h5 hdp hlow).2

end RestrictedKAP.PIT.Gen
