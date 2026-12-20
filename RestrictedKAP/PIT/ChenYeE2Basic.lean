module

public import RestrictedKAP.PIT.ChenYeE2Defs
public import RestrictedKAP.PIT.ChenYeSchur
public import RestrictedKAP.PIT.ChenYeKernelInterp
public import RestrictedKAP.PIT.ChenYeAllFour

/-!
# Field-generic lemmas of Chen–Ye, Section 4, for an arbitrary field `F`

These were proved for a general field already (`Schur.lem_line_proof`, ...); they are re-exported
under E-names here.  The exact statements are the ones of `ChenYePartial`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Partial

alias lem_line_E := Schur.lem_line_proof
alias lem_boolean_E := Schur.lem_boolean_proof
alias lem_schur_coefficient_E := Schur.lem_schur_coefficient_proof
alias lem_coefficient_rule_E := AllFour.lem_coefficient_rule_proof
alias lem_kernel_interpolation_E := KernelInterp.lem_kernel_interpolation_proof

end RestrictedKAP.PIT.ChenYe.E
