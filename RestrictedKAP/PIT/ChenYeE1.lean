module

public import RestrictedKAP.PIT.ChenYeE1a
public import RestrictedKAP.PIT.ChenYeE1b
public import RestrictedKAP.PIT.ChenYeE1c
public import RestrictedKAP.PIT.ChenYeE1d
public import RestrictedKAP.PIT.ChenYeE1e
public import RestrictedKAP.PIT.ChenYeE1f

/-!
# Chen-Ye over an arbitrary finite field `E`: first half (umbrella file)

Everything in namespace `RestrictedKAP.PIT.ChenYe.E`, parallel to the `ZMod p` originals:

* `ChenYeE1a`: `isFormOnE_*` closure lemmas, `sliceLin`, `expect_psiE_slice`, `biasE_eq_expect_ind`,
  `biasE_real`, `biasE_mul_le` (subadditivity of the bias), `PRLE_add`, `PRLE_mono`,
  `PRLE_zero_iff`, `PRLE_neg`, `PRLE_sub`  (`partitionRankLE_add` over `E`).
* `ChenYeE1b` (`ChenYeBasic`): `arankE_le_of_PRLE` (`ar ≤ pr`), `matrix_caseE`.
* `ChenYeE1c` (`ChenYeHalf`): `arank_ge_halfE`, `biasE_eq_density`.
* `ChenYeE1d` (`ChenYeLovett`): `arank_add_leE`, `arank_comp_leE`, `lem_analytic_quotientE`.
* `ChenYeE1e` (`ChenYeFibers`): `weakinverseE_mixed` (Milicevic over `E` in `MixedLinearMapE` form),
  `prop_fibersE`.
* `ChenYeE1f` (`ChenYeAllThree`): `prop_all_threeE`.

The vocabulary `MixedLinearMapE`, `fiberRank` is that of `ChenYeE2Defs`.
-/

