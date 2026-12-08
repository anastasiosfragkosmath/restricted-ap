module

public import RestrictedAPInverse.Rank.ConvMain
public import RestrictedAPInverse.Rank.InnerFromStrong
public import RestrictedAPInverse.Rank.StrongInd

/-!
# The coupled induction: `Strong(k)` for every `k`

The coupled induction of the proof of Theorems 1-4 ([LukaRank] L232-L263): by strong induction on `k`, `Strong(j)` for `j ≤ k+1` gives `Inner(k)` (`innerInv_of_strong`),
`Columns(k)` (`columnsInv_zero`, `columnsInv_succ`), hence `Conv(k+1, k+1)` (`convInv_of`), hence `Weak(k+2)`
(`weakInv_of_conv`), hence `Strong(k+2)` (`strongInv_of_weak`). The bases are `strongInv_zero` and `strongInv_one`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Rank

/-- `Strong(j)` for all `j ≤ a+1` gives `Columns(a+1)` in the source's indices, i.e. `ColumnsInv a`
(`columnsInv_zero` for `a = 0`, `innerInv_of_strong` and `columnsInv_succ` otherwise). -/
theorem columnsInv_of_strong (a : ℕ) (h : ∀ j ≤ a + 1, StrongInv j) : ColumnsInv a := by
  cases a with
  | zero => exact columnsInv_zero
  | succ a' => exact columnsInv_succ a' (innerInv_of_strong a' (fun j hj => h j (by omega)))

/-- **`LukaRank.coupled-induction`** (one turn of the coupled induction): `Strong(j)` for all `j ≤ a+1` gives `Weak(a+2)`
(`Inner`, `Columns`, `Conv`, then `weakInv_of_conv`). -/
theorem weakInv_of_strong_le (a : ℕ) (h : ∀ j ≤ a + 1, StrongInv j) : WeakInv (a + 2) :=
  weakInv_of_conv (a + 1) (convInv_of a (innerInv_of_strong a h) (columnsInv_of_strong a h) (Fin.last (a + 1)))

/-- **The coupled induction**: `Strong(k)` for every `k` (the statement of the frozen
`RestrictedAPInverse.LukaRank.strongInvThm`, [LukaRank] L239-L241), by strong induction on `k`. -/
theorem strong_inv_thm : ∀ k : ℕ, StrongInv k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact strongInv_zero
    | 1, _ => exact strongInv_one
    | a + 2, ih =>
      have hW : WeakInv (a + 2) := weakInv_of_strong_le a (fun j hj => ih j (by omega))
      refine strongInv_of_weak (a + 2) (fun j hj => ?_)
      rcases Nat.lt_or_ge j (a + 2) with hlt | hge
      · exact strongInv_imp_weakInv (ih j hlt)
      · have : j = a + 2 := le_antisymm hj hge
        subst this
        exact hW

end RestrictedAPInverse.Rank
