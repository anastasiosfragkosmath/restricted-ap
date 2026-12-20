module

public import RestrictedKAP.Bounds.Unconditional
public import RestrictedAP.Proof.ThreeAPBound
public import RestrictedKAP.PIT.RanFinalProved

/-!
# Theorem 1.2 of the revision (Main bounds), all rows

| Range | Bound | Lean |
|---|---|---|
| `k = 3` | `C (log n)^{-1/17}` | `RestrictedAP.restricted_three_ap_bound` (base, proved; used here through its proof `RestrictedAP.Proof.restricted_three_ap_bound_explicit`) |
| `4 ≤ k ≤ p` | `C (log log n)^{-1/(K_{p,k}-1)}` | `restricted_kap_bound_polynomial_unconditional` |

`restricted_kap_bound_polynomial_unconditional` is in `PIT/RanFinalProved.lean`, downstream of
the general-arity proof of the ledger halving (`PIT/GenAll.lean`).
-/

@[expose] public section

open Filter Topology

namespace RestrictedKAP

open RestrictedAP

/-- **Theorem 1.2 (Main bounds), revision of December 17, 2026.** -/
theorem main_bounds (p : ℕ) [Fact p.Prime] :
    (3 ≤ p → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      restrictedAPDensity p 3 n ≤ C * Real.log (n : ℝ) ^ (-(1 : ℝ) / 17)) ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ p →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        restrictedAPDensity p k n ≤
          C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) :=
  ⟨fun hp => RestrictedAP.Proof.restricted_three_ap_bound_explicit p hp,
    fun k hk hkp => restricted_kap_bound_polynomial_unconditional p k hk hkp⟩

end RestrictedKAP
