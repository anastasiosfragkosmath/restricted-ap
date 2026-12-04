module

public import RestrictedAP.Proof.PolynomialConstantPartition
public import RestrictedAP.Transfer.Defs

/-!
# Theorem 4.5 supplies the partition hypothesis of Proposition 5.1

As in the proofs of Theorems 1.1/1.2 (lines 2150-2155 and 2173-2177): take `R = 1`, `d = k - 2`,
`κ = 1 / (k-2)!`, `c₀ = c_{p,1,k-2}`, `m₀ = N_{p,1,k-2}`.
-/

public section

namespace RestrictedAP

/-- The partition constant is positive for `R = 1`, `d ≥ 1`. -/
theorem partitionConst_pos (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 1 ≤ d) :
    0 < partitionConst p 1 d := by
  have h := (RestrictedAP.Proof.polynomial_constant_partition_explicit p 1 d le_rfl hd).1
  have h0 : (0 : ℝ) < 1 / (8 * ((p : ℝ) * (1 : ℕ)) ^ 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  exact h0.trans h

/-- `κ = 1/(k-2)!` lies in `(0, 1]`. -/
theorem partitionExponent_pos_le_one (k : ℕ) :
    0 < 1 / ((k - 2).factorial : ℝ) ∧ 1 / ((k - 2).factorial : ℝ) ≤ 1 := by
  have h : (1 : ℝ) ≤ ((k - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h⟩

/-- Theorem 4.5 with `R = 1`, `d = k - 2` gives the partition hypothesis of Proposition 5.1. -/
theorem partitionHyp_of_partition (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 3 ≤ k) :
    PartitionHyp p k (1 / ((k - 2).factorial : ℝ)) (partitionConst p 1 (k - 2))
      (partitionThreshold p 1 (k - 2)) := by
  intro m hm P hP
  obtain ⟨ι, dim, a, v, h1, h2, h3, h4⟩ :=
    (RestrictedAP.Proof.polynomial_constant_partition_explicit p 1 (k - 2) le_rfl (by omega)).2 m hm (fun _ => P)
      (fun _ => hP)
  exact ⟨ι, dim, a, v, h1, h2, fun c => h3 c, fun c t t' => h4 c 0 t t'⟩

end RestrictedAP
