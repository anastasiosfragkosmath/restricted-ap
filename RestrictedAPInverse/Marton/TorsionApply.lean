module

public import PFR.TorsionEndgame

/-!
# [GGMT2] Theorem 1.1 in `𝔽_pⁿ × 𝔽_pⁿ`

Application of the main theorem in [GGMT2] Appendix C: the Marton conjecture in bounded torsion
(PFR's `torsion_PFR`), applied with `m = p` to `G = 𝔽_pⁿ × 𝔽_pⁿ`, which has torsion `p`.
-/

@[expose] public section

open scoped Pointwise

namespace RestrictedAPInverse.Marton

/-- `𝔽_pⁿ × 𝔽_pⁿ` has torsion `p`. -/
lemma torsion_prod_zmod (p n : ℕ) [Fact p.Prime] (x : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    p • x = 0 := by
  ext i <;> simp [nsmul_eq_mul]

/-- **[GGMT2] Theorem 1.1** for `G = 𝔽_pⁿ × 𝔽_pⁿ` (`m = p`, `p` prime): a finite nonempty
`A ⊆ G` with `|A + A| ≤ K |A|` is covered by fewer than `p K^(256 p³ + 1)` translates of a
subgroup `H` with `|H| ≤ |A|`. -/
theorem ggmt2_mainthm (p n : ℕ) [Fact p.Prime]
    {A : Set ((Fin n → ZMod p) × (Fin n → ZMod p))} (Afin : A.Finite) {K : ℝ} (hne : A.Nonempty)
    (hA : Nat.card (A + A : Set _) ≤ K * A.ncard) :
    ∃ (H : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)))
      (c : Set ((Fin n → ZMod p) × (Fin n → ZMod p))),
      c.Finite ∧ (H : Set ((Fin n → ZMod p) × (Fin n → ZMod p))).Finite ∧ Nat.card c < p * K ^ (256 * p ^ 3 + 1) ∧
      (H : Set ((Fin n → ZMod p) × (Fin n → ZMod p))).ncard ≤ A.ncard ∧ A ⊆ c + (H : Set ((Fin n → ZMod p) × (Fin n → ZMod p))) :=
  torsion_PFR (Fact.out : p.Prime).two_le (torsion_prod_zmod p n) Afin hne hA

end RestrictedAPInverse.Marton
