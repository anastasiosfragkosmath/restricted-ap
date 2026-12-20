module

public import RestrictedKAP.PIT.CapAdjoin
public import RestrictedKAP.PIT.RanThree2
public import RestrictedKAP.PIT.RanCrossEight
public import RestrictedKAP.PIT.Thm14S5Final

/-!
# Capture in adjoining form at arities `2, 3, 4`

Corollary 5.1 of `thm14_capture.tex`: for every prime `p ≥ 3` the adjoining form of the relative
capture (`CapAdjoin.CapAdjoinStmt p q`, the conclusion of
`CommonFactors.common_physical_factors_relative` at arity `q`) holds for `q = 2, 3, 4`, from the
machine-checked ledger forms `LCapStmt p 2`, `LCapStmt p 3`, `LCapStmt p 4` and
`CapAdjoin.capAdjoinStmt_of_lcapStmt`.

`common_physical_factors_relative_le4` is the statement of
`CommonFactors.common_physical_factors_relative` (which is a `sorry` there, stated for `p ≥ 5`,
`d < p`) for `2 ≤ d ≤ 4` and every prime `p ≥ 3`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.CapAdjoin
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.RanSteps

theorem lcapStmt_two (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : Raw.LCapStmt p 2 :=
  (Raw.combined_two p hp).2

theorem lcapStmt_three (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : Raw.LCapStmt p 3 :=
  (Three.combined_three p hp).2

theorem lcapStmt_four (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : Raw.LCapStmt p 4 :=
  (Cross.combined_four_of_mean p hp (Thm14.S5.Final.meanStmtFour p hp)).2

/-- `Cap_2` in adjoining form, every prime `p ≥ 3`. -/
theorem capAdjoinStmt_two (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : CapAdjoinStmt p 2 :=
  capAdjoinStmt_of_lcapStmt (lcapStmt_two p hp)

/-- `Cap_3` in adjoining form, every prime `p ≥ 3`. -/
theorem capAdjoinStmt_three (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : CapAdjoinStmt p 3 :=
  capAdjoinStmt_of_lcapStmt (lcapStmt_three p hp)

/-- `Cap_4` in adjoining form, every prime `p ≥ 3`. -/
theorem capAdjoinStmt_four (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : CapAdjoinStmt p 4 :=
  capAdjoinStmt_of_lcapStmt (lcapStmt_four p hp)

/-- The adjoining form at every arity `2 ≤ d ≤ 4`, every prime `p ≥ 3`. -/
theorem capAdjoinStmt_le4 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hd4 : d ≤ 4) : CapAdjoinStmt p d := by
  interval_cases d
  · exact capAdjoinStmt_two p hp
  · exact capAdjoinStmt_three p hp
  · exact capAdjoinStmt_four p hp

/-- **The relative form of [PIT26, Theorem 1.3] at arities `2 ≤ d ≤ 4`, every prime `p ≥ 3`**:
the statement of `CommonFactors.common_physical_factors_relative` (verbatim conclusion), proved
for `d ≤ 4` from the ledger form. -/
theorem common_physical_factors_relative_le4 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (d : ℕ)
    (hd : 2 ≤ d) (hd4 : d ≤ 4) :
    ∃ L C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
        ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
          ProperFactors p J₀ φ₀ → UnaryIndependent p J₀ φ₀ →
          (∀ I : Finset (Fin d), 2 ≤ I.card → I ⊂ Finset.univ → HasSlope p J₀ φ₀ I L) →
          ∀ r : ℕ, (∀ a, RelRankLE p J₀ φ₀ (T a) r) →
          ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
            (m₁ : ℝ) ≤ C * r ∧ ProperFactors p J₁ φ₁ ∧
            ∀ a, InIdealOf p (Fin.append J₀ J₁) (Fin.append φ₀ φ₁) (T a) :=
  capAdjoinStmt_le4 p hp d hd hd4

end RestrictedKAP.PIT.CapAdjoin
