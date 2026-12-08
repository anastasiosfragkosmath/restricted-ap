module

public import RestrictedAPInverse.Mil26F.StrFmultAssemblyStep
public import RestrictedAPInverse.GM.UkInverse
public import RestrictedAPInverse.Frozen.Definitions

/-!
# Wiring of the four frozen statements

The four frozen statements `Mil26.strFmult`, `Mil26.strFmult_le_three`, `uk_inverse_quasipoly` and
`uk_inverse_quasipoly_le_five` are not imported here.  Each theorem below states the body of the corresponding frozen
declaration verbatim, conditional on the two helper Props `Phase3Stmt` and `Phase4Stmt` (the instances named in each
docstring); the proofs in `RestrictedAPInverse/Proof/` apply them to `phase3Stmt_holds` and `phase4Stmt_holds`.

`GM.StrFmultStmt p k` is syntactically the body of the frozen `strFmult p k` (same `Classical` instance in
`S.filter`), so no bridge lemma is needed; the final `example`s in this file check the frozen types
character for character.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Mil26F

/-- The induction step to arity `k + 1` from the two phase Props at arity `k`, for `k ≥ 1`. -/
theorem strFmult_step_phases (p : ℕ) [Fact p.Prime]
    (h3 : ∀ k, 1 ≤ k → Phase3Stmt p k) (h4 : ∀ k, 1 ≤ k → Phase4Stmt p k) :
    ∀ k, 1 ≤ k → (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) → GM.StrFmultStmt p (k + 1) :=
  fun k hk hIH => strFmult_step_of_phases p k hk (h3 k hk) (h4 k hk) hIH

open Classical in
/-- **Theorem 4** (body of the frozen `Mil26.strFmult p k`, verbatim), from `Phase3Stmt p k` and `Phase4Stmt p k`
for every `k ≥ 1`. -/
theorem strFmult_of_phases (p : ℕ) [Fact p.Prime]
    (h3 : ∀ k, 1 ≤ k → Phase3Stmt p k) (h4 : ∀ k, 1 ≤ k → Phase4Stmt p k) (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  strFmult_all_of_step p (strFmult_step_phases p h3 h4) k

open Classical in
/-- **Theorem 4 for `k ≤ 3`** (body of the frozen `Mil26.strFmult_le_three p k hk`, verbatim).  Needs `Phase3Stmt p k`
and `Phase4Stmt p k` only for `k ∈ {1, 2}` (the steps to arities 2 and 3). -/
theorem strFmult_le_three_of_phases (p : ℕ) [Fact p.Prime]
    (h3 : ∀ k, 1 ≤ k → k ≤ 2 → Phase3Stmt p k) (h4 : ∀ k, 1 ≤ k → k ≤ 2 → Phase4Stmt p k)
    (k : ℕ) (hk : k ≤ 3) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  strFmult_all_le_of_step p 3
    (fun j hj hj3 ih => strFmult_step_of_phases p j hj (h3 j hj (by omega)) (h4 j hj (by omega)) ih) k hk

/-- **Theorem 2** (body of the frozen `uk_inverse_quasipoly`, verbatim), from `Phase3Stmt p k` and `Phase4Stmt p k`
for every `k ≥ 1`. -/
theorem uk_inverse_quasipoly_of_phases
    (h3 : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → Phase3Stmt p k)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → Phase4Stmt p k) :
    ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ :=
  fun k p _ hk hkp =>
    GM.uk_inverse_of_structure p k hk hkp fun j _ _ =>
      strFmult_all_of_step p (strFmult_step_phases p (fun m => h3 p m) (fun m => h4 p m)) j

/-- **Theorem 2 for `k ≤ 5`** (body of the frozen `uk_inverse_quasipoly_le_five`, verbatim).  Needs `Phase3Stmt p m`
and `Phase4Stmt p m` only for `m ∈ {1, 2}` (Theorem 4 at arities `j ≤ 3`). -/
theorem uk_inverse_quasipoly_le_five_of_phases
    (h3 : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 1 ≤ m → m ≤ 2 → Phase3Stmt p m)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 1 ≤ m → m ≤ 2 → Phase4Stmt p m) :
    ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ 5 → k ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ :=
  fun k p _ hk hk5 hkp =>
    GM.uk_inverse_of_structure p k hk hkp fun j hj hjk =>
      strFmult_all_le_of_step p 3
        (fun i hi hi3 ih => strFmult_step_of_phases p i hi (h3 p i hi (by omega)) (h4 p i hi (by omega)) ih)
        j (by omega)

/-! ### Checks against the frozen types (copied character for character from the frozen files) -/

open Classical in
example (p : ℕ) [Fact p.Prime] (h3 : ∀ k, 1 ≤ k → Phase3Stmt p k) (h4 : ∀ k, 1 ≤ k → Phase4Stmt p k)
    (k : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  by exact strFmult_of_phases p h3 h4 k

open Classical in
example (p : ℕ) [Fact p.Prime] (h3 : ∀ k, 1 ≤ k → k ≤ 2 → Phase3Stmt p k)
    (h4 : ∀ k, 1 ≤ k → k ≤ 2 → Phase4Stmt p k) (k : ℕ) (hk : k ≤ 3) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
        (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
        ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
          ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
            qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ) :=
  by exact strFmult_le_three_of_phases p h3 h4 k hk

example
    (h3 : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → Phase3Stmt p k)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → Phase4Stmt p k) :
    ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ :=
  by exact uk_inverse_quasipoly_of_phases h3 h4

example
    (h3 : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 1 ≤ m → m ≤ 2 → Phase3Stmt p m)
    (h4 : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 1 ≤ m → m ≤ 2 → Phase4Stmt p m) :
    ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ 5 → k ≤ p →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ c : ℝ, 0 < c → c ≤ gowersNorm k f →
            ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ k - 1 ∧
              Real.exp (-(C * Real.log (2 / c) ^ A)) ≤ ‖𝔼 x, f x * ep p (MvPolynomial.eval x g)‖ :=
  by exact uk_inverse_quasipoly_le_five_of_phases h3 h4

end RestrictedAPInverse.Mil26F
