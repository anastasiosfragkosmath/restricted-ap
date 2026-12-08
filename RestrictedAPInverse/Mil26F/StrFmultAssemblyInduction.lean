module

public import RestrictedAPInverse.GM.MultiaffineStep
public import RestrictedAPInverse.Mil26F.BaseCase

/-!
# [Mil26] Theorem 4: the induction on `k`

The induction in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L1997): strong induction on the number of
variables. The induction-step hypothesis is in the form of strong induction: the step at arity
`k + 1` uses Theorem 4 at every arity `1 ≤ n ≤ k`, which is the shape of `apply_phase1`'s `hIH`).

* `strFmult_of_step`: base case `k = 1` (`Mil26F.strFmult_base_case`) plus the step `hstep` give `StrFmultStmt p k` for every
  `k ≥ 1`;
* `strFmult_le_of_step`: the bounded version for `k ≤ K`, which needs the step only at `k + 1 ≤ K` (for the bounded statement
  `strFmult_le_three`, `K = 3`: the steps from arity 1 to 2 and from 1, 2 to 3);
* `strFmult_zero`: the frozen statement also covers `k = 0` (no variables: the product is a point), which is not covered by
  the printed induction ("`k ≥ 1`").  It is trivial (`Φ = φ`); `strFmult_all_of_step` assembles all `k : ℕ`, the form of the
  frozen `Mil26.strFmult`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse

/-- The base case in the form of `GM.StrFmultStmt`. -/
theorem strFmultStmt_one (p : ℕ) [Fact p.Prime] : GM.StrFmultStmt p 1 :=
  strFmult_base_case p

/-- **Strong induction, bounded** ([Mil26] L1997).  If the step from "all arities `1 ≤ n ≤ k`" to arity
`k + 1` holds for every `k ≥ 1` with `k + 1 ≤ K`, then Theorem 4 holds for all `1 ≤ n ≤ K`. -/
theorem strFmult_le_of_step (p : ℕ) [Fact p.Prime] (K : ℕ)
    (hstep : ∀ k, 1 ≤ k → k + 1 ≤ K → (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) → GM.StrFmultStmt p (k + 1)) :
    ∀ n, 1 ≤ n → n ≤ K → GM.StrFmultStmt p n := by
  have key : ∀ m, m ≤ K → ∀ n, 1 ≤ n → n ≤ m → GM.StrFmultStmt p n := by
    intro m
    induction m with
    | zero => intro _ n h1 h2; omega
    | succ m ih =>
      intro hm n h1 h2
      rcases Nat.lt_or_ge n (m + 1) with h | h
      · exact ih (by omega) n h1 (by omega)
      · have hn : n = m + 1 := by omega
        subst hn
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; exact strFmultStmt_one p
        · exact hstep m h0 hm (ih (by omega))
  exact fun n h1 h2 => key n h2 n h1 le_rfl

/-- **Strong induction** ([Mil26] L1997): the base case `k = 1` and the induction step give Theorem 4
for every `k ≥ 1`. -/
theorem strFmult_of_step (p : ℕ) [Fact p.Prime]
    (hstep : ∀ k, 1 ≤ k → (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) → GM.StrFmultStmt p (k + 1)) :
    ∀ k, 1 ≤ k → GM.StrFmultStmt p k :=
  fun k hk => strFmult_le_of_step p k (fun j hj _ ih => hstep j hj ih) k hk le_rfl

open Classical in
/-- Theorem 4 for `k = 0` (no variables; the product `∀ i : Fin 0, G i` is a point): `Φ = φ`. -/
theorem strFmult_zero (p : ℕ) [Fact p.Prime] : GM.StrFmultStmt p 0 := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro G _ _ _ H _ _ _ S c hc hdens φ _
  refine ⟨φ, fun d => d.elim0, ?_⟩
  have hcard : Fintype.card (∀ i : Fin 0, G i) = 1 := by simp
  rw [hcard] at hdens ⊢
  have hS : S.card = 1 := by
    have h1 : (S.card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ S
      rw [hcard] at this
      exact_mod_cast this
    have h2 : 0 < S.card := by
      have : (0 : ℝ) < S.card := by
        have h := lt_of_lt_of_le (mul_pos hc (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ))) hdens
        exact h
      exact_mod_cast this
    have : S.card ≤ 1 := by exact_mod_cast h1
    omega
  have hfilt : (S.filter fun x => φ x = φ x) = S := Finset.filter_true_of_mem fun _ _ => rfl
  rw [hfilt, hS]
  have : qpLower 1 1 c ≤ 1 := by
    have h1 : c ≤ 1 := by
      have : (S.card : ℝ) = 1 := by exact_mod_cast hS
      simpa [this] using hdens
    exact qpLower_le_one zero_le_one hc h1
  simpa using this

/-- Theorem 4 for every `k : ℕ`, the form of the frozen `Mil26.strFmult`: the case `k = 0` (`strFmult_zero`) and the
induction for `k ≥ 1` (`strFmult_of_step`). -/
theorem strFmult_all_of_step (p : ℕ) [Fact p.Prime]
    (hstep : ∀ k, 1 ≤ k → (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) → GM.StrFmultStmt p (k + 1)) :
    ∀ k, GM.StrFmultStmt p k := by
  intro k
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact strFmult_zero p
  · exact strFmult_of_step p hstep k h

/-- The bounded form for every `k ≤ K` including `k = 0` (the form of the fallback `strFmult_le_three` at `K = 3`). -/
theorem strFmult_all_le_of_step (p : ℕ) [Fact p.Prime] (K : ℕ)
    (hstep : ∀ k, 1 ≤ k → k + 1 ≤ K → (∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) → GM.StrFmultStmt p (k + 1)) :
    ∀ k, k ≤ K → GM.StrFmultStmt p k := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact strFmult_zero p
  · exact strFmult_le_of_step p K hstep k h hk

end RestrictedAPInverse.Mil26F
