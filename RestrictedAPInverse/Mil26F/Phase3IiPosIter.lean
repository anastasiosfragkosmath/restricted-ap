module

public import RestrictedAPInverse.Mil26F.Phase3IiPosRound
public import RestrictedAPInverse.Mil26F.Phase3IterMain

/-!
# [Mil26] §7, the regularization iteration: the iteration with the `m`-free round

`reg_terminate_pos`: the analogue of `reg_terminate` (`Phase3IterMain`) with the round `round_out_pos`: there is a state
(`RegState`, with `q = qpLower C E (regC0Pos …)`, which does not involve `m`, and `δ = q |G₀| / (m+1)^{2r}`) at which (ii) and
(iii) hold for `Λ = ⟨λ_{x,i}⟩`, and its list has length `n ≤ 1 + r (m+1)^{2r} / q`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

section Terminate

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Module (ZMod p) G₀]
  [Fintype G₀] [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **Termination of the iteration, `m`-free bias bound** ([Mil26] L1566-L1567): there is a state at which (ii) and
(iii) hold for `Λ = ⟨λ_{x,i}⟩`, with property (i) at the bound `q = qpLower C E (regC0Pos …)` (free of `m`), and its list has
length `n ≤ 1 + r (m+1)^{2r} / q`. -/
theorem reg_terminate_pos (d : MLBogData p k m r G₀ G) (hI : d.I.Nonempty) (X : Finset G₀) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) (D : ℕ) (C E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (hCE : ∀ n, 1 ≤ n → n ≤ k → BiasedConcl p C E n) :
    ∃ S : RegState d (qpLower C E (regC0Pos p k r d.I.card D η))
        (qpLower C E (regC0Pos p k r d.I.card D η) * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r))),
      d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D ∧
        (S.n : ℝ) ≤ 1 + (r : ℝ) * ((m + 1 : ℝ) ^ (2 * r)) / qpLower C E (regC0Pos p k r d.I.card D η) := by
  set q := qpLower C E (regC0Pos p k r d.I.card D η) with hq
  set δ : ℝ := q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r)) with hδ
  have hqpos : 0 < q := qpLower_pos _ _ _
  have hNpos : (0 : ℝ) < Fintype.card G₀ := by exact_mod_cast Fintype.card_pos
  have hPpos : (0 : ℝ) < ((m + 1 : ℝ)) ^ (2 * r) := by positivity
  have hδpos : 0 < δ := by positivity
  have hround : ∀ S : RegState d q δ, ¬ (d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D) →
      ∃ S' : RegState d q δ, ∑ x, S.s x < ∑ x, S'.s x := by
    intro S hS
    obtain ⟨μ, θn, γn, Y, h1, h2, h3, h4, h5, h6⟩ := round_out_pos d hI X S.Lam η hη hη1 D C E hC hE hCE hS
    obtain ⟨S', -, hS'⟩ := S.step μ θn γn Y h1 h2 h3 h4 h5 h6
    refine ⟨S', ?_⟩
    have : (∑ x, S.s x : ℝ) < ∑ x, S'.s x := by
      have := hS'; push_cast at this ⊢; linarith
    exact_mod_cast this
  have key : ∀ T : ℕ, ∀ S : RegState d q δ, r * Fintype.card G₀ ≤ ∑ x, S.s x + T →
      ∃ S' : RegState d q δ, d.CondII X S'.Lam η ∧ d.CondIII X S'.Lam η D := by
    intro T
    induction T with
    | zero =>
      intro S hS
      by_cases hg : d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D
      · exact ⟨S, hg⟩
      · obtain ⟨S', hS'⟩ := hround S hg
        have := S'.sum_s_le
        omega
    | succ T ih =>
      intro S hS
      by_cases hg : d.CondII X S.Lam η ∧ d.CondIII X S.Lam η D
      · exact ⟨S, hg⟩
      · obtain ⟨S', hS'⟩ := hround S hg
        exact ih S' (by omega)
  obtain ⟨S, hS⟩ := key (r * Fintype.card G₀) (RegState.init d q δ) (by omega)
  refine ⟨S, hS.1, hS.2, ?_⟩
  have h1 := S.cnt
  have h2 : (∑ x, (S.s x : ℝ)) ≤ r * Fintype.card G₀ := by exact_mod_cast S.sum_s_le
  have h3 : ((S.n : ℝ) - 1) ≤ (r : ℝ) * ((m + 1 : ℝ) ^ (2 * r)) / q := by
    rw [le_div_iff₀ hqpos]
    have h4 : ((S.n : ℝ) - 1) * (q * (Fintype.card G₀ : ℝ) / ((m + 1 : ℝ) ^ (2 * r))) ≤
        r * Fintype.card G₀ := h1.trans h2
    rw [mul_div_assoc', div_le_iff₀ hPpos] at h4
    have : ((S.n : ℝ) - 1) * q * ((Fintype.card G₀ : ℝ)) ≤
        r * ((m + 1 : ℝ) ^ (2 * r)) * (Fintype.card G₀ : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right this hNpos
  linarith

end Terminate

end RestrictedAPInverse.Mil26F
