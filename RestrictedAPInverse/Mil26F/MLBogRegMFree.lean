module

public import RestrictedAPInverse.Mil26F.MLBogRegMFreeAnalysis
public import RestrictedAPInverse.Mil26F.MLBogRegularization

/-!
# [Mil26] §7, Claim `mlbogregularization` with the printed bound (i)

Proposition `mlbogregularization` ([Mil26] L1523-L1532, proof L1533-L1567, arXiv:2609.33733v2/multihom2.tex).

`mlbogregularization_mfree` is `mlbogregularization` (`MLBogRegularization`) with the bias bound (i) free of
`m`, as printed (up to the factor `r`): `exp(-(C₁ (r + log(2/η))^{e₁}))`, instead of
`exp(-(C₁ (r (1 + log(m+1)) + log(2/η))^{e₁}))`. The (ii) case is the positional one
(`MLBogData.claim_biased_structure_ii_pos`, `round_out_pos`, `reg_terminate_pos`), whose density `regCiiPos` does not involve
`m`; the late pigeonhole on `(A_v, B_v)` in the round only lowers the number of points of the round, so `m` enters
the bound for `m'` alone: `m' ≤ exp(C₂ (2 r log(2η⁻¹(m+1)))^{e₂})`.

All the deviations 1, 3, 4, 5 of `MLBogRegularization` are unchanged; deviation 2 becomes: bound (i) carries `r` (equal to the printed bound once `η ≤ p^{-r}`) and no `m`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

open Classical in
/-- **`Mil26.mlbogregularization`, with the `m`-free bound (i)** ([Mil26] L1523-L1532): see the module docstring. The premise is
Theorem 4 at the arities `1..k`; the constants `C₁, e₁, C₂, e₂` are chosen after `p, k, D₀` and before `G₀, G, r, m, η`. -/
theorem mlbogregularization_mfree (p : ℕ) [Fact p.Prime] (k D₀ : ℕ)
    (hIH : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C₁ e₁ C₂ e₂ : ℝ, 0 < C₁ ∧ 0 < e₁ ∧ 0 < C₂ ∧ 0 < e₂ ∧
      ∀ (G₀ : Type) [AddCommGroup G₀] [Module (ZMod p) G₀] [Fintype G₀] (G : Fin k → Type)
        [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (r m : ℕ)
        (d : MLBogData p k m r G₀ G), d.I.Nonempty → ∀ (X : Finset G₀) (η : ℝ), 0 < η → η ≤ 1 / 2 →
      ∃ (m' : ℕ) (θ' : Fin m' → G₀ → (∀ i : d.I, G i.1) → ZMod p) (γ' : Fin m' → (∀ i : d.I, G i.1) → ZMod p)
        (s : G₀ → ℕ) (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)),
        0 < m' ∧ (m' : ℝ) ≤ Real.exp (C₂ * (2 * r * Real.log (2 / η * ((m : ℝ) + 1))) ^ e₂) ∧
        (∀ j x, IsFormOn p (Finset.univ : Finset d.I) (θ' j x)) ∧
        (∀ j x x' u, θ' j (x + x') u = θ' j x u + θ' j x' u) ∧
        (∀ j, IsFormOn p (Finset.univ : Finset d.I) (γ' j)) ∧
        (∀ x, LinearIndependent (ZMod p) (lam x)) ∧
        (∀ x i, ∃ j, Real.exp (-(C₁ * ((r : ℝ) + Real.log (2 / η)) ^ e₁)) ≤
          (bias p fun u : ∀ i : d.I, G i.1 =>
            comb (d.α x) (lam x i) (sliceI d.I 0 u) - θ' j x u - γ' j u).re) ∧
        d.CondII X (lamSpan lam) η ∧ d.CondIII X (lamSpan lam) η D₀ := by
  obtain ⟨C, E, hC, hE, hCE⟩ := biasedConcl_uniform p k hIH
  have hKnn : ∀ k : ℕ, 1 ≤ k → 0 ≤ regKP p k D₀ := fun k hk => regKP_nonneg k D₀ hk
  by_cases hk0 : 1 ≤ k
  · have hK : 0 < regKP p k D₀ := by
      have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hl : 0 < Real.log p := Real.log_pos (by linarith)
      have h0 := hKnn k hk0
      unfold regKP at h0 ⊢
      have hD1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D₀
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : 0 ≤ Real.log (2 * (8192 * ((D₀ + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4)) / Real.log 2 := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        have : 0 ≤ Real.log (2 * (8192 * ((D₀ + 1 : ℕ) : ℝ) ^ 4 * (k : ℝ) ^ 4)) := by
          refine Real.log_nonneg ?_
          have h1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hD1
          have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
          nlinarith
        positivity
      have h2 : (0 : ℝ) < ((4 * (2 + 2 ^ k) : ℕ) : ℝ) := by positivity
      have h3 : 0 ≤ 96 * ((D₀ + 1 : ℕ) : ℝ) * Real.log p := by positivity
      linarith
    refine ⟨C * regKP p k D₀ ^ E, E, C * regKP p k D₀ ^ E + 2, max E 1, by positivity, hE, by positivity,
      lt_max_of_lt_right one_pos, ?_⟩
    intro G₀ _ _ _ G _ _ _ r m d hI X η hη hη2
    have hη1 : η ≤ 1 := by linarith
    obtain ⟨S, hII, hIII, hn⟩ := reg_terminate_pos d hI X η hη hη1 D₀ C E hC hE hCE
    have hn1 : 1 ≤ d.I.card := Finset.card_pos.2 hI
    have hnk : d.I.card ≤ k := by
      have := Finset.card_le_univ d.I
      simpa using this
    have hqlow := q_ge_pos (p := p) k r d.I.card D₀ hn1 hnk hη hη1 hC hE
    -- the old-shaped bound, for `n_bound`
    have hlm : 0 ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hlu : 0 ≤ Real.log (2 / η) := (log_two_div_pos hη hη1).le
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hLL : ((r : ℝ) + Real.log (2 / η)) ≤ (r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η) := by
      nlinarith [mul_nonneg hr0 hlm]
    have hqlow' : Real.exp (-((C * regKP p k D₀ ^ E) *
        ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) ^ E)) ≤
        qpLower C E (regC0Pos p k r d.I.card D₀ η) := by
      refine le_trans (Real.exp_le_exp.2 ?_) hqlow
      have h1 : ((r : ℝ) + Real.log (2 / η)) ^ E ≤
          ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) ^ E :=
        Real.rpow_le_rpow (by positivity) hLL hE.le
      have h2 : 0 ≤ C * regKP p k D₀ ^ E := by positivity
      nlinarith
    refine ⟨S.n, fun j => S.θ' j.val, fun j => S.γ' j.val, S.s, fun x i => S.lam x i.val, S.pos, ?_,
      fun j x => S.θ'_form j.val j.2 x, fun j x x' u => S.θ'_add j.val j.2 x x' u,
      fun j => S.γ'_form j.val j.2, fun x => S.lin x, ?_, hII, hIII⟩
    · exact n_bound hη hη2 (qpLower_pos _ _ _) (by positivity) hE hqlow' hn
    · intro x i
      obtain ⟨j, hj, hb⟩ := S.inv x i.val i.2
      exact ⟨⟨j, hj⟩, hqlow.trans hb⟩
  · -- `k = 0`: no nonempty `I`
    refine ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, ?_⟩
    intro G₀ _ _ _ G _ _ _ r m d hI
    exfalso
    obtain ⟨i, -⟩ := hI
    exact hk0 (by have := i.2; omega)

end RestrictedAPInverse.Mil26F
