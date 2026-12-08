module

public import RestrictedAPInverse.Mil26F.MLBogRegAnalysis

/-!
# [Mil26] §7, Claim `mlbogregularization`
Proposition `mlbogregularization` ([Mil26] L1523-L1532, proof L1533-L1567, arXiv:2609.33733v2/multihom2.tex).

**Source statement.** In the setting of Proposition `inductivemlbogstep` (`MLBogData`: the lists `(θ_i, γ_i)_{i ∈ [m]}`, the
index sets `A_x, B_x`, the down-set `𝒟` with the maximal set `I`, the varieties `V'_x` and the forms `α_x : G_I → F_p^r`),
for `η > 0` there are `m' ≤ exp((2 r log(η⁻¹ m))^{O(1)})`, multilinear `θ'_i : G₀ × G_I → F_p`, `γ'_i : G_I → F_p`
(`i ∈ [m']`) and, for each `x ∈ G₀`, independent `λ_{x,1}, …, λ_{x,s_x} ∈ F_p^r` with `Λ_x` their span, such that
(i) each `λ_{x,i}` has some `j` with `bias(λ_{x,i}·α_x - (θ'_j)_x - γ'_j) ≥ exp(-log^{O(1)}(2η⁻¹))`; (ii), (iii) as
`MLBogData.CondII`, `MLBogData.CondIII` (`Phase3Defs`, `Phase3IiiDefs`).

**Lean statement** (`mlbogregularization`). The premise is Theorem 4 at the arities `1..k` (`∀ n, 1 ≤ n → n ≤ k →
GM.StrFmultStmt p n`): the source premise "we assume the main result for fewer variables", in the strong form
(`|I|` varies over `1..k`). The constants `C₁, e₁, C₂, e₂` are chosen after `p, k, D₀` and before `G₀, G, r, m, η`.
The forms `θ'_j(x, ·), γ'_j` are forms on `G_I` (functions on `∀ i : ↥I, G i`), `Fin m'`-indexed; the form
`λ·α_x` on `G_I` is `u ↦ comb (α x) λ (sliceI I 0 u)`.

**Deviations from the printed claim** :

1. (iii) holds for `d ∈ {1, …, D₀}` (`d = 1` is consumed by the `τ` agreement claim);
   the order of the points is `(x+a, x, y+a, y)` and the constraint carries `(-1)^i`.
2. Bound (i) carries `r`, **and `log(m+1)`**: `exp(-C₁ (r (1 + log(m+1)) + log(2/η))^{e₁})`. The `m` comes from
   the Lean (ii) case (`MLBogData.clsConst` contains `((m+1) p)^{16r}`, the pigeonhole classes there are indexed by forms,
   not positions); the (iii) case is `m`-free (late pigeonhole). The printed (i) has no `m`; removing it needs
   the positional-coefficient version of the (ii) case (the analogue of `MLBogData.phiPat` for the sliced varieties).
3. The bound on `m'` is `m' ≤ exp(C₂ (2 r log(2η⁻¹(m+1)))^{e₂})` (`log(2η⁻¹(m+1))` in place of `log(η⁻¹ m)`), valid for
   `0 < η ≤ 1/2`; the proof gives `m' ≤ 1 + r (m+1)^{2r} / q`.
4. `I ≠ ∅`; `m' ≥ 1` (the list starts with one zero entry); `(ii)` is the Lean `CondII` (with `μ'·α_x`;
   one exceptional set of pairs for all coefficient vectors).
5. Module structure on `G₀`, `G_i` is an instance argument (as in `biasedsystemmm`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse Mil26E

lemma regK_pos {p : ℕ} [Fact p.Prime] (k D : ℕ) : 0 < regK p k D := by
  unfold regK
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD1 : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
  have h0 : 0 ≤ Real.log (2 * (16 * (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 * k)) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · refine Real.log_nonneg ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 1 ≤ (8 * ((D + 1 : ℕ) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
  have := Real.log_nonneg hp
  positivity

open Classical in
/-- **`Mil26.mlbogregularization`** ([Mil26] L1523-L1532): see the module docstring for the statement and the deviations. -/
theorem mlbogregularization (p : ℕ) [Fact p.Prime] (k D₀ : ℕ)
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
        (∀ x i, ∃ j, Real.exp (-(C₁ * ((r : ℝ) * (1 + Real.log ((m : ℝ) + 1)) + Real.log (2 / η)) ^ e₁)) ≤
          (bias p fun u : ∀ i : d.I, G i.1 =>
            comb (d.α x) (lam x i) (sliceI d.I 0 u) - θ' j x u - γ' j u).re) ∧
        d.CondII X (lamSpan lam) η ∧ d.CondIII X (lamSpan lam) η D₀ := by
  obtain ⟨C, E, hC, hE, hCE⟩ := biasedConcl_uniform p k hIH
  have hK := regK_pos (p := p) k D₀
  refine ⟨C * regK p k D₀ ^ E, E, C * regK p k D₀ ^ E + 2, max E 1, by positivity, hE, by positivity,
    lt_max_of_lt_right one_pos, ?_⟩
  intro G₀ _ _ _ G _ _ _ r m d hI X η hη hη2
  have hη1 : η ≤ 1 := by linarith
  obtain ⟨S, hII, hIII, hn⟩ := reg_terminate d hI X η hη hη1 D₀ C E hC hE hCE
  have hn1 : 1 ≤ d.I.card := Finset.card_pos.2 hI
  have hnk : d.I.card ≤ k := by
    have := Finset.card_le_univ d.I
    simpa using this
  have hqlow := q_ge_main (p := p) k m r d.I.card D₀ hn1 hnk hη hη1 hC hE
  refine ⟨S.n, fun j => S.θ' j.val, fun j => S.γ' j.val, S.s, fun x i => S.lam x i.val, S.pos, ?_,
    fun j x => S.θ'_form j.val j.2 x, fun j x x' u => S.θ'_add j.val j.2 x x' u,
    fun j => S.γ'_form j.val j.2, fun x => S.lin x, ?_, hII, hIII⟩
  · exact n_bound hη hη2 (qpLower_pos _ _ _) (by positivity) hE hqlow hn
  · intro x i
    obtain ⟨j, hj, hb⟩ := S.inv x i.val i.2
    exact ⟨⟨j, hj⟩, hqlow.trans hb⟩

end RestrictedAPInverse.Mil26F
