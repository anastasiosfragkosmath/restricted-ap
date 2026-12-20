module

public import RestrictedKAP.PIT.OldRoute2A

/-!
# Old-route statements of [PIT26]: what the ledger halving gives towards `halving_step`

`RanSteps.halving_step` (`sorry` in `RanSteps.lean`, used by nothing) asks for `L, C` with
`HalvingStatement p d L C`: the new list is strong at the same threshold `L` and its **length** is
`≤ m₀ + C ρ`, for an arbitrary strong starting list.  It is **not proved here** and does not follow
from the ledger halving: the ledger halving bounds the weighted length `wlen ω` (a generator on
`k` slots costs `ω^(k-1)`), which gives only `m₁ ≤ wlen ω J₀ + C ρ ≤ ω^(d-2) m₀ + C ρ`.
See `RanHigh.lean` (header) for the pen-and-paper argument that the length form fails at `d = 3`
for every `L ≥ 4`; for `L < 0` it is the relative halving modulo arbitrary lists
(`High.WeakTranscriptHalving`), which is stronger than what [PIT26] claims.

Proved here (no `sorry`):

* `ledgerStmt_all` : `Raw.LedgerStmt p d` for all `2 ≤ d < p`, `p ≥ 3`;
* `halving_step_weighted` : the random halving in the form the ledger halving gives, with the
  conclusions `wlen ω J₁ ≤ wlen ω J₀ + C ρ` and `m₁ ≤ ω^(d-2) m₀ + C ρ`;
* `halving_step_unary` : the statement of `HalvingStatement` restricted to starting lists all of
  whose generators are unary (in particular the empty list), where `wlen ω J₀ = m₀`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.OldRoute2
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Halving RestrictedKAP.PIT.RanSteps.High
  RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.Raw RestrictedAPInverse

/-- The ledger halving at every arity `2 ≤ d < p`. -/
theorem ledgerStmt_all (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (d : ℕ) (hd : 2 ≤ d) (hdp : d < p) :
    LedgerStmt p d := by
  rcases Nat.eq_or_lt_of_le hd with rfl | h3
  · exact ledgerStmt_of_raw ⟨0, 2, 1, by norm_num, by norm_num, rawHalving_two hp 0⟩
      (fun q h2 hq => by omega)
  · exact ledger_halving p d h3 hdp
      (fun q hq hqd => combined_of_ledger p hp (ledger_halving p) q hq (by omega))

/-- **The random halving, as the ledger halving gives it**: `HalvingStatement p d L C` with the
length bound `m₁ ≤ m₀ + C ρ` replaced by the weighted bound `wlen ω J₁ ≤ wlen ω J₀ + C ρ`
(whence `m₁ ≤ ω^(d-2) m₀ + C ρ`). -/
theorem halving_step_weighted (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) :
    ∃ L ω C : ℝ, 1 ≤ ω ∧ 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
        ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
          StrongList p L J₀ φ₀ →
          ∀ (μ : RandomSubspace p Λ) (ρ : ℝ), 0 ≤ ρ →
            (∀ K ∈ μ.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
            ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
              StrongList p L J₁ φ₁ ∧ wlen ω J₁ ≤ wlen ω J₀ + C * ρ ∧
              (m₁ : ℝ) ≤ ω ^ (d - 2) * m₀ + C * ρ ∧
              (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) ≤
                μ.prob (CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊) := by
  obtain ⟨L₀, A, C₀, N, hL₀, hA, hC₀, hN, h⟩ := ledgerStmt_all p hp d hd hdp
  have hω1 : (1 : ℝ) ≤ A * L₀ + 1 := by nlinarith [mul_nonneg hA hL₀]
  have h1 : (1 : ℝ) ≤ (A * L₀ + 1) ^ (d - 2) := one_le_pow₀ hω1
  have hN' : (N : ℝ) ≤ C₀ * (A * L₀ + 1) ^ (d - 2) := by nlinarith
  have hH : HalvingStatementInv p d (strongPred p d L₀) (wlenCost p d (A * L₀ + 1))
      (C₀ * (A * L₀ + 1) ^ (d - 2)) :=
    halvingStatementInv_of_transcript hN'
      (transcriptHalvingW_of_ledger (h L₀ (A * L₀ + 1) le_rfl le_rfl))
  refine ⟨L₀, A * L₀ + 1, C₀ * (A * L₀ + 1) ^ (d - 2), hω1, by positivity, ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs μ ρ hρ hcap
  obtain ⟨m₁, J₁, φ₁, hs₁, hw, hprob⟩ := hH G Λ T hT m₀ J₀ φ₀ hs μ ρ hρ hcap
  refine ⟨m₁, J₁, φ₁, hs₁, hw, ?_, hprob⟩
  have h2 : (m₁ : ℝ) ≤ wlen (A * L₀ + 1) J₁ := le_wlen hω1 J₁
  have h3 : wlen (A * L₀ + 1) J₀ ≤ (m₀ : ℝ) * (A * L₀ + 1) ^ (d - 2) := by
    apply wlen_le_of_card hω1
    intro k
    have e := Finset.card_add_card_compl (J₀ k)
    have e' := (hs.1 k).2.1.card_pos
    simp only [Fintype.card_fin] at e
    omega
  have hw' : wlen (A * L₀ + 1) J₁ ≤ wlen (A * L₀ + 1) J₀ + C₀ * (A * L₀ + 1) ^ (d - 2) * ρ := hw
  linarith

/-- **`HalvingStatement` for unary starting lists** (in particular for the empty list, which is
all that the iteration of [PIT26, §4.4] for `Ran_d` uses at its first step): if every generator
of the strong starting list is unary, the new strong list has length `≤ m₀ + C ρ`. -/
theorem halving_step_unary (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) :
    ∃ L C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
        ∀ (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d)) (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p),
          StrongList p L J₀ φ₀ → (∀ j, (J₀ j).card = 1) →
          ∀ (μ : RandomSubspace p Λ) (ρ : ℝ), 0 ≤ ρ →
            (∀ K ∈ μ.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) →
            ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
              StrongList p L J₁ φ₁ ∧ (m₁ : ℝ) ≤ m₀ + C * ρ ∧
              (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) ≤
                μ.prob (CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊) := by
  obtain ⟨L, ω, C, hω, hC, h⟩ := halving_step_weighted p hp d hd hdp
  refine ⟨L, C, hC, ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs hun μ ρ hρ hcap
  obtain ⟨m₁, J₁, φ₁, hs₁, hw, -, hprob⟩ := h G Λ T hT m₀ J₀ φ₀ hs μ ρ hρ hcap
  refine ⟨m₁, J₁, φ₁, hs₁, ?_, hprob⟩
  have h2 : (m₁ : ℝ) ≤ wlen ω J₁ := le_wlen hω J₁
  have h3 : wlen ω J₀ = m₀ := by
    simp [wlen, hun]
  linarith

end RestrictedKAP.PIT.OldRoute2
