module

public import RestrictedAPInverse.Combinatorics.AbsgStep

/-!
# [QPU4genab] Theorem 4.1: induction on `ℓ` and the exponent bookkeeping

The induction on `ℓ` of [QPU4genab] Theorem 4.1, with its base case
(arXiv:2601.01682/genu4.tex L1368-L1371, L1388-L1397), for `X = G`, `K = 1`.

`deltaSeq κ γ ℓ` is the lower-bound constant for `|𝒵_{ℓ+1}|`: `δ₀ = γ`, `δ_{ℓ+1} = δ_ℓ³ γ³ κ² / 2^{19}`
(`absgZ_step`). `eSeq` records the exponents: if `u^398 ≤ γ` and `u^158 ≤ κ` then `u^{eSeq ℓ} ≤ δ_ℓ`
(`deltaSeq_ge`), with `eSeq 0 = 398`, `eSeq (ℓ+1) = 3 eSeq ℓ + 1529`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace RestrictedAPInverse.Combinatorics

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The exponents of `u = c/2` in the lower bounds for `|𝒵_{ℓ+1}|`. -/
def eSeq : ℕ → ℕ
  | 0 => 398
  | n + 1 => 3 * eSeq n + 1529

lemma eSeq_mono : Monotone eSeq := monotone_nat_of_le_succ fun n => by
  show eSeq n ≤ 3 * eSeq n + 1529
  omega

/-- The lower bound constants for `|𝒵_{ℓ+1}|` ([QPU4genab] L1375-L1390 with `δ = δ_ℓ`). -/
noncomputable def deltaSeq (κ γ : ℝ) : ℕ → ℝ
  | 0 => γ
  | n + 1 => deltaSeq κ γ n ^ 3 * γ ^ 3 * κ ^ 2 / 2 ^ 19

lemma pow_small {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) (m s : ℕ) : u ^ (m + s) ≤ u ^ m / 2 ^ s := by
  have h1 : u ^ s ≤ (1 / 2) ^ s := pow_le_pow_left₀ hu0.le hu s
  have h2 : u ^ m * u ^ s ≤ u ^ m * (1 / 2) ^ s :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [pow_add]
  calc u ^ m * u ^ s ≤ u ^ m * (1 / 2) ^ s := h2
    _ = u ^ m / 2 ^ s := by rw [one_div, inv_pow]; ring

lemma pow_anti {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1) {m n : ℕ} (h : m ≤ n) : u ^ n ≤ u ^ m :=
  pow_le_pow_of_le_one hu0.le hu h

lemma deltaSeq_ge {u κ γ : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) (hκ : u ^ 158 ≤ κ) (hγ : u ^ 398 ≤ γ) :
    ∀ n, u ^ (eSeq n) ≤ deltaSeq κ γ n := by
  intro n
  induction n with
  | zero => simpa [eSeq, deltaSeq] using hγ
  | succ n ih =>
    simp only [eSeq, deltaSeq]
    have h1 : (u ^ eSeq n) ^ 3 * (u ^ 398) ^ 3 * (u ^ 158) ^ 2 / 2 ^ 19 ≤
        deltaSeq κ γ n ^ 3 * γ ^ 3 * κ ^ 2 / 2 ^ 19 := by
      have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
      have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
      have hd0 : 0 ≤ deltaSeq κ γ n := le_trans (by positivity) ih
      have a1 : (u ^ eSeq n) ^ 3 ≤ deltaSeq κ γ n ^ 3 := pow_le_pow_left₀ (by positivity) ih 3
      have a2 : (u ^ 398) ^ 3 ≤ γ ^ 3 := pow_le_pow_left₀ (by positivity) hγ 3
      have a3 : (u ^ 158) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hκ 2
      have a4 : (u ^ eSeq n) ^ 3 * (u ^ 398) ^ 3 ≤ deltaSeq κ γ n ^ 3 * γ ^ 3 :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
      have a5 := mul_le_mul a4 a3 (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right a5 (by positivity)
    have h2 : (u ^ eSeq n) ^ 3 * (u ^ 398) ^ 3 * (u ^ 158) ^ 2 = u ^ (3 * eSeq n + 1510) := by ring
    rw [h2] at h1
    refine le_trans ?_ h1
    have := pow_small hu0 hu (3 * eSeq n + 1510) 19
    rwa [show 3 * eSeq n + 1529 = 3 * eSeq n + 1510 + 19 by ring]

lemma deltaSeq_pos {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) : ∀ n, 0 < deltaSeq κ γ n := by
  intro n
  induction n with
  | zero => simpa [deltaSeq] using hγ
  | succ n ih => simp only [deltaSeq]; positivity

/-- **Induction on `ℓ`** ([QPU4genab] L1370-L1397, `X = G`, `K = 1`): by induction on `ℓ`,
`|𝒵_{ℓ+1}^{(a)}| ≥ δ_ℓ N^{3ℓ+2}` for all `a ∈ B'^{ℓ+1}`, with `𝒵` taken inside `B`. -/
theorem absgZ_induct (B B' : Finset G) (Q : Set (G × G × G × G))
    (hadd : ∀ q ∈ Q, q.1 + q.2.2.2 = q.2.1 + q.2.2.1) (κ γ c' : ℝ) (hκ : 0 < κ) (hγ : 0 < γ) (k : ℕ)
    (hbase : ∀ a ∈ B', γ * (Fintype.card G : ℝ) ^ 2 ≤
      (absgZ (B : Set G) Q 0 (fun _ => a)).ncard)
    (hrich : ∀ (W W' : Finset G), W ⊆ B → W' ⊆ B → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      β₁ * (Fintype.card G : ℝ) ≤ #W → β₂ * (Fintype.card G : ℝ) ≤ #W' →
      c' ≤ (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 / 10 →
      (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 * (Fintype.card G : ℝ) ^ 3 ≤
        #(univ.filter fun q : G × G × G × G =>
          q ∈ Q ∧ q.1 ∈ W ∧ q.2.1 ∈ W ∧ q.2.2.1 ∈ W' ∧ q.2.2.2 ∈ W'))
    (hcond : ∀ ℓ, ℓ + 2 ≤ k → c' ≤ (deltaSeq κ γ ℓ * γ * κ / 4) ^ 2 / 2 ^ 13 / 10) :
    ∀ ℓ, ℓ + 1 ≤ k → ∀ a : Fin (ℓ + 1) → G, (∀ j, a j ∈ B') →
      deltaSeq κ γ ℓ * (Fintype.card G : ℝ) ^ (3 * ℓ + 2) ≤ (absgZ (B : Set G) Q ℓ a).ncard := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ a ha
    have : a = fun _ => a 0 := funext fun j => by
      rw [show j = 0 from Fin.ext (by have := j.2; simp at this ⊢)]
    rw [this]
    simpa [deltaSeq] using hbase (a 0) (ha 0)
  | succ ℓ ih =>
    intro hk a ha
    have := absgZ_step B Q hadd κ γ (deltaSeq κ γ ℓ) c' hκ hγ (deltaSeq_pos hκ hγ ℓ) ℓ a
      (ih (by omega) (Fin.init a) (fun j => ha _)) (hbase _ (ha (Fin.last _))) hrich
      (hcond ℓ hk)
    have e : 3 * (ℓ + 1) + 2 = 3 * ℓ + 5 := by ring
    rw [e]
    exact this

end RestrictedAPInverse.Combinatorics
