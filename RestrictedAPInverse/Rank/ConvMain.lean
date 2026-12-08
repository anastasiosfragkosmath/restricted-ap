module

public import RestrictedAPInverse.Rank.ConvStep
public import RestrictedAPInverse.Rank.ConvNum
public import RestrictedAPInverse.Rank.StrongBase

/-!
# `Columns(k-1) ∧ Inner(k-1) ⇒ Conv(k)`

The theorem `convAppThm` ([LukaRank] L600-L650, the induction on `k` followed by the induction on
`l`), with the base case `l = 0` (`ConvOutT.zero`), the applications of `Inner` (`exists_phi`) and `Columns` (`exists_delta`) and
the step `l-1 → l` (`convStep`). In Lean indices `InnerInv j ∧ ColumnsInv j ⇒ ConvInv (j+1) l` for every direction `l`.

* `conv_bound`: by induction on the number `n` of convolutions, polynomial bounds `A (r ℓ)^E` (with `ℓ = log_p(p/ε)`, `r ≥ 1`,
  `ε < 1`) for `ConvOut`;
* `convInv_of`: the exponent is replaced by the even number `2E` (so that the bound is nonnegative also for `ε ≥ 1`), and the
  trivial cases `ε ≥ 1`, `r = 0` are treated by `ConvOutT.of_one_le`, `ConvOutT.of_rank_zero`.

**Deviations from the printed statement** (see also `convStep`): the constants `C^conv_{k,l}`, `D^conv_{k,l}` are existential
(`A'`, `E'` of `step_numeric`) instead of the closed forms of L648-L649; the exponent `D` is a natural number (even).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Arith

variable {p : ℕ} [Fact p.Prime]

/-- `ℓ_θ ≤ 8 ℓ` for `θ = ε²/64` ([LukaRank] L612, the induction hypothesis at the smaller parameter). -/
lemma logb_sq_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.logb p (p / (ε ^ 2 / 64)) ≤ 8 * Real.logb p (p / ε) := by
  have hp : (2 : ℝ) ≤ p := two_le_p
  have hp0 : (0 : ℝ) < p := by linarith
  have h := logb_le_of_le_pow (p := p) hε (a := (p : ℝ) / (ε ^ 2 / 64)) (by positivity) 6 2 (by
    have e1 : (p : ℝ) / (ε ^ 2 / 64) = 64 * p / ε ^ 2 := by field_simp
    have e2 : (p : ℝ) ^ 6 * ((p : ℝ) / ε) ^ 2 = (p : ℝ) ^ 8 / ε ^ 2 := by rw [div_pow]; ring
    rw [e1, e2]
    refine (div_le_div_iff_of_pos_right (by positivity)).2 ?_
    have h7 : (128 : ℝ) ≤ (p : ℝ) ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 7
      norm_num at this
      exact this
    nlinarith)
  have hL := logb_div_nonneg (p := p) hε hε1
  push_cast at h
  linarith

end Arith

lemma ConvOut.mono {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] {n : ℕ} {hn : n ≤ k + 1} {ε : ℝ} {f : (∀ i, G i) → ℂ} {B B' : ℝ}
    (h : ConvOut p G n hn ε f B) (hB : B ≤ B') : ConvOut p G n hn ε f B' := by
  obtain ⟨s, t, hs, ht, rest⟩ := h
  exact ⟨s, t, hs.trans hB, ht.trans hB, rest⟩

section Main

/-- The polynomial bounds of `ConvOut` after `n` convolutions, for `ε < 1` and `r ≥ 1`. -/
def ConvBound (j n : ℕ) (hn : n ≤ j + 2) : Prop :=
  ∃ (A : ℝ) (E : ℕ), 1 ≤ A ∧ 1 ≤ E ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin (j + 2) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (ε : ℝ) (r : ℕ) (α : Fin r → (∀ i, G i) → ZMod p),
      (∀ i, IsFormOn p Finset.univ (α i)) → 0 < ε → ε < 1 → 1 ≤ r →
      ConvOut p G n hn ε (fun y => if ∀ i, α i y = 0 then (1 : ℂ) else 0)
        (A * ((r : ℝ) * Real.logb p (p / ε)) ^ E)

lemma norm_indicator_le (P : Prop) [Decidable P] : ‖(if P then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

/-- **The induction on `l`** ([LukaRank] L605-L650): polynomial bounds for `ConvOut`
after `n` convolutions, from `Inner(j+1)` and `Columns(j+1)` (the base case is `ConvOutT.zero`, the step is `convStep`). -/
theorem conv_bound (j : ℕ) (hI : InnerInv j) (hC : ColumnsInv j) : ∀ (n : ℕ) (hn : n ≤ j + 2), ConvBound j n hn := by
  obtain ⟨Ci, Di, hCi, hDi, hI'⟩ := hI
  obtain ⟨Cc, Dc, hCc, hDc, hC'⟩ := hC
  intro n
  induction n with
  | zero =>
    intro hn
    refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
    intro p _ G _ _ _ ε r α hα hε hε1 hr
    have hL : 1 ≤ Real.logb p (p / ε) := logb_div_nonneg hε hε1.le
    have hrL : (r : ℝ) ≤ 1 * ((r : ℝ) * Real.logb p (p / ε)) ^ 1 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    refine (ConvOutT.zero α (fun i => isMultiaffine_of_additive (fun a x u v => ?_)) hrL ?_ _ (fun y => rfl) ε hε).toFin
    · exact (hα i).2 a (Finset.mem_univ _) x u v
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      positivity
  | succ n ih =>
    intro hn
    obtain ⟨A, E, hA, hE, hih⟩ := ih (Nat.le_of_succ_le hn)
    have hA8 : 1 ≤ A * 8 ^ E := by
      have : (1 : ℝ) ≤ 8 ^ E := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨A', E', hA', hE', hnum⟩ := step_numeric (A * 8 ^ E) Ci Cc Di Dc E hA8 hCi.le hCc.le hDi.le hDc.le
    refine ⟨A', E', hA', hE', ?_⟩
    intro p _ G _ _ _ ε r α hα hε hε1 hr
    have hL : 1 ≤ Real.logb p (p / ε) := logb_div_nonneg hε hε1.le
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hy : 1 ≤ (r : ℝ) * Real.logb p (p / ε) := by nlinarith
    have hθ : 0 < ε ^ 2 / 64 := by positivity
    have hθ1 : ε ^ 2 / 64 < 1 := by nlinarith
    have hih' := hih p G (ε ^ 2 / 64) r α hα hθ hθ1 hr
    have hlogθ := logb_sq_le (p := p) hε hε1.le
    have hy0 : 0 ≤ (r : ℝ) * Real.logb p (p / (ε ^ 2 / 64)) := by
      have := logb_div_nonneg (p := p) hθ hθ1.le
      positivity
    have hB0 : A * ((r : ℝ) * Real.logb p (p / (ε ^ 2 / 64))) ^ E ≤
        A * 8 ^ E * ((r : ℝ) * Real.logb p (p / ε)) ^ E := by
      have h1 : (r : ℝ) * Real.logb p (p / (ε ^ 2 / 64)) ≤ 8 * ((r : ℝ) * Real.logb p (p / ε)) := by nlinarith
      calc A * ((r : ℝ) * Real.logb p (p / (ε ^ 2 / 64))) ^ E ≤ A * (8 * ((r : ℝ) * Real.logb p (p / ε))) ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 h1 E) (by linarith)
        _ = _ := by rw [mul_pow]; ring
    have hB00 : 0 ≤ A * ((r : ℝ) * Real.logb p (p / (ε ^ 2 / 64))) ^ E := by positivity
    obtain ⟨hn1, hn2⟩ := hnum ((r : ℝ) * Real.logb p (p / ε)) (Real.logb p (p / ε))
      (A * ((r : ℝ) * Real.logb p (p / (ε ^ 2 / 64))) ^ E) hy hL (by nlinarith) hB00 hB0
    have hI2 : InnerWith j Ci Di := hI'
    have hC2 : ColumnsWith j Cc Dc := hC'
    have hstep := convStep (p := p) (G := G) hCi.le hDi.le hCc.le hDc.le hI2 hC2 n hn
      (fun y => if ∀ i, α i y = 0 then (1 : ℂ) else 0) (fun y => norm_indicator_le _) ε hε hε1.le
      (B0 := A * ((r : ℝ) * Real.logb p (p / (ε ^ 2 / 64))) ^ E) (B' := A' * ((r : ℝ) * Real.logb p (p / ε)) ^ E')
      hih' hn1 hn2
    exact hstep.toFin

/-- **`convAppThm`** ([LukaRank] L260-L263 and L600-L650): `Inner(j+1) ∧ Columns(j+1) ⇒ Conv(j+2, l+1)` in Lean indices, for every
direction `l`. -/
theorem convInv_of (j : ℕ) (hI : InnerInv j) (hC : ColumnsInv j) (l : Fin (j + 2)) : ConvInv (j + 1) l := by
  obtain ⟨A, E, hA, hE, hbd⟩ := conv_bound j hI hC (l.val + 1) (Nat.succ_le_of_lt l.2)
  refine ⟨A, ((2 * E : ℕ) : ℝ), by linarith, by exact_mod_cast (by omega : 0 < 2 * E), ?_⟩
  intro p _ G _ _ _ ε hε r α hα
  have hpow : ∀ x : ℝ, x ^ ((2 * E : ℕ) : ℝ) = x ^ (2 * E) := fun x => Real.rpow_natCast x _
  simp only [hpow]
  have hB0 : 0 ≤ A * ((r : ℝ) * Real.logb p (p / ε)) ^ (2 * E) :=
    mul_nonneg (by linarith) (Even.pow_nonneg ⟨E, by ring⟩ _)
  have hout : ConvOut p G (l.val + 1) (Nat.succ_le_of_lt l.2) ε
      (fun y => if ∀ i, α i y = 0 then (1 : ℂ) else 0) (A * ((r : ℝ) * Real.logb p (p / ε)) ^ (2 * E)) := by
    by_cases hε1 : 1 ≤ ε
    · exact (ConvOutT.of_one_le _ _ _ (fun y => norm_indicator_le _) hB0 ε hε1).toFin
    · by_cases hr : r = 0
      · subst hr
        exact (ConvOutT.of_rank_zero _ _ _ (fun y => by simp) hB0 ε hε).toFin
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr
        have hL : 1 ≤ Real.logb p (p / ε) := logb_div_nonneg hε (not_le.1 hε1).le
        have hy : 1 ≤ (r : ℝ) * Real.logb p (p / ε) := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          nlinarith
        refine (hbd p G ε r α hα hε (not_le.1 hε1) hr1).mono ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) (by linarith)
  obtain ⟨s, t, hs, ht, β, γ, m, c, μ, Λ, hβ, hγ, hig, -, hc, hden, happ⟩ := hout
  exact ⟨s, t, hs, ht, β, γ, m, c, μ, Λ, hβ, hγ, fun x z => hig l rfl x z, hc, hden, happ⟩

end Main

end RestrictedAPInverse.Rank
