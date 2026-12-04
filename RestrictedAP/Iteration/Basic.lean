module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Abstract stopping-time core of Propositions 6.1 and 6.2

Abstract form of the iteration in `prop:general-iteration` (lines 1587-1682 of the source),
Steps 1-3.  No progressions are mentioned: `S` is a set of achievable (dimension, density)
pairs, `B` is the threshold, `Δ` the density increment, and `σ, κ` the dimension-decay
constants of the dimension bound `n' ≥ σ n ^ κ`.
-/

@[expose] public section

namespace RestrictedAP

/-- Abstract hypotheses of the iteration of Proposition 6.1 (source lines 1580-1612):
`S` is the set of achievable (dimension, density) pairs, `B` the threshold, `Δ` the increment,
`0 < σ < 1`, `0 < κ ≤ 1`.  (densities) every density in `S` is at most `1`;
(increment) from `(m, β) ∈ S` with `0 < β` and `B β ≤ m` one reaches `(m', β') ∈ S` with
`σ m ^ κ ≤ m'` and `β + Δ β ≤ β'`; (monotonicity) on `(0,1]`, `Δ` is nondecreasing and positive,
`B` is nonincreasing, and `1 ≤ B`. -/
def IterationHyp (S : Set (ℕ × ℝ)) (B Δ : ℝ → ℝ) (σ κ : ℝ) : Prop :=
  0 < σ ∧ σ < 1 ∧ 0 < κ ∧ κ ≤ 1 ∧
  (∀ p ∈ S, p.2 ≤ 1) ∧
  (∀ p ∈ S, 0 < p.2 → B p.2 ≤ (p.1 : ℝ) →
    ∃ q ∈ S, σ * (p.1 : ℝ) ^ κ ≤ q.1 ∧ p.2 + Δ p.2 ≤ q.2) ∧
  (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → Δ u ≤ Δ v ∧ B v ≤ B u) ∧
  (∀ u : ℝ, 0 < u → u ≤ 1 → 0 < Δ u ∧ 1 ≤ B u)

/-- A chain of `t` consecutive admissible updates (Step 1 of Proposition 6.1) starting from
`(n, α)`: the pairs `(m j, β j)`, `j ≤ t`, lie in `S`, and each of the `t` updates is admissible
(`B (β j) ≤ m j`) and satisfies the increment clause. -/
def IsIterChain (S : Set (ℕ × ℝ)) (B Δ : ℝ → ℝ) (σ κ : ℝ) (n : ℕ) (α : ℝ) (t : ℕ)
    (m : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  m 0 = n ∧ β 0 = α ∧ (∀ j ≤ t, (m j, β j) ∈ S) ∧
  ∀ j < t, B (β j) ≤ m j ∧ σ * (m j : ℝ) ^ κ ≤ m (j + 1) ∧ β j + Δ (β j) ≤ β (j + 1)

variable {S : Set (ℕ × ℝ)} {B Δ : ℝ → ℝ} {σ κ : ℝ} {n : ℕ} {α : ℝ} {t : ℕ}
  {m : ℕ → ℕ} {β : ℕ → ℝ}

/-- Along a chain the densities stay `≥ α` and grow by at least `Δ α` per update. -/
theorem IsIterChain.density_ge (h : IterationHyp S B Δ σ κ) (hα : 0 < α)
    (hc : IsIterChain S B Δ σ κ n α t m β) :
    ∀ j ≤ t, α ≤ β j ∧ α + j * Δ α ≤ β j := by
  obtain ⟨hσ0, hσ1, hκ0, hκ1, hS1, hinc, hmono, hpos⟩ := h
  obtain ⟨hm0, hβ0, hmem, hstep⟩ := hc
  have hα1 : α ≤ 1 := by
    have := hS1 _ (hmem 0 (Nat.zero_le _))
    simpa [hβ0] using this
  intro j
  induction j with
  | zero => intro _; simp [hβ0]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hβj1 : β j ≤ 1 := hS1 _ (hmem j (by omega))
    have hD := (hmono α (β j) hα h1 hβj1).1
    have hDpos := (hpos α hα hα1).1
    have hs := (hstep j (by omega)).2.2
    push_cast
    constructor <;> nlinarith

/-- Step 1 of Proposition 6.1: if `T Δ(α) ≥ 1` there is no chain of `T` admissible updates
from `(n, α) ∈ S` (the density would exceed `1`). -/
theorem not_isIterChain_of_one_le (h : IterationHyp S B Δ σ κ) (hα : 0 < α) (T : ℕ)
    (hT : 1 ≤ (T : ℝ) * Δ α) :
    ¬ ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α T m β := by
  rintro ⟨m, β, hc⟩
  have h1 := (hc.density_ge h hα T le_rfl).2
  have h2 := h.2.2.2.2.1 _ (hc.2.2.1 T le_rfl)
  simp only at h2
  linarith

/-- Step 2 (`0 < κ < 1`), sharp form: a sequence of dimensions with `m (j+1) ≥ σ (m j)^κ`
satisfies `m j ≥ σ ^ ((1 - κ ^ j)/(1 - κ)) * n ^ (κ ^ j)`. -/
theorem iteration_dimension_decay_sharp (hσ0 : 0 < σ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (n t : ℕ)
    (m : ℕ → ℕ) (h0 : m 0 = n) (hstep : ∀ j < t, σ * (m j : ℝ) ^ κ ≤ m (j + 1)) :
    ∀ j ≤ t, σ ^ ((1 - κ ^ j) / (1 - κ)) * (n : ℝ) ^ (κ ^ j) ≤ m j := by
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs := hstep j (by omega)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hk : 1 - κ ≠ 0 := by linarith
    have h1 : (σ ^ ((1 - κ ^ j) / (1 - κ)) * (n : ℝ) ^ (κ ^ j)) ^ κ ≤ (m j : ℝ) ^ κ :=
      Real.rpow_le_rpow (by positivity) ih' hκ0.le
    have e : σ ^ ((1 - κ ^ (j + 1)) / (1 - κ)) * (n : ℝ) ^ (κ ^ (j + 1)) =
        σ * (σ ^ ((1 - κ ^ j) / (1 - κ)) * (n : ℝ) ^ (κ ^ j)) ^ κ := by
      have ee : (1 - κ ^ (j + 1)) / (1 - κ) = 1 + (1 - κ ^ j) / (1 - κ) * κ := by
        field_simp; ring
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hσ0.le,
        ← Real.rpow_mul hn, ee, Real.rpow_add hσ0, Real.rpow_one, pow_succ, mul_assoc]
    rw [e]
    calc σ * (σ ^ ((1 - κ ^ j) / (1 - κ)) * (n : ℝ) ^ (κ ^ j)) ^ κ
        ≤ σ * (m j : ℝ) ^ κ := by gcongr
      _ ≤ _ := hs

/-- Step 2 of Proposition 6.1 (`0 < κ < 1`): `n_j ≥ a n ^ (κ ^ j)` with `a = σ ^ (1/(1-κ))`. -/
theorem iteration_dimension_decay (hσ0 : 0 < σ) (hσ1 : σ < 1) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (n t : ℕ) (m : ℕ → ℕ) (h0 : m 0 = n)
    (hstep : ∀ j < t, σ * (m j : ℝ) ^ κ ≤ m (j + 1)) :
    ∀ j ≤ t, σ ^ (1 / (1 - κ)) * (n : ℝ) ^ (κ ^ j) ≤ m j := by
  intro j hj
  refine le_trans ?_ (iteration_dimension_decay_sharp hσ0 hκ0 hκ1 n t m h0 hstep j hj)
  have hk : 0 < 1 - κ := by linarith
  have : σ ^ (1 / (1 - κ)) ≤ σ ^ ((1 - κ ^ j) / (1 - κ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1.le
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hκ0.le j]) hk.le
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- Step 3 of Proposition 6.1 (`κ = 1`): `n_j ≥ σ ^ j n`. -/
theorem iteration_dimension_decay_one (hσ0 : 0 < σ) (n t : ℕ) (m : ℕ → ℕ) (h0 : m 0 = n)
    (hstep : ∀ j < t, σ * (m j : ℝ) ^ (1 : ℝ) ≤ m (j + 1)) :
    ∀ j ≤ t, σ ^ j * (n : ℝ) ≤ m j := by
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs := hstep j (by omega)
    rw [Real.rpow_one] at hs
    calc σ ^ (j + 1) * (n : ℝ) = σ * (σ ^ j * n) := by ring
      _ ≤ σ * m j := by gcongr
      _ ≤ _ := hs

/-- Generic existence of chains: if every dimension sequence obeying the recursion has
`m t ≥ B α` for `t < T`, then `T` consecutive admissible updates exist. -/
theorem exists_isIterChain_of_lower (h : IterationHyp S B Δ σ κ) (hn : (n, α) ∈ S)
    (hα : 0 < α) (T : ℕ)
    (hlow : ∀ (m : ℕ → ℕ) (t : ℕ), t < T → m 0 = n →
      (∀ j < t, σ * (m j : ℝ) ^ κ ≤ m (j + 1)) → B α ≤ m t) :
    ∀ t ≤ T, ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α t m β := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun _ => n, fun _ => α, rfl, rfl, fun j _ => hn, fun j hj => absurd hj (by omega)⟩
  | succ t ih =>
    intro ht
    obtain ⟨m, β, hc⟩ := ih (by omega)
    have hdens := hc.density_ge h hα
    obtain ⟨hσ0, hσ1, hκ0, hκ1, hS1, hinc, hmono, hpos⟩ := h
    obtain ⟨hm0, hβ0, hmem, hstep⟩ := hc
    have hβt1 : β t ≤ 1 := hS1 _ (hmem t le_rfl)
    have hα1 : α ≤ 1 := by
      have := hS1 _ hn
      simpa using this
    have hadm : B (β t) ≤ m t :=
      le_trans (hmono α (β t) hα (hdens t le_rfl).1 hβt1).2
        (hlow m t (by omega) hm0 (fun j hj => (hstep j hj).2.1))
    obtain ⟨q, hq, hq1, hq2⟩ :=
      hinc (m t, β t) (hmem t le_rfl) (lt_of_lt_of_le hα (hdens t le_rfl).1) hadm
    refine ⟨fun j => if j = t + 1 then q.1 else m j, fun j => if j = t + 1 then q.2 else β j,
      ?_, ?_, ?_, ?_⟩
    · simp [hm0]
    · simp [hβ0]
    · intro j hj
      by_cases hjt : j = t + 1
      · simpa [hjt] using hq
      · simpa [hjt] using hmem j (by omega)
    · intro j hj
      by_cases hjt : j = t
      · subst hjt
        simp only [show j ≠ j + 1 by omega, ↓reduceIte]
        exact ⟨hadm, hq1, hq2⟩
      · have h1 : j ≠ t + 1 := by omega
        have h2 : j + 1 ≠ t + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hstep j (by omega)

/-- Stage 2 of Proposition 6.1 (`0 < κ < 1`): if `n ≥ (B α / a)^(κ^(-T))`, where
`a = σ^(1/(1-κ))`, then `T` consecutive updates are admissible. -/
theorem exists_isIterChain_of_large_dim (h : IterationHyp S B Δ σ κ) (hκ : κ < 1)
    (hn : (n, α) ∈ S) (hα : 0 < α) (T : ℕ)
    (hthr : (B α / σ ^ (1 / (1 - κ))) ^ ((κ ^ T)⁻¹) ≤ (n : ℝ)) :
    ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α T m β := by
  obtain ⟨hσ0, hσ1, hκ0, hκ1, hS1, hinc, hmono, hpos⟩ := h
  have h' : IterationHyp S B Δ σ κ := ⟨hσ0, hσ1, hκ0, hκ1, hS1, hinc, hmono, hpos⟩
  have hα1 : α ≤ 1 := by
    have := hS1 _ hn
    simpa using this
  have hB1 : 1 ≤ B α := (hpos α hα hα1).2
  set a := σ ^ (1 / (1 - κ)) with ha
  have hk : 0 < 1 - κ := by linarith
  have ha0 : 0 < a := Real.rpow_pos_of_pos hσ0 _
  have ha1 : a < 1 := Real.rpow_lt_one hσ0.le hσ1 (by positivity)
  have hX : 1 ≤ B α / a := by rw [le_div_iff₀ ha0]; linarith
  have hkT : 0 < κ ^ T := pow_pos hκ0 T
  have hn1 : (1 : ℝ) ≤ n :=
    le_trans (Real.one_le_rpow hX (by positivity)) hthr
  have hnk : B α / a ≤ (n : ℝ) ^ (κ ^ T) := by
    have := Real.rpow_le_rpow (by positivity) hthr hkT.le
    rwa [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hkT.ne', Real.rpow_one] at this
  refine exists_isIterChain_of_lower h' hn hα T ?_ T le_rfl
  intro m t ht hm0 hstep
  have hd := iteration_dimension_decay hσ0 hσ1 hκ0 hκ n t m hm0 hstep t le_rfl
  have hpow : (n : ℝ) ^ (κ ^ T) ≤ (n : ℝ) ^ (κ ^ t) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (pow_le_pow_of_le_one hκ0.le hκ.le ht.le)
  calc B α = a * (B α / a) := by field_simp
    _ ≤ a * (n : ℝ) ^ (κ ^ T) := by gcongr
    _ ≤ a * (n : ℝ) ^ (κ ^ t) := by gcongr
    _ ≤ m t := hd

/-- Stage 3 of Proposition 6.1 (`κ = 1`): if `n ≥ B α σ^(-T)` then `T` consecutive updates are
admissible. -/
theorem exists_isIterChain_of_large_dim_one (h : IterationHyp S B Δ σ κ) (hκ : κ = 1)
    (hn : (n, α) ∈ S) (hα : 0 < α) (T : ℕ)
    (hthr : B α * (σ ^ T)⁻¹ ≤ (n : ℝ)) :
    ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α T m β := by
  have hσ0 : 0 < σ := h.1
  have hσ1 : σ < 1 := h.2.1
  refine exists_isIterChain_of_lower h hn hα T ?_ T le_rfl
  intro m t ht hm0 hstep
  subst hκ
  have hd := iteration_dimension_decay_one hσ0 n t m hm0 hstep t le_rfl
  have hpow : σ ^ T ≤ σ ^ t := pow_le_pow_of_le_one hσ0.le hσ1.le ht.le
  have hσT : 0 < σ ^ T := pow_pos hσ0 T
  calc B α = σ ^ T * (B α * (σ ^ T)⁻¹) := by field_simp
    _ ≤ σ ^ T * n := by gcongr
    _ ≤ σ ^ t * n := by gcongr
    _ ≤ m t := hd

/-- `eq:loglog-stopping-bound`, `T`-parametric: if there is no chain of `T` admissible updates
from `(n, α) ∈ S` then, for `n ≥ 3` and `0 < κ < 1`,
`log log n < T log (1/κ) + log log (B α / a)`, `a = σ^(1/(1-κ))`. -/
theorem iteration_loglog_of_no_chain (h : IterationHyp S B Δ σ κ) (hκ : κ < 1)
    (hn : (n, α) ∈ S) (hα : 0 < α) (hn3 : 3 ≤ n) (T : ℕ)
    (hno : ¬ ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α T m β) :
    Real.log (Real.log n) <
      T * Real.log (1 / κ) + Real.log (Real.log (B α / σ ^ (1 / (1 - κ)))) := by
  have hσ0 : 0 < σ := h.1
  have hσ1 : σ < 1 := h.2.1
  have hκ0 : 0 < κ := h.2.2.1
  have hα1 : α ≤ 1 := by
    have := h.2.2.2.2.1 _ hn
    simpa using this
  have hB1 : 1 ≤ B α := (h.2.2.2.2.2.2.2 α hα hα1).2
  have hk : 0 < 1 - κ := by linarith
  have ha0 : 0 < σ ^ (1 / (1 - κ)) := Real.rpow_pos_of_pos hσ0 _
  have ha1 : σ ^ (1 / (1 - κ)) < 1 := Real.rpow_lt_one hσ0.le hσ1 (by positivity)
  have hX : 1 < B α / σ ^ (1 / (1 - κ)) := by rw [lt_div_iff₀ ha0]; linarith
  have hlt : (n : ℝ) < (B α / σ ^ (1 / (1 - κ))) ^ ((κ ^ T)⁻¹) := by
    by_contra hge
    exact hno (exists_isIterChain_of_large_dim h hκ hn hα T (not_lt.mp hge))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogX : 0 < Real.log (B α / σ ^ (1 / (1 - κ))) := Real.log_pos hX
  have h1 : Real.log n < (κ ^ T)⁻¹ * Real.log (B α / σ ^ (1 / (1 - κ))) := by
    have := Real.log_lt_log hn0 hlt
    rwa [Real.log_rpow (by linarith)] at this
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have h2 := Real.log_lt_log hlogn h1
  rw [Real.log_mul (by positivity) hlogX.ne'] at h2
  have e : Real.log ((κ ^ T)⁻¹) = T * Real.log (1 / κ) := by
    rw [Real.log_inv, Real.log_pow, one_div, Real.log_inv]; ring
  linarith

/-- `eq:log-stopping-bound`, `T`-parametric: if there is no chain of `T` admissible updates
from `(n, α) ∈ S`, `κ = 1`, `1 ≤ n`, then `log n < T log (1/σ) + log (B α)`. -/
theorem iteration_log_of_no_chain (h : IterationHyp S B Δ σ κ) (hκ : κ = 1)
    (hn : (n, α) ∈ S) (hα : 0 < α) (hn1 : 1 ≤ n) (T : ℕ)
    (hno : ¬ ∃ (m : ℕ → ℕ) (β : ℕ → ℝ), IsIterChain S B Δ σ κ n α T m β) :
    Real.log n < T * Real.log (1 / σ) + Real.log (B α) := by
  have hσ0 : 0 < σ := h.1
  have hσ1 : σ < 1 := h.2.1
  have hα1 : α ≤ 1 := by
    have := h.2.2.2.2.1 _ hn
    simpa using this
  have hB1 : 1 ≤ B α := (h.2.2.2.2.2.2.2 α hα hα1).2
  have hlt : (n : ℝ) < B α * (σ ^ T)⁻¹ := by
    by_contra hge
    exact hno (exists_isIterChain_of_large_dim_one h hκ hn hα T (not_lt.mp hge))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 := Real.log_lt_log hn0 hlt
  rw [Real.log_mul (by linarith) (by positivity)] at h2
  have e : Real.log ((σ ^ T)⁻¹) = T * Real.log (1 / σ) := by
    rw [Real.log_inv, Real.log_pow, one_div, Real.log_inv]; ring
  linarith

/-- `eq:loglog-stopping-bound` (Proposition 6.1, Step 2): for `(n, α) ∈ S`, `0 < α`, `n ≥ 3`,
`0 < κ < 1`, and `T = ⌈1/Δ(α)⌉`:
`log log n < T log(1/κ) + log log (B α / a)`, `a = σ^(1/(1-κ))`. -/
theorem iteration_loglog_bound (h : IterationHyp S B Δ σ κ) (hκ : κ < 1)
    (hn : (n, α) ∈ S) (hα : 0 < α) (hn3 : 3 ≤ n) :
    Real.log (Real.log n) <
      (⌈1 / Δ α⌉₊ : ℕ) * Real.log (1 / κ) +
        Real.log (Real.log (B α / σ ^ (1 / (1 - κ)))) := by
  have hα1 : α ≤ 1 := by
    have := h.2.2.2.2.1 _ hn
    simpa using this
  have hD := (h.2.2.2.2.2.2.2 α hα hα1).1
  refine iteration_loglog_of_no_chain h hκ hn hα hn3 _ (not_isIterChain_of_one_le h hα _ ?_)
  have := Nat.le_ceil (1 / Δ α)
  rw [div_le_iff₀ hD] at this
  exact this

/-- `eq:log-stopping-bound` (Proposition 6.1, Step 3): for `(n, α) ∈ S`, `0 < α`, `1 ≤ n`,
`κ = 1` and `T = ⌈1/Δ(α)⌉`: `log n < T log(1/σ) + log (B α)`. -/
theorem iteration_log_bound (h : IterationHyp S B Δ σ κ) (hκ : κ = 1)
    (hn : (n, α) ∈ S) (hα : 0 < α) (hn1 : 1 ≤ n) :
    Real.log n < (⌈1 / Δ α⌉₊ : ℕ) * Real.log (1 / σ) + Real.log (B α) := by
  have hα1 : α ≤ 1 := by
    have := h.2.2.2.2.1 _ hn
    simpa using this
  have hD := (h.2.2.2.2.2.2.2 α hα hα1).1
  refine iteration_log_of_no_chain h hκ hn hα hn1 _ (not_isIterChain_of_one_le h hα _ ?_)
  have := Nat.le_ceil (1 / Δ α)
  rw [div_le_iff₀ hD] at this
  exact this

end RestrictedAP
