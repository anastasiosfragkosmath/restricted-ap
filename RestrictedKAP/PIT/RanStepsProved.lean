module

public import RestrictedKAP.PIT.RanCopies

/-!
# Proved replacement for `RanSteps.independent_copies_sum`

`independent_copies_sum` was `sorry` in `RanSteps.lean`; it is proved in `RanCopies` (which imports
`RanSteps`).  It is moved here unchanged (same name, same statement) and proved from
`Copies.independent_copies_sum_proof`; `independent_copies_sum_proved` remains as the twin.  The
declarations that depend on it (`one_scale`, `all_scales`, `ran_induction`,
`common_physical_factors_ran_proof`) are moved here too.  `halving_step` is still `sorry` in
`RanSteps.lean`, so `ran_induction` and `common_physical_factors_ran_proof` still depend on it.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps
open RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedAPInverse

/-- **Step lemma 1: sum of `n` independent copies of a random subspace** ([PIT26, L1046-L1048,
L1051-L1055]).  Given a random subspace `K ~ μ` of `Λ` and `n ≥ 1`, there is a random subspace `ν`
(the law of `K₁ + ⋯ + Kₙ` for `K₁, …, Kₙ` independent copies of `K`) such that

* every `K` in the support of `ν` is `⨆ i, f i` for some `f i` in the support of `μ`, and each
  element of `K` is a sum `∑ xᵢ` with `xᵢ ∈ f i`;
* the *`n`-th power inequality*: if `E, F` are events with
  "`⨆ f ∈ F` (for `f i ∈ supp μ`) implies `f i ∈ E` for all `i`" then `ν(F) ≤ μ(E)ⁿ`.

*Why true.*  Take `ν.weight S = ∑_{f : Fin n → Submodule, ⨆ f = S} ∏ᵢ μ.weight (f i)`; it is a
finitely supported probability weight (the product weight on `Fin n → Submodule` has total mass
`1`, pushed forward along `f ↦ ⨆ f`).  Then `ν(F) = ∑_{f, ⨆ f ∈ F} ∏ μ(f i)`; terms with some
`f i ∉ supp μ` vanish, and for the others `f i ∈ E` by hypothesis, so
`ν(F) ≤ ∑_{f, ∀ i, f i ∈ E} ∏ μ(f i) = (∑_{K ∈ E} μ(K))ⁿ = μ(E)ⁿ`.  (Pure finite probability.) -/
theorem independent_copies_sum {p : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]
    (μ : RandomSubspace p Λ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ν : RandomSubspace p Λ,
      (∀ K ∈ ν.supp, ∃ f : Fin n → Submodule (ZMod p) Λ, (∀ i, f i ∈ μ.supp) ∧
        K = ⨆ i, f i ∧ ∀ a ∈ K, ∃ x : Fin n → Λ, (∀ i, x i ∈ f i) ∧ a = ∑ i, x i) ∧
      ∀ E F : Set (Submodule (ZMod p) Λ),
        (∀ f : Fin n → Submodule (ZMod p) Λ, (∀ i, f i ∈ μ.supp) → (⨆ i, f i) ∈ F →
          ∀ i, f i ∈ E) → ν.prob F ≤ μ.prob E ^ n :=
  Copies.independent_copies_sum_proof μ n hn

section Assembly

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {L C : ℝ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {T : Λ → (∀ i, G i) → ZMod p}

/-- One scale of the iteration of §4.4: `n` independent copies, `⌈log₂ (2n)⌉` halvings of their sum
space, and the `n`-th root. -/
theorem one_scale (hC : 0 < C) (hH : HalvingStatement p d L C) (hT : IsTensorPencil p T)
    (n : ℕ) (hn : 1 ≤ n) (m₀ : ℕ) (J₀ : Fin m₀ → Finset (Fin d))
    (φ₀ : Fin m₀ → (∀ i, G i) → ZMod p) (hs : StrongList p L J₀ φ₀)
    (ν : RandomSubspace p Λ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcap : ∀ K ∈ ν.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊) :
    ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p),
      StrongList p L J₁ φ₁ ∧ (m₁ : ℝ) ≤ m₀ + 2 * C * (n * ρ) ∧
      (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) * (Nat.clog 2 (2 * n) : ℝ) / n)) ≤
        ν.prob (CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊) := by
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨νs, hsupp, hpow⟩ := independent_copies_sum ν n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcap' : ∀ K ∈ νs.supp, ∀ a ∈ K, RelRankLE p J₀ φ₀ (T a) ⌊(n : ℝ) * ρ⌋₊ := by
    intro K hK a ha
    obtain ⟨f, hf, rfl, hdec⟩ := hsupp K hK
    obtain ⟨x, hx, rfl⟩ := hdec a ha
    have h := relRankLE_sum hT J₀ φ₀ n x (fun _ => ⌊ρ⌋₊)
      (fun i => hcap (f i) (hf i) (x i) (hx i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    refine relRankLE_mono ?_ h
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hρ) hn0.le
  obtain ⟨m₁, J₁, φ₁, F, hs₁, hm₁, hprob, hFsub⟩ :=
    halving_chain hC hH hT (Nat.clog 2 (2 * n)) m₀ J₀ φ₀ hs νs (n * ρ) (by positivity) hcap'
  refine ⟨m₁, J₁, φ₁, hs₁, hm₁, ?_⟩
  set E := CapEvent T J₁ φ₁ ⌊ρ / 2⌋₊ with hE
  have hFE : ∀ f : Fin n → Submodule (ZMod p) Λ, (∀ i, f i ∈ ν.supp) → (⨆ i, f i) ∈ F →
      ∀ i, f i ∈ E := by
    intro f _ hmem i a ha
    have h1 := hFsub hmem a ((le_iSup f i) ha)
    refine relRankLE_mono (Nat.floor_le_floor ?_) h1
    exact cap_after_halvings n hn ρ hρ
  have h2 := hpow E F hFE
  set c : ℝ := C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) with hc
  set t := Nat.clog 2 (2 * n) with ht
  have hx0 : 0 ≤ ν.prob E := prob_nonneg _ _
  have e1 : ((p : ℝ) ^ (-c)) ^ t = (p : ℝ) ^ (-c * t) := (Real.rpow_mul_natCast hp1.le _ _).symm
  have e2 : ((p : ℝ) ^ (-(c * t / n))) ^ n = (p : ℝ) ^ (-c * t) := by
    rw [← Real.rpow_mul_natCast hp1.le]
    congr 1
    field_simp
  have h3 : ((p : ℝ) ^ (-(c * t / n))) ^ n ≤ (ν.prob E) ^ n := by
    rw [e2, ← e1]
    exact hprob.trans h2
  have := (pow_le_pow_iff_left₀ (Real.rpow_nonneg hp1.le _) hx0 (by omega)).1 h3
  exact this

/-- All scales: after `J` scales, a strong list of length `≤ 4 C r ∑_{j<J} e_j` and an event of
probability `≥ p^{-C(1+b) ∑_{j<J} e_j}` on which every label has relative rank `≤ ⌊r/2^J⌋`. -/
theorem all_scales (hC : 0 < C) (hH : HalvingStatement p d L C) (hd : 2 ≤ d)
    (hT : IsTensorPencil p T) (μ : RandomSubspace p Λ) (r : ℕ)
    (hcap0 : ∀ K ∈ μ.supp, ∀ a ∈ K, prank p (T a) ≤ r) :
    ∀ J : ℕ, ∃ (m₁ : ℕ) (J₁ : Fin m₁ → Finset (Fin d)) (φ₁ : Fin m₁ → (∀ i, G i) → ZMod p)
      (F : Set (Submodule (ZMod p) Λ)),
      StrongList p L J₁ φ₁ ∧ (m₁ : ℝ) ≤ 4 * C * r * ∑ j ∈ Finset.range J, eJ j ∧
      (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) * ∑ j ∈ Finset.range J, eJ j)) ≤
        μ.prob F ∧ F ⊆ CapEvent T J₁ φ₁ ⌊(r : ℝ) / 2 ^ J⌋₊ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set c : ℝ := C * (1 + (Module.finrank (ZMod p) Λ : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  intro J
  induction J with
  | zero =>
    refine ⟨0, fun j => j.elim0, fun j => j.elim0, {K | K ∈ μ.supp}, strongList_empty p L _ _,
      by simp, ?_, ?_⟩
    · rw [prob_eq_one_of_supp_subset μ (S := {K | K ∈ μ.supp}) fun K hK => hK]; simp
    · intro K hK a ha
      have hform := hT.2 a
      have h1 := prank_spec hd (T a) hform
      have h2 : PartitionRankLE p (T a) r := by
        obtain ⟨r', hr', rest⟩ := h1
        exact ⟨r', hr'.trans (hcap0 K hK a ha), rest⟩
      simpa using relRankLE_of_partitionRankLE (J := fun j : Fin 0 => j.elim0)
        (φ := fun j : Fin 0 => j.elim0) h2
  | succ J ih =>
    obtain ⟨m₁, J₁, φ₁, F, hs, hm, hprob, hF⟩ := ih
    have hq0 : 0 < (p : ℝ) ^ (-(c * ∑ j ∈ Finset.range J, eJ j)) := Real.rpow_pos_of_pos hp0 _
    have hpos : 0 < μ.prob F := lt_of_lt_of_le hq0 hprob
    obtain ⟨ν, hsupp, hcond⟩ := condition_exists μ F hpos
    have hρ : (0 : ℝ) ≤ (r : ℝ) / 2 ^ J := by positivity
    obtain ⟨m₂, J₂, φ₂, hs₂, hm₂, hprob₂⟩ := one_scale hC hH hT (nsc J) (nsc_ge_one J) m₁ J₁ φ₁
      hs ν ((r : ℝ) / 2 ^ J) hρ (fun K hK a ha => hF (hsupp K hK).2 a ha)
    refine ⟨m₂, J₂, φ₂, CapEvent T J₂ φ₂ ⌊((r : ℝ) / 2 ^ J) / 2⌋₊ ∩ F, hs₂, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]
      have h1 := nsc_mul_le J (r : ℝ) (Nat.cast_nonneg r)
      have h2 : 0 ≤ eJ J := (eJ_pos J).le
      have h3 : 0 ≤ ∑ j ∈ Finset.range J, eJ j := Finset.sum_nonneg fun j _ => (eJ_pos j).le
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * C)]
    · rw [← hcond (CapEvent T J₂ φ₂ ⌊((r : ℝ) / 2 ^ J) / 2⌋₊)]
      rw [Finset.sum_range_succ, mul_add, neg_add, Real.rpow_add hp0]
      have h1 : (p : ℝ) ^ (-(c * eJ J)) ≤
          (p : ℝ) ^ (-(c * (Nat.clog 2 (2 * nsc J) : ℝ) / (nsc J : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1
        have := clog_div_le J
        have h3 : c * (Nat.clog 2 (2 * nsc J) : ℝ) / (nsc J : ℝ) ≤ c * eJ J := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left this hc0.le
        linarith
      have key := mul_le_mul (h1.trans hprob₂) hprob hq0.le (prob_nonneg _ _)
      rw [mul_comm]
      exact key
    · intro K hK
      have e : (r : ℝ) / 2 ^ J / 2 = (r : ℝ) / 2 ^ (J + 1) := by rw [pow_succ]; ring
      rw [← e]
      exact hK.1

end Assembly

/-! ### The main theorem -/

-- `ran_induction` (old-route statement, never proved and unused) was deleted on 2026-12-19.

theorem independent_copies_sum_proved : type_of% @independent_copies_sum :=
  @independent_copies_sum

end RestrictedKAP.PIT.RanSteps

namespace RestrictedKAP.PIT.CommonFactors

-- `common_physical_factors_ran_proof` (old-route statement, never proved and unused) was deleted on 2026-12-19.

end RestrictedKAP.PIT.CommonFactors
