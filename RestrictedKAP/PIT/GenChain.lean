module

public import RestrictedKAP.PIT.GenDefs

/-!
# The halving at general arity: the abstract chain of stages

The proofs of [U, Theorem 7.1] and of [H, Theorem 2.3] have the same shape: a decoder from
transcripts to states, built stage by stage, such that for every good subspace `𝒦` of labels
some transcript gives a state whose domain contains `𝒦`, which satisfies the bookkeeping
invariant, and whose mean cost over `𝒦` is bounded.  This file proves that shape once, for an
arbitrary type of states.  No `sorry`.

* `Reach has cost good Lev Inv NA NB e`: a decoder `(Fin NA → Λ) × Fin NB → St` (`NA` labels and
  a discrete component with `NB` values) with `Lev (dec c)` for *every* transcript `c`, and for
  every good `𝒦` a transcript `c` with `𝒦 ⊆ dom (dec c)`, `Inv (dec c)` and
  `∑_{h ∈ 𝒦} cost (dec c) h ≤ |𝒦| e`.
* `Step (p := p) has cost Lev Lev' Inv Inv' a b A δ`: one stage (the shape of [U, Corollary 6.2] and
  [H, Corollary 6.4]): a new state as a function of the old one and of `a` labels and a discrete
  value in `Fin b`, with mean cost `≤ A e + δ`.
* `reach_step`, `reach_chain` (`n` stages: mean cost `≤ A^n (e₀ + ∑ δ_j)`), `reach_repack`
  (transcripts `(Fin N → Λ) × Fin N`), `reach_mono`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module

section Chain

variable {p : ℕ} [Fact p.Prime] {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
  {St : Type} (has : St → Λ → Prop) (cost : St → Λ → ℝ)

/-- The invariant of a chain of stages (see the file docstring). -/
def Reach (good : Submodule (ZMod p) Λ → Prop) (Lev Inv : St → Prop) (NA NB : ℕ) (e : ℝ) :
    Prop :=
  ∃ dec : (Fin NA → Λ) × Fin NB → St, (∀ c, Lev (dec c)) ∧
    ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], good 𝒦 →
      ∃ c, (∀ h ∈ 𝒦, has (dec c) h) ∧ Inv (dec c) ∧
        ∑ h : 𝒦, cost (dec c) h ≤ Fintype.card 𝒦 * e

/-- One stage with its decoder (see the file docstring). -/
def Step (Lev Lev' Inv Inv' : St → Prop) (a b : ℕ) (A δ : ℝ) : Prop :=
  ∀ s, Lev s → ∃ nxt : (Fin a → Λ) × Fin b → St, (∀ c, Lev' (nxt c)) ∧
    ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, has s h) → Inv s →
      ∃ c, (∀ h ∈ 𝒦, has (nxt c) h) ∧ Inv' (nxt c) ∧
        ∑ h : 𝒦, cost (nxt c) h ≤ A * ∑ h : 𝒦, cost s h + Fintype.card 𝒦 * δ

variable {has cost}
variable {good : Submodule (ZMod p) Λ → Prop} {Lev Lev' Inv Inv' : St → Prop}

theorem reach_mono {NA NB : ℕ} {e e' : ℝ} (he : e ≤ e')
    (h : Reach has cost good Lev Inv NA NB e) : Reach has cost good Lev Inv NA NB e' := by
  obtain ⟨dec, hL, hdec⟩ := h
  refine ⟨dec, hL, fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := hdec 𝒦 h𝒦
  exact ⟨c, h1, h2, h3.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩

/-- **One stage of a chain.** -/
theorem reach_step {NA NB a b : ℕ} {e A δ : ℝ} (hA : 0 ≤ A)
    (h : Reach has cost good Lev Inv NA NB e)
    (hstep : Step (p := p) has cost Lev Lev' Inv Inv' a b A δ) :
    Reach has cost good Lev' Inv' (NA + a) (NB * b) (A * e + δ) := by
  classical
  obtain ⟨dec, hL, hdec⟩ := h
  choose nxt hnxtL hnxt using fun s : {s : St // Lev s} => hstep s.1 s.2
  refine ⟨fun c => nxt ⟨dec (fun i => c.1 (Fin.castAdd a i), (finProdFinEquiv.symm c.2).1), hL _⟩
    (fun i => c.1 (Fin.natAdd NA i), (finProdFinEquiv.symm c.2).2), fun c => hnxtL _ _,
    fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨c₁, hhas, hinv, hm⟩ := hdec 𝒦 h𝒦
  obtain ⟨c₂, hhas', hinv', hm'⟩ := hnxt ⟨dec c₁, hL c₁⟩ 𝒦 hhas hinv
  refine ⟨(Fin.append c₁.1 c₂.1, finProdFinEquiv (c₁.2, c₂.2)), ?_⟩
  have e1 : ((fun i => Fin.append c₁.1 c₂.1 (Fin.castAdd a i),
      (finProdFinEquiv.symm (finProdFinEquiv (c₁.2, c₂.2))).1) : (Fin NA → Λ) × Fin NB) = c₁ := by
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (funext fun i => Fin.append_left _ _ i) rfl
  have e2 : ((fun i => Fin.append c₁.1 c₂.1 (Fin.natAdd NA i),
      (finProdFinEquiv.symm (finProdFinEquiv (c₁.2, c₂.2))).2) : (Fin a → Λ) × Fin b) = c₂ := by
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (funext fun i => Fin.append_right _ _ i) rfl
  simp only [e1, e2]
  refine ⟨hhas', hinv', ?_⟩
  have := mul_le_mul_of_nonneg_left hm hA
  calc ∑ h : 𝒦, cost (nxt ⟨dec c₁, hL c₁⟩ c₂) h
      ≤ A * ∑ h : 𝒦, cost (dec c₁) h + Fintype.card 𝒦 * δ := hm'
    _ ≤ A * (Fintype.card 𝒦 * e) + Fintype.card 𝒦 * δ := by linarith
    _ = Fintype.card 𝒦 * (A * e + δ) := by ring

/-- **A chain of `n` stages**: with a common factor `A ≥ 1` the mean cost is at most
`A^n (e₀ + ∑_{j<n} δ_j)`; the transcript has `NA + ∑ a_j` labels and a discrete component with
`NB ∏ b_j` values. -/
theorem reach_chain {Lv Iv : ℕ → St → Prop} {a b : ℕ → ℕ} {A : ℝ} {δ : ℕ → ℝ} (hA : 1 ≤ A)
    (hδ : ∀ j, 0 ≤ δ j) {NA NB : ℕ} {e₀ : ℝ} (he₀ : 0 ≤ e₀) (n : ℕ)
    (h0 : Reach has cost good (Lv 0) (Iv 0) NA NB e₀)
    (hstep : ∀ j, j < n → Step (p := p) has cost (Lv j) (Lv (j + 1)) (Iv j) (Iv (j + 1)) (a j) (b j) A
      (δ j)) :
    Reach has cost good (Lv n) (Iv n) (NA + ∑ j ∈ Finset.range n, a j)
      (NB * ∏ j ∈ Finset.range n, b j) (A ^ n * (e₀ + ∑ j ∈ Finset.range n, δ j)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := reach_step (by linarith) (ih fun j hj => hstep j (by omega)) (hstep n (by omega))
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← mul_assoc]
    refine reach_mono ?_ h1
    have hS : 0 ≤ e₀ + ∑ j ∈ Finset.range n, δ j :=
      add_nonneg he₀ (Finset.sum_nonneg fun j _ => hδ j)
    have hAn : 1 ≤ A ^ (n + 1) := one_le_pow₀ hA
    have e : A * (A ^ n * (e₀ + ∑ j ∈ Finset.range n, δ j)) =
        A ^ (n + 1) * (e₀ + ∑ j ∈ Finset.range n, δ j) := by ring
    rw [e]
    nlinarith [hδ n, mul_nonneg (sub_nonneg.2 hAn) (hδ n)]

/-- Transcripts with `N` labels and a discrete component in `Fin N`. -/
theorem reach_repack {NA NB N : ℕ} {e : ℝ} (hNA : NA ≤ N) (hNB : NB ≤ N) (hNB0 : 0 < NB)
    (h : Reach has cost good Lev Inv NA NB e) : Reach has cost good Lev Inv N N e := by
  obtain ⟨dec, hL, hdec⟩ := h
  refine ⟨fun c => dec (fun i => c.1 (Fin.castLE hNA i),
    ⟨min c.2.1 (NB - 1), by omega⟩), fun c => hL _, fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := hdec 𝒦 h𝒦
  refine ⟨(fun i => if hi : i.1 < NA then c.1 ⟨i.1, hi⟩ else 0, ⟨c.2.1, by omega⟩), ?_⟩
  have e1 : ((fun i : Fin NA => (if hi : (Fin.castLE hNA i).1 < NA then
      c.1 ⟨(Fin.castLE hNA i).1, hi⟩ else 0),
      (⟨min c.2.1 (NB - 1), by omega⟩ : Fin NB)) : (Fin NA → Λ) × Fin NB) = c := by
    refine Prod.ext (funext fun i => ?_) (Fin.ext ?_)
    · simp
    · show min c.2.1 (NB - 1) = c.2.1
      have := c.2.2
      omega
  simp only [e1]
  exact ⟨h1, h2, h3⟩

end Chain

end RestrictedKAP.PIT.Gen
