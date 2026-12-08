module

public import RestrictedAPInverse.Rank.ColumnsSetup
public import RestrictedAPInverse.Rank.ColumnsArith
public import RestrictedAPInverse.Rank.StrongBase

/-!
# `Inner ⇒ Columns`: auxiliary counting and constants
* `card_submodule_le`: an `F_p`-subspace of `F_p^r` is the span of `r` vectors, so there are at most `p^{r²}` of them;
* `card_biUnion_le_real`: the union bound with a real bound for each piece;
* `intApprox_of_const`, `extApprox_of_const`: a column set that does not depend on the point is approximated with `s = 0`;
* `logb_eps0`: the logarithm of the error budget `ε₀ = ε / (2 p^{r²+r})`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Submod

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

theorem card_submodule_le [Fintype (Submodule (ZMod p) (Fin r → ZMod p))] :
    Fintype.card (Submodule (ZMod p) (Fin r → ZMod p)) ≤ p ^ (r * r) := by
  let f : (Fin r → Fin r → ZMod p) → Submodule (ZMod p) (Fin r → ZMod p) := fun ν => Submodule.span (ZMod p) (Set.range ν)
  have hf : Function.Surjective f := by
    intro M
    obtain ⟨g, hg, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod p) (M : Set (Fin r → ZMod p))
    have hspan' : Submodule.span (ZMod p) (Set.range g) = M := hspan.trans (Submodule.span_eq M)
    have hdr : Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) (M : Set (Fin r → ZMod p))) ≤ r := by
      have := Submodule.finrank_le (Submodule.span (ZMod p) (M : Set (Fin r → ZMod p)))
      simpa using this
    generalize Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) (M : Set (Fin r → ZMod p))) = d at g hg hspan' hdr
    refine ⟨fun i => if h : (i : ℕ) < d then g ⟨i, h⟩ else 0, ?_⟩
    show Submodule.span (ZMod p) _ = M
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : (i : ℕ) < d
      · simp only [h, dite_true]; exact hg _
      · simp only [h, dite_false]; exact M.zero_mem
    · rw [← hspan', Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      refine Submodule.subset_span ⟨⟨a, lt_of_lt_of_le a.2 hdr⟩, ?_⟩
      simp
  refine (Fintype.card_le_of_surjective f hf).trans ?_
  simp [ZMod.card, ← pow_mul]

end Submod

section Union

theorem card_biUnion_le_real {β γ : Type*} [DecidableEq γ] (s : Finset β) (f : β → Finset γ) (c : ℝ)
    (hf : ∀ b ∈ s, ((f b).card : ℝ) ≤ c) : ((s.biUnion f).card : ℝ) ≤ s.card * c := by
  calc ((s.biUnion f).card : ℝ) ≤ ((∑ b ∈ s, (f b).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ b ∈ s, ((f b).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ b ∈ s, c := Finset.sum_le_sum hf
    _ = s.card * c := by simp

end Union

section Const

variable {Ω : Type*} [Fintype Ω] {p : ℕ} [Fact p.Prime]

theorem intApprox_of_const (β : Ω → Fin 0 → ZMod p) (X : Set Ω) (hX : ∀ x y, x ∈ X ↔ y ∈ X) {ε : ℝ}
    (hε : 0 ≤ ε) : IntApprox β X ε := by
  by_cases h : ∃ x, x ∈ X
  · obtain ⟨x₀, hx₀⟩ := h
    refine ⟨Finset.univ, fun x _ => (hX x x₀).2 hx₀, ?_⟩
    have : (Finset.univ.filter fun x : Ω => x ∈ X ∧ β x ∉ (Finset.univ : Finset (Fin 0 → ZMod p))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx => hx.2 (Finset.mem_univ _)
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)
  · refine ⟨∅, fun x hx => by simp at hx, ?_⟩
    have : (Finset.univ.filter fun x : Ω => x ∈ X ∧ β x ∉ (∅ : Finset (Fin 0 → ZMod p))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx => h ⟨x, hx.1⟩
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)

theorem extApprox_of_const (β : Ω → Fin 0 → ZMod p) (X : Set Ω) (hX : ∀ x y, x ∈ X ↔ y ∈ X) {ε : ℝ}
    (hε : 0 ≤ ε) : ExtApprox β X ε := by
  by_cases h : ∃ x, x ∈ X
  · obtain ⟨x₀, hx₀⟩ := h
    refine ⟨Finset.univ, fun x _ => Finset.mem_univ _, ?_⟩
    have : (Finset.univ.filter fun x : Ω => β x ∈ (Finset.univ : Finset (Fin 0 → ZMod p)) ∧ x ∉ X).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx => hx.2 ((hX x x₀).2 hx₀)
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)
  · refine ⟨∅, fun x hx => absurd ⟨x, hx⟩ h, ?_⟩
    have : (Finset.univ.filter fun x : Ω => β x ∈ (∅ : Finset (Fin 0 → ZMod p)) ∧ x ∉ X).card = 0 := by
      simp
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)

end Const

section Logb

variable {p : ℕ} [Fact p.Prime]

/-- `log_p(p/ε₀) = log_p 2 + n + log_p(p/ε)` for `ε₀ = ε/(2 p^n)`. -/
theorem logb_eps0 {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Real.logb p ((p : ℝ) / (ε / (2 * (p : ℝ) ^ n))) = Real.logb p 2 + n + Real.logb p ((p : ℝ) / ε) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have : (p : ℝ) / (ε / (2 * (p : ℝ) ^ n)) = 2 * (p : ℝ) ^ n * ((p : ℝ) / ε) := by field_simp
  rw [this, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one hp1]
  simp

end Logb

end RestrictedAPInverse.Rank
