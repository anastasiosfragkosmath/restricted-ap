module

public import RestrictedAPInverse.Marton.Subgroups
public import RestrictedAPInverse.Marton.TorsionApply
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Pi

/-!
# [GGMT2] Appendix C: a popular translate, and the combined statement

Popular translate step of [GGMT2] Appendix C (the source does not prove it; it is proved here): if the graph
`Γ' = {(h, ξ h) | h ∈ H'}` is covered by `L` translates of the graph of `2M`, then some
`ξ₀` has `#{h ∈ H' | ξ h = 2 M h + ξ₀} ≥ |H'| / L`.  (The source writes `1_H(h)`; the set meant
is `H'`, the domain of `ξ`.)

The theorem `graph_popular_translate` chains the steps: apply the main theorem, the subgroups `H₀, H₁`,
the linear map `2M`, the cover by a graph, and the popular translate.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open scoped Pointwise BigOperators

namespace RestrictedAPInverse.Marton

variable {p : ℕ} [Fact p.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod p) E]

/-- The graph `{(h, ξ h) | h ∈ H'}` of a function `ξ` on `H'`. -/
def graphSet (H' : Finset E) (ξ : E → E) : Set (E × E) :=
  (fun h => (h, ξ h)) '' (H' : Set E)

lemma graphSet_injective_ncard (H' : Finset E) (ξ : E → E) :
    (graphSet H' ξ).ncard = H'.card := by
  rw [graphSet, Set.ncard_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1),
    Set.ncard_coe_finset]

lemma image_fst_graphSet (H' : Finset E) (ξ : E → E) :
    Prod.fst '' graphSet H' ξ = (H' : Set E) := by
  ext x; simp [graphSet]

/-- **Popular translate (count form).** If `Γ' = {(h, ξ h) | h ∈ H'}` is covered by the
translates `c + graph(2M)`, there is `ξ₀` with `|H'| ≤ |c| · #{h ∈ H' | ξ h = 2 M h + ξ₀}`. -/
theorem popular_translate_nat [DecidableEq E] (M : E →ₗ[ZMod p] E) (H' : Finset E) (ξ : E → E)
    {c : Set (E × E)} (hc : c.Finite) (h : graphSet H' ξ ⊆ c + graph2 M) :
    ∃ ξ₀ : E, H'.card ≤
      c.ncard * (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card := by
  classical
  let cF := hc.toFinset
  let S : E × E → Finset E := fun a =>
    H'.filter fun x => ξ x = (2 : ZMod p) • M x + (a.2 - (2 : ZMod p) • M a.1)
  have hcover : H' ⊆ cF.biUnion S := by
    intro x hx
    obtain ⟨a, ha, w, hw', hw⟩ := h ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, (t, (2 : ZMod p) • M t) = w := hw'
    have h1 : x = a.1 + t := (Prod.ext_iff.1 hw.symm).1
    have h2 : ξ x = a.2 + (2 : ZMod p) • M t := (Prod.ext_iff.1 hw.symm).2
    refine Finset.mem_biUnion.2 ⟨a, hc.mem_toFinset.2 ha, Finset.mem_filter.2 ⟨hx, ?_⟩⟩
    have : t = x - a.1 := by rw [h1]; abel
    rw [h2, this, map_sub, smul_sub]
    abel
  have hsum : H'.card ≤ ∑ a ∈ cF, (S a).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard : c.ncard = cF.card := Set.ncard_eq_toFinset_card c hc
  by_cases hne : cF.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image cF (fun a => (S a).card) hne
    refine ⟨a.2 - (2 : ZMod p) • M a.1, ?_⟩
    rw [hcard]
    refine hsum.trans ?_
    calc ∑ b ∈ cF, (S b).card ≤ ∑ _b ∈ cF, (S a).card := Finset.sum_le_sum hmax
      _ = cF.card * (S a).card := by simp
  · refine ⟨0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    exact hsum.trans (Nat.zero_le _)

/-- **Popular translate (real form).** `#{h ∈ H' | ξ h = 2 M h + ξ₀} ≥ |H'| / L`. -/
theorem popular_translate [DecidableEq E] (M : E →ₗ[ZMod p] E) (H' : Finset E) (ξ : E → E)
    {c : Set (E × E)} (hc : c.Finite) (h : graphSet H' ξ ⊆ c + graph2 M) :
    ∃ ξ₀ : E, (H'.card : ℝ) / c.ncard ≤
      (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card := by
  obtain ⟨ξ₀, hξ⟩ := popular_translate_nat M H' ξ hc h
  refine ⟨ξ₀, ?_⟩
  rcases Nat.eq_zero_or_pos c.ncard with h0 | hpos
  · rw [h0]; simp
  · rw [div_le_iff₀ (by exact_mod_cast hpos), mul_comm]
    exact_mod_cast hξ

/-- Count to expectation: `𝔼_h 1_{H'}(h) 1_{ξ h = 2 M h + ξ₀} = #{...} / |E|`. -/
lemma expect_eq_count_div [Fintype E] [DecidableEq E] (M : E →ₗ[ZMod p] E) (H' : Finset E)
    (ξ : E → E) (ξ₀ : E) :
    (𝔼 h : E, (if h ∈ H' then (1 : ℝ) else 0) *
        (if ξ h = (2 : ZMod p) • M h + ξ₀ then 1 else 0)) =
      ((H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card : ℝ) / Fintype.card E := by
  rw [Finset.expect_eq_sum_div_card]
  congr 1
  have key : ∀ x : E, (if x ∈ H' then (1 : ℝ) else 0) *
      (if ξ x = (2 : ZMod p) • M x + ξ₀ then 1 else 0) =
      if x ∈ H'.filter (fun x => ξ x = (2 : ZMod p) • M x + ξ₀) then 1 else 0 := by
    intro x
    by_cases a : x ∈ H' <;> by_cases b : ξ x = (2 : ZMod p) • M x + ξ₀ <;> simp [a, b]
  simp only [key, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Popular translate (normalized form).**
`𝔼_h 1_{H'}(h) 1_{ξ h = 2 M h + ξ₀} ≥ (|H'|/|E|)/L`. -/
theorem popular_translate_expect [Fintype E] [DecidableEq E] (M : E →ₗ[ZMod p] E)
    (H' : Finset E) (ξ : E → E) {c : Set (E × E)} (hc : c.Finite)
    (h : graphSet H' ξ ⊆ c + graph2 M) :
    ∃ ξ₀ : E, ((H'.card : ℝ) / Fintype.card E) / c.ncard ≤
      𝔼 x : E, (if x ∈ H' then (1 : ℝ) else 0) *
        (if ξ x = (2 : ZMod p) • M x + ξ₀ then 1 else 0) := by
  obtain ⟨ξ₀, hξ⟩ := popular_translate M H' ξ hc h
  refine ⟨ξ₀, ?_⟩
  rw [expect_eq_count_div, div_right_comm]
  exact div_le_div_of_nonneg_right hξ (Nat.cast_nonneg _)

section Combined

variable {n : ℕ}

/-- **Combined chain** (`apply-mainthm` → `subgroups-H0-H1` → `linear-map-2M` →
`cover-by-graph` → `popular-translate`).  Let `Γ' = {(h, ξ h) | h ∈ H'}` with `H' ⊆ 𝔽_pⁿ`
nonempty and `|Γ' + Γ'| ≤ K |Γ'|`, `p` odd.  Then there are a linear `M : 𝔽_pⁿ → 𝔽_pⁿ` and
`ξ₀` with `#{h ∈ H' | ξ h = 2 M h + ξ₀} ≥ |H'| / (p K^(256 p³ + 1))²`.  (The covering number
of `Γ'` by translates of the graph of `2M` is at most `|c| · |H₁| ≤ |c|²`, since
`|H| ≤ |Γ'| = |H'|` forces `|H₁| ≤ |c|`.) -/
theorem graph_popular_translate (hp : p ≠ 2) (H' : Finset (Fin n → ZMod p))
    (hne : H'.Nonempty) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) {K : ℝ}
    (hK : Nat.card (graphSet H' ξ + graphSet H' ξ : Set _) ≤ K * (graphSet H' ξ).ncard) :
    ∃ (M : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) (ξ₀ : Fin n → ZMod p),
      (H'.card : ℝ) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2 ≤
        (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card ∧
      ((H'.card : ℝ) / (p : ℝ) ^ n) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2 ≤
        𝔼 x : Fin n → ZMod p, (if x ∈ H' then (1 : ℝ) else 0) *
          (if ξ x = (2 : ZMod p) • M x + ξ₀ then 1 else 0) := by
  classical
  set Γ := graphSet H' ξ with hΓ
  have hΓfin : Γ.Finite := Set.toFinite _
  have hΓne : Γ.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, ξ x), x, hx, rfl⟩
  have hΓcard : Γ.ncard = H'.card := graphSet_injective_ncard H' ξ
  -- Theorem 1.1
  obtain ⟨H, c, hcfin, -, hccard, hHcard, hcov⟩ := ggmt2_mainthm p n hΓfin hΓne hK
  let V : Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
    AddSubgroup.toZModSubmodule p H
  have hVH : (V : Set ((Fin n → ZMod p) × (Fin n → ZMod p))) = H := rfl
  have hcov' : Γ ⊆ c + (V : Set ((Fin n → ZMod p) × (Fin n → ZMod p))) := by
    rw [hVH]; exact hcov
  have hVcard : Nat.card V ≤ H'.card := by
    have : Nat.card V = (H : Set ((Fin n → ZMod p) × (Fin n → ZMod p))).ncard := rfl
    rw [this, ← hΓcard]; exact hHcard
  -- subgroups H₀, H₁
  have hproj := card_H₁_mul_ncard_proj_le hcov'
  rw [image_fst_graphSet, Set.ncard_coe_finset] at hproj
  have hH1 : Nat.card (H₁ V) ≤ c.ncard := by
    have hpos : 0 < H'.card := Finset.card_pos.2 hne
    have : Nat.card (H₁ V) * H'.card ≤ c.ncard * H'.card :=
      hproj.trans (by rw [mul_comm c.ncard]; exact Nat.mul_le_mul_right _ hVcard)
    exact Nat.le_of_mul_le_mul_right this hpos
  -- linear map and covering by graphs
  obtain ⟨M, hM⟩ := exists_linear_map_two_mul hp V
  obtain ⟨c', hc'card, hc'cov⟩ := cover_by_graph hM hcov'
  have hc'fin : c'.Finite := Set.toFinite _
  obtain ⟨ξ₀, hξ⟩ := popular_translate_nat M H' ξ hc'fin hc'cov
  -- bookkeeping of constants
  have hCpos : (0 : ℝ) < (p : ℝ) * K ^ (256 * p ^ 3 + 1) :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hccard)
  have hc2 : (c'.ncard : ℝ) ≤ ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2 := by
    have h1 : c'.ncard ≤ c.ncard * c.ncard := hc'card.trans (Nat.mul_le_mul_left _ hH1)
    have h2 : (c.ncard : ℝ) ≤ (p : ℝ) * K ^ (256 * p ^ 3 + 1) := by
      have : (Nat.card c : ℝ) < (p : ℝ) * K ^ (256 * p ^ 3 + 1) := hccard
      exact this.le
    calc (c'.ncard : ℝ) ≤ (c.ncard : ℝ) * c.ncard := by exact_mod_cast h1
      _ ≤ ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) * ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) :=
        mul_le_mul h2 h2 (Nat.cast_nonneg _) hCpos.le
      _ = _ := by ring
  have hcount : (H'.card : ℝ) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2 ≤
      (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card := by
    rw [div_le_iff₀ (by positivity)]
    have : (H'.card : ℝ) ≤ c'.ncard * (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card := by
      exact_mod_cast hξ
    calc (H'.card : ℝ) ≤ c'.ncard * (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card :=
          this
      _ ≤ ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2 *
            (H'.filter fun x => ξ x = (2 : ZMod p) • M x + ξ₀).card :=
          mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨M, ξ₀, hcount, ?_⟩
  rw [expect_eq_count_div]
  have hcard : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    simp [ZMod.card]
  rw [hcard, div_right_comm]
  exact div_le_div_of_nonneg_right hcount (by positivity)

/-- Matrix form of `graph_popular_translate`: `M` is a `Matrix (Fin n) (Fin n) (ZMod p)`,
acting by `mulVec`. -/
theorem graph_popular_translate_matrix (hp : p ≠ 2) (H' : Finset (Fin n → ZMod p))
    (hne : H'.Nonempty) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) {K : ℝ}
    (hK : Nat.card (graphSet H' ξ + graphSet H' ξ : Set _) ≤ K * (graphSet H' ξ).ncard) :
    ∃ (A : Matrix (Fin n) (Fin n) (ZMod p)) (ξ₀ : Fin n → ZMod p),
      (H'.card : ℝ) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2 ≤
        (H'.filter fun x => ξ x = (2 : ZMod p) • A.mulVec x + ξ₀).card := by
  classical
  obtain ⟨M, ξ₀, h, -⟩ := graph_popular_translate hp H' hne ξ hK
  refine ⟨LinearMap.toMatrix' M, ξ₀, ?_⟩
  simpa [LinearMap.toMatrix'_mulVec] using h

end Combined

end RestrictedAPInverse.Marton
