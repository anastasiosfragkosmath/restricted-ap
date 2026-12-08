module

public import RestrictedAPInverse.Additive.BSGPlunnecke

/-!
# [GT] Proposition 5.4: `h ↦ ξ_h` is nearly affine-linear

On `G = 𝔽_pⁿ`, `N = p^n`: if `f` is `1`-bounded with `‖f‖_{U³} ≥ η > 0`, there are `H' ⊆ G` and `ξ : G → G`
whose graph `Γ' = {(h, ξ_h) : h ∈ H'}` satisfies `|Γ'| ≥ 2^{-14} η^{64} N`,
`|k Γ' - l Γ'| ≤ (2^{90} η^{-384})^{k+l} |Γ'|` (all `k, l`), and `|𝔼_x f(x+h) conj f(x) e_p(-ξ_h·x)| ≥ η⁴/2` on `H'`.
Also `|2 Γ'| ≤ (2^{90} η^{-384})² |Γ'|` and `|2 Γ'| ≤ (2^{90} η^{-384})² N`, the bound used by [GGMT2] Appendix C.

The choice of `K` in the proof (not specified in [GT]) is `K = |Γ|³ / Q` with `Q = 2^{-8} η^{64} N³`.
-/

@[expose] public section

open Finset
open scoped Pointwise BigOperators ComplexConjugate

namespace RestrictedAPInverse.Additive

/-- The graph `{(h, ξ_h) : h ∈ H}` of `ξ` over `H`. -/
def graph {α β : Type*} [DecidableEq α] [DecidableEq β] (H : Finset α) (ξ : α → β) :
    Finset (α × β) :=
  H.image fun h => (h, ξ h)

lemma mem_graph {α β : Type*} [DecidableEq α] [DecidableEq β] {H : Finset α} {ξ : α → β}
    {z : α × β} : z ∈ graph H ξ ↔ z.1 ∈ H ∧ ξ z.1 = z.2 := by
  unfold graph
  constructor
  · intro hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨hh, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.2 ⟨z.1, h1, Prod.ext rfl h2⟩

lemma card_graph_le {α β : Type*} [DecidableEq α] [DecidableEq β] (H : Finset α) (ξ : α → β) :
    #(graph H ξ) ≤ #H := Finset.card_image_le

section application

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Application of Balog–Szemerédi–Gowers.** From `≥ 2^{-8} η^{64} N³` additive quadruples in a finite
set `Γ` with `|Γ| ≤ N` (in [GT] `Γ` is a graph over a group of order `N`, so `|Γ| ≤ |H| ≤ N`; the ambient
group here is arbitrary) one gets `Γ' ⊆ Γ` with `|Γ'| ≥ 2^{-14} η^{64} N` and
`|Γ' - Γ'| ≤ 2^{90} η^{-384} |Γ'|`; the value of `K` in `GT.bsg` is `|Γ|³ / (2^{-8} η^{64} N³)`. -/
theorem bsg_application (Γ : Finset G) {η N : ℝ} (hη : 0 < η) (hN0 : 0 < N)
    (hΓN : (#Γ : ℝ) ≤ N)
    (hq : η ^ 64 * N ^ 3 / 2 ^ 8 ≤ quadrupleCount Γ) :
    ∃ Γ' ⊆ Γ, η ^ 64 * N / 2 ^ 14 ≤ #Γ' ∧
      (#(Γ' - Γ') : ℝ) ≤ 2 ^ 90 * (η ^ 384)⁻¹ * #Γ' := by
  set Q : ℝ := η ^ 64 * N ^ 3 / 2 ^ 8 with hQ
  have hQ0 : 0 < Q := by positivity
  have hne : Γ.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    subst hcon
    simp [quadrupleCount] at hq
    linarith
  have hg0 : (0 : ℝ) < #Γ := by exact_mod_cast hne.card_pos
  have hgN : (#Γ : ℝ) ≤ N := hΓN
  set K : ℝ := (#Γ : ℝ) ^ 3 / Q with hK
  have hK0 : 0 < K := by positivity
  have hqK : (#Γ : ℝ) ^ 3 / K ≤ quadrupleCount Γ := by
    have : (#Γ : ℝ) ^ 3 / K = Q := by rw [hK]; field_simp
    rw [this]; exact hq
  obtain ⟨Γ', hsub, h1, h2⟩ := bsg_of_quadruples Γ hne hK0 hqK
  refine ⟨Γ', hsub, ?_, ?_⟩
  · refine le_trans ?_ h1
    have e1 : (#Γ : ℝ) / (2 ^ 6 * K) = Q / (2 ^ 6 * (#Γ : ℝ) ^ 2) := by
      rw [hK]; field_simp
    rw [e1]
    have e2 : η ^ 64 * N / 2 ^ 14 = Q / (2 ^ 6 * N ^ 2) := by
      rw [hQ]; field_simp
    rw [e2]
    apply div_le_div_of_nonneg_left hQ0.le (by positivity)
    have : (#Γ : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hg0.le hgN 2
    linarith
  · refine h2.trans ?_
    have hKb : K ≤ 2 ^ 8 * (η ^ 64)⁻¹ := by
      rw [hK, hQ, div_le_iff₀ hQ0]
      have : (#Γ : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hg0.le hgN 3
      calc (#Γ : ℝ) ^ 3 ≤ N ^ 3 := this
        _ = 2 ^ 8 * (η ^ 64)⁻¹ * (η ^ 64 * N ^ 3 / 2 ^ 8) := by field_simp
    have hK6 : K ^ 6 ≤ (2 ^ 8 * (η ^ 64)⁻¹) ^ 6 := pow_le_pow_left₀ hK0.le hKb 6
    have : (2 : ℝ) ^ 42 * K ^ 6 ≤ 2 ^ 90 * (η ^ 384)⁻¹ := by
      calc (2 : ℝ) ^ 42 * K ^ 6 ≤ 2 ^ 42 * (2 ^ 8 * (η ^ 64)⁻¹) ^ 6 := by gcongr
        _ = 2 ^ 90 * (η ^ 384)⁻¹ := by field_simp
    gcongr

omit [Fintype G] in
/-- **Application of Plünnecke.** From the doubling bound `|Γ' - Γ'| ≤ K' |Γ'|` with
`K' = 2^{90} η^{-384}`, Plünnecke gives `|k Γ' - l Γ'| ≤ K'^{k+l} |Γ'|` for all `k, l`, and
`|2 Γ'| ≤ K'^2 |Γ'|` (the pure sumset bound used in [GGMT2] Appendix C). -/
theorem plun_application (Γ' : Finset G) (hne : Γ'.Nonempty) {η : ℝ}
    (hd : (#(Γ' - Γ') : ℝ) ≤ 2 ^ 90 * (η ^ 384)⁻¹ * #Γ') :
    (∀ k l : ℕ, (#(k • Γ' - l • Γ') : ℝ) ≤ (2 ^ 90 * (η ^ 384)⁻¹) ^ (k + l) * #Γ') ∧
      (#(2 • Γ') : ℝ) ≤ (2 ^ 90 * (η ^ 384)⁻¹) ^ 2 * #Γ' :=
  ⟨fun k l => plunnecke_nsmul_sub_nsmul Γ' hne hd k l, plunnecke_nsmul Γ' hne hd 2⟩

/-- **Inheriting the bias bound.** A pointwise bound valid on `H` restricts to any subset
`H' ⊆ H`, and `η⁴/√2 ≥ η⁴/2`. -/
theorem inherit_bias {α : Type*} {H H' : Finset α} (hsub : H' ⊆ H) {η : ℝ} (hη : 0 < η)
    {b : α → ℝ} (hb : ∀ h ∈ H, η ^ 4 / Real.sqrt 2 ≤ b h) : ∀ h ∈ H', η ^ 4 / 2 ≤ b h := by
  intro h hh
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : η ^ 4 / 2 ≤ η ^ 4 / Real.sqrt 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by norm_num)) h2
  exact h3.trans (hb h (hsub hh))

end application

section main

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- **[GT] Proposition 5.4 (`GT.add-quad-2`).** -/
theorem nearly_linear_of_U3 (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hU : η ≤ gowersNorm 3 f) :
    ∃ (H' : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)),
      η ^ 64 * (Fintype.card (Fin n → ZMod p) : ℝ) / 2 ^ 14 ≤ #(graph H' ξ) ∧
      (∀ k l : ℕ, (#(k • graph H' ξ - l • graph H' ξ) : ℝ) ≤
          (2 ^ 90 * (η ^ 384)⁻¹) ^ (k + l) * #(graph H' ξ)) ∧
      (#(2 • graph H' ξ) : ℝ) ≤ (2 ^ 90 * (η ^ 384)⁻¹) ^ 2 * #(graph H' ξ) ∧
      (#(2 • graph H' ξ) : ℝ) ≤ (2 ^ 90 * (η ^ 384)⁻¹) ^ 2 * Fintype.card (Fin n → ZMod p) ∧
      ∀ h ∈ H', η ^ 4 / 2 ≤ ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖ := by
  obtain ⟨H, ξ, hq, hb⟩ := many_quadruples_of_U3 (p := p) f hf hη hU
  have hN0 : (0 : ℝ) < Fintype.card (Fin n → ZMod p) := by exact_mod_cast Fintype.card_pos
  have hΓN : (#(graph H ξ) : ℝ) ≤ Fintype.card (Fin n → ZMod p) := by
    exact_mod_cast (card_graph_le H ξ).trans (Finset.card_le_univ H)
  obtain ⟨Γ', hsub, hcard, hd⟩ := bsg_application (graph H ξ) hη hN0 hΓN hq
  have hne : Γ'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < #Γ' := lt_of_lt_of_le (by positivity) hcard
    exact_mod_cast this
  -- the retained points form again a graph of `ξ`
  set H' : Finset (Fin n → ZMod p) := H.filter fun h => (h, ξ h) ∈ Γ' with hH'
  have hgr : graph H' ξ = Γ' := by
    ext ⟨z1, z2⟩
    rw [mem_graph]
    constructor
    · rintro ⟨hz1, hz2⟩
      simp only at hz1 hz2
      subst hz2
      exact (Finset.mem_filter.1 hz1).2
    · intro hz
      obtain ⟨hz1, hz2⟩ := mem_graph.1 (hsub hz)
      simp only at hz1 hz2
      refine ⟨Finset.mem_filter.2 ⟨hz1, ?_⟩, hz2⟩
      rw [hz2]; exact hz
  obtain ⟨hplun, h2⟩ := plun_application Γ' hne hd
  have hΓ'N : (#Γ' : ℝ) ≤ Fintype.card (Fin n → ZMod p) := by
    have h1 : #Γ' ≤ #(graph H ξ) := Finset.card_le_card hsub
    have h2 : #(graph H ξ) ≤ #H := card_graph_le H ξ
    exact_mod_cast h1.trans (h2.trans (Finset.card_le_univ H))
  refine ⟨H', ξ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgr]; exact hcard
  · rw [hgr]; exact hplun
  · rw [hgr]; exact h2
  · rw [hgr]
    refine h2.trans ?_
    gcongr
  · exact inherit_bias (Finset.filter_subset _ _) hη
      (b := fun h => ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖) hb

end main

end RestrictedAPInverse.Additive
