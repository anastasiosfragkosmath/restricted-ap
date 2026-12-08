module

public import RestrictedAPInverse.Combinatorics.Chain
public import Mathlib.Tactic.Abel

/-!
# The hypotheses of the abstract BSG theorem, and chains of pairs of pairs

`AbsgSetup` collects the hypotheses of [Mil26] Theorem `absg` (= [QPU4genab] Theorem 4.1 with `X = G`, `K = 1`),
in the exact form of the frozen statement `RestrictedAPInverse.Mil26.absg`, with the harmless normalisation
`0 ≤ c'` (a larger `c'` only weakens the weak-transitivity hypothesis).

`chain_from_Q` is the iterated weak transitivity argument ([QPU4genab] L1313-L1320 and the end of the proof of
Claim `absBSGarithrich`) applied to pairs of pairs `(u + δ, u), (v + δ, v)` of a fixed difference `δ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The hypotheses of [Mil26] Theorem `absg` (frozen statement), with `0 ≤ c'`. -/
structure AbsgSetup (A : Finset G) (Q : ℕ → Set (G × G × G × G)) (c c' : ℝ) : Prop where
  quad : ∀ i, 1 ≤ i → i ≤ 36 → ∀ q ∈ Q i,
    q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1
  large : c * (Fintype.card G : ℝ) ^ 3 ≤ (Q 1).ncard
  symm : ∀ i, 1 ≤ i → i ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G, (a₁, a₂, a₃, a₄) ∈ Q i →
    (a₃, a₄, a₁, a₂) ∈ Q i ∧ (a₂, a₁, a₄, a₃) ∈ Q i ∧ (a₁, a₃, a₂, a₄) ∈ Q i
  trans : ∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G,
    a₁ ∈ A → a₂ ∈ A → a₃ ∈ A → a₄ ∈ A → a₁ + a₄ = a₂ + a₃ →
    c' * Fintype.card G ≤ {b : G × G | b.1 ∈ A ∧ b.2 ∈ A ∧
      (a₁, a₂, b.1, b.2) ∈ Q i ∧ (b.1, b.2, a₃, a₄) ∈ Q j}.ncard →
    (a₁, a₂, a₃, a₄) ∈ Q (i + j)
  hc : 0 < c
  hc' : 0 ≤ c'
  hN : 8 / c ≤ Fintype.card G

variable {A : Finset G} {Q : ℕ → Set (G × G × G × G)} {c c' : ℝ}

lemma AbsgSetup.card_pos (h : AbsgSetup A Q c c') : 0 < Fintype.card G := by
  have h1 : 0 < 8 / c := by have := h.hc; positivity
  have : (0 : ℝ) < Fintype.card G := lt_of_lt_of_le h1 h.hN
  exact_mod_cast this

/-- The relation "the pairs of pairs `(u+δ, u)`, `(v+δ, v)` form a quadruple of `Q i`". -/
def pairRel (Q : ℕ → Set (G × G × G × G)) (i : ℕ) (δ : G) (u v : G) : Prop :=
  (u + δ, u, v + δ, v) ∈ Q i

/-- **Iterated weak transitivity on pairs of pairs** ([QPU4genab] L1313-L1320). If there are at least
`(θ + j c') N^j` chains of length `j + 1` for the relation `pairRel Q ρ δ` from `u` to `v`, then
`(u+δ, u, v+δ, v) ∈ Q (ρ (j+1))`, provided `ρ (j + 1) ≤ 36`. -/
lemma AbsgSetup.chain_from_Q (h : AbsgSetup A Q c c') (ρ : ℕ) (hρ : 1 ≤ ρ) (K : ℕ) (hK : ρ * K ≤ 36)
    (δ : G) (θ : ℝ) (hθ : 0 < θ) :
    ∀ j : ℕ, j + 1 ≤ K → ∀ u v : G,
      (θ + j * c') * (Fintype.card G : ℝ) ^ j ≤ (relMat (pairRel Q ρ δ) ^ (j + 1)) u v →
        (u + δ, u, v + δ, v) ∈ Q (ρ * (j + 1)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · intro j hj; omega
  have hρ36 : ρ ≤ 36 := by
    have : ρ ≤ ρ * K := Nat.le_mul_of_pos_right _ hK0
    omega
  have hK1 : 1 ≤ K := hK0
  -- the generic chain lemma
  have key := chain_lemma (pairRel Q ρ δ) (fun k u v => (u + δ, u, v + δ, v) ∈ Q (ρ * k)) c' h.hc'
    h.card_pos K (fun u v hE => by simpa [pairRel] using hE) ?_ θ hθ
  · exact key
  intro k hk hkK u v hpos hcount
  have hρk : ρ * k ≤ 36 := by
    have : ρ * k ≤ ρ * K := Nat.mul_le_mul_left _ hkK.le
    omega
  have hρk1 : 1 ≤ ρ * k := Nat.mul_pos hρ hk
  have hsum : ρ * k + ρ ≤ 36 := by
    have : ρ * (k + 1) ≤ ρ * K := Nat.mul_le_mul_left _ hkK
    nlinarith
  obtain ⟨w₁, hw₁⟩ := exists_step_left (pairRel Q ρ δ) k u v hpos
  obtain ⟨w₂, hw₂⟩ := exists_step_right (pairRel Q ρ δ) k u v hpos
  have hq1 := (h.quad ρ hρ hρ36 _ hw₁)
  have hq2 := (h.quad ρ hρ hρ36 _ hw₂)
  simp only at hq1 hq2
  have hmem := h.trans (ρ * k) ρ hρk1 hρ hsum (u + δ) u (v + δ) v hq1.1 hq1.2.1 hq2.2.2.1
    hq2.2.2.2.1 (by abel)
  have hcnt : c' * (Fintype.card G : ℝ) ≤ {b : G × G | b.1 ∈ A ∧ b.2 ∈ A ∧
      (u + δ, u, b.1, b.2) ∈ Q (ρ * k) ∧ (b.1, b.2, v + δ, v) ∈ Q ρ}.ncard := by
    refine hcount.trans ?_
    have hinj : Function.Injective (fun w : G => (w + δ, w)) := fun a b hab => (Prod.mk.inj hab).2
    have hcard : #(univ.filter fun w : G =>
        (u + δ, u, w + δ, w) ∈ Q (ρ * k) ∧ pairRel Q ρ δ w v) ≤ {b : G × G | b.1 ∈ A ∧ b.2 ∈ A ∧
          (u + δ, u, b.1, b.2) ∈ Q (ρ * k) ∧ (b.1, b.2, v + δ, v) ∈ Q ρ}.ncard := by
      rw [← card_image_of_injective _ hinj, ← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro b hb
      simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_setOf_eq] at hb
      obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hb
      have hq := h.quad (ρ * k) hρk1 hρk _ h1
      exact ⟨hq.2.2.1, hq.2.2.2.1, h1, h2⟩
    exact_mod_cast hcard
  have := hmem hcnt
  simpa [Nat.mul_add] using this

end RestrictedAPInverse.Combinatorics
