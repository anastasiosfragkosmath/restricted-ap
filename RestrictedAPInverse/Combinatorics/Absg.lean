module

public import RestrictedAPInverse.Combinatorics.AbsgCore

/-!
# [Mil26] Theorem `absg` (abstract Balog-Szemeredi-Gowers theorem)

`mil26_absg` has exactly the type of the frozen statement `RestrictedAPInverse.Mil26.absg`
(`RestrictedAPInverse/Frozen/Mil26/Absg.lean`): [QPU4genab] Theorem 4.1 specialised to `X = G`,
`K = 1`. It is derived from `AbsgSetup.absg_core`, which
proves the theorem directly in this case (the general case `|X - X| ≤ K |X|` is not proved here).

The constants are `C = 2 e_k + 1500`, `D = 17` and `E (ℓ + 1) = e_ℓ`, with the explicit sequence `eSeq`
(`e_0 = 398`, `e_{ℓ+1} = 3 e_ℓ + 1529`); they depend only on `k`.

[QPU4genab]'s recursive definition of `𝒵_ℓ` (with `A ⊆ X`) is the definition `absgZ`, index by index
(see the docstring of `AbsgZLemmas.lean`), so `absgZ` is used directly.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedAPInverse.Combinatorics

lemma eSeq_pos (n : ℕ) : 0 < eSeq n := by
  cases n <;> simp [eSeq] <;> omega

/-- **Mil26.absg** ([Mil26] Theorem `absg`, `arXiv:2609.33733v2/multihom2.tex` L678-L699):
the type is that of `RestrictedAPInverse.Mil26.absg`. -/
theorem mil26_absg (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ E : ℕ → ℝ, (∀ ℓ, 0 < E ℓ) ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G) (Q : ℕ → Set (G × G × G × G))
        (c c' : ℝ),
        (∀ i, 1 ≤ i → i ≤ 36 → ∀ q ∈ Q i,
          q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.1 + q.2.2.2 = q.2.1 + q.2.2.1) →
        c * (Fintype.card G : ℝ) ^ 3 ≤ (Q 1).ncard →
        (∀ i, 1 ≤ i → i ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G, (a₁, a₂, a₃, a₄) ∈ Q i →
          (a₃, a₄, a₁, a₂) ∈ Q i ∧ (a₂, a₁, a₄, a₃) ∈ Q i ∧ (a₁, a₃, a₂, a₄) ∈ Q i) →
        (∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ 36 → ∀ a₁ a₂ a₃ a₄ : G,
          a₁ ∈ A → a₂ ∈ A → a₃ ∈ A → a₄ ∈ A → a₁ + a₄ = a₂ + a₃ →
          c' * Fintype.card G ≤ {b : G × G | b.1 ∈ A ∧ b.2 ∈ A ∧
            (a₁, a₂, b.1, b.2) ∈ Q i ∧ (b.1, b.2, a₃, a₄) ∈ Q j}.ncard →
          (a₁, a₂, a₃, a₄) ∈ Q (i + j)) →
        0 < c → c' ≤ (c / 2) ^ C → 8 / c ≤ Fintype.card G →
          ∃ A' ⊆ A, (c / 2) ^ D * Fintype.card G ≤ A'.card ∧
            ∀ ℓ : ℕ, ℓ + 1 ≤ k → ∀ a : Fin (ℓ + 1) → G, (∀ j, a j ∈ A') →
              (c / 2) ^ E (ℓ + 1) * (Fintype.card G : ℝ) ^ (3 * (ℓ + 1) - 1) ≤
                (absgZ (A : Set G) (Q 36) ℓ a).ncard := by
  refine ⟨((2 * eSeq k + 1500 : ℕ) : ℝ), 17, by positivity, by norm_num,
    fun n => ((if n = 0 then 1 else eSeq (n - 1) : ℕ) : ℝ), ?_, ?_⟩
  · intro ℓ
    by_cases h0 : ℓ = 0
    · simp [h0]
    · have := eSeq_pos (ℓ - 1)
      simp only [h0, if_false]
      exact_mod_cast this
  intro G _ _ _ A Q c c' hQA hlarge hsymm htrans hc hc' hN
  classical
  have hNpos : 0 < (Fintype.card G : ℝ) := by
    have : 0 < 8 / c := by positivity
    exact lt_of_lt_of_le this hN
  -- `c ≤ 1`
  have hc1 : c ≤ 1 := by
    have h1 : (Q 1).ncard ≤ Fintype.card G ^ 3 := by
      have hinj : Set.InjOn (fun q : G × G × G × G => (q.1, q.2.1, q.2.2.2)) (Q 1) := by
        rintro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hq' h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h4⟩ := h
        have e1 := (hQA 1 le_rfl (by norm_num) _ hq).2.2.2.2
        have e2 := (hQA 1 le_rfl (by norm_num) _ hq').2.2.2.2
        simp only at e1 e2
        have h3 : a₃ = b₃ := by
          have ea : a₃ = a₁ + a₄ - a₂ := by rw [eq_sub_iff_add_eq, add_comm]; exact e1.symm
          have eb : b₃ = b₁ + b₄ - b₂ := by rw [eq_sub_iff_add_eq, add_comm]; exact e2.symm
          rw [ea, eb, h1, h2, h4]
        rw [h1, h2, h3, h4]
      calc (Q 1).ncard ≤ (Set.univ : Set (G × G × G)).ncard :=
            Set.ncard_le_ncard_of_injOn (fun q => (q.1, q.2.1, q.2.2.2)) (fun _ _ => Set.mem_univ _) hinj
              (Set.toFinite _)
        _ = Fintype.card G ^ 3 := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]; ring
    have h2 : c * (Fintype.card G : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 := by
      refine hlarge.trans ?_
      exact_mod_cast h1
    have h3 : 0 < (Fintype.card G : ℝ) ^ 3 := by positivity
    nlinarith
  have h : AbsgSetup A Q c (max c' 0) :=
    ⟨hQA, hlarge, hsymm, fun i j hi hj hij a₁ a₂ a₃ a₄ h1 h2 h3 h4 hadd hcnt =>
      htrans i j hi hj hij a₁ a₂ a₃ a₄ h1 h2 h3 h4 hadd
        (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hcnt),
      hc, le_max_right _ _, hN⟩
  have hcu : max c' 0 ≤ (c / 2) ^ (2 * eSeq k + 1500) := by
    refine max_le ?_ (by positivity)
    have : (c / 2) ^ ((2 * eSeq k + 1500 : ℕ) : ℝ) = (c / 2) ^ (2 * eSeq k + 1500) :=
      Real.rpow_natCast _ _
    rw [← this]
    exact hc'
  obtain ⟨A', hA'A, hsize, hZ⟩ := h.absg_core k hc1 hcu
  refine ⟨A', hA'A, ?_, ?_⟩
  · have : (c / 2) ^ (17 : ℝ) = (c / 2) ^ (17 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (c / 2) 17
    rw [this]
    exact hsize
  · intro ℓ hℓ a ha
    have h1 := hZ ℓ hℓ a ha
    have e : ((if ℓ + 1 = 0 then 1 else eSeq (ℓ + 1 - 1) : ℕ) : ℝ) = ((eSeq ℓ : ℕ) : ℝ) := by
      simp
    have e2 : 3 * (ℓ + 1) - 1 = 3 * ℓ + 2 := by omega
    show (c / 2) ^ ((if ℓ + 1 = 0 then 1 else eSeq (ℓ + 1 - 1) : ℕ) : ℝ) * _ ≤ _
    rw [e, e2, Real.rpow_natCast]
    exact h1

end RestrictedAPInverse.Combinatorics
