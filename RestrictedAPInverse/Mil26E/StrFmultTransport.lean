module

public import RestrictedAPInverse.GM.MultiaffineStep

/-!
# Theorem 4 on an arbitrary finite index type
`GM.StrFmultStmt p n` (`RestrictedAPInverse/GM/MultiaffineStep.lean`, verbatim the frozen `Mil26.strFmult` at arity `n`) is stated
for `G : Fin n → Type`. The face-agreement lemma (`PassStepFace`) applies it to the faces `{0} ∪ K` of the coordinate set, whose
index type is `Option ↥K`. This module transports it along `Fintype.equivFin` (as `Rank.strongWith_on_type` and
`Extension.qr_extension_fintype` do), with the same constants:

* `StrOn p n C A` — the statement for every index type `κ` of cardinality `n`, with fixed constants;
* `strOn_of_stmt` — `GM.StrFmultStmt p n → ∃ C A > 0, StrOn p n C A`;
* `exists_strOn_uniform` — from `GM.StrFmultStmt p n` for all `1 ≤ n ≤ k` (the strong induction hypothesis), one pair of constants
  `C, A` (depending on `p`, `k` and the hypothesis only) valid for all these arities.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Mil26E

section Transport

variable (p : ℕ) [Fact p.Prime]

/-- Theorem 4 at arity `n` with fixed constants `C, A`, stated for an arbitrary index type of cardinality `n`. -/
def StrOn (n : ℕ) (C A : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
    ∀ (G : κ → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
      (S : Finset (∀ i, G i)) (c : ℝ), 0 < c → c * Fintype.card (∀ i, G i) ≤ S.card →
      ∀ φ : (∀ i, G i) → H, IsFreimanMultihom (S : Set (∀ i, G i)) φ →
        ∃ Φ : (∀ i, G i) → H, IsMultiaffine Φ ∧
          qpLower C A c * Fintype.card (∀ i, G i) ≤ ((S.filter fun x => φ x = Φ x).card : ℝ)

variable {p}

lemma update_piCongrLeft {κ : Type} [DecidableEq κ] {n : ℕ} (e : Fin n ≃ κ) (G : κ → Type)
    (y : ∀ a, G (e a)) (a : Fin n) (v : G (e a)) :
    Equiv.piCongrLeft G e (Function.update y a v) = Function.update (Equiv.piCongrLeft G e y) (e a) v := by
  funext b
  obtain ⟨a', rfl⟩ := e.surjective b
  rw [Equiv.piCongrLeft_apply_apply]
  by_cases hii : a' = a
  · subst hii; simp
  · rw [Function.update_of_ne hii, Function.update_of_ne (fun h => hii (e.injective h)),
      Equiv.piCongrLeft_apply_apply]

/-- **Transport of Theorem 4** (`GM.StrFmultStmt p n`, the frozen `Mil26.strFmult` at arity `n`) to an arbitrary finite
index type of cardinality `n`, with the same constants. -/
theorem strOn_of_stmt {n : ℕ} (h : GM.StrFmultStmt p n) : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ StrOn p n C A := by
  obtain ⟨C, A, hC, hA, h⟩ := h
  refine ⟨C, A, hC, hA, ?_⟩
  intro κ _ _ hκ G _ _ _ H _ _ _ S c hc hS φ hφ
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  obtain ⟨P, hP⟩ : ∃ P : (∀ a, G (e a)) ≃ ∀ b, G b,
      ∀ y a v, P (Function.update y a v) = Function.update (P y) (e a) v :=
    ⟨Equiv.piCongrLeft G e, update_piCongrLeft e G⟩
  have hPs : ∀ z a v, P.symm (Function.update z (e a) v) = Function.update (P.symm z) a v := by
    intro z a v
    apply P.injective
    rw [hP, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcard : Fintype.card (∀ a, G (e a)) = Fintype.card (∀ b, G b) := Fintype.card_congr P
  have hmem : ∀ y, y ∈ (S.map P.symm.toEmbedding : Finset _) ↔ P y ∈ S := by
    intro y
    simp only [Finset.mem_map_equiv, Equiv.symm_symm]
  obtain ⟨Φ', hΦ', hcnt⟩ := h (fun a => G (e a)) H (S.map P.symm.toEmbedding) c hc
    (by rw [Finset.card_map, hcard]; exact hS) (fun y => φ (P y))
    (by
      intro d y a₁ a₂ a₃ a₄ hq h1 h2 h3 h4
      simp only [Finset.mem_coe, hmem, hP] at h1 h2 h3 h4 ⊢
      exact hφ (e d) (P y) a₁ a₂ a₃ a₄ hq h1 h2 h3 h4)
  refine ⟨fun z => Φ' (P.symm z), ?_, ?_⟩
  · intro d z a b c'
    obtain ⟨a', rfl⟩ := e.surjective d
    simp only [hPs]
    exact hΦ' a' (P.symm z) a b c'
  · have hfil : (S.filter fun x => φ x = Φ' (P.symm x)).map P.symm.toEmbedding =
        (S.map P.symm.toEmbedding).filter fun y => φ (P y) = Φ' y := by
      ext y
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Equiv.symm_symm]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; simp⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; simp⟩
    have := congrArg Finset.card hfil
    rw [Finset.card_map] at this
    rw [← hcard, this]
    exact hcnt

/-- Two quasipolynomial lower bounds are bounded below by one. -/
lemma exists_qpLower_le_both {C₁ A₁ C₂ A₂ : ℝ} (hC₁ : 0 < C₁) (hA₁ : 0 < A₁) (hC₂ : 0 < C₂) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      qpLower C A c ≤ qpLower C₁ A₁ c ∧ qpLower C A c ≤ qpLower C₂ A₂ c := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < C₁ * Real.log 2 ^ (A₁ - max A₁ A₂) := mul_pos hC₁ (Real.rpow_pos_of_pos hl2 _)
  have h2 : 0 < C₂ * Real.log 2 ^ (A₂ - max A₁ A₂) := mul_pos hC₂ (Real.rpow_pos_of_pos hl2 _)
  refine ⟨C₁ * Real.log 2 ^ (A₁ - max A₁ A₂) + C₂ * Real.log 2 ^ (A₂ - max A₁ A₂), max A₁ A₂, add_pos h1 h2,
    lt_max_of_lt_left hA₁, fun c hc hc1 => ⟨?_, ?_⟩⟩
  · exact (qpLower_anti (by linarith : C₁ * Real.log 2 ^ (A₁ - max A₁ A₂) ≤ _) hc hc1).trans
      (qpLower_le_of_exponent_le hC₁.le (le_max_left _ _) hc hc1)
  · exact (qpLower_anti (by linarith : C₂ * Real.log 2 ^ (A₂ - max A₁ A₂) ≤
        C₁ * Real.log 2 ^ (A₁ - max A₁ A₂) + C₂ * Real.log 2 ^ (A₂ - max A₁ A₂)) hc hc1).trans
      (qpLower_le_of_exponent_le hC₂.le (le_max_right _ _) hc hc1)

lemma StrOn.mono {n : ℕ} {C₁ A₁ C₂ A₂ : ℝ} (h : StrOn p n C₁ A₁)
    (hle : ∀ c : ℝ, 0 < c → c ≤ 1 → qpLower C₂ A₂ c ≤ qpLower C₁ A₁ c) : StrOn p n C₂ A₂ := by
  intro κ _ _ hκ G _ _ _ H _ _ _ S c hc hS φ hφ
  obtain ⟨Φ, hΦ, hcnt⟩ := h κ hκ G H S c hc hS φ hφ
  have hN : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hc1 : c ≤ 1 := by
    have h1 : (S.card : ℝ) ≤ Fintype.card (∀ i, G i) := by exact_mod_cast Finset.card_le_univ S
    by_contra hcon
    have := not_le.1 hcon
    nlinarith
  exact ⟨Φ, hΦ, le_trans (mul_le_mul_of_nonneg_right (hle c hc hc1) hN.le) hcnt⟩

/-- Uniform constants for all arities `1 ≤ n ≤ k` (strong induction hypothesis). -/
theorem exists_strOn_uniform (k : ℕ) (h : ∀ n, 1 ≤ n → n ≤ k → GM.StrFmultStmt p n) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n, 1 ≤ n → n ≤ k → StrOn p n C A := by
  induction k with
  | zero => exact ⟨1, 1, one_pos, one_pos, fun n h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨C₁, A₁, hC₁, hA₁, h₁⟩ := ih (fun n h1 h2 => h n h1 (by omega))
    obtain ⟨C₂, A₂, hC₂, _, h₂⟩ := strOn_of_stmt (h (k + 1) (by omega) le_rfl)
    obtain ⟨C, A, hC, hA, hb⟩ := exists_qpLower_le_both hC₁ hA₁ hC₂
    refine ⟨C, A, hC, hA, fun n hn1 hn2 => ?_⟩
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · exact (h₁ n hn1 (by omega)).mono (fun c hc hc1 => (hb c hc hc1).1)
    · have : n = k + 1 := by omega
      subst this
      exact h₂.mono (fun c hc hc1 => (hb c hc hc1).2)

end Transport

end RestrictedAPInverse.Mil26E
