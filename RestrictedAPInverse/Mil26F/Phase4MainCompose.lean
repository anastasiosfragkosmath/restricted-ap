module

public import RestrictedAPInverse.Mil26F.Phase4RBRMain

/-!
# [Mil26] Phase 4, `phase4mainres`: the 16-term formula

Part of the chain in the proof of `phase4mainres` (arXiv:2609.33733v2/multihom2.tex L1975): "for each `a ∈ S` we have at least
`exp(-s)|G_0|^{15}` choices of `y_{[16]}` in `X` such that `∑ (-1)^i y_i = a` and `θ_a = ∑ (-1)^i φ_{y_i}`". The printed proof
does not write the composition: the map of `ph4step4` is a signed sum of four
maps of `rob-bog-ruzsa-step2`, each a signed sum of four `φ`; `3 + 4·3 = 15` free elements.

* `ph4m_blk_entries`: the entries of a block tuple `ph4r_blk`.
* `ph4m_compose`: the count. `Γ` is a set of triples `τ` good for `a` at the upper level (`θ' = ph4r_quad θ τ a`), `Δ u` a set
  of triples good for `u` at the lower level (`θ_u = ph4r_quad φ σ u`), for each of the four elements
  `u ∈ {τ_0, τ_2, τ_1, τ_0 + τ_1 - τ_2 - a}`. The 16-tuple is made of the four blocks of these elements in this order, so that
  the signs alternate; the map `(τ, σ) ↦ y` is injective.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Entries

variable {G₀ : Type} [AddCommGroup G₀] {n : ℕ}

/-- The entries of a block tuple: the three entries of the triple and the fourth element of each block. -/
lemma ph4m_blk_entries (a : Fin n → G₀) (σ : Fin n → Fin 3 → G₀) (i : Fin n) :
    σ i 0 = ph4r_blk a σ (finProdFinEquiv (i, if Even (i : ℕ) then 0 else 1)) ∧
    σ i 1 = ph4r_blk a σ (finProdFinEquiv (i, if Even (i : ℕ) then 2 else 3)) ∧
    σ i 2 = ph4r_blk a σ (finProdFinEquiv (i, if Even (i : ℕ) then 1 else 0)) ∧
    σ i 0 + σ i 1 - σ i 2 - a i = ph4r_blk a σ (finProdFinEquiv (i, if Even (i : ℕ) then 3 else 2)) := by
  simp only [ph4r_blk, Equiv.symm_apply_apply, ph4r_blk4]
  split_ifs <;> simp

/-- The order of the four elements: `(τ_0, τ_2, τ_1, τ_0 + τ_1 - τ_2 - a)`. -/
def ph4m_four (τ : Fin 3 → G₀) (a : G₀) : Fin 4 → G₀ := ![τ 0, τ 2, τ 1, τ 0 + τ 1 - τ 2 - a]

lemma ph4m_four_altSum (τ : Fin 3 → G₀) (a : G₀) : altSum (ph4m_four τ a) = a := by
  rw [ph4x_alt4]
  show τ 0 - τ 2 + τ 1 - (τ 0 + τ 1 - τ 2 - a) = a
  abel

lemma ph4m_four_inj {τ τ' : Fin 3 → G₀} {a : G₀} (h : ph4m_four τ a = ph4m_four τ' a) : τ = τ' := by
  have h0 : τ 0 = τ' 0 := congrFun h 0
  have h1 : τ 2 = τ' 2 := congrFun h 1
  have h2 : τ 1 = τ' 1 := congrFun h 2
  funext i
  fin_cases i
  · exact h0
  · exact h2
  · exact h1

end Entries

section Compose

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {H : Type} [AddCommGroup H] {r : ℕ}

open Classical in
/-- **The 16-term formula and its count** ([Mil26] L1975). See the module docstring. `γ` is the final linear system, `S`
the final variety. -/
theorem ph4m_compose (γ : LinSys p G₀ G r) (S : Set (∀ i, G i)) (φ θ : G₀ → (∀ i, G i) → H)
    (θ' : (∀ i, G i) → H) (a : G₀) (X' : Finset G₀) (Γ : Finset (Fin 3 → G₀)) (Δ : G₀ → Finset (Fin 3 → G₀))
    (hΓ : ∀ τ ∈ Γ, ∀ z ∈ S, z ∈ γ.zeroSet a → (∀ j, z ∈ γ.zeroSet (τ j)) → θ' z = ph4r_quad θ τ a z)
    (hΔ : ∀ τ ∈ Γ, ∀ i : Fin 4, ∀ σ ∈ Δ (ph4m_four τ a i), ph4r_rep X' (ph4m_four τ a i) σ ∧
      ∀ z ∈ S, z ∈ γ.zeroSet (ph4m_four τ a i) → (∀ j, z ∈ γ.zeroSet (σ j)) →
        θ (ph4m_four τ a i) z = ph4r_quad φ σ (ph4m_four τ a i) z)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΓcard : A ≤ Γ.card)
    (hΔcard : ∀ τ ∈ Γ, ∀ i : Fin 4, B ≤ (Δ (ph4m_four τ a i)).card) :
    A * B ^ 4 ≤ ((Finset.univ.filter fun y : Fin (4 * 4) → G₀ => (∀ j, y j ∈ X') ∧ altSum y = a ∧
      ∀ w ∈ S, w ∈ γ.zeroSet a → (∀ j, w ∈ γ.zeroSet (y j)) → θ' w = altMap φ y w).card : ℝ) := by
  let D : Finset (Σ _ : Fin 3 → G₀, Fin 4 → Fin 3 → G₀) :=
    Γ.sigma fun τ => Fintype.piFinset fun i => Δ (ph4m_four τ a i)
  have hDcard : A * B ^ 4 ≤ (D.card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc A * B ^ 4 ≤ (Γ.card : ℝ) * B ^ 4 := mul_le_mul_of_nonneg_right hΓcard (pow_nonneg hB 4)
      _ = ∑ _τ ∈ Γ, B ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          calc B ^ 4 = ∏ _i : Fin 4, B := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => hB) (fun i _ => hΔcard τ hτ i)
  refine hDcard.trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn
    (fun q => ph4r_blk (ph4m_four q.1 a) q.2) ?_ ?_))
  · rintro ⟨τ, σ⟩ hq
    rw [Finset.mem_coe, Finset.mem_sigma] at hq
    obtain ⟨hτ, hσ⟩ := hq
    have hσ' : ∀ i, σ i ∈ Δ (ph4m_four τ a i) := fun i => Fintype.mem_piFinset.1 hσ i
    rw [Finset.mem_coe]
    refine ph4x_mem_filter_of (Finset.mem_univ _) ⟨?_, ?_, ?_⟩
    · exact fun idx => ph4r_blk_ind _ σ (· ∈ X') (fun i => (hΔ τ hτ i (σ i) (hσ' i)).1) idx
    · show altSum (ph4r_blk (ph4m_four τ a) σ) = a
      have h := ph4r_blk_sum (fun x : G₀ => x) (ph4m_four τ a) σ
      refine (h.trans ?_).trans (ph4m_four_altSum τ a)
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      abel
    · intro w hw hwa hwy
      -- membership of the entries
      have hσw : ∀ i l, w ∈ γ.zeroSet (σ i l) := by
        intro i l
        obtain ⟨e0, e1, e2, -⟩ := ph4m_blk_entries (ph4m_four τ a) σ i
        fin_cases l
        · show w ∈ γ.zeroSet (σ i 0)
          rw [e0]; exact hwy _
        · show w ∈ γ.zeroSet (σ i 1)
          rw [e1]; exact hwy _
        · show w ∈ γ.zeroSet (σ i 2)
          rw [e2]; exact hwy _
      have hbw : ∀ i, w ∈ γ.zeroSet (ph4m_four τ a i) := by
        intro i
        obtain ⟨-, -, -, e3⟩ := ph4m_blk_entries (ph4m_four τ a) σ i
        have h4 : w ∈ γ.zeroSet (σ i 0 + σ i 1 - σ i 2 - ph4m_four τ a i) := by rw [e3]; exact hwy _
        have h5 := linSys_mem_sub γ (linSys_mem_sub γ (linSys_mem_add γ (hσw i 0) (hσw i 1)) (hσw i 2)) h4
        have e : σ i 0 + σ i 1 - σ i 2 - (σ i 0 + σ i 1 - σ i 2 - ph4m_four τ a i) = ph4m_four τ a i := by abel
        rwa [e] at h5
      have hτw : ∀ j, w ∈ γ.zeroSet (τ j) := by
        intro j
        fin_cases j
        · exact hbw 0
        · exact hbw 2
        · exact hbw 1
      have e1 : altMap φ (ph4r_blk (ph4m_four τ a) σ) w =
          ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • ph4r_quad φ (σ i) (ph4m_four τ a i) w :=
        ph4r_blk_sum (fun x : G₀ => φ x w) (ph4m_four τ a) σ
      have e2 : ∀ i : Fin 4, ph4r_quad φ (σ i) (ph4m_four τ a i) w = θ (ph4m_four τ a i) w := fun i =>
        ((hΔ τ hτ i (σ i) (hσ' i)).2 w hw (hbw i) (hσw i)).symm
      rw [hΓ τ hτ w hw hwa hτw, e1]
      simp only [e2, Fin.sum_univ_four]
      show θ (τ 0) w + θ (τ 1) w - θ (τ 2) w - θ (τ 0 + τ 1 - τ 2 - a) w = _
      have f0 : ph4m_four τ a 0 = τ 0 := rfl
      have f1 : ph4m_four τ a 1 = τ 2 := rfl
      have f2 : ph4m_four τ a 2 = τ 1 := rfl
      have f3 : ph4m_four τ a 3 = τ 0 + τ 1 - τ 2 - a := rfl
      rw [f0, f1, f2, f3]
      simp
      abel
  · rintro ⟨τ, σ⟩ hq ⟨τ', σ'⟩ hq' h
    have h' : ph4r_blk (ph4m_four τ a) σ = ph4r_blk (ph4m_four τ' a) σ' := h
    have hσ : ∀ i l, σ i l = σ' i l := by
      intro i l
      obtain ⟨e0, e1, e2, -⟩ := ph4m_blk_entries (ph4m_four τ a) σ i
      obtain ⟨e0', e1', e2', -⟩ := ph4m_blk_entries (ph4m_four τ' a) σ' i
      fin_cases l
      · show σ i 0 = σ' i 0
        rw [e0, e0', h']
      · show σ i 1 = σ' i 1
        rw [e1, e1', h']
      · show σ i 2 = σ' i 2
        rw [e2, e2', h']
    have hσeq : σ = σ' := funext fun i => funext fun l => hσ i l
    have hb : ph4m_four τ a = ph4m_four τ' a := by
      funext i
      obtain ⟨-, -, -, e3⟩ := ph4m_blk_entries (ph4m_four τ a) σ i
      obtain ⟨-, -, -, e3'⟩ := ph4m_blk_entries (ph4m_four τ' a) σ' i
      have h4 : σ i 0 + σ i 1 - σ i 2 - ph4m_four τ a i = σ' i 0 + σ' i 1 - σ' i 2 - ph4m_four τ' a i := by
        rw [e3, e3', h']
      rw [hσ i 0, hσ i 1, hσ i 2] at h4
      exact sub_right_injective h4
    rw [ph4m_four_inj hb, hσeq]

end Compose

end RestrictedAPInverse.Mil26F
