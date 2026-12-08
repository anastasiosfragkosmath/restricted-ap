module

public import RestrictedAPInverse.Rank.StrongBase

/-!
# Monotone constants for the Weak and Strong states

Design choice for the lower levels `j ≤ k` ([LukaRank] L477-L478, L533-L536: Weak(j) and Strong(j) for `j ≤ k` are used with the
constants of level `k`): constants can be enlarged, because the size bounds have the shape `C · L^D` with
`L = log_p(p/c) ≥ 1` (`c ≤ bias ≤ 1`); so the constants of the finitely many levels `j ≤ K` can be replaced by their
maximum (`weakInv_common`, `strongInv_common`). The induction of the paper therefore needs, at level `K`, the states of
all levels `j ≤ K` (the induction state is `∀ j ≤ K, StrongInv j`); `StrongInv j → WeakInv j`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse.Rank

/-- `Weak(k+1)` with the explicit constants `C, D` (the body of `WeakInv`). -/
def WeakWith (k : ℕ) (C D : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
    ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
      ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
        ∃ (I : Fin r → Finset (Fin (k + 1))) (β : Fin r → (∀ i, G i) → ZMod p),
          (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j)) ∧
          ∀ x, (∀ j, β j x = 0) → α x = 0

/-- `Strong(k+1)` with the explicit constants `C, D` (the body of `StrongInv`). -/
def StrongWith (k : ℕ) (C D : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
    ∀ c : ℝ, 0 < c → c ≤ (bias p α).re →
      ∃ r : ℕ, (r : ℝ) ≤ C * Real.logb p (p / c) ^ D ∧
        ∃ (I : Fin r → Finset (Fin (k + 1))) (β γ : Fin r → (∀ i, G i) → ZMod p),
          (∀ j, (I j).Nonempty ∧ I j ⊆ Finset.univ.erase (Fin.last k) ∧ IsFormOn p (I j) (β j) ∧
            IsFormOn p (I j)ᶜ (γ j)) ∧
          ∀ x, α x = ∑ j, β j x * γ j x

theorem weakInv_iff (k : ℕ) : WeakInv k ↔ ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ WeakWith k C D := Iff.rfl

theorem strongInv_iff (k : ℕ) : StrongInv k ↔ ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ StrongWith k C D := Iff.rfl

/-- The quantity `C L^D` is monotone in `C` and `D` for `L ≥ 1`. -/
lemma mul_rpow_mono {C D C' D' L : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') (hDD : D ≤ D') (hL : 1 ≤ L) :
    C * L ^ D ≤ C' * L ^ D' := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have h1 : L ^ D ≤ L ^ D' := Real.rpow_le_rpow_of_exponent_le hL hDD
  have h2 : 0 ≤ L ^ D := Real.rpow_nonneg hL0.le D
  have hC' : 0 ≤ C' := hC.trans hCC
  calc C * L ^ D ≤ C' * L ^ D := mul_le_mul_of_nonneg_right hCC h2
    _ ≤ C' * L ^ D' := mul_le_mul_of_nonneg_left h1 hC'

theorem WeakWith.mono {k : ℕ} {C D C' D' : ℝ} (h : WeakWith k C D) (hC : 0 ≤ C) (hCC : C ≤ C') (hDD : D ≤ D') :
    WeakWith k C' D' := by
  intro p _ G _ _ _ α hα c hc hcb
  obtain ⟨r, hr, rest⟩ := h p G α hα c hc hcb
  exact ⟨r, hr.trans (mul_rpow_mono hC hCC hDD (logb_div_nonneg hc (hcb.trans (bias_re_le_one α)))), rest⟩

theorem StrongWith.mono {k : ℕ} {C D C' D' : ℝ} (h : StrongWith k C D) (hC : 0 ≤ C) (hCC : C ≤ C')
    (hDD : D ≤ D') : StrongWith k C' D' := by
  intro p _ G _ _ _ α hα c hc hcb
  obtain ⟨r, hr, rest⟩ := h p G α hα c hc hcb
  exact ⟨r, hr.trans (mul_rpow_mono hC hCC hDD (logb_div_nonneg hc (hcb.trans (bias_re_le_one α)))), rest⟩

/-- **Common constants for Weak** (the source does not prove this; [LukaRank] L477-L478): if Weak holds at every level `j ≤ K`, then one pair
of constants works at all these levels simultaneously. (Design: the induction state carries all lower levels, and the
constants are enlarged to a common value; the printed "same constants" statement is the corollary of
`WeakWith.mono`.) -/
theorem weakInv_common : ∀ K : ℕ, (∀ j ≤ K, WeakInv j) → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ j ≤ K, WeakWith j C D
  | 0, h => by
    obtain ⟨C, D, hC, hD, hw⟩ := h 0 le_rfl
    exact ⟨C, D, hC, hD, fun j hj => by obtain rfl : j = 0 := Nat.le_zero.1 hj; exact hw⟩
  | K + 1, h => by
    obtain ⟨C, D, hC, hD, hw⟩ := weakInv_common K (fun j hj => h j (by omega))
    obtain ⟨C', D', hC', hD', hw'⟩ := h (K + 1) le_rfl
    refine ⟨max C C', max D D', lt_max_of_lt_left hC, lt_max_of_lt_left hD, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (K + 1) with hlt | hge
    · exact (hw j (by omega)).mono hC.le (le_max_left _ _) (le_max_left _ _)
    · obtain rfl : j = K + 1 := by omega
      exact (show WeakWith (K + 1) C' D' from hw').mono hC'.le (le_max_right _ _) (le_max_right _ _)

/-- **Common constants for Strong** (the source does not prove this; [LukaRank] L533-L536): the same for Strong. -/
theorem strongInv_common : ∀ K : ℕ, (∀ j ≤ K, StrongInv j) → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ j ≤ K, StrongWith j C D
  | 0, h => by
    obtain ⟨C, D, hC, hD, hw⟩ := h 0 le_rfl
    exact ⟨C, D, hC, hD, fun j hj => by obtain rfl : j = 0 := Nat.le_zero.1 hj; exact hw⟩
  | K + 1, h => by
    obtain ⟨C, D, hC, hD, hw⟩ := strongInv_common K (fun j hj => h j (by omega))
    obtain ⟨C', D', hC', hD', hw'⟩ := h (K + 1) le_rfl
    refine ⟨max C C', max D D', lt_max_of_lt_left hC, lt_max_of_lt_left hD, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (K + 1) with hlt | hge
    · exact (hw j (by omega)).mono hC.le (le_max_left _ _) (le_max_left _ _)
    · obtain rfl : j = K + 1 := by omega
      exact (show StrongWith (K + 1) C' D' from hw').mono hC'.le (le_max_right _ _) (le_max_right _ _)

end RestrictedAPInverse.Rank
