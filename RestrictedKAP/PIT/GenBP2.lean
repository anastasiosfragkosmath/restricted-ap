module

public import RestrictedKAP.PIT.GenBP1
public import RestrictedKAP.PIT.GenWireSyz

/-!
# The bounded presentation ([H, Proposition 4.2]), part 2: `SyzBox.BPStmt p d`

Reference: [H] = `halving_general.tex`, Proposition 4.2.

* `GenBP.bounded_pres` : **[H, Proposition 4.2]** on a slot type `ι`, constants chosen from
  `LowM p |ι|`, `M(|ι|, h)` (`2 ≤ h < |ι|`) and capture at the arities `≤ |ι| - 1`: proper lists
  with independent unaries on the whole spaces.  The freeness of the working list is
  `GenRIn.reg_exists` at `h = |ι|` (every proper generator has degree `< |ι|`).
* `GenBP.bpStmt_of_mfull` : `SyzBox.BPStmt p d` from capture at the arities `< d`, `LowM p d` and
  `M(d, h)`, `2 ≤ h < d`.
* `GenBP.bpStmt_of_combined` : the same with capture from `Combined p q`, `2 ≤ q < d`.
* `GenBP.bpStmt_of_top` : `SyzBox.BPStmt p d` from the reinsertion statement `RInputTop p` and
  `Combined p q`, `2 ≤ q < d`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenBP
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree RestrictedKAP.PIT.GenRIn

variable {p : ℕ} [Fact p.Prime]

/-- **[H, Proposition 4.2] (bounded presentation)**: the constants from `LowM p m`, `M(m, h)`
(`2 ≤ h < m`) and the capture at the arities `≤ m - 1`. -/
theorem bounded_pres {ι : Type} [Fintype ι] [DecidableEq ι] (hlow : LowM p (Fintype.card ι))
    (hM : ∀ h, 2 ≤ h → h < Fintype.card ι → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h C ϑ)
    {Lc Cc : ℝ} (hLc : 1 ≤ Lc) (hCc : 0 ≤ Cc)
    (hcap : ∀ q, 2 ≤ q → q ≤ Fintype.card ι - 1 → CapI p ι q Lc Cc) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
      (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (X : (∀ i, G i) → ZMod p) (e : ℕ),
      (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
      UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) L) →
      X ∈ Idl J g S Finset.univ (tb p G) → PartitionRankLE p X e →
      ∃ (β : Type) (_ : Fintype β) (D : β → Finset ι) (γ Γ : β → (∀ i, G i) → ZMod p),
        (Fintype.card β : ℝ) ≤ C * e ∧
        (∀ b, (D b).Nonempty ∧ D b ≠ Finset.univ ∧ γ b ∈ Idl J g S (D b) (tb p G) ∧
          IsFormOn p (D b)ᶜ (Γ b)) ∧ ∀ x, X x = ∑ b, γ b x * Γ b x := by
  classical
  obtain ⟨Lreg, hLreg0, hreg⟩ := reg_exists hlow (Fintype.card ι) hM
  set m := Fintype.card ι with hmdef
  set L1 : ℝ := max Lc Lreg with hL1
  have hL11 : 1 ≤ L1 := hLc.trans (le_max_left _ _)
  have hb1 : (1 : ℝ) ≤ 1 + Cc * L1 := by nlinarith [mul_nonneg hCc (le_trans zero_le_one hL11)]
  have ha1 : (1 : ℝ) ≤ (1 + Cc * L1) ^ (m - 1) := one_le_pow₀ hb1
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ one_le_two
  refine ⟨(2 : ℝ) ^ (m + 1) * ((1 + Cc * L1) ^ (m - 1) + 1),
    2 * (1 + Cc * L1) ^ (m - 1) + 3, by nlinarith, by linarith, ?_⟩
  intro G _ _ _ κ _ _ J g S X e hg hprop hU hsl hX hpr
  by_cases hm : 2 ≤ m
  · have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := hne
    refine bp_core hm hcap (le_max_left _ _) hL11 hCc (le_max_right _ _)
      (fun κ _ _ J g S hg' hprop' hU' hsl' =>
        hreg G κ J g S j hg' hprop' hU' hsl' fun k hk _ => ?_) le_rfl J g S hg hprop hU hsl hX hpr
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hprop' k hk).2)
    rwa [Finset.card_univ] at this
  · -- no generator
    have hS : ∀ k, k ∉ S := by
      intro k hk
      have h1 := Finset.card_pos.2 (hprop k hk).1
      have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hprop k hk).2)
      rw [Finset.card_univ] at h2
      omega
    obtain ⟨ψ, -, hXx⟩ := hX
    refine ⟨Fin 0, inferInstance, fun b => b.elim0, fun b => b.elim0, fun b => b.elim0,
      ?_, fun b => b.elim0, fun x => ?_⟩
    · simp only [Fintype.card_fin, Nat.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    · rw [hXx x (onS_top _ _)]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).1 (hS k)

/-- **[H, Proposition 4.2] at arity `d`** (`SyzBox.BPStmt p d`) from capture at the arities
`< d`, Theorem 1.4 below arity `d` (`LowM p d`) and `M(d, h)`, `2 ≤ h < d`. -/
theorem bpStmt_of_mfull {d : ℕ} (hcap : ∀ q, 2 ≤ q → q < d → CapAdjoin.CapAdjoinStmt p q)
    (hlow : LowM p d)
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p (Fin d) h C ϑ) :
    Gen.SyzBox.BPStmt p d := by
  classical
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  obtain ⟨Lc, Cc, hLc, hCc, hcapI⟩ := capI_common p (d - 1) fun q h2 hq => hcap q h2 (by omega)
  obtain ⟨L, C, hL, hC, hbp⟩ := bounded_pres (ι := Fin d) (by rw [hcard]; exact hlow)
    (fun h h2 hh => hM h h2 (by rwa [hcard] at hh)) hLc (le_trans zero_le_one hCc)
    (fun q h2 hq => hcapI (Fin d) q h2 (by rwa [hcard] at hq))
  refine ⟨L, C, hL, hC, ?_⟩
  intro G _ _ _ κ _ J g S X e hg hprop hsl hX hpr
  have hprop' : ∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ := by
    intro k hk
    obtain ⟨h2, hc⟩ := hprop k hk
    refine ⟨Finset.card_pos.1 (by omega), fun h => ?_⟩
    rw [h, Finset.compl_univ] at hc
    exact Finset.not_nonempty_empty hc
  have hU : UnInd J g S (tb p G) := by
    intro i c hc _ k
    refine hc k ?_
    rintro ⟨hk, hJ⟩
    have h2 := (hprop k hk).1
    rw [hJ, Finset.card_singleton] at h2
    omega
  obtain ⟨β, _, D, γ, Γ, hcount, hD, hXx⟩ := hbp G κ J g S X e hg hprop' hU hsl hX hpr
  set eβ := Fintype.equivFin β with heβ
  refine ⟨Fintype.card β, fun b => D (eβ.symm b), fun b => γ (eβ.symm b),
    fun b => Γ (eβ.symm b), hcount, fun b => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hD (eβ.symm b)
    refine ⟨h1, ?_, h3, h4⟩
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => h2 ((Finset.compl_eq_empty_iff _).1 h)
  · rw [hXx x]
    exact (Equiv.sum_comp eβ.symm fun b => γ b x * Γ b x).symm

/-- `SyzBox.BPStmt p d` from `Combined p q` (`2 ≤ q < d`), Theorem 1.4 below arity `d` and
`M(d, h)`, `2 ≤ h < d`. -/
theorem bpStmt_of_combined {d : ℕ}
    (hcomb : ∀ q, 2 ≤ q → q < d → RanSteps.Raw.Combined p q) (hlow : LowM p d)
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p (Fin d) h C ϑ) :
    Gen.SyzBox.BPStmt p d :=
  bpStmt_of_mfull (Gen.capAdjoinStmt_of_combined hcomb) hlow hM

/-- **`SyzBox.BPStmt p d` from the reinsertion statement `RInputTop p`** and `Combined p q`,
`2 ≤ q < d` (the form of the hypothesis `hBP` of `Gen.ledger_halving_of_rinput`). -/
theorem bpStmt_of_top (hR : RInputTop p) (d : ℕ)
    (hcomb : ∀ q, 2 ≤ q → q < d → RanSteps.Raw.Combined p q) : Gen.SyzBox.BPStmt p d := by
  have hcap := Gen.capAdjoinStmt_of_combined hcomb
  have hin := rinput_of_top hR
  refine bpStmt_of_mfull hcap (fun ι' _ _ hlt =>
    mfull_all hin (Fintype.card ι') ι' rfl fun q h2 hq => hcap q h2 (by omega)) fun h h2 hh => ?_
  exact mfull_all hin d (Fin d) (Fintype.card_fin d) hcap h h2 (by simpa using hh)

end RestrictedKAP.PIT.GenBP
