module

public import RestrictedKAP.PIT.GenPS4

/-!
# The parameter-slot lemma ([R, Lemma 3.5])

Reference: [R] = `thm14_reinsertion.tex`, Lemma 3.5.

* `paramSlot_of_mfull_cap` : **[R, Lemma 3.5]**: `M(d-1, h)` (on `Fin (d-1)`, constant `C`,
  threshold `ϑ`) and capture at the size `d - h` on the slots `ι` (threshold `Lc`, constant
  `Cc`) give `GenRIn.ParamSlot p ι h (max ϑ Lc) (2^d (|Cc| C + 1))`, for `1 ≤ h ≤ d - 2`.
* `paramSlot_exists` : from `LowM p d` and capture at the sizes `2 ≤ q < d` on the slots `ι`.
* `paramSlot_exists'` : the same with capture given on every slot type.
* `paramSlot_of_stmt` : the same from `CapAdjoin.CapAdjoinStmt p q`, `2 ≤ q < d`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.GenPS
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14
  RestrictedKAP.PIT.GenFree RestrictedKAP.PIT.GenRIn

variable {p : ℕ} [Fact p.Prime]

/-- **[R, Lemma 3.5] (the quantitative theorem with a parameter slot).** -/
theorem paramSlot_of_mfull_cap {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} (h1 : 1 ≤ h)
    (hh : h + 2 ≤ Fintype.card ι) {C ϑ Lc Cc : ℝ} (hC : 0 ≤ C)
    (hM : MFull p (Fin (Fintype.card ι - 1)) h C ϑ)
    (hcap : CapI p ι (Fintype.card ι - h) Lc Cc) :
    ParamSlot p ι h (max ϑ Lc) (2 ^ Fintype.card ι * (|Cc| * C + 1)) := by
  classical
  intro G _ _ _ κ _ J g S j i₀ P E w hg hprop hU hsl hdeg hij hi₀ hP hE hrel
  have hne : ∀ k ∈ S, (J k).Nonempty := fun k hk => (hprop k hk).1
  obtain ⟨κ', fκ', ν, hνc, hpt⟩ := ps_pointwise h1 hh hC hM G κ J g S j i₀ P E w hg hne
    (le_max_left ϑ Lc) hsl hdeg hij hi₀ hP hE hrel
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hB0 : 0 ≤ (|Cc| * C + 1) * w :=
    mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hC) zero_le_one) hw0
  have key : ∀ I : Finset ι, ∃ N : ℕ, (N : ℝ) ≤ (|Cc| * C + 1) * w ∧
      (j ∈ I → I.card = h →
        TrkLE J g S I (fun _ => ⊤) (S.filter fun k => J k = I) P N) := by
    intro I
    by_cases hI : j ∈ I ∧ I.card = h
    swap
    · exact ⟨0, by simpa using hB0, fun h1 h2 => absurd ⟨h1, h2⟩ hI⟩
    obtain ⟨hjI, hIc⟩ := hI
    by_cases hT : (S.filter fun k => J k = I).Nonempty
    swap
    · exact ⟨0, by simpa using hB0, fun _ _ => trk_zero fun k hk => absurd ⟨k, hk⟩ hT⟩
    obtain ⟨k₁, hk₁⟩ := hT
    obtain ⟨hk₁S, hk₁I⟩ := Finset.mem_filter.1 hk₁
    have hi₀I : i₀ ∉ I := hk₁I ▸ hi₀ k₁ hk₁S
    have hcardc : Iᶜ.card = Fintype.card ι - h := by rw [Finset.card_compl, hIc]
    obtain ⟨N, hN, htrk⟩ := ps_capture (L := max ϑ Lc) (R := ⌊C * w⌋₊) hi₀I hg hne hi₀
      (le_max_right ϑ Lc) hsl (hcardc ▸ hcap)
      (fun k hk => by
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk
        have := hP k h3 (h4 ▸ hjI) (h4 ▸ hIc)
        rwa [h4] at this) ν
      (fun x hx => by
        obtain ⟨r', hr', Cs, b, γ, Q, c1, c2, c3⟩ := hpt x hx I hjI hIc hi₀I
        exact ⟨r', Nat.le_floor hr', Cs, b, γ, Q, c1, c2, c3⟩)
    refine ⟨N, ?_, fun _ _ => htrk⟩
    have hR : ((⌊C * w⌋₊ : ℕ) : ℝ) ≤ C * w := Nat.floor_le (mul_nonneg hC hw0)
    have e1 : Cc * ((⌊C * w⌋₊ : ℕ) : ℝ) ≤ |Cc| * (C * w) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cc) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hR (abs_nonneg Cc))
    have e2 : (Fintype.card κ' : ℝ) ≤ w := by exact_mod_cast hνc
    have e3 : (|Cc| * C + 1) * w = |Cc| * (C * w) + w := by ring
    rw [e3]
    linarith
  choose r hr1 hr2 using key
  refine ⟨r, fun I hj hc => hr2 I hj hc, ?_⟩
  push_cast
  have hcard : (((S.filter fun k => j ∈ J k ∧ (J k).card = h).image J).card : ℝ) ≤
      2 ^ Fintype.card ι := by
    have := Finset.card_le_univ ((S.filter fun k => j ∈ J k ∧ (J k).card = h).image J)
    rw [Fintype.card_finset] at this
    exact_mod_cast this
  calc ∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, (r I : ℝ)
      ≤ ∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J, (|Cc| * C + 1) * w :=
        Finset.sum_le_sum fun I _ => hr1 I
    _ = ((S.filter fun k => j ∈ J k ∧ (J k).card = h).image J).card * ((|Cc| * C + 1) * w) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ((|Cc| * C + 1) * w) := mul_le_mul_of_nonneg_right hcard hB0
    _ = 2 ^ Fintype.card ι * (|Cc| * C + 1) * w := by ring

/-- [R, Lemma 3.5] from the lower-arity input `LowM p d` and capture at the sizes `2 ≤ q < d`
on the slots `ι`. -/
theorem paramSlot_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    (hlow : LowM p (Fintype.card ι))
    (hcap : ∀ q, 2 ≤ q → q < Fintype.card ι → ∃ Lc Cc : ℝ, CapI p ι q Lc Cc)
    (h : ℕ) (h2 : 2 ≤ h) (hh : h + 2 ≤ Fintype.card ι) :
    ∃ L C : ℝ, ParamSlot p ι h L C := by
  obtain ⟨C, ϑ, hC, -, hM⟩ := hlow (Fin (Fintype.card ι - 1))
    (by rw [Fintype.card_fin]; omega) h h2 (by rw [Fintype.card_fin]; omega)
  obtain ⟨Lc, Cc, hc⟩ := hcap (Fintype.card ι - h) (by omega) (by omega)
  exact ⟨_, _, paramSlot_of_mfull_cap (by omega) hh hC hM hc⟩

/-- The same, with capture given on every slot type. -/
theorem paramSlot_exists' {ι : Type} [Fintype ι] [DecidableEq ι]
    (hlow : LowM p (Fintype.card ι))
    (hcap : ∀ q, 2 ≤ q → q < Fintype.card ι →
      ∃ Lc Cc : ℝ, ∀ (ι' : Type) [DecidableEq ι'], CapI p ι' q Lc Cc)
    (h : ℕ) (h2 : 2 ≤ h) (hh : h + 2 ≤ Fintype.card ι) :
    ∃ L C : ℝ, ParamSlot p ι h L C :=
  paramSlot_exists hlow (fun q hq hq' => by
    obtain ⟨Lc, Cc, hc⟩ := hcap q hq hq'
    exact ⟨Lc, Cc, hc ι⟩) h h2 hh

/-- The same from the adjoining form of capture at the arities `2 ≤ q < d`. -/
theorem paramSlot_of_stmt {ι : Type} [Fintype ι] [DecidableEq ι]
    (hlow : LowM p (Fintype.card ι))
    (hcap : ∀ q, 2 ≤ q → q < Fintype.card ι → CapAdjoin.CapAdjoinStmt p q)
    (h : ℕ) (h2 : 2 ≤ h) (hh : h + 2 ≤ Fintype.card ι) :
    ∃ L C : ℝ, ParamSlot p ι h L C :=
  paramSlot_exists hlow (fun q hq hq' => by
    obtain ⟨Lc, Cc, -, hc⟩ := capI_of_stmt (hcap q hq hq')
    exact ⟨Lc, Cc, hc ι⟩) h h2 hh

end RestrictedKAP.PIT.GenPS
