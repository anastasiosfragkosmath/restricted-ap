module

public import RestrictedKAP.PIT.ChenYeE1
public import RestrictedKAP.PIT.ChenYeE2Schur
public import RestrictedKAP.PIT.ChenYeE2AllFour
public import RestrictedKAP.PIT.ChenYeSmall

/-!
# `partial_approx`, `iterate` and the large-field Chen-Ye theorem over a finite field `E`
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.Final

open RestrictedKAP.PIT.ChenYe.Small
open RestrictedKAP.PIT.ChenYe.E
open RestrictedKAP.PIT.ChenYe.Partial (baseSet)


theorem arankE_zero_of (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E]
    {ι : Type} {G : ι → Type} [∀ i, AddCommGroup (G i)] [Fintype (∀ i, G i)] (T : (∀ i, G i) → E)
    (h0 : ∀ x, T x = 0) : arankE p E T = 0 := by
  have : Nonempty (∀ i, G i) := ⟨0⟩
  have hb : biasE p E T = 1 := by simp [biasE, h0, psiE_zero]
  simp [arankE, hb]


/-- First two moves of the proof of `thm:partial`: `prop:fibers` followed by
`prop:relativeschur` (chenye.tex L739-L744, (thm:partial:eq1), (thm:partial:eq2)). -/
theorem stepE (a : ℕ) (ha : 3 ≤ a) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E], 2 * (a - 2) ≤ Fintype.card E →
        ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → E), IsFormOnE E Finset.univ T →
          ∃ (s' : ℕ) (Γ' : MixedLinearMapE E G s') (S : (∀ i, G i) → E) (β s0 : ℕ),
            IsFormOnE E Finset.univ S ∧ Γ'.IsHomogeneous ∧ (∀ j, Γ'.supp j ⊆ baseSet a) ∧
            (s' : ℝ) ≤ 2 ^ (a - 2) * s0 ∧ (s0 : ℝ) + β ≤ C1 * (arankE p E T + 1) ∧
            PRLE E (fun x => T x - S x) (2 ^ (a - 2) * β) ∧
            ∀ x ∈ Γ'.zeroSet, (fiberRank E (by omega) S x : ℝ) ≤
              ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 2) * β / (Fintype.card E : ℝ) := by
  obtain ⟨C1, hC1, hF⟩ := prop_fibersE a ha
  refine ⟨C1, hC1, ?_⟩
  intro p _ E _ _ _ hp G _ _ _ T hT
  obtain ⟨s0, Γ, β, hh, hs, hβ, hsum⟩ := hF p E G T hT
  obtain ⟨s', Γ', S, hS, hh', hs', -, hs'le, hpr, hrank⟩ :=
    prop_relativeschur_E a ha E (by omega) G T hT Γ hh hs β hβ
  refine ⟨s', Γ', S, β, s0, hS, hh', hs', ?_, hsum, hpr, ?_⟩
  · have : s' ≤ 2 ^ (a - 2) * s0 :=
      hs'le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact_mod_cast this
  · intro x hx
    refine (hrank x hx).trans ?_
    have hk : ((a - 2 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    have hp2 : (2 * ((a - 2 : ℕ) : ℝ)) ≤ Fintype.card E := by exact_mod_cast hp
    have hp' : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hp'] at hp2
    have hpk : (Fintype.card E : ℝ) / 2 ≤ (Fintype.card E : ℝ) - ((a - 2 : ℕ) : ℝ) := by
      rw [hp']; linarith
    have hppos : (0 : ℝ) < (Fintype.card E : ℝ) / 2 := by
      have : (3 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have e : a - 2 = (a - 3) + 1 := by omega
    have hnum : (0 : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β := by positivity
    calc ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β / ((Fintype.card E : ℝ) - ((a - 2 : ℕ) : ℝ))
        ≤ ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 3) * β / ((Fintype.card E : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum hppos hpk
      _ = ((a - 2 : ℕ) : ℝ) * 2 ^ (a - 2) * β / (Fintype.card E : ℝ) := by
          rw [e, pow_succ]; field_simp


/-- `d = 3` (`k = 1`) case of the construction of `T'` (chenye.tex L755-L757). -/
theorem core_threeE :
    ∃ C2 B : ℝ, 0 < C2 ∧ 0 < B ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E], 2 * (3 - 2) ≤ Fintype.card E →
        ∀ (G : Fin 3 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → E), IsFormOnE E Finset.univ T →
          ∃ T' : (∀ i, G i) → E, IsFormOnE E Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C2 * (arankE p E T + 1) ∧
              PRLE E (fun x => T x - T' x) r) ∧
            arankE p E T' ≤ B * (arankE p E T + 1) / (Fintype.card E : ℝ) := by
  obtain ⟨C1, hC1, hstep⟩ := stepE 3 le_rfl
  refine ⟨2 * C1, 2 * C1, by positivity, by positivity, ?_⟩
  intro p _ E _ _ _ hp G _ _ _ T hT
  obtain ⟨s', Γ', S, β, s0, hS, hh, hs, hs', hsum, hpr, hrk⟩ := hstep p E hp G T hT
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) := by
    have : 0 < Fintype.card E := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨T', hT', hpr2, har⟩ := prop_all_threeE p G S hS Γ' hh hs
    (((3 - 2 : ℕ) : ℝ) * 2 ^ (3 - 2) * β / (Fintype.card E : ℝ)) hrk
  refine ⟨T', hT', ⟨2 ^ (3 - 2) * β + s', ?_, ?_⟩, ?_⟩
  · push_cast
    norm_num at hs' ⊢
    nlinarith
  · have := PRLE_add hpr hpr2
    have e : (fun x => (T x - S x) + (S x - T' x)) = fun x => T x - T' x := by
      funext x; ring
    rwa [e] at this
  · refine har.trans ?_
    norm_num
    rw [div_le_div_iff_of_pos_right hpos]
    linarith

/-- The construction of `T'` for `d ≥ 4` (chenye.tex L758-L766). -/
theorem core_ge_fourE (a : ℕ) (ha : 4 ≤ a) :
    ∃ C2 B : ℝ, 0 < C2 ∧ 0 < B ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E], (2 * (a - 2)) ^ (2 ^ (a - 3)) ≤ Fintype.card E →
        ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → E), IsFormOnE E Finset.univ T →
          ∃ T' : (∀ i, G i) → E, IsFormOnE E Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C2 * (arankE p E T + 1) ∧
              PRLE E (fun x => T x - T' x) r) ∧
            arankE p E T' ≤ B * (arankE p E T + 1) / (Fintype.card E : ℝ) ^ ((1 : ℝ) / ((2 ^ (a - 3) : ℕ) : ℝ)) := by
  obtain ⟨C1, hC1, hstep⟩ := stepE a (by omega)
  obtain ⟨C3, hC3, hall⟩ := prop_all_ge_four_E a ha
  set k : ℝ := ((a - 2 : ℕ) : ℝ) with hk
  set K2 : ℝ := (2 : ℝ) ^ (a - 2) with hK2
  have hk1 : 1 ≤ k := by
    have : 1 ≤ a - 2 := by omega
    rw [hk]; exact_mod_cast this
  have hK2pos : 0 < K2 := by positivity
  refine ⟨K2 * (1 + C3) * C1, C3 * 2 * K2 * k * C1, by positivity, by positivity, ?_⟩
  intro p _ E _ _ _ hp G _ _ _ T hT
  have hp2 : 2 * (a - 2) ≤ Fintype.card E := by
    refine le_trans ?_ hp
    calc 2 * (a - 2) = (2 * (a - 2)) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (a - 2)) ^ (2 ^ (a - 3)) :=
        Nat.pow_le_pow_right (by omega) (Nat.one_le_two_pow)
  obtain ⟨s', Γ', S, β, s0, hS, hh, hs, hs', hsum, hpr, hrk⟩ := hstep p E hp2 G T hT
  have hppos : (0 : ℝ) < (Fintype.card E : ℝ) := by
    have : 0 < Fintype.card E := Fintype.card_pos
    exact_mod_cast this
  set D : ℕ := 2 ^ (a - 3) with hD
  have hD2 : 2 ≤ D := by
    rw [hD]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  set y : ℝ := (Fintype.card E : ℝ) ^ ((1 : ℝ) / (D : ℝ)) with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos hppos _
  have hypow : y ^ D = (Fintype.card E : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le, one_div_mul_cancel hDpos.ne',
      Real.rpow_one]
  have hy2k : 2 * k ≤ y := by
    by_contra h
    push Not at h
    have h1 : y ^ D < (2 * k) ^ D := pow_lt_pow_left₀ h hypos.le (by omega)
    have h2 : ((2 * (a - 2) : ℕ) : ℝ) ^ D ≤ Fintype.card E := by exact_mod_cast hp
    have h3 : ((2 * (a - 2) : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    rw [h3] at h2
    linarith
  set m : ℕ := ⌊y⌋₊ with hm
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le hypos.le
  have hm_lt : y < m + 1 := Nat.lt_floor_add_one y
  have hm_ge : 2 * (a - 2) ≤ m := by
    have h1 : ((2 * (a - 2) : ℕ) : ℝ) < m + 1 := by
      have : ((2 * (a - 2) : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
      rw [this]; linarith
    have h2 : 2 * (a - 2) < m + 1 := by exact_mod_cast h1
    omega
  have hm1 : (2 : ℝ) ≤ m := by
    have : 2 ≤ m := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  have hm_half : y / 2 ≤ m := by linarith
  have hm_p : (m : ℝ) ≤ (Fintype.card E : ℝ) ^ (((1 : ℝ) / 2) ^ (a - 4)) := by
    refine hm_le.trans ?_
    rw [hy]
    refine Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (Fintype.card E : ℝ) by exact_mod_cast Fintype.card_pos) ?_
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hD]
    push_cast
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (by omega)
  set t : ℝ := k * K2 * β / (Fintype.card E : ℝ) with ht
  obtain ⟨T', hT', ⟨r2, hr2, hpr2⟩, harank⟩ :=
    hall p E G S hS Γ' hh hs t (by
      intro x hx
      exact hrk x hx)
  have hharank := harank m (by omega) hm_p
  have hs'0 : (0 : ℝ) ≤ s' := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s0 := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hDm : D - 1 + 1 = D := by omega
  -- the key estimate  s'/m + m^(D-1) t ≤ (2 K2 k (s0 + β)) / y
  have h1 : (s' : ℝ) / m ≤ 2 * s' / y := by
    calc (s' : ℝ) / m ≤ s' / (y / 2) :=
          div_le_div_of_nonneg_left hs'0 (by positivity) hm_half
      _ = 2 * s' / y := by field_simp
  have h2 : (m : ℝ) ^ (D - 1) * t ≤ k * K2 * β / y := by
    have ht0 : 0 ≤ t := by positivity
    calc (m : ℝ) ^ (D - 1) * t ≤ y ^ (D - 1) * t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmpos.le hm_le _) ht0
      _ = k * K2 * β / y := by
          rw [ht, ← hypow, ← hDm, pow_succ]
          simp only [Nat.add_sub_cancel]
          have : y ^ (D - 1) ≠ 0 := by positivity
          field_simp
  have h3 : (s' : ℝ) / m + (m : ℝ) ^ (D - 1) * t ≤ 2 * K2 * k * (C1 * (arankE p E T + 1)) / y := by
    have : (s' : ℝ) / m + (m : ℝ) ^ (D - 1) * t ≤ (2 * s' + k * K2 * β) / y := by
      rw [add_div]; linarith
    refine this.trans ?_
    refine div_le_div_of_nonneg_right ?_ hypos.le
    have : 2 * (s' : ℝ) + k * K2 * β ≤ 2 * K2 * k * ((s0 : ℝ) + β) := by
      nlinarith [mul_nonneg hK2pos.le (sub_nonneg.2 hk1), mul_nonneg
        (mul_nonneg hK2pos.le (sub_nonneg.2 hk1)) hs0,
        mul_nonneg (mul_nonneg hK2pos.le (sub_nonneg.2 hk1)) hb0]
    refine this.trans ?_
    have : 0 ≤ 2 * K2 * k := by positivity
    nlinarith
  refine ⟨T', hT', ⟨2 ^ (a - 2) * β + r2, ?_, ?_⟩, ?_⟩
  · push_cast
    have : (r2 : ℝ) ≤ C3 * K2 * s0 := by
      calc (r2 : ℝ) ≤ C3 * s' := hr2
        _ ≤ C3 * (K2 * s0) := mul_le_mul_of_nonneg_left hs' hC3.le
        _ = C3 * K2 * s0 := by ring
    have h4 : (K2 * (1 + C3)) * ((s0 : ℝ) + β) ≤ K2 * (1 + C3) * (C1 * (arankE p E T + 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith [mul_nonneg hK2pos.le hb0, mul_nonneg (mul_nonneg hC3.le hK2pos.le) hs0]
  · have := PRLE_add hpr hpr2
    have e : (fun x => (T x - S x) + (S x - T' x)) = fun x => T x - T' x := by
      funext x; ring
    rwa [e] at this
  · have hfin : arankE p E T' ≤ C3 * (2 * K2 * k * (C1 * (arankE p E T + 1)) / y) :=
      hharank.trans (mul_le_mul_of_nonneg_left h3 hC3.le)
    refine hfin.trans (le_of_eq ?_)
    ring


/-- Unified form of `core_three`/`core_ge_four`: for `a ≥ 3`, `p ≥ (2(a-2))^D`, `D = 2^(a-3)`. -/
theorem coreE (a : ℕ) (ha : 3 ≤ a) :
    ∃ C2 B : ℝ, 0 < C2 ∧ 0 < B ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E], (2 * (a - 2)) ^ (2 ^ (a - 3)) ≤ Fintype.card E →
        ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
          [∀ i, Fintype (G i)] (T : (∀ i, G i) → E), IsFormOnE E Finset.univ T →
          ∃ T' : (∀ i, G i) → E, IsFormOnE E Finset.univ T' ∧
            (∃ r : ℕ, (r : ℝ) ≤ C2 * (arankE p E T + 1) ∧
              PRLE E (fun x => T x - T' x) r) ∧
            arankE p E T' ≤ B * (arankE p E T + 1) / (Fintype.card E : ℝ) ^ ((1 : ℝ) / ((2 ^ (a - 3) : ℕ) : ℝ)) := by
  rcases Nat.lt_or_ge a 4 with h | h
  · obtain rfl : a = 3 := by omega
    obtain ⟨C2, B, hC2, hB, H⟩ := core_threeE
    refine ⟨C2, B, hC2, hB, ?_⟩
    intro p _ E _ _ _ hp G _ _ _ T hT
    have := H p E (by simpa using hp) G T hT
    simpa using this
  · exact core_ge_fourE a h

/-- **Theorem `thm:partial`** (chenye.tex L220-L228), proved from `prop:fibers`,
`prop:relativeschur`, `prop:all` and `lem:bias` (i), (iv); statement verbatim that of
`RestrictedKAP.PIT.ChenYe.partial_approx`. -/
theorem partial_approxE (a : ℕ) (ha : 3 ≤ a) :
    ∃ (C : ℝ) (Q : ℕ), 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E], Q ≤ Fintype.card E → ∀ (G : Fin a → Type) [∀ i, AddCommGroup (G i)]
        [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → E),
        IsFormOnE E Finset.univ T →
          ∃ T' : (∀ i, G i) → E, IsFormOnE E Finset.univ T' ∧
            arankE p E T' ≤ arankE p E T / 2 ∧
            ∃ r : ℕ, (r : ℝ) ≤ C * arankE p E T ∧ PRLE E (fun x => T x - T' x) r := by
  obtain ⟨C2, B, hC2, hB, H⟩ := coreE a ha
  set D : ℕ := 2 ^ (a - 3) with hD
  have hD1 : 1 ≤ D := Nat.one_le_two_pow
  refine ⟨3 * C2, max (max ((2 * (a - 2)) ^ D) ((a - 1) ^ 2)) ⌈(6 * B) ^ D⌉₊,
    by positivity, ?_⟩

  intro p _ E _ _ _ hpQ G _ _ _ T hT
  have hp1 : (2 * (a - 2)) ^ D ≤ Fintype.card E :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpQ
  have hp2 : (a - 1) ^ 2 ≤ Fintype.card E :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpQ
  have hp3 : (6 * B) ^ D ≤ (Fintype.card E : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hpQ)
  by_cases h0 : ∃ x, T x ≠ 0
  · obtain ⟨T', hT', ⟨r, hr, hpr⟩, har⟩ := H p E hp1 G T hT
    have hhalf := arank_ge_halfE (p := p) a (by omega) hp2 G T hT h0
    set y : ℝ := (Fintype.card E : ℝ) ^ ((1 : ℝ) / (D : ℝ)) with hy
    have hppos : (0 : ℝ) < (Fintype.card E : ℝ) := by
      have : 0 < Fintype.card E := Fintype.card_pos
      exact_mod_cast this
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
    have hypos : 0 < y := Real.rpow_pos_of_pos hppos _
    have hypow : y ^ D = (Fintype.card E : ℝ) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hppos.le, one_div_mul_cancel hDpos.ne',
        Real.rpow_one]
    have hy6 : 6 * B ≤ y := by
      by_contra h
      push Not at h
      have h1 : y ^ D < (6 * B) ^ D := pow_lt_pow_left₀ h hypos.le (by omega)
      linarith
    refine ⟨T', hT', ?_, ⟨r, ?_, hpr⟩⟩
    · refine har.trans ?_
      have h1 : B * (arankE p E T + 1) / y ≤ (arankE p E T + 1) / 6 := by
        rw [div_le_div_iff₀ hypos (by norm_num)]
        nlinarith
      linarith
    · refine hr.trans ?_
      nlinarith
  · push Not at h0
    refine ⟨T, hT, ?_, ⟨0, ?_, (PRLE_zero_iff _).2 (by intro x; simp)⟩⟩
    · rw [arankE_zero_of p E T h0]; norm_num
    · rw [arankE_zero_of p E T h0]; simp

/-- Iteration over `E` (copy of `ChenYe.iterate`). -/
theorem iterateE (a : ℕ) (ha : 3 ≤ a) (C : ℝ) (hC : 0 < C)
    (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hq : (a - 1) ^ 2 ≤ Fintype.card E)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]
    (hQ : ∀ (T : (∀ i, G i) → E), IsFormOnE E Finset.univ T →
          ∃ T' : (∀ i, G i) → E, IsFormOnE E Finset.univ T' ∧
            arankE p E T' ≤ arankE p E T / 2 ∧
            ∃ r : ℕ, (r : ℝ) ≤ C * arankE p E T ∧ PRLE E (fun x => T x - T' x) r) :
    ∀ (k : ℕ) (T : (∀ i, G i) → E), IsFormOnE E Finset.univ T →
      arankE p E T < (2 : ℝ) ^ k / 2 →
        ∃ r : ℕ, (r : ℝ) ≤ 2 * C * arankE p E T ∧ PRLE E T r := by
  intro k
  induction k with
  | zero =>
    intro T hT h
    have h0 : ∀ x, T x = 0 := by
      by_contra hc
      push Not at hc
      have := arank_ge_halfE (p := p) a (by omega) hq G T hT hc
      norm_num at h
      linarith
    refine ⟨0, ?_, (PRLE_zero_iff T).2 h0⟩
    rw [arankE_zero_of p E T h0]; simp
  | succ k ih =>
    intro T hT h
    obtain ⟨T', hT', har, r0, hr0, hpr0⟩ := hQ T hT
    have h' : arankE p E T' < (2 : ℝ) ^ k / 2 := by
      rw [pow_succ] at h; linarith
    obtain ⟨r1, hr1, hpr1⟩ := ih T' hT' h'
    refine ⟨r0 + r1, ?_, ?_⟩
    · push_cast
      nlinarith
    · have := PRLE_add hpr0 hpr1
      have e : (fun x => (T x - T' x) + T' x) = T := by funext x; ring
      rwa [e] at this

/-- The large-field Chen-Ye theorem over arbitrary finite fields, fully proved. -/
theorem largeField_final (a : ℕ) (ha : 3 ≤ a) : LargeFieldStmt a := by
  obtain ⟨C1, Q, hC1, hQ⟩ := partial_approxE a ha
  refine ⟨2 * C1, max Q ((a - 1) ^ 2), by positivity, ?_⟩
  intro p _ E _ _ _ hlarge H _ _ _ T
  have hQE : Q ≤ Fintype.card E := le_trans (le_max_left _ _) hlarge
  have hq : (a - 1) ^ 2 ≤ Fintype.card E := le_trans (le_max_right _ _) hlarge
  have hT : IsFormOnE E Finset.univ (⇑T) :=
    ⟨fun x y hxy => by
        have : x = y := funext fun i => hxy i (Finset.mem_univ i)
        rw [this],
     fun i _ x u v => T.map_update_add x i u v,
     fun i _ x c u => by simpa [smul_eq_mul] using T.map_update_smul x i c u⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * arankE p E (⇑T) + 1) (by norm_num : (1 : ℝ) < 2)
  have hlt : arankE p E (⇑T) < (2 : ℝ) ^ k / 2 := by linarith
  obtain ⟨r, hr, hpr⟩ := iterateE a ha C1 hC1 p E hq H (fun T' hT' => hQ p E hQE H T' hT') k ⇑T hT hlt
  exact ⟨r, by linarith [hr], hpr⟩

end RestrictedKAP.PIT.ChenYe.Final
