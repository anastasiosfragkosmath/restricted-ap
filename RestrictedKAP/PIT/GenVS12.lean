module

public import RestrictedKAP.PIT.GenVS11
public import RestrictedKAP.PIT.GenCoreCommon

/-!
# [R, Theorem 5.1]: `RInputTop p` from the statement of [R, Lemma 3.5]

Reference: [R] = `thm14_reinsertion.tex`, Theorem 5.1.

* `unInd_sublist`, `slope_sublist`, `OSU.mono`.
* `rprimeTop_of_rpu` : `RPrimeTop p ι h L (2^|ι| b)` from `RPU p ι h L b` and the
  regular-sequence property (`GenRIn.reg_exists`).
* `const_fin` : the constants on `Fin d`: `RPU p (Fin d) h L' b` for `L' ≥ L`, from `LowM p d`,
  capture below `d`, and `ParamSlot` on the slot types of cardinality `d`.
* `rinputTop_of_paramSlot` : **`RInputTop p`** from [R, Lemma 3.5] in the shape
  `GenRIn.ParamSlot` on the slot types of the cardinality of `ι`.
* `rinputTop_of_paramSlot'` : the same from [R, Lemma 3.5] on `ι` itself and the invariance of
  `MFull` under relabelling of the slots (`MFullRelabel p`).

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Sublist

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
  {κ : Type} [Fintype κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

theorem unInd_sublist {S S' : Finset κ} (hS : S' ⊆ S) {Y : Bx p G} (hU : UnInd J g S Y) :
    UnInd J g S' Y := by
  classical
  intro i c hc h0
  have hc0 : ∀ k, k ∉ S' → c k = 0 := fun k hk => hc k fun h' => hk h'.1
  refine hU i c (fun k hk => ?_) (fun x hx => ?_)
  · by_cases hk' : k ∈ S'
    · exact hc k fun h' => hk ⟨hS h'.1, h'.2⟩
    · exact hc0 k hk'
  · exact Eq.trans (Finset.sum_subset hS fun k _ hk' => by rw [hc0 k hk', zero_mul]).symm
      (h0 x hx)

theorem slope_sublist {S S' : Finset κ} (hS : S' ⊆ S) {A : Finset ι} {U : Bx p G} {L : ℝ}
    (h : Slope J g S A U L) : Slope J g S' A U L := by
  classical
  intro W hW hpos
  obtain ⟨c, hc, hr⟩ := h W (fun c hc k hk => hW c hc k fun h' => hk ⟨hS h'.1, h'.2⟩) hpos
  refine ⟨c, hc, fun r hrel => hr r ?_⟩
  obtain ⟨β, ε, hβ, hε, he⟩ := hrel
  refine ⟨β, ε, idl_mono (fun k hk _ => ?_) (fun _ => le_rfl) hβ, hε, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨hS h1, h2⟩
  · rw [← he x hx]
    exact (Finset.sum_subset hS fun k _ hk' => by
      rw [hW c hc k (fun h' => hk' h'.1), zero_mul]).symm

end Sublist

theorem OSU.mono {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {L L' C C' : ℝ} (h : OSU p ι L C) (hL : L ≤ L') (hC : C ≤ C') : OSU p ι L' C' := by
  intro G _ _ _ κ _ _ J g S j' X e hg hprop hU hsl hj hX hpr
  obtain ⟨β, hβ, D, γ, Γ, hn, hb, hs⟩ := h G κ J g S j' X e hg hprop hU
    (fun A hA => (hsl A hA).anti hL) hj hX hpr
  exact ⟨β, hβ, D, γ, Γ, hn.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)), hb, hs⟩

/-- `RPrimeTop` from the uniform form and the regular-sequence property. -/
theorem rprimeTop_of_rpu {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    {L Lreg b : ℝ} (hb : 0 ≤ b) (hL : Lreg ≤ L)
    (hreg : ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (κ : Type) [Fintype κ] [DecidableEq κ] (J : κ → Finset ι)
      (g : κ → (∀ i, G i) → ZMod p) (S : Finset κ) (j : ι),
      (∀ k ∈ S, IsFormOn p (J k) (g k)) → (∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ) →
      UnInd J g S (tb p G) → (∀ A, 2 ≤ A.card → Slope J g S A (tb p G) Lreg) →
      (∀ k ∈ S, j ∈ J k → (J k).card < h) →
      ∀ T, T ⊆ S → T.Nonempty → ∃ k ∈ T, Reg J g T k)
    (hR : RPU p ι h L b) : RPrimeTop p ι h L ((2 : ℝ) ^ Fintype.card ι * b) := by
  classical
  intro G _ _ _ κ _ J g S j Os Bq P θ _ A γ Γ hg hprop hU hsl hdeg hOs hBq hP hγ hrel
  have hsub : S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)) ⊆ S := Finset.filter_subset _ _
  have hreg' := hreg G κ J g (S.filter fun k => ¬ (j ∈ J k ∧ (J k).card = h)) j
    (fun k hk => hg k (hsub hk)) (fun k hk => hprop k (hsub hk)) (unInd_sublist hsub hU)
    (fun A hA => (slope_sublist hsub (hsl A hA)).anti hL) (fun k hk hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      have := hdeg k h1 hj
      by_contra hcon
      exact h2 ⟨hj, by omega⟩)
  have key := hR G κ J g S j Os Bq P θ A γ Γ hg hprop hU hsl hdeg hOs hBq hP hγ hrel hreg'
  choose! r hr ht using key
  have hθ : 0 ≤ b * (Fintype.card θ : ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
  refine ⟨fun I => if j ∈ I ∧ I.card = h then r I else 0, fun I hj hc => ?_, ?_⟩
  · beta_reduce
    rw [if_pos (And.intro hj hc)]
    exact ht I hj hc
  · have hle : ∀ I : Finset ι, (((if j ∈ I ∧ I.card = h then r I else 0 : ℕ)) : ℝ) ≤
        b * Fintype.card θ := by
      intro I
      split_ifs with hI
      · exact hr I hI.1 hI.2
      · simpa using hθ
    rw [Nat.cast_sum]
    calc ∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J,
          (((if j ∈ I ∧ I.card = h then r I else 0 : ℕ)) : ℝ)
        ≤ ∑ I ∈ (S.filter fun k => j ∈ J k ∧ (J k).card = h).image J,
          b * (Fintype.card θ : ℝ) := Finset.sum_le_sum fun I _ => hle I
      _ = (((S.filter fun k => j ∈ J k ∧ (J k).card = h).image J).card : ℝ) *
          (b * Fintype.card θ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ Fintype.card ι * (b * Fintype.card θ) := by
          refine mul_le_mul_of_nonneg_right ?_ hθ
          have := Finset.card_le_univ ((S.filter fun k => j ∈ J k ∧ (J k).card = h).image J)
          rw [Fintype.card_finset] at this
          exact_mod_cast this
      _ = (2 : ℝ) ^ Fintype.card ι * b * Fintype.card θ := by ring

theorem lowM_mono {p : ℕ} [Fact p.Prime] {d d' : ℕ} (hd : d' ≤ d) (h : LowM p d) : LowM p d' :=
  fun ι' _ _ hc h' h2 hh => h ι' (lt_of_lt_of_le hc hd) h' h2 hh

theorem card_ES_le {d : ℕ} {Q : Finset (Finset (Fin d))} (hpat : IsPat Q)
    (hne : ∀ A ∈ Q, A.Nonempty) :
    Fintype.card (ES Q (rest Q)) = Q.card + (rest Q).card ∧ Q.card + (rest Q).card ≤ d := by
  classical
  have h5 : Fintype.card (ES Q (rest Q)) = Q.card + (rest Q).card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have h3 : (rest Q).card = d - (Q.biUnion id).card := by
    unfold rest
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
  have h4 : (Q.biUnion id).card ≤ d := by
    have := Finset.card_le_univ (Q.biUnion id)
    rwa [Fintype.card_fin] at this
  have h6 : (Q.biUnion id).card = ∑ A ∈ Q, A.card :=
    Finset.card_biUnion fun A hA B hB hAB => hpat hA hB hAB
  have h7 : Q.card ≤ ∑ A ∈ Q, A.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun A hA => Finset.card_pos.2 (hne A hA)
  exact ⟨h5, by omega⟩

/-- **The constants on `Fin d`.** -/
theorem const_fin {p : ℕ} [Fact p.Prime] {d h : ℕ} (h2 : 2 ≤ h) (hlow : LowM p d)
    (hcap : ∀ q, 2 ≤ q → q < d → CapAdjoin.CapAdjoinStmt p q)
    (hPSd : ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'], Fintype.card ι' = d →
      ∃ L C : ℝ, 0 ≤ C ∧ ParamSlot p ι' h L C) :
    ∃ L b : ℝ, 0 ≤ L ∧ 0 ≤ b ∧ ∀ L', L ≤ L' → RPU p (Fin d) h L' b := by
  classical
  obtain ⟨Lc, Cc, hLc, hCc, hcapI⟩ := capI_common p (d - 1) (fun q h2 hq => hcap q h2 (by omega))
  have hOSex : ∀ Q : Finset (Finset (Fin d)), ∃ L C : ℝ, 0 ≤ C ∧
      (IsPat Q → (∀ A ∈ Q, A.Nonempty) → OSU p (ES Q (rest Q)) L C) := by
    intro Q
    by_cases hQ : IsPat Q ∧ ∀ A ∈ Q, A.Nonempty
    · have hc := card_ES_le hQ.1 hQ.2
      obtain ⟨L, C, hL, hC, hos⟩ := one_sided (p := p) (ι := ES Q (rest Q))
        (lowM_mono (by omega) hlow) hLc (by linarith)
        (fun q h2 hq => hcapI _ q h2 (by omega))
      exact ⟨L, C, hC, fun _ _ => hos⟩
    · exact ⟨0, 0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hQ⟩
  have hPSex : ∀ Q : Finset (Finset (Fin d)), ∃ L C : ℝ, 0 ≤ C ∧
      (IsPat Q → Q.Nonempty → (∀ A ∈ Q, A.Nonempty) →
        (∃ I : Finset (Fin d), I.card = h ∧ I ⊆ rest Q) →
        ParamSlot p (ES Q (rest Q)) h L C) := by
    intro Q
    by_cases hQ : IsPat Q ∧ Q.Nonempty ∧ (∀ A ∈ Q, A.Nonempty) ∧
        ∃ I : Finset (Fin d), I.card = h ∧ I ⊆ rest Q
    · obtain ⟨hpat, hne, hA, I, hI, hIsub⟩ := hQ
      have hc := card_ES_le hpat hA
      by_cases hlt : Fintype.card (ES Q (rest Q)) < d
      · have hh : h < Fintype.card (ES Q (rest Q)) := by
          rw [hc.1]
          have := Finset.card_le_card hIsub
          have := hne.card_pos
          omega
        obtain ⟨C, ϑ, hC, hϑ, hM⟩ := hlow (ES Q (rest Q)) hlt h h2 hh
        exact ⟨ϑ, C, hC, fun _ _ _ _ => paramSlot_of_mfull hM⟩
      · obtain ⟨L, C, hC, hps⟩ := hPSd (ES Q (rest Q)) (by omega)
        exact ⟨L, C, hC, fun _ _ _ _ => hps⟩
    · exact ⟨0, 0, le_rfl, fun a b c e => absurd ⟨a, b, c, e⟩ hQ⟩
  choose LO CO hCO hOS using hOSex
  choose LP CP hCP hPS using hPSex
  set L : ℝ := ∑ Q, |LO Q| + ∑ Q, |LP Q| with hLdef
  set COS : ℝ := ∑ Q, CO Q with hCOSdef
  set CM : ℝ := ∑ Q, CP Q with hCMdef
  have hLO0 : 0 ≤ ∑ Q, |LO Q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLP0 : 0 ≤ ∑ Q, |LP Q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCOS : 0 ≤ COS := Finset.sum_nonneg fun Q _ => hCO Q
  have hCM : 0 ≤ CM := Finset.sum_nonneg fun Q _ => hCP Q
  have hLOle : ∀ Q, LO Q ≤ L := fun Q =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun Q => |LO Q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ Q)).trans (by linarith))
  have hLPle : ∀ Q, LP Q ≤ L := fun Q =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun Q => |LP Q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ Q)).trans (by linarith))
  have hCOle : ∀ Q, CO Q ≤ COS := fun Q =>
    Finset.single_le_sum (f := CO) (fun Q _ => hCO Q) (Finset.mem_univ Q)
  have hCPle : ∀ Q, CP Q ≤ CM := fun Q =>
    Finset.single_le_sum (f := CP) (fun Q _ => hCP Q) (Finset.mem_univ Q)
  have hcc : 0 ≤ COS * (1 + CM) := mul_nonneg hCOS (by linarith)
  refine ⟨L, _, by linarith, ?_, fun L' hL' => rpu_fin (L := L') hCM hCOS
    (fun Q a b c e => ParamSlot.mono (hPS Q a b c e) ((hLPle Q).trans hL') (hCPle Q))
    (fun Q a b c => OSU.mono (hOS Q a c) ((hLOle Q).trans hL') (hCOle Q))⟩
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (by linarith))) (pow_nonneg (by
      have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hcc
      linarith) d)

/-- **`RInputTop p`** ([R, Theorem 5.1] on the whole spaces) from [R, Lemma 3.5] in the shape
`GenRIn.ParamSlot`, on the slot types of the cardinality of `ι`. -/
theorem rinputTop_of_paramSlot {p : ℕ} [Fact p.Prime]
    (H : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 4 ≤ Fintype.card ι →
      (∀ q, 2 ≤ q → q < Fintype.card ι → CapAdjoin.CapAdjoinStmt p q) →
      LowM p (Fintype.card ι) → ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 →
      (∀ h', 2 ≤ h' → h' < h → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h' C ϑ) →
      ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'], Fintype.card ι' = Fintype.card ι →
        ∃ L C : ℝ, 0 ≤ C ∧ ParamSlot p ι' h L C) :
    RInputTop p := by
  intro ι _ _ hd hcap hlow h h2 hh hM
  obtain ⟨Lreg, hLreg0, hreg⟩ := reg_exists hlow h hM
  obtain ⟨L, b, hL, hb, hR⟩ := const_fin (d := Fintype.card ι) h2 hlow hcap
    (H ι hd hcap hlow h h2 hh hM)
  exact ⟨max L Lreg, (2 : ℝ) ^ Fintype.card ι * b, mul_nonneg (by positivity) hb,
    rprimeTop_of_rpu hb (le_max_right _ _) hreg ((hR _ (le_max_left _ _)).transfer rfl)⟩

/-- Invariance of `MFull` under relabelling of the slots. Not proved here. -/
def MFullRelabel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'],
    Fintype.card ι' = Fintype.card ι → ∀ (h : ℕ) (C ϑ : ℝ), MFull p ι h C ϑ → MFull p ι' h C ϑ

/-- **`RInputTop p`** from [R, Lemma 3.5] on `ι` itself and `MFullRelabel p`. -/
theorem rinputTop_of_paramSlot' {p : ℕ} [Fact p.Prime] (hrel : MFullRelabel p)
    (H : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 4 ≤ Fintype.card ι →
      (∀ q, 2 ≤ q → q < Fintype.card ι → CapAdjoin.CapAdjoinStmt p q) →
      LowM p (Fintype.card ι) → ∀ h, 2 ≤ h → h ≤ Fintype.card ι - 2 →
      (∀ h', 2 ≤ h' → h' < h → ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ MFull p ι h' C ϑ) →
      ∃ L C : ℝ, 0 ≤ C ∧ ParamSlot p ι h L C) :
    RInputTop p := by
  refine rinputTop_of_paramSlot fun ι _ _ hd hcap hlow h h2 hh hM ι' _ _ hc => ?_
  refine H ι' (hc ▸ hd) (fun q h2 hq => hcap q h2 (hc ▸ hq)) (hc ▸ hlow) h h2 (hc ▸ hh)
    fun h' h2' hh' => ?_
  obtain ⟨C, ϑ, hC, hϑ, hM'⟩ := hM h' h2' hh'
  exact ⟨C, ϑ, hC, hϑ, hrel ι ι' hc h' C ϑ hM'⟩

end RestrictedKAP.PIT.Gen.SyzBox
