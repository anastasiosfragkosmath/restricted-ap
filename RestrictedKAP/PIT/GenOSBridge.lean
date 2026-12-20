module

public import RestrictedKAP.PIT.GenSyzBoxFinal
public import RestrictedKAP.PIT.GenWireSyz
public import RestrictedKAP.PIT.GenRIn4
public import RestrictedKAP.PIT.GenCoreR7

/-!
# `OSStmt p d` from `GenRIn.one_sided`, and `ledger_halving` from `RInputTop` and `BPStmt`

No `sorry`.

* `Gen.SyzBox.OSAt.transfer` : `OSAt p (Fin m) L C → |ι| = m → OSAt p ι L C` (relabelling).
* `Gen.SyzBox.osAt_fin` : `OSAt p (Fin m) L C` from `GenRIn.one_sided`.
* `Gen.SyzBox.osStmt_of_rinput` : `OSStmt p d` from `RInputTop p` and `Combined p q`, `2 ≤ q < d`.
* `Gen.ledger_halving_of_rinput_bp`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn
open RestrictedKAP.PIT.RanSteps.Raw

section Transfer

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {m : ℕ}

theorem pr_pull (eqv : Fin m ≃ ι) {X : (∀ i, G i) → ZMod p} {r : ℕ}
    (h : PartitionRankLE p X r) :
    PartitionRankLE p (G := fun a => ↥(tb p G (eqv a)))
      (fun y => X (upT (K := tb p G) (fun a => eqv a) y)) r := by
  obtain ⟨r', hr', I, β, γ, hI, hX⟩ := h
  have he : Function.Injective (fun a => eqv a) := eqv.injective
  refine ⟨r', hr', fun j => preT (fun a => eqv a) (I j),
    fun j y => β j (upT (K := tb p G) (fun a => eqv a) y),
    fun j y => γ j (upT (K := tb p G) (fun a => eqv a) y), fun j => ?_, fun y => hX _⟩
  obtain ⟨h1, h2, h3, h4⟩ := hI j
  have hc : (preT (fun a => eqv a) (I j))ᶜ = preT (fun a => eqv a) (I j)ᶜ := by
    ext a
    simp [preT]
  refine ⟨?_, ?_, fo_pull he h3, ?_⟩
  · obtain ⟨i, hi⟩ := h1
    exact ⟨eqv.symm i, mem_preT.2 (by simpa using hi)⟩
  · rw [hc]
    obtain ⟨i, hi⟩ := h2
    exact ⟨eqv.symm i, mem_preT.2 (by simpa using hi)⟩
  · rw [hc]
    exact fo_pull he h4

theorem compl_image_equiv (eqv : Fin m ≃ ι) (B : Finset (Fin m)) :
    (B.image (fun a => eqv a))ᶜ = (Bᶜ).image (fun a => eqv a) := by
  ext i
  obtain ⟨a, rfl⟩ := eqv.surjective i
  simp [eqv.injective.eq_iff]

end Transfer

/-- Relabelling of the slots. -/
theorem OSAt.transfer {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {L C : ℝ} (hc : Fintype.card ι = m) (h : OSAt p (Fin m) L C) : OSAt p ι L C := by
  classical
  intro G _ _ _ κ _ J g S j' X e hg hprop hsl hX hpr
  obtain ⟨eqv0⟩ := Fintype.card_eq.1 (by simpa using hc.symm : Fintype.card (Fin m) = Fintype.card ι)
  set eqv : Fin m ≃ ι := eqv0 with heqv
  have he : Function.Injective (fun a => eqv a) := eqv.injective
  have hJ : ∀ k ∈ S, ∀ i ∈ J k, ∃ a, (fun a => eqv a) a = i := fun k _ i _ => eqv.surjective i
  obtain ⟨π, hπ⟩ := exists_proj (tb p G)
  letI : ∀ a, Fintype ↥(tb p G (eqv a)) := fun a => Fintype.ofFinite _
  have hcard : ∀ k ∈ S, (preT (fun a => eqv a) (J k)).card = (J k).card := fun k _ =>
    card_preT he (fun i _ => eqv.surjective i) (Finset.Subset.refl _)
  obtain ⟨n, D, γ, Γ, hn, hb, hsum⟩ := h (fun a => ↥(tb p G (eqv a))) κ
    (fun k => preT (fun a => eqv a) (J k)) (fun k y => g k (upT (K := tb p G) (fun a => eqv a) y))
    S (eqv.symm j') (fun y => X (upT (K := tb p G) (fun a => eqv a) y)) e
    (fun k hk => fo_pull he (hg k hk))
    (fun k hk => ⟨by rw [hcard k hk]; exact (hprop k hk).1, fun hmem =>
      (hprop k hk).2 (by simpa using mem_preT.1 hmem)⟩)
    (fun A' hA' => by
      refine slope_pull he hπ hg hJ (hsl (A'.image fun a => eqv a) ?_)
      rwa [Finset.card_image_of_injective _ he])
    (by
      have := idl_pull (e := fun a => eqv a) he hX
      rwa [preT_univ (fun a => Finset.mem_univ _)] at this)
    (pr_pull eqv hpr)
  have hup : ∀ x : ∀ i, G i, upT (K := tb p G) (fun a => eqv a) (dnT π (fun a => eqv a) x) = x := by
    intro x
    funext i
    obtain ⟨a, rfl⟩ := eqv.surjective i
    exact upT_dnT he hπ x a Submodule.mem_top
  refine ⟨n, fun b => (D b).image fun a => eqv a, fun b x => γ b (dnT π (fun a => eqv a) x),
    fun b x => Γ b (dnT π (fun a => eqv a) x), hn, fun b => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hb b
    refine ⟨h1.image _, ?_, idl_push he hπ hg hJ h3, ?_⟩
    · rw [compl_image_equiv]
      exact h2.image _
    · rw [compl_image_equiv]
      exact fo_push he π h4
  · have := hsum (dnT π (fun a => eqv a) x)
    simp only [hup] at this
    exact this

/-- `OSAt p (Fin m) L C` from `GenRIn.one_sided`. -/
theorem osAt_fin {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) (hlow : LowM p m)
    {Lc Cc : ℝ} (hLc : 1 ≤ Lc) (hCc : 0 ≤ Cc)
    (hcap : ∀ q, 2 ≤ q → q ≤ m - 1 → CapI p (Fin m) q Lc Cc) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ OSAt p (Fin m) L C := by
  classical
  obtain ⟨L0, C0, hL0, hC0, h⟩ := GenRIn.one_sided (p := p) (ι := Fin m)
    (by simpa using hlow) hLc hCc (by simpa using hcap)
  refine ⟨max L0 1, max C0 1, le_max_right _ _, le_max_right _ _, ?_⟩
  intro G _ _ _ κ _ J g S j' X e hg hprop hsl hX hpr
  have hprop' : ∀ k ∈ S, (J k).Nonempty ∧ J k ≠ Finset.univ := fun k hk =>
    ⟨Finset.card_pos.1 (by have := (hprop k hk).1; omega), fun hu =>
      (hprop k hk).2 (hu ▸ Finset.mem_univ j')⟩
  have hU : UnInd J g S (tb p G) := fun i c hc _ k => hc k fun hk => by
    have := (hprop k hk.1).1
    rw [hk.2] at this
    simp at this
  obtain ⟨β, hβ, D, γ, Γ, hn, hb, hsum⟩ := h G κ J g S j' X e hg hprop' hU
    (fun A hA => (hsl A hA).anti (le_max_left _ _)) (fun k hk => (hprop k hk).2) hX hpr
  let ee := Fintype.equivFin β
  refine ⟨Fintype.card β, fun b => D (ee.symm b), fun b => γ (ee.symm b),
    fun b => Γ (ee.symm b), ?_, fun b => ?_, fun x => ?_⟩
  · calc (Fintype.card β : ℝ) ≤ C0 * e := hn
      _ ≤ max C0 1 * e := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · obtain ⟨h1, h2, h3, h4⟩ := hb (ee.symm b)
    exact ⟨h1, Finset.nonempty_iff_ne_empty.2 fun h => h2 ((Finset.compl_eq_empty_iff _).1 h), h3, h4⟩
  · rw [hsum x]
    exact (Equiv.sum_comp ee.symm (fun b => γ b x * Γ b x)).symm

/-- **`OSStmt p d`** ([R, Lemma 3.3] on fewer than `d` slots, common constants) from the
reinsertion statement and `Combined p q`, `2 ≤ q < d`. -/
theorem osStmt_of_rinput {p : ℕ} [Fact p.Prime] (hR : Gen14.RInputTop p) (d : ℕ)
    (hlow : ∀ q, 2 ≤ q → q < d → Combined p q) : OSStmt p d := by
  classical
  have hcapA := capAdjoinStmt_of_combined hlow
  obtain ⟨Lc, Cc, hLc, hCc, hcap⟩ := Gen14.capI_common p (d - 1)
    (fun q h2 hq => hcapA q h2 (by omega))
  have hLow : ∀ m, m < d → LowM p m := fun m hm ι' _ _ hlt h h2 hh =>
    Gen14.mfull_all (Gen14.rinput_of_top hR) (Fintype.card ι') ι' rfl
      (fun q h2 hq => hcapA q h2 (by omega)) h h2 hh
  have hex : ∀ m, ∃ L C : ℝ, 2 ≤ m → m < d → 1 ≤ L ∧ 1 ≤ C ∧ OSAt p (Fin m) L C := by
    intro m
    by_cases h : 2 ≤ m ∧ m < d
    · obtain ⟨L, C, hL, hC, hO⟩ := osAt_fin h.1 (hLow m h.2) hLc (by linarith)
        (fun q h2 hq => hcap (Fin m) q h2 (by omega))
      exact ⟨L, C, fun _ _ => ⟨hL, hC, hO⟩⟩
    · exact ⟨1, 1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Lm Cm hm using hex
  set L : ℝ := 1 + ∑ m ∈ Finset.range d, |Lm m| with hLdef
  set C : ℝ := 1 + ∑ m ∈ Finset.range d, |Cm m| with hCdef
  have hLle : ∀ m, m < d → Lm m ≤ L := fun m hm' => by
    calc Lm m ≤ |Lm m| := le_abs_self _
      _ ≤ ∑ m ∈ Finset.range d, |Lm m| := Finset.single_le_sum (f := fun m => |Lm m|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm')
      _ ≤ L := by rw [hLdef]; linarith
  have hCle : ∀ m, m < d → Cm m ≤ C := fun m hm' => by
    calc Cm m ≤ |Cm m| := le_abs_self _
      _ ≤ ∑ m ∈ Finset.range d, |Cm m| := Finset.single_le_sum (f := fun m => |Cm m|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm')
      _ ≤ C := by rw [hCdef]; linarith
  have hL1 : 1 ≤ L := by
    have : 0 ≤ ∑ m ∈ Finset.range d, |Lm m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hLdef]; linarith
  have hC1 : 1 ≤ C := by
    have : 0 ≤ ∑ m ∈ Finset.range d, |Cm m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hCdef]; linarith
  refine ⟨L, C, hL1, hC1, fun ι _ _ h2 hd => ?_⟩
  obtain ⟨-, -, hO⟩ := hm (Fintype.card ι) h2 hd
  refine OSAt.transfer rfl ?_
  intro G _ _ _ κ _ J g S j' X e h1 h2' h3 h4 h5
  obtain ⟨n, D, γ, Γ, hn, hb, hs⟩ := hO G κ J g S j' X e h1 h2' (fun A hA => (h3 A hA).anti (hLle _ hd))
    h4 h5
  exact ⟨n, D, γ, Γ, hn.trans (mul_le_mul_of_nonneg_right (hCle _ hd) (Nat.cast_nonneg _)), hb, hs⟩

end RestrictedKAP.PIT.Gen.SyzBox

namespace RestrictedKAP.PIT.Gen
open RestrictedKAP.PIT.RanSteps.Raw

/-- **`LedgerHalvingStmt p`** from the reinsertion statement and the bounded presentation. -/
theorem ledger_halving_of_rinput_bp (p : ℕ) [Fact p.Prime] (hR : Gen14.RInputTop p)
    (hBP : ∀ d, 5 ≤ d → d < p → (∀ q, 2 ≤ q → q < d → Combined p q) → SyzBox.BPStmt p d) :
    LedgerHalvingStmt p :=
  ledger_halving_of_rinput p hR hBP fun d _ _ hlow => SyzBox.osStmt_of_rinput hR d hlow

end RestrictedKAP.PIT.Gen
