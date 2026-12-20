module

public import RestrictedKAP.PIT.RanThree2Out

/-!
# The halving at arity three: `MeanStmt p` for `p ≥ 3`

This file assembles the proof of `RanSteps.Three.MeanStmt p` (the mean form of the raw halving at
arity three, see `RanThree.lean`), hence of `Raw.RawStmt p 3` and `Raw.Combined p 3`.

* `RanThree2Core`, `RanThree2Stage`, `RanThree2One`, `RanThree2Reg`, `RanThree2Abs`: the proof in
  the dual language ("vanishing on boxes"), ending with `abs_core`;
* `RanThree2Bridge`, `RanThree2In`, `RanThree2Slope`, `RanThree2Tab`, `RanThree2Out`: translation
  between `IsFormOn`/`RelRankLE`/`HasSlope` and the dual language;
* here: the transcript encoding and the constants.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Three
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
  RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw

/-- The index type of the transcript: three training tuples and anchors of stage 1, then the
training tuple and the anchor of each of the two shift stages. -/
abbrev TIdx (n : ℕ) : Type := (Fin 3 × Fin n) ⊕ (Fin 3 ⊕ (Fin n ⊕ (Unit ⊕ (Fin n ⊕ Unit))))

open Classical in
/-- **The mean form of the raw halving at arity three.** -/
theorem meanStmt (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : MeanStmt p := by
  set β : ℝ := 1 / 3060 with hβ
  set nn : ℕ := ⌈1 / β⌉₊ + 1 with hnn
  set X : ℝ := 5832 + 72 * ((nn : ℝ) + 2) with hX
  have hXpos : 0 < X := by positivity
  set Ls : ℝ := 12 * X with hLs
  set L₀ : ℝ := 18 * Ls + 31754 with hL₀
  set N : ℕ := Fintype.card (TIdx nn) with hN
  set C₁ : ℝ := 6 * (nn : ℝ) + 36 * ((nn : ℝ) + 2) + 54 * Ls with hC₁
  have hC₁pos : 0 ≤ C₁ := by positivity
  refine ⟨L₀, C₁ + 3 + N, N, by positivity, by linarith, ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  obtain ⟨hP, hU, hsl⟩ := hs
  set R₀ : ℕ := ⌊ρ⌋₊ with hR₀
  have hRρ : (R₀ : ℝ) ≤ ρ := Nat.floor_le hρ
  obtain ⟨𝔗, h𝔗⟩ := exists_tab1 hP T R₀
  have hslope := slope_bridge hP hsl
  have hF : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  obtain ⟨dec, hdec⟩ := abs_core hF hT.1
    (fun a i x => lin_of_form (hT.2 a) (Finset.mem_univ i) x) (β := β) (Ls := Ls) (L₀ := L₀)
    (by positivity) (by linarith) (by linarith) hslope 𝔗 nn rfl
  let eI : TIdx nn ≃ Fin N := Fintype.equivFin (TIdx nn)
  obtain ⟨out, hout⟩ : ∃ out : (Fin N → Λ) × Fin N → FinOut 𝔗, ∀ t, out t =
      dec (fun s k => t.1 (eI (Sum.inl (s, k)))) (fun s => t.1 (eI (Sum.inr (Sum.inl s))))
        (fun k => t.1 (eI (Sum.inr (Sum.inr (Sum.inl k)))))
        (t.1 (eI (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
        (fun k => t.1 (eI (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
        (t.1 (eI (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) := ⟨_, fun t => rfl⟩
  choose n Jn φn hn hPn hrel using fun t => out_list hP hT.2 𝔗 (out t)
  refine ⟨n, Jn, φn, fun K hK => ?_⟩
  obtain ⟨t1, a1, t2, a2, t3, a3, -, -, -, -, -, -, hgood, hcd, hmean⟩ :=
    hdec K (fun h hh => (h𝔗 h).2 (hK h hh))
  have ht : out (fun i => (Sum.elim (fun q : Fin 3 × Fin nn => t1 q.1 q.2) (Sum.elim a1
      (Sum.elim t2 (Sum.elim (fun _ : Unit => a2) (Sum.elim t3 (fun _ : Unit => a3))))))
        (eI.symm i), eI (Sum.inr (Sum.inl 0))) = dec t1 a1 t2 a2 t3 a3 := by
    rw [hout]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  generalize ((fun i => (Sum.elim (fun q : Fin 3 × Fin nn => t1 q.1 q.2) (Sum.elim a1
      (Sum.elim t2 (Sum.elim (fun _ : Unit => a2) (Sum.elim t3 (fun _ : Unit => a3))))))
        (eI.symm i), eI (Sum.inr (Sum.inl 0))) : (Fin N → Λ) × Fin N) = t at ht
  have hn' := hn t
  rw [ht] at hn'
  refine ⟨t, ?_, hPn t, fun h => cd (out t).Yf ((out t).N h), fun h hh =>
    hrel t h (by rw [ht]; exact hgood h hh), ?_⟩
  · rw [hn']
    push_cast
    have h1 : C₁ * (R₀ : ℝ) ≤ C₁ * ρ := mul_le_mul_of_nonneg_left hRρ hC₁pos
    have h2 : (0 : ℝ) ≤ (N : ℝ) * ρ := by positivity
    linarith
  · rw [ht]
    refine hmean.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e1 : 255 * β = 1 / 12 := by rw [hβ]; norm_num
    have e2 : 2646 / (L₀ - 2) ≤ 1 / 12 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e3 : (5832 + 72 * ((nn : ℝ) + 2)) / Ls = 1 / 12 := by
      rw [hLs, ← hX]
      field_simp
    rw [e1, e3]
    have h3 : (1 / 12 + 2646 / (L₀ - 2) + 1 / 12) * (R₀ : ℝ) ≤ 1 / 4 * (R₀ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith

/-- The raw halving statement at arity three. -/
theorem rawStmt_three (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : RawStmt p 3 :=
  rawStmt_three_of_mean (meanStmt p hp)

/-- `Ran_3` and the ledger-form relative capture at arity three. -/
theorem combined_three (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : Combined p 3 :=
  combined_three_of_mean p hp (meanStmt p hp)

end RestrictedKAP.PIT.RanSteps.Three

