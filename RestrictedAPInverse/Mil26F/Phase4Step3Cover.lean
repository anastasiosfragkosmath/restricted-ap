module

public import RestrictedAPInverse.Mil26E.DichotomyFinal

/-!
# [Mil26] Phase 4, `ph4step3`: iterating the dichotomy

The iterated dichotomy in `ph4step3` (arXiv:2609.33733v2/multihom2.tex L1936-L1938).

* `ph4s3_cover`: the greedy covering behind "each time at least an `Ω(1)` proportion of the remaining maps is removed":
  if every nonempty subfamily has a part of proportion `≥ 1/Λ` that is covered by one point or by the variety, then
  the family is covered by at most `Λ log |S| + 1` points (the number of rounds is `O(log m)`).
* `ph4s3_iter_poly`: iterating a polynomial bound.
* `ph4s3_points`: the output of the iteration for `m` maps multilinear on `W`: a finite set `F` of points, of size at
  most `Λ log m + 1` (`Λ` depends on `k` only), and **one** homogeneous variety `C ⊆ W` of codimension `≤ K (r+1)^B` (the
  variety of the dichotomy depends on `W` only, not on the family; this repairs the printed statement) such that every `ψ_j` is
  nonzero at a point of `F ∩ W` or vanishes on `C`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

/-- Greedy covering: if every nonempty subfamily `S` has a part `T` of proportion at least `1/Λ` that is covered either
by one point (`cov`) or by the variety (`Zc`), then every finite family is covered by at most `Λ log |S| + 1` points. -/
lemma ph4s3_cover {J P : Type} [DecidableEq J] [DecidableEq P] (Λ : ℕ) (hΛ : 1 ≤ Λ) (cov : P → J → Prop)
    (Zc : J → Prop)
    (step : ∀ S : Finset J, S.Nonempty → ∃ T ⊆ S, (S.card : ℝ) / Λ ≤ T.card ∧
      ((∃ x, ∀ j ∈ T, cov x j) ∨ ∀ j ∈ T, Zc j)) :
    ∀ S : Finset J, ∃ F : Finset P, (F.card : ℝ) ≤ (if S = ∅ then 0 else Λ * Real.log S.card + 1) ∧
      ∀ j ∈ S, (∃ x ∈ F, cov x j) ∨ Zc j := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  by_cases hS : S = ∅
  · subst hS
    exact ⟨∅, by simp, by simp⟩
  have hne : S.Nonempty := Finset.nonempty_of_ne_empty hS
  obtain ⟨T, hTS, hTcard, hT⟩ := step S hne
  have hΛpos : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hne
  have hTpos : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hTcard
  have hTne : T.Nonempty := Finset.card_pos.1 (by exact_mod_cast hTpos)
  have hS'card : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hTS
  have hTle : T.card ≤ S.card := Finset.card_le_card hTS
  obtain ⟨F', hF'card, hF'⟩ := ih (S \ T) (Finset.sdiff_ssubset hTS hTne)
  have hcover : ∀ F : Finset P, F' ⊆ F →
      (∀ j ∈ T, (∃ x ∈ F, cov x j) ∨ Zc j) → ∀ j ∈ S, (∃ x ∈ F, cov x j) ∨ Zc j := by
    intro F h2 h3 j hj
    by_cases hjT : j ∈ T
    · exact h3 j hjT
    · rcases hF' j (Finset.mem_sdiff.2 ⟨hj, hjT⟩) with ⟨x, hx, hc⟩ | hz
      · exact Or.inl ⟨x, h2 hx, hc⟩
      · exact Or.inr hz
  have hS'real : ((S \ T).card : ℝ) = S.card - T.card := by
    rw [hS'card, Nat.cast_sub hTle]
  have hbound : (if S \ T = ∅ then (0 : ℝ) else Λ * Real.log (S \ T).card + 1) + 1 ≤
      Λ * Real.log S.card + 1 := by
    by_cases hE : S \ T = ∅
    · simp only [hE, ite_true]
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hne
      have := Real.log_nonneg this
      nlinarith
    · simp only [hE, ite_false]
      have hpos' : (0 : ℝ) < (S \ T).card := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_of_ne_empty hE)
      have hratio : ((S \ T).card : ℝ) / S.card ≤ 1 - 1 / Λ := by
        rw [div_le_iff₀ hSpos, hS'real]
        have : (S.card : ℝ) / Λ ≤ T.card := hTcard
        have h2 : (S.card : ℝ) * (1 / Λ) ≤ T.card := by rw [mul_one_div]; exact this
        nlinarith
      have hlog : Real.log ((S \ T).card : ℝ) ≤ Real.log S.card - 1 / Λ := by
        have h1 : Real.log (((S \ T).card : ℝ) / S.card) ≤ ((S \ T).card : ℝ) / S.card - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hpos'.ne' hSpos.ne'] at h1
        linarith
      have : (Λ : ℝ) * Real.log ((S \ T).card : ℝ) ≤ Λ * Real.log S.card - 1 := by
        have := mul_le_mul_of_nonneg_left hlog hΛpos.le
        have e : (Λ : ℝ) * (1 / Λ) = 1 := by field_simp
        nlinarith
      linarith
  have hrhs : (if S = ∅ then (0 : ℝ) else Λ * Real.log S.card + 1) = Λ * Real.log S.card + 1 := by
    simp [hS]
  rcases hT with ⟨x, hx⟩ | hz
  · classical
    refine ⟨insert x F', ?_, ?_⟩
    · rw [hrhs]
      refine le_trans ?_ hbound
      calc ((insert x F').card : ℝ) ≤ F'.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
        _ ≤ _ := by linarith
    · refine hcover _ (Finset.subset_insert _ _) ?_
      intro j hj
      exact Or.inl ⟨x, Finset.mem_insert_self _ _, hx j hj⟩
  · refine ⟨F', ?_, ?_⟩
    · rw [hrhs]
      refine le_trans hF'card (le_trans ?_ hbound)
      linarith
    · refine hcover _ (subset_refl _) ?_
      intro j hj
      exact Or.inr (hz j hj)

/-- Iterating a polynomial bound `f r ≤ K (r+1)^B` gives a polynomial bound for `f^[n]`. -/
lemma ph4s3_iter_poly (f : ℕ → ℕ) (K B : ℕ) (hf : ∀ r, f r ≤ K * (r + 1) ^ B) (n : ℕ) :
    ∃ K' B' : ℕ, ∀ r, f^[n] r ≤ K' * (r + 1) ^ B' := by
  induction n with
  | zero => exact ⟨1, 1, fun r => by simp⟩
  | succ n ih =>
    obtain ⟨K', B', h⟩ := ih
    refine ⟨K * (K' + 1) ^ B, B' * B, fun r => ?_⟩
    rw [Function.iterate_succ_apply']
    have h1 : f^[n] r + 1 ≤ (K' + 1) * (r + 1) ^ B' := by
      have := h r
      have hp : 1 ≤ (r + 1) ^ B' := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc f (f^[n] r) ≤ K * (f^[n] r + 1) ^ B := hf _
      _ ≤ K * ((K' + 1) * (r + 1) ^ B') ^ B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = K * (K' + 1) ^ B * (r + 1) ^ (B' * B) := by rw [mul_pow, ← pow_mul]; ring

/-- The cardinality of a filter along `Finset.equivFin`. -/
lemma ph4s3_card_filter_fin {J : Type} (S : Finset J) (P : J → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin S.card => P (S.equivFin.symm i).val).card = (S.filter P).card := by
  refine Finset.card_bij (fun i _ => (S.equivFin.symm i).val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.2 ⟨(S.equivFin.symm i).2, hi⟩
  · intro i _ j _ h
    exact S.equivFin.symm.injective (Subtype.ext h)
  · intro j hj
    obtain ⟨hjS, hjP⟩ := Finset.mem_filter.1 hj
    refine ⟨S.equivFin ⟨j, hjS⟩, ?_, by simp⟩
    simp [hjP]

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

open Classical in
/-- **The iterated dichotomy in `ph4step3`** ([Mil26] L1936-L1938), with a repair of the printed text: for `m` maps multilinear on a
homogeneous variety `W` of codimension `r` there are a set `F` of at most `Λ log m + 1` points and one homogeneous
variety `C ⊆ W` of codimension at most `K (r+1)^B` such that every `ψ_j` is nonzero at a point of `F ∩ W` or vanishes
on `C`. `Λ` depends on `k` only; `K, B` on `p` and `k`; neither on `W`, `m` or the maps. -/
theorem ph4s3_points (k : ℕ) :
    ∃ Λ : ℕ, 1 ≤ Λ ∧ ∀ (p : ℕ) [Fact p.Prime], ∃ K B : ℕ,
      ∀ (ι : Type) [DecidableEq ι] [Fintype ι], Fintype.card ι = k →
      ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
        (H : Type) [AddCommGroup H] [Module (ZMod p) H] {r : ℕ} (W : MixedLinearMap p G r), W.IsHomogeneous →
        ∃ (s : ℕ) (C : MixedLinearMap p G s), s ≤ K * (r + 1) ^ B ∧ C.IsHomogeneous ∧ C.zeroSet ⊆ W.zeroSet ∧
          ∀ (m : ℕ) (ψ : Fin m → (∀ i, G i) → H), (∀ i, IsMultilinearOn W.zeroSet (ψ i)) →
            ∃ F : Finset (∀ i, G i), (F.card : ℝ) ≤ Λ * Real.log m + 1 ∧
              ∀ j, (∃ x ∈ F, x ∈ W.zeroSet ∧ ψ j x ≠ 0) ∨ ∀ x ∈ C.zeroSet, ψ j x = 0 := by
  obtain ⟨c, Cz, Az, hCz, hAz, hpoly, hmain⟩ := dichotomy_unconditional k
  set L : ℕ := ((fun ℓ => (k + 2) ^ 2 * ℓ * 2 ^ k)^[2 ^ k] 1) with hL
  have hL1 : 1 ≤ L := by
    have : ∀ n, 1 ≤ ((fun ℓ => (k + 2) ^ 2 * ℓ * 2 ^ k)^[n] 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h4 : 1 ≤ (k + 2) ^ 2 * 2 ^ k := Nat.mul_pos (by positivity) (by positivity)
        calc 1 ≤ ((fun ℓ => (k + 2) ^ 2 * ℓ * 2 ^ k)^[n] 1) := ih
          _ ≤ (k + 2) ^ 2 * ((fun ℓ => (k + 2) ^ 2 * ℓ * 2 ^ k)^[n] 1) * 2 ^ k := by nlinarith
    exact this _
  refine ⟨2 ^ (k + 1) * L, Nat.mul_pos (by positivity) hL1, ?_⟩
  intro p _
  obtain ⟨K₀, B₀, hKB⟩ := hpoly p
  have hf : ∀ r', (fun r' => r' + Rcod p c Cz Az r') r' ≤ (K₀ + 1) * (r' + 1) ^ (B₀ + 1) := by
    intro r'
    have h1 := hKB r'
    have hp : (r' + 1) ^ B₀ ≤ (r' + 1) ^ (B₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r' + 1 ≤ (r' + 1) ^ (B₀ + 1) := by
      calc r' + 1 = (r' + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    show r' + Rcod p c Cz Az r' ≤ _
    nlinarith
  obtain ⟨K, B, hKB'⟩ := ph4s3_iter_poly _ (K₀ + 1) (B₀ + 1) hf (2 ^ k)
  refine ⟨K, B, ?_⟩
  intro ι _ _ hk G _ _ _ H _ _ r W hW
  obtain ⟨s, C, hs, hCh, hCW, hdich⟩ := hmain p ι hk G H W hW
  have hs' : s ≤ K * (r + 1) ^ B := by
    refine hs.trans ?_
    rw [hk]
    exact hKB' r
  refine ⟨s, C, hs', hCh, hCW, ?_⟩
  intro m ψ hψ
  have hΛ2 : 2 ≤ 2 ^ (k + 1) * L := by
    calc 2 = 2 ^ 1 * 1 := by norm_num
      _ ≤ 2 ^ (k + 1) * L := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hL1
  have hΛ : (2 : ℝ) ≤ ((2 ^ (k + 1) * L : ℕ) : ℝ) := by exact_mod_cast hΛ2
  have hΛ1 : 1 ≤ 2 ^ (k + 1) * L := by omega
  have hstep : ∀ S : Finset (Fin m), S.Nonempty → ∃ T ⊆ S, (S.card : ℝ) / ((2 ^ (k + 1) * L : ℕ) : ℝ) ≤ T.card ∧
      ((∃ x : ∀ i, G i, ∀ j ∈ T, x ∈ W.zeroSet ∧ ψ j x ≠ 0) ∨ ∀ j ∈ T, ∀ x ∈ C.zeroSet, ψ j x = 0) := by
    intro S _
    set e := S.equivFin with he
    set ψ' : Fin S.card → (∀ i, G i) → H := fun i => ψ (e.symm i).val with hψ'
    have hψ'ml : ∀ i, IsMultilinearOn W.zeroSet (ψ' i) := fun i => hψ _
    rcases hdich S.card ψ' hψ'ml with ⟨x, hxW, hx⟩ | hB
    · refine ⟨S.filter (fun j => ψ j x ≠ 0), Finset.filter_subset _ _, ?_, Or.inl ⟨x, ?_⟩⟩
      · have := ph4s3_card_filter_fin S (fun j => ψ j x ≠ 0)
        have hx' : (S.card : ℝ) / ((2 ^ (k + 1) * L : ℕ) : ℝ) ≤ ((S.filter (fun j => ψ j x ≠ 0)).card : ℝ) := by
          rw [← this]
          simpa [hL, hk, ψ'] using hx
        exact hx'
      · intro j hj
        exact ⟨hxW, (Finset.mem_filter.1 hj).2⟩
    · refine ⟨S.filter (fun j => ∀ x ∈ C.zeroSet, ψ j x = 0), Finset.filter_subset _ _, ?_, Or.inr ?_⟩
      · have := ph4s3_card_filter_fin S (fun j => ∀ x ∈ C.zeroSet, ψ j x = 0)
        rw [← this]
        refine le_trans ?_ hB
        have : (S.card : ℝ) / ((2 ^ (k + 1) * L : ℕ) : ℝ) ≤ (S.card : ℝ) / 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hΛ
        exact this
      · intro j hj
        exact (Finset.mem_filter.1 hj).2
  obtain ⟨F, hFcard, hF⟩ := ph4s3_cover (J := Fin m) (P := ∀ i, G i) (2 ^ (k + 1) * L) hΛ1
    (fun x j => x ∈ W.zeroSet ∧ ψ j x ≠ 0) (fun j => ∀ x ∈ C.zeroSet, ψ j x = 0) hstep Finset.univ
  refine ⟨F, ?_, ?_⟩
  · refine hFcard.trans ?_
    by_cases h : (Finset.univ : Finset (Fin m)) = ∅
    · simp only [h, ite_true]
      have : (0 : ℝ) ≤ Real.log m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp
        · exact Real.log_nonneg (by exact_mod_cast h0)
      positivity
    · simp only [h, ite_false]
      simp
  · intro j
    rcases hF j (Finset.mem_univ _) with ⟨x, hxF, hx⟩ | hz
    · exact Or.inl ⟨x, hxF, hx⟩
    · exact Or.inr hz

end RestrictedAPInverse.Mil26F
