module

public import RestrictedKAP.PIT.AffineFitSteps

@[expose] public noncomputable section


open scoped BigOperators ENNReal
open Classical

namespace RestrictedKAP.PIT.AffineSteps.Tail

/-- Discrete layer cake. -/
theorem le_sum_indicator (L : ℝ) (N : ℕ) (h0 : 0 ≤ L) (hN : L ≤ N) :
    L ≤ ∑ k ∈ Finset.range N, if (k : ℝ) < L then (1 : ℝ) else 0 := by
  have h1 : ⌈L⌉₊ ≤ N := Nat.ceil_le.2 hN
  calc L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
    _ = ∑ k ∈ Finset.range ⌈L⌉₊, if (k : ℝ) < L then (1 : ℝ) else 0 := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
        · simp
        · intro k hk
          rw [if_pos]
          exact Nat.lt_ceil.1 (Finset.mem_range.1 hk)
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h1)
        intro k _ _
        split_ifs <;> norm_num

theorem geom_tail (p : ℕ) (hp : 2 ≤ p) (M : ℕ) (hM : 1 ≤ M) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ∑ k ∈ Finset.range N, min 1 (4 * (p : ℝ) ^ (c - (k : ℝ) / M)) ≤ M * (c + 2) + 1 + 2 * M := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set ρ : ℝ := (p : ℝ) ^ (-(1 / (M : ℝ))) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hp0 _
  have hρ1 : ρ < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg hp1
    have : 0 < 1 / (M : ℝ) := by positivity
    linarith
  have hρM : ρ ^ M = 1 / p := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    have : -(1 / (M : ℝ)) * M = -1 := by field_simp
    rw [this, Real.rpow_neg_one]; simp
  have hbern : (1 : ℝ) / (2 * M) ≤ 1 - ρ := by
    have h := one_add_mul_le_pow (a := ρ - 1) (by linarith) M
    have hp2 : (1 : ℝ) / p ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast hp
    have : 1 + (M : ℝ) * (ρ - 1) ≤ 1 / 2 := by
      calc _ ≤ (1 + (ρ - 1)) ^ M := h
        _ = 1 / p := by rw [add_sub_cancel]; exact hρM
        _ ≤ _ := hp2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hrp : ∀ k : ℕ, (p : ℝ) ^ (c - (k : ℝ) / M) = (p : ℝ) ^ c * ρ ^ k := by
    intro k
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
    congr 1; ring
  set m : ℕ := ⌈(M : ℝ) * (c + 2)⌉₊ with hm
  have hmle : (m : ℝ) ≤ M * (c + 2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hmge : (M : ℝ) * (c + 2) ≤ m := Nat.le_ceil _
  have hkey : 4 * ((p : ℝ) ^ c * ρ ^ m) ≤ 1 := by
    rw [← hrp]
    have h1 : (p : ℝ) ^ (c - (m : ℝ) / M) ≤ (p : ℝ) ^ (-2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1.le
      have : (M : ℝ) * (c + 2) / M ≤ m / M := div_le_div_of_nonneg_right hmge hM0.le
      rw [mul_div_cancel_left₀ _ hM0.ne'] at this
      linarith
    have h2 : (p : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hp0.le]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
      have : (4 : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  set g : ℕ → ℝ := fun k => if k < m then 1 else 4 * ((p : ℝ) ^ c * ρ ^ k) with hg
  have hfg : ∀ k : ℕ, min 1 (4 * (p : ℝ) ^ (c - (k : ℝ) / M)) ≤ g k := by
    intro k
    by_cases hk : k < m
    · simp only [hg, if_pos hk]; exact min_le_left _ _
    · simp only [hg, if_neg hk]
      refine (min_le_right _ _).trans ?_
      rw [hrp, ← mul_assoc]
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k; simp only [hg]; split_ifs
    · norm_num
    · positivity
  calc ∑ k ∈ Finset.range N, min 1 (4 * (p : ℝ) ^ (c - (k : ℝ) / M))
      ≤ ∑ k ∈ Finset.range N, g k := Finset.sum_le_sum fun k _ => hfg k
    _ ≤ ∑ k ∈ Finset.range (m + N), g k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_range] at *; omega
        · intro k _ _; exact hg0 k
    _ = ∑ k ∈ Finset.range m, g k + ∑ j ∈ Finset.range N, g (m + j) := Finset.sum_range_add _ _ _
    _ ≤ m + ∑ j ∈ Finset.range N, ρ ^ j := by
        gcongr with j hj
        · refine le_of_eq ?_
          calc ∑ k ∈ Finset.range m, g k = ∑ k ∈ Finset.range m, (1 : ℝ) := by
                apply Finset.sum_congr rfl
                intro k hk; simp only [hg]; rw [if_pos (Finset.mem_range.1 hk)]
            _ = m := by simp
        · simp only [hg]
          rw [if_neg (by omega), pow_add]
          calc 4 * ((p : ℝ) ^ c * (ρ ^ m * ρ ^ j)) = (4 * ((p : ℝ) ^ c * ρ ^ m)) * ρ ^ j := by ring
            _ ≤ 1 * ρ ^ j := by gcongr
            _ = _ := one_mul _
    _ ≤ m + 1 / (1 - ρ) := by
        gcongr
        rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq (ρ ^ N - 1), neg_sub, neg_sub]
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : 0 ≤ ρ ^ N := by positivity
        linarith
    _ ≤ M * (c + 2) + 1 + 2 * M := by
        have : 1 / (1 - ρ) ≤ 2 * M := by
          rw [div_le_iff₀ (by linarith)]
          rw [div_le_iff₀ (by positivity)] at hbern
          linarith
        linarith

/-- Number of heavy labels. -/
theorem heavy_labels_card {Q Lb : Type} (Qv : Finset Q) (lab : Q → Lb) (N P t : ℝ) (hP : 1 < P)
    (hN : 0 < N) (hQ : (Qv.card : ℝ) ≤ N) :
    ((((Qv.image lab).filter fun A => P ^ (-t) * N ≤ ((Qv.filter fun q => lab q = A).card : ℝ)).card : ℕ) : ℝ)
      ≤ P ^ t := by
  set Hv := (Qv.image lab).filter fun A => P ^ (-t) * N ≤ ((Qv.filter fun q => lab q = A).card : ℝ) with hHv
  have hP0 : 0 < P := by linarith
  have h1 : ((Qv.filter fun q => lab q ∈ Hv).card : ℕ) = ∑ A ∈ Hv, (Qv.filter fun q => lab q = A).card := by
    refine (Finset.card_eq_sum_card_fiberwise (f := lab) (t := Hv)
      (fun x hx => (Finset.mem_filter.1 hx).2)).trans ?_
    apply Finset.sum_congr rfl
    intro A hA
    congr 1
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hA⟩, h2⟩
  have h2 : (Hv.card : ℝ) * (P ^ (-t) * N) ≤ N := by
    calc (Hv.card : ℝ) * (P ^ (-t) * N) = ∑ A ∈ Hv, P ^ (-t) * N := by simp [mul_comm]
      _ ≤ ∑ A ∈ Hv, ((Qv.filter fun q => lab q = A).card : ℝ) :=
          Finset.sum_le_sum fun A hA => (Finset.mem_filter.1 hA).2
      _ = ((Qv.filter fun q => lab q ∈ Hv).card : ℝ) := by rw [h1]; push_cast; rfl
      _ ≤ Qv.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ N := hQ
  have h3 : P ^ (-t) * P ^ t = 1 := by
    rw [← Real.rpow_add hP0]; simp
  have h4 : 0 < P ^ (-t) := Real.rpow_pos_of_pos hP0 _
  have : (Hv.card : ℝ) * P ^ (-t) ≤ 1 := by
    have : ((Hv.card : ℝ) * P ^ (-t)) * N ≤ 1 * N := by nlinarith
    exact le_of_mul_le_mul_right this hN
  calc (Hv.card : ℝ) = (Hv.card : ℝ) * P ^ (-t) * P ^ t := by rw [mul_assoc, h3, mul_one]
    _ ≤ 1 * P ^ t := by gcongr
    _ = _ := one_mul _

theorem bad_card {Q Lb Xv : Type} (E : Finset Q) (Qv : Xv → Finset Q) (hQ : ∀ v, Qv v ⊆ E)
    (lab : Xv → Q → Lb) (P : ℝ) (hP : 1 < P) (B Cc : ℝ) (hCc : 0 < Cc)
    (hcell : ∀ v, ∀ t : ℝ, 0 ≤ t →
      (((Qv v).filter fun q => (((Qv v).filter fun q' => lab v q' = lab v q).card : ℝ) <
          P ^ (-t) * E.card).card : ℝ) ≤ P ^ (Cc * B - t / Cc) * E.card)
    (hE : 0 < E.card) (m : ℕ) (y : Fin m → Xv) (z t : ℝ) (ht : 0 ≤ t) :
    ((E.filter fun q => (∀ s, q ∈ Qv (y s)) ∧
        (((E.filter fun q' => ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q).card : ℝ) <
          P ^ (-z) * E.card)).card : ℝ)
      ≤ (m * P ^ (Cc * B - t / Cc) + P ^ ((m : ℝ) * t - z)) * E.card := by
  have hP0 : 0 < P := by linarith
  have hN : (0 : ℝ) < E.card := by exact_mod_cast hE
  set Light := E.filter fun q => ∃ s, q ∈ Qv (y s) ∧
      (((Qv (y s)).filter fun q' => lab (y s) q' = lab (y s) q).card : ℝ) < P ^ (-t) * E.card
    with hLight
  set HB := E.filter fun q => (∀ s, q ∈ Qv (y s) ∧
      P ^ (-t) * E.card ≤ (((Qv (y s)).filter fun q' => lab (y s) q' = lab (y s) q).card : ℝ)) ∧
      (((E.filter fun q' => ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q).card : ℝ) <
          P ^ (-z) * E.card) with hHB
  have hsub : (E.filter fun q => (∀ s, q ∈ Qv (y s)) ∧
        (((E.filter fun q' => ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q).card : ℝ) <
          P ^ (-z) * E.card)) ⊆ Light ∪ HB := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqE, hadm, hI⟩ := hq
    by_cases hl : ∃ s, (((Qv (y s)).filter fun q' => lab (y s) q' = lab (y s) q).card : ℝ) <
        P ^ (-t) * E.card
    · obtain ⟨s, hs⟩ := hl
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hqE, s, hadm s, hs⟩)
    · push_neg at hl
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqE, fun s => ⟨hadm s, hl s⟩, hI⟩)
  -- light part
  have hLight_le : (Light.card : ℝ) ≤ m * (P ^ (Cc * B - t / Cc) * E.card) := by
    have hsub2 : Light ⊆ Finset.univ.biUnion (fun s : Fin m =>
        (Qv (y s)).filter fun q => (((Qv (y s)).filter fun q' => lab (y s) q' = lab (y s) q).card : ℝ) <
          P ^ (-t) * E.card) := by
      intro q hq
      obtain ⟨_, s, hs1, hs2⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Finset.mem_filter.2 ⟨hs1, hs2⟩⟩
    calc (Light.card : ℝ) ≤ ((Finset.univ.biUnion (fun s : Fin m =>
        (Qv (y s)).filter fun q => (((Qv (y s)).filter fun q' => lab (y s) q' = lab (y s) q).card : ℝ) <
          P ^ (-t) * E.card)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub2
      _ ≤ ∑ s : Fin m, (((Qv (y s)).filter fun q => (((Qv (y s)).filter fun q' => lab (y s) q' = lab (y s) q).card : ℝ) <
          P ^ (-t) * E.card).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ s : Fin m, P ^ (Cc * B - t / Cc) * E.card :=
          Finset.sum_le_sum fun s _ => hcell (y s) t ht
      _ = m * (P ^ (Cc * B - t / Cc) * E.card) := by simp
  -- heavy part
  have hHB_le : (HB.card : ℝ) ≤ P ^ ((m : ℝ) * t - z) * E.card := by
    set Hv : Fin m → Finset Lb := fun s => ((Qv (y s)).image (lab (y s))).filter
      fun A => P ^ (-t) * E.card ≤ (((Qv (y s)).filter fun q => lab (y s) q = A).card : ℝ) with hHv
    set Patt := Fintype.piFinset Hv with hPatt
    have hmaps : ∀ q ∈ HB, (fun s => lab (y s) q) ∈ Patt := by
      intro q hq
      obtain ⟨_, h1, _⟩ := Finset.mem_filter.1 hq
      rw [hPatt, Fintype.mem_piFinset]
      intro s
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨q, (h1 s).1, rfl⟩, (h1 s).2⟩
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    have hfib : ∀ π ∈ Patt, ((HB.filter fun q => (fun s => lab (y s) q) = π).card : ℝ) ≤
        P ^ (-z) * E.card := by
      intro π _
      by_cases hne : (HB.filter fun q => (fun s => lab (y s) q) = π).Nonempty
      · obtain ⟨q1, hq1⟩ := hne
        obtain ⟨hq1HB, hq1π⟩ := Finset.mem_filter.1 hq1
        obtain ⟨hq1E, hq1h, hq1I⟩ := Finset.mem_filter.1 hq1HB
        have : (HB.filter fun q => (fun s => lab (y s) q) = π) ⊆
            E.filter fun q' => ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q1 := by
          intro q hq
          obtain ⟨hqHB, hqπ⟩ := Finset.mem_filter.1 hq
          obtain ⟨hqE, hqh, _⟩ := Finset.mem_filter.1 hqHB
          refine Finset.mem_filter.2 ⟨hqE, fun s => ⟨(hqh s).1, ?_⟩⟩
          have e1 : lab (y s) q = π s := congrFun hqπ s
          have e2 : lab (y s) q1 = π s := congrFun hq1π s
          rw [e1, e2]
        calc _ ≤ ((E.filter fun q' => ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q1).card : ℝ) := by
              exact_mod_cast Finset.card_le_card this
          _ ≤ _ := hq1I.le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]; simp only [Finset.card_empty, Nat.cast_zero]
        exact (mul_pos (Real.rpow_pos_of_pos hP0 _) hN).le
    have hPatt_card : (Patt.card : ℝ) ≤ P ^ ((m : ℝ) * t) := by
      rw [hPatt, Fintype.card_piFinset]
      push_cast
      have : ∀ s : Fin m, ((Hv s).card : ℝ) ≤ P ^ t := by
        intro s
        apply heavy_labels_card (Qv (y s)) (lab (y s)) E.card P t hP hN
        exact_mod_cast Finset.card_le_card (hQ (y s))
      calc ∏ s : Fin m, ((Hv s).card : ℝ) ≤ ∏ s : Fin m, P ^ t := by
            gcongr with s hs; exact this s
        _ = P ^ ((m : ℝ) * t) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm (m : ℝ) t, Real.rpow_mul hP0.le,
              Real.rpow_natCast]
    calc (HB.card : ℝ) = ∑ π ∈ Patt, ((HB.filter fun q => (fun s => lab (y s) q) = π).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ π ∈ Patt, P ^ (-z) * E.card := Finset.sum_le_sum hfib
      _ = Patt.card * (P ^ (-z) * E.card) := by simp
      _ ≤ P ^ ((m : ℝ) * t) * (P ^ (-z) * E.card) := by
          gcongr
      _ = P ^ ((m : ℝ) * t - z) * E.card := by
          rw [← mul_assoc, ← Real.rpow_add hP0, ← sub_eq_add_neg]
  calc _ ≤ ((Light ∪ HB).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (Light.card : ℝ) + HB.card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by nlinarith

/-- The quadruples lying in the selected cells of `q` at all probes of the tuple `y` (generic). -/
def IsetG {Q Lb Xv : Type} (E : Finset Q) (Qv : Xv → Finset Q) (lab : Xv → Q → Lb) (q : Q) {m : ℕ}
    (y : Fin m → Xv) : Finset Q :=
  E.filter fun q' => ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q

theorem mem_IsetG {Q Lb Xv : Type} (E : Finset Q) (Qv : Xv → Finset Q) (lab : Xv → Q → Lb)
    (q : Q) {m : ℕ} (y : Fin m → Xv) (q' : Q) :
    q' ∈ IsetG E Qv lab q y ↔ q' ∈ E ∧ ∀ s, q' ∈ Qv (y s) ∧ lab (y s) q' = lab (y s) q :=
  Finset.mem_filter

theorem avg_L_le {Q Lb Xv : Type} [Fintype Xv] (E : Finset Q) (Qv : Xv → Finset Q)
    (hQ : ∀ v, Qv v ⊆ E)
    (lab : Xv → Q → Lb) (p : ℕ) (hp : 2 ≤ p) (B Cc : ℝ) (hB : 1 ≤ B) (hCc : 1 ≤ Cc) (D : ℕ)
    (hcell : ∀ v, ∀ t : ℝ, 0 ≤ t →
      (((Qv v).filter fun q => (((Qv v).filter fun q' => lab v q' = lab v q).card : ℝ) <
          (p : ℝ) ^ (-t) * E.card).card : ℝ) ≤ (p : ℝ) ^ (Cc * B - t / Cc) * E.card)
    (hE : 0 < E.card) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (Pq : Q → (Fin m → Xv) → ℝ) (σ : (Fin m → Xv) → ℝ)
    (hP0 : ∀ q y, 0 ≤ Pq q y) (hPsum : ∀ q ∈ E, ∑ y, Pq q y = 1) (hσ0 : ∀ y, 0 ≤ σ y)
    (hσsum : ∑ y, σ y ≤ 1)
    (hdom : ∀ q ∈ E, ∀ y, Pq q y ≤ (p : ℝ) ^ D * σ y)
    (hadm : ∀ q ∈ E, ∀ y, Pq q y ≠ 0 → ∀ s, q ∈ Qv (y s)) :
    (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y * Real.logb p (E.card /
        ((IsetG E Qv lab q y).card : ℝ))
      ≤ ⌈6 * Cc⌉₊ * (((D : ℝ) + Cc * B) + 2) + 1 + 2 * ⌈6 * Cc⌉₊ := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hP0' : (0 : ℝ) < p := by linarith
  have hN : (0 : ℝ) < E.card := by exact_mod_cast hE
  set M : ℕ := ⌈6 * Cc⌉₊ with hM
  have hM6 : 6 * Cc ≤ M := Nat.le_ceil _
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM0 : (0 : ℝ) < M := by linarith
  set I : Q → (Fin m → Xv) → ℝ := fun q y => ((IsetG E Qv lab q y).card : ℝ) with hI
  set L : Q → (Fin m → Xv) → ℝ := fun q y => Real.logb p (E.card / I q y) with hL
  have hIle : ∀ q y, I q y ≤ E.card := fun q y => by
    simp only [hI, IsetG]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  set N0 : ℕ := ⌈Real.logb p E.card⌉₊ with hN0
  have hLbd : ∀ q y, 0 ≤ L q y ∧ L q y ≤ N0 := by
    intro q y
    by_cases h0 : I q y = 0
    · simp only [hL, h0, div_zero, Real.logb_zero]
      exact ⟨le_refl _, Nat.cast_nonneg _⟩
    · have hpos : 0 < I q y := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
      have h1 : (1 : ℝ) ≤ I q y := by
        have : 1 ≤ (IsetG E Qv lab q y).card :=
          Nat.pos_of_ne_zero (fun h => h0 (by simp only [hI]; exact_mod_cast h))
        simp only [hI]; exact_mod_cast this
      refine ⟨Real.logb_nonneg hP1 ?_, ?_⟩
      · rw [le_div_iff₀ hpos]; simpa using hIle q y
      · calc L q y ≤ Real.logb p E.card := by
              apply Real.logb_le_logb_of_le hP1 (div_pos hN hpos)
              rw [div_le_iff₀ hpos]; nlinarith
          _ ≤ N0 := Nat.le_ceil _
  have hlayer : ∀ q y, L q y ≤ ∑ k ∈ Finset.range N0, if (k : ℝ) < L q y then (1 : ℝ) else 0 :=
    fun q y => le_sum_indicator _ _ (hLbd q y).1 (hLbd q y).2
  -- indicator of the bad event
  set Ind : ℕ → Q → (Fin m → Xv) → ℝ := fun k q y =>
    if (∀ s, q ∈ Qv (y s)) ∧ I q y < (p : ℝ) ^ (-(k : ℝ)) * E.card then 1 else 0 with hInd
  have hpt : ∀ k : ℕ, ∀ q ∈ E, ∀ y, Pq q y * (if (k : ℝ) < L q y then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ D * (σ y * Ind k q y) := by
    intro k q hq y
    by_cases hz : Pq q y = 0
    · rw [hz, zero_mul]
      have : 0 ≤ σ y * Ind k q y := mul_nonneg (hσ0 y) (by simp only [hInd]; split_ifs <;> norm_num)
      positivity
    · by_cases hk : (k : ℝ) < L q y
      · have hadm' := hadm q hq y hz
        have hIpos : 0 < I q y := by
          by_contra hcon
          have : I q y = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
          have : L q y = 0 := by simp only [hL, this, div_zero, Real.logb_zero]
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          linarith
        have hk' : (p : ℝ) ^ (k : ℝ) < E.card / I q y :=
          (Real.lt_logb_iff_rpow_lt hP1 (div_pos hN hIpos)).1 hk
        have hcond : I q y < (p : ℝ) ^ (-(k : ℝ)) * E.card := by
          rw [Real.rpow_neg hP0'.le]
          have hpk : (0 : ℝ) < (p : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos hP0' _
          rw [lt_div_iff₀ hIpos] at hk'
          rw [inv_mul_eq_div, lt_div_iff₀ hpk]
          linarith
        simp only [hInd, if_pos hk, if_pos (And.intro hadm' hcond), mul_one]
        exact hdom q hq y
      · simp only [if_neg hk, mul_zero]
        have : 0 ≤ σ y * Ind k q y := mul_nonneg (hσ0 y) (by simp only [hInd]; split_ifs <;> norm_num)
        positivity
  -- tail estimate
  have htail : ∀ k : ℕ, (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y *
      (if (k : ℝ) < L q y then (1 : ℝ) else 0) ≤
      min 1 (4 * (p : ℝ) ^ (((D : ℝ) + Cc * B) - (k : ℝ) / M)) := by
    intro k
    apply le_min
    · calc (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y * (if (k : ℝ) < L q y then (1 : ℝ) else 0)
          ≤ (1 / (E.card : ℝ)) * ∑ q ∈ E, (1 : ℝ) := by
            gcongr with q hq
            refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hPsum q hq).le
            have := hP0 q y
            split_ifs <;> linarith
        _ = 1 := by simp; field_simp
    · set t : ℝ := (k : ℝ) / (2 * m) with ht
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have ht0 : 0 ≤ t := by positivity
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hbad := fun y => bad_card E Qv hQ lab (p : ℝ) hP1 B Cc (by linarith) hcell hE m y (k : ℝ) t ht0
      -- sum over q of the indicator
      have hsum1 : ∀ y, ∑ q ∈ E, Ind k q y ≤
          ((m : ℝ) * (p : ℝ) ^ (Cc * B - t / Cc) + (p : ℝ) ^ ((m : ℝ) * t - k)) * E.card := by
        intro y
        refine le_trans (le_of_eq ?_) (hbad y)
        simp only [hInd, hI, IsetG, Finset.sum_boole]
      have hbound : ((m : ℝ) * (p : ℝ) ^ (Cc * B - t / Cc) + (p : ℝ) ^ ((m : ℝ) * t - k)) ≤
          4 * (p : ℝ) ^ (Cc * B - (k : ℝ) / M) := by
        have e1 : (p : ℝ) ^ (Cc * B - t / Cc) ≤ (p : ℝ) ^ (Cc * B - (k : ℝ) / M) := by
          apply Real.rpow_le_rpow_of_exponent_le hP1.le
          have : (k : ℝ) / M ≤ t / Cc := by
            rw [ht, div_div, div_le_div_iff₀ hM0 (by positivity)]
            have hm3' : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
            have h2 : 2 * (m : ℝ) * Cc ≤ M := by nlinarith
            exact mul_le_mul_of_nonneg_left h2 hk0
          linarith
        have e2 : (p : ℝ) ^ ((m : ℝ) * t - k) ≤ (p : ℝ) ^ (Cc * B - (k : ℝ) / M) := by
          apply Real.rpow_le_rpow_of_exponent_le hP1.le
          have : (m : ℝ) * t - k = -(k : ℝ) / 2 := by rw [ht]; field_simp; ring
          rw [this]
          have : (k : ℝ) / M ≤ k / 2 := by
            apply div_le_div_of_nonneg_left hk0 (by norm_num)
            linarith
          have : 0 ≤ Cc * B := by positivity
          linarith
        have hm3' : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
        have : 0 ≤ (p : ℝ) ^ (Cc * B - (k : ℝ) / M) := by positivity
        nlinarith
      calc (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y * (if (k : ℝ) < L q y then (1 : ℝ) else 0)
          ≤ (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, (p : ℝ) ^ D * (σ y * Ind k q y) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
              Finset.sum_le_sum fun y _ => hpt k q hq y) (by positivity)
        _ = (1 / (E.card : ℝ)) * ((p : ℝ) ^ D * ∑ y, σ y * ∑ q ∈ E, Ind k q y) := by
            rw [Finset.sum_comm]
            congr 2
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ (1 / (E.card : ℝ)) * ((p : ℝ) ^ D * ∑ y, σ y * (4 * (p : ℝ) ^ (Cc * B - (k : ℝ) / M) *
              E.card)) := by
            gcongr with y hy
            · exact hσ0 y
            · exact (hsum1 y).trans (by gcongr)
        _ = (p : ℝ) ^ D * (4 * (p : ℝ) ^ (Cc * B - (k : ℝ) / M)) * (∑ y, σ y) := by
            rw [← Finset.sum_mul]
            field_simp
        _ ≤ (p : ℝ) ^ D * (4 * (p : ℝ) ^ (Cc * B - (k : ℝ) / M)) * 1 := by
            gcongr
        _ = 4 * (p : ℝ) ^ (((D : ℝ) + Cc * B) - (k : ℝ) / M) := by
            rw [mul_one, show ((D : ℝ) + Cc * B) - (k : ℝ) / M = (D : ℝ) + (Cc * B - (k : ℝ) / M) by ring,
              Real.rpow_add hP0', Real.rpow_natCast]
            ring
  calc (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y * L q y
      ≤ (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y *
          ∑ k ∈ Finset.range N0, (if (k : ℝ) < L q y then (1 : ℝ) else 0) := by
        gcongr with q hq y hy
        · exact hP0 q y
        · exact hlayer q y
    _ = ∑ k ∈ Finset.range N0, (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y *
          (if (k : ℝ) < L q y then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range N0, min 1 (4 * (p : ℝ) ^ (((D : ℝ) + Cc * B) - (k : ℝ) / M)) :=
        Finset.sum_le_sum fun k _ => htail k
    _ ≤ _ := geom_tail p hp M hM1 _ (by positivity) N0

/-! ### PMF bookkeeping -/

theorem nu_toReal {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (ρ : PMF α) (μ : PMF β)
    (F : α → β → γ) (y : γ) :
    ((ρ.bind fun x => μ.bind fun ψ => PMF.pure (F x ψ)) y).toReal =
      ∑ x, (ρ x).toReal * ∑ ψ, (μ ψ).toReal * (if y = F x ψ then 1 else 0) := by
  simp only [PMF.bind_apply, PMF.pure_apply, tsum_fintype]
  have hne : ∀ x ψ, μ ψ * (if y = F x ψ then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
    intro x ψ
    split_ifs
    · simpa using PMF.apply_ne_top μ ψ
    · simp
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.2 fun ψ _ => hne x ψ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun ψ _ => hne x ψ)]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [ENNReal.toReal_mul]
  split_ifs <;> simp

theorem transfer {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (ρ : PMF α) (μ : PMF β)
    (F : α → β → γ) (f : γ → ℝ) :
    ∑ y, ((ρ.bind fun x => μ.bind fun ψ => PMF.pure (F x ψ)) y).toReal * f y =
      ∑ x, (ρ x).toReal * ∑ ψ, (μ ψ).toReal * f (F x ψ) := by
  simp only [nu_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_eq_single (F x ψ)]
  · simp [mul_assoc]
  · intro y _ hy; simp [hy]
  · simp [mul_assoc]

theorem bind_pure_sum {α β : Type} [Fintype α] [Fintype β] (ρ : PMF α) (T : α → β) (f : β → ℝ) :
    ∑ y, ((ρ.bind fun a => PMF.pure (T a)) y).toReal * f y = ∑ a, (ρ a).toReal * f (T a) := by
  have h := transfer ρ (PMF.pure (0 : Unit)) (fun a _ => T a) f
  have e : (ρ.bind fun x => (PMF.pure (0 : Unit)).bind fun ψ => PMF.pure (T x)) =
      ρ.bind fun a => PMF.pure (T a) := by
    congr 1; funext x; rw [PMF.pure_bind]
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem sum_toReal_one {α : Type} [Fintype α] (ρ : PMF α) : ∑ x, (ρ x).toReal = 1 := by
  have h := ρ.tsum_coe
  rw [tsum_fintype] at h
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this

theorem nu_ne_zero {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (ρ : PMF α) (μ : PMF β)
    (F : α → β → γ) (y : γ)
    (h : ((ρ.bind fun x => μ.bind fun ψ => PMF.pure (F x ψ)) y).toReal ≠ 0) :
    ∃ x ψ, μ ψ ≠ 0 ∧ y = F x ψ := by
  rw [nu_toReal] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 : ∑ ψ, (μ ψ).toReal * (if y = F x ψ then (1 : ℝ) else 0) ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨ψ, _, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  refine ⟨x, ψ, fun h0 => hψ (by simp [h0]), ?_⟩
  by_contra hne
  exact hψ (by simp [hne])

/-- The uniform PMF on a nonempty finite type. -/
def unifP (Ω : Type) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  ⟨fun _ => ((Fintype.card Ω : ℝ≥0∞))⁻¹, by
    have h : ∑ _ : Ω, ((Fintype.card Ω : ℝ≥0∞))⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by simp)
    exact h ▸ hasSum_fintype _⟩

theorem unifP_toReal (Ω : Type) [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    (unifP Ω ω).toReal = 1 / (Fintype.card Ω : ℝ) := by
  have : unifP Ω ω = ((Fintype.card Ω : ℝ≥0∞))⁻¹ := rfl
  rw [this, ENNReal.toReal_inv]; simp

/-! ### Linearization of an affine map and a rank bound -/

/-- The linearization `(h, c) ↦ A.linear h + c • A 0` of an affine map. -/
def linz {p : ℕ} [Fact p.Prime] {G Y : Type} [AddCommGroup G] [Module (ZMod p) G]
    [AddCommGroup Y] [Module (ZMod p) Y] (A : G →ᵃ[ZMod p] Y) : (G × ZMod p) →ₗ[ZMod p] Y :=
  A.linear.comp (LinearMap.fst (ZMod p) G (ZMod p)) +
    (LinearMap.snd (ZMod p) G (ZMod p)).smulRight (A 0)

theorem linz_one {p : ℕ} [Fact p.Prime] {G Y : Type} [AddCommGroup G] [Module (ZMod p) G]
    [AddCommGroup Y] [Module (ZMod p) Y] (A : G →ᵃ[ZMod p] Y) (h : G) : linz A (h, 1) = A h := by
  have := congrFun (AffineMap.decomp A) h
  simp [linz, this, add_comm]

theorem rank_le {p : ℕ} [Fact p.Prime] {G Z : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    [AddCommGroup Z] [Module (ZMod p) Z]
    (D : (G × ZMod p) →ₗ[ZMod p] Z) (S : Finset G) (hS : ∀ h ∈ S, D (h, 1) = 0) :
    (p : ℝ) ^ (lrank D) * S.card ≤ p * Fintype.card G := by
  haveI : Fintype (LinearMap.ker D) := Fintype.ofFinite _
  have h1 : S.card ≤ Fintype.card (LinearMap.ker D) := by
    have : S.card = Fintype.card S := (Fintype.card_coe S).symm
    rw [this]
    refine Fintype.card_le_of_injective
      (fun h : S => (⟨(h.1, 1), LinearMap.mem_ker.2 (hS h.1 h.2)⟩ : LinearMap.ker D)) ?_
    intro a b hab
    have := congrArg (fun z : LinearMap.ker D => z.1.1) hab
    exact Subtype.ext this
  have h2 := LinearMap.finrank_range_add_finrank_ker D
  have h3 : Module.finrank (ZMod p) (G × ZMod p) = Module.finrank (ZMod p) G + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have h4 : Fintype.card (LinearMap.ker D) = p ^ Module.finrank (ZMod p) (LinearMap.ker D) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have h5 : Fintype.card G = p ^ Module.finrank (ZMod p) G := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have h6 : (S.card : ℝ) ≤ (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.ker D) := by
    have : (S.card : ℝ) ≤ (Fintype.card (LinearMap.ker D) : ℝ) := by exact_mod_cast h1
    rw [h4] at this; simpa using this
  calc (p : ℝ) ^ (lrank D) * S.card ≤ (p : ℝ) ^ (lrank D) * (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.ker D) := by
        gcongr
    _ = (p : ℝ) ^ (lrank D + Module.finrank (ZMod p) (LinearMap.ker D)) := (pow_add _ _ _).symm
    _ = (p : ℝ) ^ (Module.finrank (ZMod p) G + 1) := by
        rw [show lrank D + Module.finrank (ZMod p) (LinearMap.ker D) =
          Module.finrank (ZMod p) G + 1 by rw [← h3, ← h2]]
    _ = p * Fintype.card G := by rw [h5]; push_cast; ring

/-! ### Cells at a probe, selected cells at a tuple of probes -/

section Cells

variable {p : ℕ} [Fact p.Prime] {G W X : Type} [AddCommGroup G] [Module (ZMod p) G]
  [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup X] [Module (ZMod p) X]

/-- The quadruples of `E` on which the defect vanishes at the probe `v`. -/
def Qv (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G)) (v : X) :
    Finset (G × G × G) :=
  E.filter fun q => Φ q.1 v + Φ q.2.1 v = Φ q.2.2 v + Φ (q.1 + q.2.1 - q.2.2) v

/-- The quadruples lying in the selected cells (those of `q`) at all probes of the tuple `y`. -/
def Iset (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G))
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p))) (q : G × G × G) {m : ℕ}
    (y : Fin m → X) : Finset (G × G × G) :=
  IsetG E (Qv Φ E) lab q y

/-- `log_p (1 / b*)`. -/
def LL (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G))
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p))) (q : G × G × G) {m : ℕ}
    (y : Fin m → X) : ℝ :=
  Real.logb p ((E.card : ℝ) / (Iset Φ E lab q y).card)

theorem mem_Iset (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G))
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p))) (q : G × G × G) {m : ℕ}
    (y : Fin m → X) (q' : G × G × G) :
    q' ∈ Iset Φ E lab q y ↔ q' ∈ E ∧ ∀ s, q' ∈ Qv Φ E (y s) ∧ lab (y s) q' = lab (y s) q :=
  mem_IsetG E (Qv Φ E) lab q y q'

theorem Iset_label (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G))
    (B Cc : ℝ) (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p)))
    (hlab : ∀ v, HasCells p (Qv Φ E v) (fun h => Φ h v) (E.card : ℝ) B Cc (lab v))
    (q0 : G × G × G) {m : ℕ} (y : Fin m → X) (q' : G × G × G) (hq' : q' ∈ Iset Φ E lab q0 y)
    (s : Fin m) : Φ q'.1 (y s) = linz (lab (y s) q0) (q'.1, 1) := by
  obtain ⟨_, h⟩ := (mem_Iset _ _ _ _ _ _).1 hq'
  have h1 := (hlab (y s)).1 q' (h s).1
  rw [linz_one, ← (h s).2]
  exact h1

theorem Iset_card_le (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G))
    [Fintype G] (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p))) (q0 : G × G × G)
    {m : ℕ} (y : Fin m → X) :
    ((Iset Φ E lab q0 y).card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 *
      ((Iset Φ E lab q0 y).image Prod.fst).card := by
  have : (Iset Φ E lab q0 y).card ≤ Fintype.card G ^ 2 * ((Iset Φ E lab q0 y).image Prod.fst).card := by
    apply Finset.card_le_mul_card_image
    intro a _
    calc ((Iset Φ E lab q0 y).filter fun x => x.1 = a).card
        ≤ (Finset.univ : Finset (G × G)).card := by
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro x _; exact Finset.mem_univ _
          · intro x hx x' hx' h
            have h1 := (Finset.mem_filter.1 hx).2
            have h2 := (Finset.mem_filter.1 hx').2
            ext
            · rw [h1, h2]
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h
      _ = Fintype.card G ^ 2 := by simp [sq]
  exact_mod_cast this

variable [Fintype G]

theorem g_bound (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (H : Finset G)
    (E : Finset (G × G × G)) (B Cc : ℝ)
    (hB : (p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3 ≤ E.card)
    (hH : ∀ q ∈ E, q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧ q.1 + q.2.1 - q.2.2 ∈ H)
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p)))
    (hlab : ∀ v, HasCells p (Qv Φ E v) (fun h => Φ h v) (E.card : ℝ) B Cc (lab v))
    (q0 : G × G × G) (hq0 : q0 ∈ E) (v : X) (hadm : q0 ∈ Qv Φ E v) :
    0 < ((H.filter fun h => Φ h v = linz (lab v q0) (h, 1)).card : ℝ) / Fintype.card G ∧
    Real.logb p (1 / (((H.filter fun h => Φ h v = linz (lab v q0) (h, 1)).card : ℝ) /
      Fintype.card G)) ≤ B + LL Φ E lab q0 (fun _ : Fin 1 => v) := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set I := Iset Φ E lab q0 (fun _ : Fin 1 => v) with hI
  set S0 := H.filter fun h => Φ h v = linz (lab v q0) (h, 1) with hS0
  have hq0I : q0 ∈ I := (mem_Iset _ _ _ _ _ _).2 ⟨hq0, fun _ => ⟨hadm, rfl⟩⟩
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.2 ⟨q0, hq0I⟩
  have hsub : I.image Prod.fst ⊆ S0 := by
    intro a ha
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 ha
    refine Finset.mem_filter.2 ⟨(hH q' ((mem_Iset _ _ _ _ _ _).1 hq').1).1, ?_⟩
    exact Iset_label Φ E B Cc lab hlab q0 _ q' hq' 0
  have hcardG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hle : (I.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 * S0.card :=
    (Iset_card_le Φ E lab q0 _).trans (by
      gcongr)
  have hS0pos : (0 : ℝ) < S0.card := by
    by_contra h
    have : (S0.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hle
    nlinarith
  refine ⟨by positivity, ?_⟩
  have hGE : (Fintype.card G : ℝ) ^ 3 ≤ (p : ℝ) ^ B * E.card := by
    have h1 : (p : ℝ) ^ B * (p : ℝ) ^ (-B) = 1 := by
      rw [← Real.rpow_add hP0]; simp
    calc (Fintype.card G : ℝ) ^ 3 = (p : ℝ) ^ B * ((p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ _ := by gcongr
  have h1g : 1 / ((S0.card : ℝ) / Fintype.card G) ≤ (p : ℝ) ^ B * (E.card / I.card) := by
    rw [one_div_div, mul_div_assoc', div_le_div_iff₀ hS0pos hIpos]
    have : (Fintype.card G : ℝ) * I.card ≤ (Fintype.card G : ℝ) ^ 3 * S0.card := by
      calc (Fintype.card G : ℝ) * I.card ≤ (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) ^ 2 * S0.card) := by
            gcongr
        _ = (Fintype.card G : ℝ) ^ 3 * S0.card := by ring
    calc (Fintype.card G : ℝ) * I.card ≤ (Fintype.card G : ℝ) ^ 3 * S0.card := this
      _ ≤ ((p : ℝ) ^ B * E.card) * S0.card := by gcongr
  have hEpos : (0 : ℝ) < E.card := by
    have : 0 < E.card := Finset.card_pos.2 ⟨q0, hq0⟩
    exact_mod_cast this
  calc Real.logb p (1 / ((S0.card : ℝ) / Fintype.card G))
      ≤ Real.logb p ((p : ℝ) ^ B * (E.card / I.card)) := by
        apply Real.logb_le_logb_of_le hP1 (by positivity) h1g
    _ = B + LL Φ E lab q0 (fun _ : Fin 1 => v) := by
        rw [Real.logb_mul (Real.rpow_pos_of_pos hP0 _).ne' (by positivity), Real.logb_rpow hP0 hP1.ne']
        rfl

theorem rank_bound (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p))
    (E : Finset (G × G × G)) (B Cc : ℝ)
    (hB : (p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3 ≤ E.card)
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p)))
    (hlab : ∀ v, HasCells p (Qv Φ E v) (fun h => Φ h v) (E.card : ℝ) B Cc (lab v))
    (q0 : G × G × G) (hq0 : q0 ∈ E) (y : Fin 3 → X) (hadm : ∀ s, q0 ∈ Qv Φ E (y s))
    (hy : y 0 + y 1 = y 2) :
    (lrank (linz (lab (y 0) q0) + linz (lab (y 1) q0) - linz (lab (y 2) q0)) : ℝ) ≤
      1 + B + LL Φ E lab q0 y := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set I := Iset Φ E lab q0 y with hI
  set D := linz (lab (y 0) q0) + linz (lab (y 1) q0) - linz (lab (y 2) q0) with hD
  have hq0I : q0 ∈ I := (mem_Iset _ _ _ _ _ _).2 ⟨hq0, fun s => ⟨hadm s, rfl⟩⟩
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.2 ⟨q0, hq0I⟩
  have hEpos : (0 : ℝ) < E.card := by
    have : 0 < E.card := Finset.card_pos.2 ⟨q0, hq0⟩
    exact_mod_cast this
  have hker : ∀ h ∈ I.image Prod.fst, D (h, 1) = 0 := by
    intro h hh
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hh
    have e0 := Iset_label Φ E B Cc lab hlab q0 y q' hq' 0
    have e1 := Iset_label Φ E B Cc lab hlab q0 y q' hq' 1
    have e2 := Iset_label Φ E B Cc lab hlab q0 y q' hq' 2
    simp only [hD, LinearMap.sub_apply, LinearMap.add_apply]
    rw [← e0, ← e1, ← e2]
    have h3 : Φ q'.1 (y 0) + Φ q'.1 (y 1) = Φ q'.1 (y 2) := by rw [← map_add, hy]
    rw [h3]; simp
  have hr := rank_le D _ hker
  have hle := Iset_card_le Φ E lab q0 y
  have hGE : (Fintype.card G : ℝ) ^ 3 ≤ (p : ℝ) ^ B * E.card := by
    have h1 : (p : ℝ) ^ B * (p : ℝ) ^ (-B) = 1 := by
      rw [← Real.rpow_add hP0]; simp
    calc (Fintype.card G : ℝ) ^ 3 = (p : ℝ) ^ B * ((p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ _ := by gcongr
  have hmain : (p : ℝ) ^ (lrank D) * I.card ≤ (p : ℝ) ^ (1 + B) * E.card := by
    calc (p : ℝ) ^ (lrank D) * I.card
        ≤ (p : ℝ) ^ (lrank D) * ((Fintype.card G : ℝ) ^ 2 * (I.image Prod.fst).card) := by gcongr
      _ = ((p : ℝ) ^ (lrank D) * (I.image Prod.fst).card) * (Fintype.card G : ℝ) ^ 2 := by ring
      _ ≤ (p * Fintype.card G) * (Fintype.card G : ℝ) ^ 2 := by gcongr
      _ = p * (Fintype.card G : ℝ) ^ 3 := by ring
      _ ≤ p * ((p : ℝ) ^ B * E.card) := by gcongr
      _ = (p : ℝ) ^ (1 + B) * E.card := by
          rw [Real.rpow_add hP0, Real.rpow_one]; ring
  have h2 : (p : ℝ) ^ (lrank D) ≤ (p : ℝ) ^ (1 + B) * (E.card / I.card) := by
    rw [mul_div_assoc', le_div_iff₀ hIpos]; exact hmain
  calc (lrank D : ℝ) = Real.logb p ((p : ℝ) ^ (lrank D)) := by
        rw [← Real.rpow_natCast, Real.logb_rpow hP0 hP1.ne']
    _ ≤ Real.logb p ((p : ℝ) ^ (1 + B) * (E.card / I.card)) :=
        Real.logb_le_logb_of_le hP1 (by positivity) h2
    _ = 1 + B + LL Φ E lab q0 y := by
        rw [Real.logb_mul (Real.rpow_pos_of_pos hP0 _).ne' (by positivity), Real.logb_rpow hP0 hP1.ne']
        rfl

end Cells

/-! ### The core averaged estimate -/

section Core

variable {p : ℕ} [Fact p.Prime] {G W X : Type} [AddCommGroup G] [Module (ZMod p) G]
  [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup X] [Module (ZMod p) X] [Fintype G]

theorem avg_L_le' [Fintype X] (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p))
    (E : Finset (G × G × G)) (B Cc : ℝ)
    (hB1 : 1 ≤ B) (hCc : 1 ≤ Cc) (D : ℕ)
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p)))
    (hlab : ∀ v, HasCells p (Qv Φ E v) (fun h => Φ h v) (E.card : ℝ) B Cc (lab v))
    (hE : 0 < E.card) (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (Pq : G × G × G → (Fin m → X) → ℝ) (σ : (Fin m → X) → ℝ)
    (hP0 : ∀ q y, 0 ≤ Pq q y) (hPsum : ∀ q ∈ E, ∑ y, Pq q y = 1) (hσ0 : ∀ y, 0 ≤ σ y)
    (hσsum : ∑ y, σ y ≤ 1)
    (hdom : ∀ q ∈ E, ∀ y, Pq q y ≤ (p : ℝ) ^ D * σ y)
    (hadm : ∀ q ∈ E, ∀ y, Pq q y ≠ 0 → ∀ s, q ∈ Qv Φ E (y s)) :
    (1 / (E.card : ℝ)) * ∑ q ∈ E, ∑ y, Pq q y * LL Φ E lab q y ≤
      ⌈6 * Cc⌉₊ * (((D : ℝ) + Cc * B) + 2) + 1 + 2 * ⌈6 * Cc⌉₊ :=
  avg_L_le E (Qv Φ E) (fun v => Finset.filter_subset _ _) lab p (Fact.out : p.Prime).two_le B Cc
    hB1 hCc D (fun v t ht => (hlab v).2 t ht) hE m hm1 hm3 Pq σ hP0 hPsum hσ0 hσsum hdom hadm

theorem core [Fintype X] [Fintype (X →ₗ[ZMod p] X)] {Vt : Type} [Fintype Vt] (tp : Vt → X)
    (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)) (E : Finset (G × G × G)) (B Cc : ℝ)
    (hB1 : 1 ≤ B) (hCc : 1 ≤ Cc) (D : ℕ)
    (lab : X → G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p)))
    (hlab : ∀ v, HasCells p (Qv Φ E v) (fun h => Φ h v) (E.card : ℝ) B Cc (lab v))
    (hE : 0 < E.card) (ψd : E → PMF (X →ₗ[ZMod p] X))
    (hkill : ∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ u, q.1 ∈ Qv Φ E (ψ (tp u)))
    (hdom : ∀ m : ℕ, m = 1 ∨ m = 3 → ∀ ρ : PMF (Fin m → Vt),
        ∃ σ : PMF (Fin m → X), ∀ (q : E) (y : Fin m → X),
          (ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (tp (x s))) y ≤
            (p : ℝ≥0∞) ^ D * σ y)
    (m : ℕ) (hm : m = 1 ∨ m = 3) (Ω : Type) [Fintype Ω] [Nonempty Ω] (T : Ω → Fin m → Vt) :
    ∑ q : E, (1 / (E.card : ℝ)) * ∑ ψ, (ψd q ψ).toReal *
        𝔼 ω, LL Φ E lab q.1 (fun s => ψ (tp (T ω s)))
      ≤ ⌈6 * Cc⌉₊ * (((D : ℝ) + Cc * B) + 2) + 1 + 2 * ⌈6 * Cc⌉₊ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hm3 : m ≤ 3 := by rcases hm with rfl | rfl <;> norm_num
  set ρ : PMF (Fin m → Vt) := (unifP Ω).bind (fun ω => PMF.pure (T ω)) with hρ
  obtain ⟨σ, hσ⟩ := hdom m hm ρ
  set F : (Fin m → Vt) → (X →ₗ[ZMod p] X) → (Fin m → X) := fun x ψ s => ψ (tp (x s)) with hF
  set ν : E → PMF (Fin m → X) := fun q => ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure (F x ψ)
    with hν
  have hν_eq : ∀ (q : E) (f : (Fin m → X) → ℝ),
      ∑ y, (ν q y).toReal * f y = ∑ ω, (unifP Ω ω).toReal * ∑ ψ, (ψd q ψ).toReal * f (F (T ω) ψ) := by
    intro q f
    rw [hν]
    simp only
    rw [transfer ρ (ψd q) F f]
    exact bind_pure_sum (unifP Ω) T (fun x => ∑ ψ, (ψd q ψ).toReal * f (F x ψ))
  set Pq : G × G × G → (Fin m → X) → ℝ := fun q y => if h : q ∈ E then (ν ⟨q, h⟩ y).toReal else 0
    with hPq
  have hmain' := avg_L_le' Φ E B Cc hB1 hCc D lab hlab hE m hm1 hm3 Pq (fun y => (σ y).toReal)
    (by intro q y; simp only [hPq]; split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
    (by intro q hq; simp only [hPq, dif_pos hq]; exact sum_toReal_one (ν ⟨q, hq⟩))
    (fun y => ENNReal.toReal_nonneg) (le_of_eq (sum_toReal_one σ))
    (by
      intro q hq y
      simp only [hPq, dif_pos hq]
      have h1 := hσ ⟨q, hq⟩ y
      have h2 : (p : ℝ≥0∞) ^ D * σ y ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (PMF.apply_ne_top _ _)
      have := ENNReal.toReal_mono h2 h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at this
      exact this)
    (by
      intro q hq y hne s
      simp only [hPq, dif_pos hq] at hne
      obtain ⟨x, ψ, hψ, rfl⟩ := nu_ne_zero ρ (ψd ⟨q, hq⟩) F y hne
      exact hkill ⟨q, hq⟩ ψ ((PMF.mem_support_iff _ _).2 hψ) (x s))
  refine le_trans (le_of_eq ?_) hmain'
  rw [← Finset.sum_coe_sort E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : (q : G × G × G) ∈ E := q.2
  simp only [hPq, dif_pos hq]
  have := hν_eq q (fun y => LL Φ E lab q.1 y)
  rw [show (⟨q.1, hq⟩ : E) = q from rfl]
  rw [this]
  congr 1
  simp only [Fintype.expect_eq_sum_div_card, unifP_toReal, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ψ _ => ?_
  ring

end Core

theorem expect_prod' {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 ω : α × β, f ω) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem tp_add {p d : ℕ} [Fact p.Prime] (V : Fin d → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    (tp : MultilinearMap (RingHom.id (ZMod p)) V X) (u : ∀ i, V i) (i : Fin d) (x : V i) :
    tp u + tp (Function.update u i x) = tp (Function.update u i (u i + x)) := by
  rw [MultilinearMap.map_update_add, Function.update_eq_self]

theorem tail_integration_proof (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 1 ≤ d) (Cc : ℝ) (hCc : 1 ≤ Cc) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)]
      (X : Type) [AddCommGroup X] [Module (ZMod p) X] [Finite X]
      (tp : MultilinearMap (RingHom.id (ZMod p)) V X)
      (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
      (Φ : G → X →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p))
      (H : Finset G) (E : Finset (G × G × G)) (B : ℝ) (D : ℕ),
      1 ≤ B → (p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3 ≤ E.card →
      (∀ q ∈ E, q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧ q.1 + q.2.1 - q.2.2 ∈ H) →
      ∀ ψd : E → PMF (X →ₗ[ZMod p] X),
      (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ u,
        Φ (q : G × G × G).1 (ψ (tp u)) + Φ (q : G × G × G).2.1 (ψ (tp u)) =
          Φ (q : G × G × G).2.2 (ψ (tp u)) +
            Φ ((q : G × G × G).1 + (q : G × G × G).2.1 - (q : G × G × G).2.2) (ψ (tp u))) →
      (∀ m : ℕ, m = 1 ∨ m = 3 → ∀ ρ : PMF (Fin m → ∀ i, V i),
        ∃ σ : PMF (Fin m → X), ∀ (q : E) (y : Fin m → X),
          (ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (tp (x s))) y ≤
            (p : ℝ≥0∞) ^ D * σ y) →
      (∀ v : X, ∃ lab : G × G × G → (G →ᵃ[ZMod p] (W →ₗ[ZMod p] ZMod p)),
        HasCells p (E.filter fun q => Φ q.1 v + Φ q.2.1 v = Φ q.2.2 v + Φ (q.1 + q.2.1 - q.2.2) v)
          (fun h => Φ h v) (E.card : ℝ) B Cc lab) →
      ∃ (q0 : E) (ψ0 : X →ₗ[ZMod p] X), ψ0 ∈ (ψd q0).support ∧
        ∃ C : (∀ i, V i) → ((G × ZMod p) →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p)),
          (∀ u, 0 < ((H.filter fun h => Φ h (ψ0 (tp u)) = C u (h, 1)).card : ℝ) / Fintype.card G) ∧
          (𝔼 u : (∀ i, V i), Real.logb p
              (1 / (((H.filter fun h => Φ h (ψ0 (tp u)) = C u (h, 1)).card : ℝ) / Fintype.card G))) +
            ∑ i : Fin d, 𝔼 u : (∀ i, V i), 𝔼 x : V i,
              (lrank (C u + C (Function.update u i x) - C (Function.update u i (u i + x))) : ℝ)
            ≤ K2 * (B + D) := by
  set M : ℝ := (⌈6 * Cc⌉₊ : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set A : ℝ := M * (Cc + 5) + 1 with hA
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨1 + 2 * d + (d + 1) * A, by positivity, ?_⟩
  intro G _ _ _ V _ _ _ X _ _ _ tp W _ _ _ Φ H E B D hB1 hE hH ψd hkill hdom hcells
  haveI : Fintype X := Fintype.ofFinite X
  haveI : Finite (X →ₗ[ZMod p] X) :=
    Finite.of_injective (fun f : X →ₗ[ZMod p] X => (f : X → X)) DFunLike.coe_injective
  haveI : Fintype (X →ₗ[ZMod p] X) := Fintype.ofFinite _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hEpos : 0 < E.card := by
    have h1 : (0 : ℝ) < (p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3 :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (by positivity)
    exact_mod_cast lt_of_lt_of_le h1 hE
  have hNpos : (0 : ℝ) < E.card := by exact_mod_cast hEpos
  choose lab hlab using hcells
  have hlab' : ∀ v, HasCells p (Qv Φ E v) (fun h => Φ h v) (E.card : ℝ) B Cc (lab v) := hlab
  have hkill' : ∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ u, q.1 ∈ Qv Φ E (ψ (tp u)) :=
    fun q ψ hψ u => Finset.mem_filter.2 ⟨q.2, hkill q ψ hψ u⟩
  set N : ℝ := (E.card : ℝ) with hN
  set w : E → (X →ₗ[ZMod p] X) → ℝ := fun q ψ => (1 / N) * (ψd q ψ).toReal with hw
  have hw0 : ∀ q ψ, 0 ≤ w q ψ := fun q ψ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hwsum : ∑ q : E, ∑ ψ, w q ψ = 1 := by
    have : ∀ q : E, ∑ ψ, w q ψ = 1 / N := by
      intro q; simp only [hw]; rw [← Finset.mul_sum, sum_toReal_one, mul_one]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
    exact hN.symm
  set a1 : E → (X →ₗ[ZMod p] X) → ℝ := fun q ψ =>
    𝔼 u : (∀ i, V i), LL Φ E lab q.1 (fun _ : Fin 1 => ψ (tp u)) with ha1
  set a3 : Fin d → E → (X →ₗ[ZMod p] X) → ℝ := fun i q ψ =>
    𝔼 u : (∀ i, V i), 𝔼 x : V i, LL Φ E lab q.1 (fun s : Fin 3 => ψ (tp
      (![u, Function.update u i x, Function.update u i (u i + x)] s))) with ha3
  set Qf : E → (X →ₗ[ZMod p] X) → ℝ := fun q ψ =>
    (𝔼 u : (∀ i, V i), Real.logb p
      (1 / (((H.filter fun h => Φ h (ψ (tp u)) = linz (lab (ψ (tp u)) q.1) (h, 1)).card : ℝ) /
        Fintype.card G))) +
    ∑ i : Fin d, 𝔼 u : (∀ i, V i), 𝔼 x : V i,
      (lrank (linz (lab (ψ (tp u)) q.1) + linz (lab (ψ (tp (Function.update u i x))) q.1) -
        linz (lab (ψ (tp (Function.update u i (u i + x)))) q.1)) : ℝ) with hQf
  set c0 : ℝ := B + d * (1 + B) with hc0
  have hpt : ∀ q : E, ∀ ψ ∈ (ψd q).support, Qf q ψ ≤ c0 + a1 q ψ + ∑ i, a3 i q ψ := by
    intro q ψ hψ
    have h1 : (𝔼 u : (∀ i, V i), Real.logb p
      (1 / (((H.filter fun h => Φ h (ψ (tp u)) = linz (lab (ψ (tp u)) q.1) (h, 1)).card : ℝ) /
        Fintype.card G))) ≤ B + a1 q ψ := by
      calc _ ≤ 𝔼 u : (∀ i, V i), (B + LL Φ E lab q.1 (fun _ : Fin 1 => ψ (tp u))) :=
            Finset.expect_le_expect fun u _ =>
              (g_bound Φ H E B Cc hE hH lab hlab' q.1 q.2 (ψ (tp u)) (hkill' q ψ hψ u)).2
        _ = B + a1 q ψ := by rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    have h2 : ∀ i : Fin d, (𝔼 u : (∀ i, V i), 𝔼 x : V i,
      (lrank (linz (lab (ψ (tp u)) q.1) + linz (lab (ψ (tp (Function.update u i x))) q.1) -
        linz (lab (ψ (tp (Function.update u i (u i + x)))) q.1)) : ℝ)) ≤ (1 + B) + a3 i q ψ := by
      intro i
      calc _ ≤ 𝔼 u : (∀ i, V i), 𝔼 x : V i, ((1 + B) + LL Φ E lab q.1 (fun s : Fin 3 => ψ (tp
            (![u, Function.update u i x, Function.update u i (u i + x)] s)))) := by
            refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun x _ => ?_
            have := rank_bound Φ E B Cc hE lab hlab' q.1 q.2
              (fun s : Fin 3 => ψ (tp (![u, Function.update u i x, Function.update u i (u i + x)] s)))
              (fun s => hkill' q ψ hψ _)
              (by
                show ψ (tp u) + ψ (tp (Function.update u i x)) = ψ (tp (Function.update u i (u i + x)))
                rw [← map_add, tp_add])
            exact this
        _ = (1 + B) + a3 i q ψ := by
            simp only [ha3]
            rw [show (fun u : (∀ i, V i) => 𝔼 x : V i, ((1 + B) + LL Φ E lab q.1 (fun s : Fin 3 => ψ (tp
              (![u, Function.update u i x, Function.update u i (u i + x)] s))))) =
              fun u => (1 + B) + 𝔼 x : V i, LL Φ E lab q.1 (fun s : Fin 3 => ψ (tp
              (![u, Function.update u i x, Function.update u i (u i + x)] s))) from
              funext fun u => by rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]]
            rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    calc Qf q ψ ≤ (B + a1 q ψ) + ∑ i : Fin d, ((1 + B) + a3 i q ψ) :=
          add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
      _ = c0 + a1 q ψ + ∑ i, a3 i q ψ := by
          rw [Finset.sum_add_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hc0]; ring
  set K3 : ℝ := ⌈6 * Cc⌉₊ * (((D : ℝ) + Cc * B) + 2) + 1 + 2 * ⌈6 * Cc⌉₊ with hK3
  have hT1 : ∑ q : E, ∑ ψ, w q ψ * a1 q ψ ≤ K3 := by
    have := core (⇑tp) Φ E B Cc hB1 hCc D lab hlab' hEpos ψd hkill' hdom 1 (Or.inl rfl)
      (∀ i, V i) (fun u _ => u)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    simp only [hw, ha1]; ring
  have hT3 : ∀ i : Fin d, ∑ q : E, ∑ ψ, w q ψ * a3 i q ψ ≤ K3 := by
    intro i
    have := core (⇑tp) Φ E B Cc hB1 hCc D lab hlab' hEpos ψd hkill' hdom 3 (Or.inr rfl)
      ((∀ i, V i) × V i)
      (fun a s => ![a.1, Function.update a.1 i a.2, Function.update a.1 i (a.1 i + a.2)] s)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    simp only [hw, ha3, expect_prod']; ring
  have hTot : ∑ q : E, ∑ ψ, w q ψ * Qf q ψ ≤ (1 + 2 * d + (d + 1) * A) * (B + D) := by
    calc ∑ q : E, ∑ ψ, w q ψ * Qf q ψ
        ≤ ∑ q : E, ∑ ψ, w q ψ * (c0 + a1 q ψ + ∑ i, a3 i q ψ) := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun ψ _ => ?_
          by_cases h : ψ ∈ (ψd q).support
          · exact mul_le_mul_of_nonneg_left (hpt q ψ h) (hw0 q ψ)
          · have : ψd q ψ = 0 := by
              by_contra h0; exact h ((PMF.mem_support_iff _ _).2 h0)
            simp [hw, this]
      _ = c0 * (∑ q : E, ∑ ψ, w q ψ) + ∑ q : E, ∑ ψ, w q ψ * a1 q ψ +
            ∑ i : Fin d, ∑ q : E, ∑ ψ, w q ψ * a3 i q ψ := by
          have e : ∀ q ψ, w q ψ * (c0 + a1 q ψ + ∑ i, a3 i q ψ) =
              w q ψ * c0 + w q ψ * a1 q ψ + ∑ i, w q ψ * a3 i q ψ := by
            intro q ψ; rw [mul_add, mul_add, Finset.mul_sum]
          have e2 : ∑ q : E, ∑ ψ, ∑ i : Fin d, w q ψ * a3 i q ψ =
              ∑ i : Fin d, ∑ q : E, ∑ ψ, w q ψ * a3 i q ψ :=
            (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans Finset.sum_comm
          simp only [e, Finset.sum_add_distrib]
          have e3 : ∑ q : E, ∑ ψ, w q ψ * c0 = c0 * ∑ q : E, ∑ ψ, w q ψ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ψ _ => mul_comm _ _
          rw [e2, e3]
      _ ≤ c0 * 1 + K3 + ∑ i : Fin d, K3 := by
          rw [hwsum]
          exact add_le_add (add_le_add le_rfl hT1) (Finset.sum_le_sum fun i _ => hT3 i)
      _ = c0 + (d + 1) * K3 := by simp; ring
      _ ≤ (1 + 2 * d + (d + 1) * A) * (B + D) := by
          have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
          have hK3A : K3 ≤ A * (B + D) := by
            simp only [hK3, hA]
            nlinarith [mul_nonneg hM0 hD0, mul_nonneg hM0 (sub_nonneg.2 hB1),
              mul_nonneg (mul_nonneg hM0 (by linarith : (0 : ℝ) ≤ Cc)) hD0, mul_nonneg hM0 hD0,
              mul_nonneg hM0 (by linarith : (0 : ℝ) ≤ Cc - 1)]
          have : c0 ≤ (1 + 2 * d) * (B + D) := by
            simp only [hc0]; nlinarith [mul_nonneg hd0 hD0, mul_nonneg hd0 (sub_nonneg.2 hB1)]
          nlinarith [mul_nonneg hd0 (mul_nonneg (by positivity : (0:ℝ) ≤ A) (by linarith : (0:ℝ) ≤ B + D))]
  set K : ℝ := (1 + 2 * d + (d + 1) * A) * (B + D) with hK
  obtain ⟨q0, ψ0, hwne, hle⟩ : ∃ (q : E) (ψ : X →ₗ[ZMod p] X), w q ψ ≠ 0 ∧ Qf q ψ ≤ K := by
    by_contra hcon
    push_neg at hcon
    have hex : ∃ (q : E) (ψ : X →ₗ[ZMod p] X), w q ψ ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at hwsum
    obtain ⟨q1, ψ1, h1⟩ := hex
    have key : ∀ q ψ, 0 ≤ w q ψ * (Qf q ψ - K) ∧ (w q ψ ≠ 0 → 0 < w q ψ * (Qf q ψ - K)) := by
      intro q ψ
      by_cases h : w q ψ = 0
      · simp [h]
      · have h' := hcon q ψ h
        have hpos : 0 < w q ψ := lt_of_le_of_ne (hw0 q ψ) (Ne.symm h)
        exact ⟨(mul_pos hpos (by linarith)).le, fun _ => mul_pos hpos (by linarith)⟩
    have hpos : 0 < ∑ q : E, ∑ ψ, w q ψ * (Qf q ψ - K) :=
      Finset.sum_pos' (fun q _ => Finset.sum_nonneg fun ψ _ => (key q ψ).1)
        ⟨q1, Finset.mem_univ _, Finset.sum_pos' (fun ψ _ => (key q1 ψ).1)
          ⟨ψ1, Finset.mem_univ _, (key q1 ψ1).2 h1⟩⟩
    have heq : ∑ q : E, ∑ ψ, w q ψ * (Qf q ψ - K) = ∑ q : E, ∑ ψ, w q ψ * Qf q ψ - K := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ q : E, ∑ ψ, w q ψ * K = K by simp only [← Finset.sum_mul, hwsum, one_mul]]
    linarith
  have hψ0 : ψ0 ∈ (ψd q0).support := by
    rw [PMF.mem_support_iff]
    intro h0
    apply hwne
    simp [hw, h0]
  refine ⟨q0, ψ0, hψ0, fun u => linz (lab (ψ0 (tp u)) q0.1), fun u => ?_, hle⟩
  exact (g_bound Φ H E B Cc hE hH lab hlab' q0.1 q0.2 (ψ0 (tp u)) (hkill' q0 ψ0 hψ0 u)).1


end RestrictedKAP.PIT.AffineSteps.Tail
