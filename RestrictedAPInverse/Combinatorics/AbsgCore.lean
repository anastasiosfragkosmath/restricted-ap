module

public import RestrictedAPInverse.Combinatorics.AbsgInduct

/-!
# [QPU4genab] Theorem 4.1 (abstract Balog-Szemeredi-Gowers): the core, for `X = G`, `K = 1`

The contradiction for `B'` and the theorem itself (arXiv:2601.01682/genu4.tex L1354-L1400).
`AbsgSetup.absg_core` assembles the proof: the set `P` of pairs (`AbsgSetup.exists_P`), the set `B` of the
6-path lemma applied to the graph `Π` (`AbsgSetup.exists_B`), Claim `absBSGarithrich` (`AbsgSetup.rich_claim`),
the set `B'` of elements of `B` with at least `γ N²` triples (`card_bad_le`), and the induction on `ℓ`
(`absgZ_induct`). The exponents are those of `eSeq`, and all thresholds are powers of `u = c/2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace RestrictedAPInverse.Combinatorics

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A : Finset G} {Q : ℕ → Set (G × G × G × G)} {c c' : ℝ}

lemma pow_le_small {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) (m s C : ℕ) (hC : m + s ≤ C) :
    u ^ C ≤ u ^ m / 2 ^ s :=
  (pow_anti hu0 (by linarith) hC).trans (pow_small hu0 hu m s)

/-- **QPU4genab.absg#B-prime-contradiction** ([QPU4genab] L1354-L1357, `X = G`, `K = 1`): the set `R` of
elements `a ∈ B` with fewer than `γ N²` triples `(b, c, d) ∈ B³` with `(a, b, c, d) ∈ 𝒬₃₆` has at most `β N`
elements (otherwise Claim `absBSGarithrich` for `B₁ = B₂ = R` gives too many quadruples). -/
lemma AbsgSetup.card_bad_le (h : AbsgSetup A Q c c') (P : G → G → Prop)
    (hPQ : ∀ x x' y y', P x x' → P y y' → x - x' = y - y' → (x, x', y, y') ∈ Q 6)
    (B : Finset G) (κ β : ℝ) (hκ : 0 < κ) (hβ : 0 < β)
    (hwalk : ∀ b ∈ B, ∀ b' ∈ B, κ * (Fintype.card G : ℝ) ^ 5 ≤
      (#((PiGraph P).finsetWalkLength 6 b b') : ℝ))
    (hc' : c' ≤ (β * β * κ) ^ 2 / 2 ^ 13 / 10) :
    (#(B.filter fun a => ¬ ((β * β * κ) ^ 2 / 2 ^ 14) * (Fintype.card G : ℝ) ^ 2 ≤
      ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ)) : ℝ) ≤ β * Fintype.card G := by
  have hNpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast h.card_pos
  generalize hN : (Fintype.card G : ℝ) = N at *
  obtain ⟨R, hRdef⟩ : ∃ R : Finset G, R = B.filter fun a =>
      ¬ ((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2 ≤ ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ) :=
    ⟨_, rfl⟩
  rw [← hRdef]
  by_contra hnot
  push_neg at hnot
  have hRB : R ⊆ B := by rw [hRdef]; exact filter_subset _ _
  have hRbad : ∀ a ∈ R, ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ) <
      ((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2 := by
    intro a ha
    rw [hRdef, mem_filter] at ha
    exact not_le.1 ha.2
  have hr := h.rich_claim P hPQ R R κ β β hκ hβ hβ (by rw [hN]; exact hnot.le) (by rw [hN]; exact hnot.le)
    (fun b hb b' hb' => by rw [hN]; exact hwalk b (hRB hb) b' (hRB hb')) hc'
  rw [hN] at hr
  obtain ⟨Qr, hQrmem, hQrcard⟩ : ∃ Qr : Finset (G × G × G × G),
      (∀ q, q ∈ Qr ↔ q ∈ Q 36 ∧ q.1 ∈ R ∧ q.2.1 ∈ R ∧ q.2.2.1 ∈ R ∧ q.2.2.2 ∈ R) ∧
      (β * β * κ) ^ 2 / 2 ^ 13 * N ^ 3 ≤ #Qr :=
    ⟨_, fun q => by simp, hr⟩
  -- every `a ∈ R` is the first entry of at most `cnt a` quadruples of `Qr`
  have hfib : ∀ a ∈ R, (#(Qr.filter fun q => q.1 = a) : ℝ) ≤
      ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ) := by
    intro a ha
    have hle : #(Qr.filter fun q => q.1 = a) ≤ (absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard := by
      have hinj : Set.InjOn (fun q : G × G × G × G => (![q.2.1, q.2.2.2, q.2.2.1] : Fin 3 → G))
          (↑(Qr.filter fun q => q.1 = a) : Set (G × G × G × G)) := by
        rintro ⟨q1, q2, q3, q4⟩ hq ⟨q1', q2', q3', q4'⟩ hq' hqq
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hq hq'
        have h1 := congrFun hqq 0
        have h2 := congrFun hqq 1
        have h3 := congrFun hqq 2
        simp at h1 h2 h3
        have e1 : q1 = a := hq.2
        have e2 : q1' = a := hq'.2
        rw [e1, e2, h1, h2, h3]
      have hsub : (↑((Qr.filter fun q => q.1 = a).image
          fun q : G × G × G × G => (![q.2.1, q.2.2.2, q.2.2.1] : Fin 3 → G)) : Set (Fin 3 → G)) ⊆
          absgZ (B : Set G) (Q 36) 0 (fun _ => a) := by
        intro y hy
        simp only [coe_image, Set.mem_image, Finset.mem_coe, mem_filter] at hy
        obtain ⟨⟨q1, q2, q3, q4⟩, ⟨hq, hq1⟩, rfl⟩ := hy
        have hq' := (hQrmem _).1 hq
        simp only at hq1
        rw [absgZ]
        refine ⟨?_, ?_⟩
        · intro j
          fin_cases j
          · exact Finset.mem_coe.2 (hRB hq'.2.2.1)
          · exact Finset.mem_coe.2 (hRB hq'.2.2.2.2)
          · exact Finset.mem_coe.2 (hRB hq'.2.2.2.1)
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          rw [← hq1]
          exact hq'.1
      calc #(Qr.filter fun q => q.1 = a)
          = #((Qr.filter fun q => q.1 = a).image
            fun q : G × G × G × G => (![q.2.1, q.2.2.2, q.2.2.1] : Fin 3 → G)) :=
            (card_image_of_injOn hinj).symm
        _ ≤ _ := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
    exact_mod_cast hle
  have hsum : (#Qr : ℝ) = ∑ a ∈ R, (#(Qr.filter fun q => q.1 = a) : ℝ) := by
    have := card_eq_sum_card_fiberwise (s := Qr) (t := R) (f := fun q : G × G × G × G => q.1)
      (fun q hq => ((hQrmem q).1 hq).2.1)
    exact_mod_cast this
  have hbound : (#Qr : ℝ) ≤ #R * (((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2) := by
    rw [hsum]
    have := sum_le_sum (s := R) (f := fun a => (#(Qr.filter fun q => q.1 = a) : ℝ))
      (g := fun _ => ((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2)
      (fun a ha => (hfib a ha).trans (hRbad a ha).le)
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have hRN : (#R : ℝ) ≤ N := by
    rw [← hN]; exact_mod_cast (card_le_univ R)
  have hγ0 : 0 < ((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2 := by positivity
  have h2 : (β * β * κ) ^ 2 / 2 ^ 13 * N ^ 3 ≤ #R * (((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2) :=
    hQrcard.trans hbound
  have h3 : #R * (((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2) ≤ N * (((β * β * κ) ^ 2 / 2 ^ 14) * N ^ 2) :=
    mul_le_mul_of_nonneg_right hRN hγ0.le
  have hpos : 0 < (β * β * κ) ^ 2 / 2 ^ 14 * N ^ 3 := by positivity
  nlinarith

/-- **QPU4genab.absg** ([QPU4genab] Theorem 4.1, `X = G`, `K = 1`, L1265-L1400): the core of the abstract
Balog-Szemeredi-Gowers theorem. If `c' ≤ (c/2)^{2 e_k + 1500}` there is `A' ⊆ A` of size at least
`(c/2)^{17} N` with `|𝒵_ℓ^{(a)}| ≥ (c/2)^{e_{ℓ}} N^{3ℓ+2}` (Lean index `ℓ`, i.e. `𝒵_{ℓ+1}`) for all `ℓ + 1 ≤ k`
and all `a ∈ A'^{ℓ+1}`. -/
theorem AbsgSetup.absg_core (k : ℕ) (h : AbsgSetup A Q c c') (hc1 : c ≤ 1)
    (hcu : c' ≤ (c / 2) ^ (2 * eSeq k + 1500)) :
    ∃ A' ⊆ A, (c / 2) ^ 17 * (Fintype.card G : ℝ) ≤ #A' ∧
      ∀ ℓ : ℕ, ℓ + 1 ≤ k → ∀ a : Fin (ℓ + 1) → G, (∀ j, a j ∈ A') →
        (c / 2) ^ eSeq ℓ * (Fintype.card G : ℝ) ^ (3 * ℓ + 2) ≤
          (absgZ (A : Set G) (Q 36) ℓ a).ncard := by
  have hc := h.hc
  have hNpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast h.card_pos
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = c / 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu : u ≤ 1 / 2 := by rw [hudef]; linarith
  have hcu2 : c = 2 * u := by rw [hudef]; ring
  rw [← hudef] at hcu ⊢
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * eSeq k + 1500 := ⟨_, rfl⟩
  rw [← hC] at hcu
  -- threshold for the first half
  have hA : c' ≤ 1 / 2 ^ 37 * (c / 16) ^ 11 / 10 := by
    refine hcu.trans ?_
    have h1 : u ^ C ≤ u ^ 11 / 2 ^ 74 := pow_le_small hu0 hu 11 74 C (by omega)
    have h2 : 1 / 2 ^ 37 * (c / 16) ^ 11 / 10 = u ^ 11 / (2 ^ 70 * 10) := by rw [hcu2]; ring
    rw [h2]
    refine h1.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  obtain ⟨P, B, hPQ, hBA, hBsize, hBwalk⟩ := h.exists_B hA
  -- the constants
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 / 2 ^ 37 * (c ^ 2 / 2 ^ 11) ^ 11 := ⟨_, rfl⟩
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = 1 / 2 ^ 5 * (c ^ 2 / 2 ^ 11) := ⟨_, rfl⟩
  rw [← hκdef] at hBwalk
  rw [← hc1def] at hBsize
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = c1 / 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = (β * β * κ) ^ 2 / 2 ^ 14 := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  have hc1pos : 0 < c1 := by rw [hc1def]; positivity
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hγpos : 0 < γ := by rw [hγdef]; positivity
  have hκu : u ^ 158 ≤ κ := by
    have : κ = u ^ 22 / 2 ^ 136 := by rw [hκdef, hcu2]; ring
    rw [this]
    exact pow_le_small hu0 hu 22 136 158 (by norm_num)
  have hc1u : u ^ 16 ≤ c1 := by
    have : c1 = u ^ 2 / 2 ^ 14 := by rw [hc1def, hcu2]; ring
    rw [this]
    exact pow_le_small hu0 hu 2 14 16 (by norm_num)
  have hβu : u ^ 17 ≤ β := by
    rw [hβdef]
    have : u ^ 17 = u ^ 16 * u := by ring
    rw [this]
    have h1 : u ^ 16 * u ≤ u ^ 16 * (1 / 2) := mul_le_mul_of_nonneg_left hu (by positivity)
    linarith
  have hββκ : u ^ 192 ≤ β * β * κ := by
    have h1 : u ^ 17 * u ^ 17 ≤ β * β := mul_le_mul hβu hβu (by positivity) hβpos.le
    have h2 := mul_le_mul h1 hκu (by positivity) (by positivity)
    have h3 : u ^ 17 * u ^ 17 * u ^ 158 = u ^ 192 := by ring
    rwa [h3] at h2
  have hsq : u ^ 384 ≤ (β * β * κ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hββκ 2
    have h3 : (u ^ 192) ^ 2 = u ^ 384 := by ring
    rwa [h3] at this
  have hγu : u ^ 398 ≤ γ := by
    rw [hγdef]
    have h1 : u ^ 398 ≤ u ^ 384 / 2 ^ 14 := pow_le_small hu0 hu 384 14 398 (by norm_num)
    exact h1.trans (div_le_div_of_nonneg_right hsq (by positivity))
  -- the threshold for `rich_claim` with `β₁ = β₂ = β`
  have hcβ : c' ≤ (β * β * κ) ^ 2 / 2 ^ 13 / 10 := by
    refine hcu.trans ?_
    have h1 : u ^ C ≤ u ^ 384 / 2 ^ 17 := pow_le_small hu0 hu 384 17 C (by omega)
    refine h1.trans ?_
    have h2 : u ^ 384 / 2 ^ 17 ≤ u ^ 384 / 2 ^ 13 / 10 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
    exact h2.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity))
      (by positivity))
  have hadd36 : ∀ q ∈ Q 36, q.1 + q.2.2.2 = q.2.1 + q.2.2.1 :=
    fun q hq => (h.quad 36 (by norm_num) le_rfl q hq).2.2.2.2
  have hrich : ∀ (W W' : Finset G), W ⊆ B → W' ⊆ B → ∀ β₁ β₂ : ℝ, 0 < β₁ → 0 < β₂ →
      β₁ * (Fintype.card G : ℝ) ≤ #W → β₂ * (Fintype.card G : ℝ) ≤ #W' →
      c' ≤ (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 / 10 →
      (β₁ * β₂ * κ) ^ 2 / 2 ^ 13 * (Fintype.card G : ℝ) ^ 3 ≤
        #(univ.filter fun q : G × G × G × G =>
          q ∈ Q 36 ∧ q.1 ∈ W ∧ q.2.1 ∈ W ∧ q.2.2.1 ∈ W' ∧ q.2.2.2 ∈ W') :=
    fun W W' hW hW' β₁ β₂ h1 h2 hs1 hs2 hc'' =>
      h.rich_claim P hPQ W W' κ β₁ β₂ hκpos h1 h2 hs1 hs2
        (fun b hb b' hb' => hBwalk b (hW hb) b' (hW' hb')) hc''
  -- the set `B'`
  have hRle := h.card_bad_le P hPQ B κ β hκpos hβpos hBwalk hcβ
  rw [← hγdef] at hRle
  obtain ⟨B', hB'def⟩ : ∃ B' : Finset G, B' = B.filter fun a =>
      γ * (Fintype.card G : ℝ) ^ 2 ≤ ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ) := ⟨_, rfl⟩
  have hB'B : B' ⊆ B := by rw [hB'def]; exact filter_subset _ _
  have hB'size : β * (Fintype.card G : ℝ) ≤ #B' := by
    have := card_filter_add_card_filter_not (s := B)
      (fun a => γ * (Fintype.card G : ℝ) ^ 2 ≤ ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ))
    have h2 : ((#B' : ℝ)) + #(B.filter fun a => ¬ γ * (Fintype.card G : ℝ) ^ 2 ≤
        ((absgZ (B : Set G) (Q 36) 0 (fun _ => a)).ncard : ℝ)) = #B := by
      rw [hB'def]; exact_mod_cast this
    have h3 : c1 = 2 * β := by rw [hβdef]; ring
    rw [h3] at hBsize
    linarith only [h2, hRle, hBsize]
  refine ⟨B', hB'B.trans hBA, ?_, ?_⟩
  · have : u ^ 17 * (Fintype.card G : ℝ) ≤ β * Fintype.card G :=
      mul_le_mul_of_nonneg_right hβu hNpos.le
    exact this.trans hB'size
  · intro ℓ hℓ a ha
    have hind := absgZ_induct B B' (Q 36) hadd36 κ γ c' hκpos hγpos k
      (fun a ha => by
        rw [hB'def, mem_filter] at ha
        exact ha.2) hrich (by
      intro ℓ' hℓ'
      refine hcu.trans ?_
      have hd : u ^ eSeq ℓ' ≤ deltaSeq κ γ ℓ' := deltaSeq_ge hu0 hu hκu hγu ℓ'
      have hx : u ^ (eSeq ℓ' + 556) / 4 ≤ deltaSeq κ γ ℓ' * γ * κ / 4 := by
        have h1 : u ^ eSeq ℓ' * u ^ 398 * u ^ 158 ≤ deltaSeq κ γ ℓ' * γ * κ := by
          have hγ0 : 0 ≤ γ := hγpos.le
          have hd0 : 0 ≤ deltaSeq κ γ ℓ' := (deltaSeq_pos hκpos hγpos ℓ').le
          have := mul_le_mul (mul_le_mul hd hγu (by positivity) hd0) hκu (by positivity)
            (mul_nonneg hd0 hγ0)
          exact this
        have h2 : u ^ eSeq ℓ' * u ^ 398 * u ^ 158 = u ^ (eSeq ℓ' + 556) := by ring
        rw [h2] at h1
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hx2 : (u ^ (eSeq ℓ' + 556) / 4) ^ 2 ≤ (deltaSeq κ γ ℓ' * γ * κ / 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx 2
      have hmono : eSeq ℓ' ≤ eSeq k := eSeq_mono (by omega)
      have h1 : u ^ C ≤ u ^ (2 * eSeq ℓ' + 1112) / 2 ^ 21 :=
        pow_le_small hu0 hu (2 * eSeq ℓ' + 1112) 21 C (by omega)
      refine h1.trans ?_
      have h2 : (u ^ (eSeq ℓ' + 556) / 4) ^ 2 = u ^ (2 * eSeq ℓ' + 1112) / 16 := by ring
      rw [h2] at hx2
      have h3 : u ^ (2 * eSeq ℓ' + 1112) / 2 ^ 21 ≤ u ^ (2 * eSeq ℓ' + 1112) / 16 / 2 ^ 13 / 10 := by
        rw [div_div, div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
      refine h3.trans ?_
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hx2 (by positivity)) (by positivity))
      ℓ hℓ a ha
    have hd : u ^ eSeq ℓ ≤ deltaSeq κ γ ℓ := deltaSeq_ge hu0 hu hκu hγu ℓ
    have hN3 : 0 ≤ (Fintype.card G : ℝ) ^ (3 * ℓ + 2) := by positivity
    calc u ^ eSeq ℓ * (Fintype.card G : ℝ) ^ (3 * ℓ + 2)
        ≤ deltaSeq κ γ ℓ * (Fintype.card G : ℝ) ^ (3 * ℓ + 2) := mul_le_mul_of_nonneg_right hd hN3
      _ ≤ (absgZ (B : Set G) (Q 36) ℓ a).ncard := hind
      _ ≤ (absgZ (A : Set G) (Q 36) ℓ a).ncard := by
        exact_mod_cast Set.ncard_le_ncard (absgZ_mono (Finset.coe_subset.2 hBA) (Q 36) ℓ a)
          (Set.toFinite _)

end RestrictedAPInverse.Combinatorics
