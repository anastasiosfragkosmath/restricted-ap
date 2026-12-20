module

public import RestrictedKAP.PIT.GenStmts

/-!
# `UH_d` from its components ([U, Theorem 7.1], the assembly)

`uhStmt_of_components`: the unary reduction `UHStmt p d` ([H, Definition 2.2]) follows from

* `RegStmt p d` (the ledger; proved from the lower arities, `regStmt_of_lower`),
* `UInitStmt p d` (level `0`),
* `UStageStmt p d` ([U, Corollary 6.2]),
* `UOutStmt p d` (the conclusion).

The proof is the proof of [U, Theorem 7.1]: the types are removed in the order of increasing
potential (`liveSeq`), the constants `β_j`, `q_j`, `r_j` are chosen as in (i)-(iii) there
(`uβ`, `uQ`, `ur`), and the chain is `reach_chain`.  No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox)

/-! ### The constants of [U, Theorem 7.1] (i) -/

/-- `β_j` as a function of `r_{j-1}`. -/
def uβ (ε A₁ : ℝ) (N : ℕ) (r : ℝ) : ℝ := min 1 (ε / (2 * (N + 1) * A₁ ^ N * r))

/-- `q_j = ⌈1/β_j⌉`. -/
def uQ (ε A₁ : ℝ) (N : ℕ) (r : ℝ) : ℕ := ⌈1 / uβ ε A₁ N r⌉₊

/-- `r_j`: `r_0 = 1`, `r_j = (1 + (q_j + 1) D₁) r_{j-1}`. -/
def ur (ε A₁ D₁ : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (1 + ((uQ ε A₁ N (ur ε A₁ D₁ N j) : ℝ) + 1) * D₁) * ur ε A₁ D₁ N j

theorem ur_ge_one {ε A₁ D₁ : ℝ} (hD : 0 ≤ D₁) (N : ℕ) : ∀ j, 1 ≤ ur ε A₁ D₁ N j
  | 0 => le_rfl
  | j + 1 => by
    have h := ur_ge_one (ε := ε) (A₁ := A₁) hD N j
    have h1 : (1 : ℝ) ≤ 1 + ((uQ ε A₁ N (ur ε A₁ D₁ N j) : ℝ) + 1) * D₁ := by
      have : (0 : ℝ) ≤ ((uQ ε A₁ N (ur ε A₁ D₁ N j) : ℝ) + 1) * D₁ := by positivity
      linarith
    show 1 ≤ (1 + ((uQ ε A₁ N (ur ε A₁ D₁ N j) : ℝ) + 1) * D₁) * ur ε A₁ D₁ N j
    nlinarith

theorem uβ_pos {ε A₁ r : ℝ} (hε : 0 < ε) (hA : 0 < A₁) (hr : 0 < r) (N : ℕ) :
    0 < uβ ε A₁ N r := by
  unfold uβ
  exact lt_min one_pos (by positivity)

theorem uβ_le_one (ε A₁ r : ℝ) (N : ℕ) : uβ ε A₁ N r ≤ 1 := min_le_left _ _

theorem uβ_mul_le {ε A₁ r : ℝ} (hε : 0 < ε) (hA : 0 < A₁) (hr : 0 < r) (N : ℕ) :
    uβ ε A₁ N r * r ≤ ε / (2 * (N + 1) * A₁ ^ N) := by
  have h : uβ ε A₁ N r ≤ ε / (2 * (N + 1) * A₁ ^ N * r) := min_le_right _ _
  calc uβ ε A₁ N r * r ≤ ε / (2 * (N + 1) * A₁ ^ N * r) * r :=
        mul_le_mul_of_nonneg_right h hr.le
    _ = ε / (2 * (N + 1) * A₁ ^ N) := by field_simp

/-- **[U, Theorem 7.1]**: `UH_d` from the ledger, the level `0`, the stage and the conclusion. -/
theorem uhStmt_of_components {p d : ℕ} [Fact p.Prime] (hreg : RegStmt p d)
    (hinit : UInitStmt p d) (hstage : UStageStmt p d) (hout : UOutStmt p d) : UHStmt p d := by
  classical
  obtain ⟨Ls, As, hLs, hAs, hregall⟩ := hreg
  obtain ⟨A₁, Cc, Lc, D₁, hA₁, hCc, hLc, hD₁, hst⟩ := hstage
  intro ε hε hε1
  have hA0 : 0 < A₁ := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (allTypes d).card := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ → ℝ, r = ur ε A₁ D₁ N := ⟨_, rfl⟩
  have r0 : r 0 = 1 := by rw [hrdef]; rfl
  have rs : ∀ j, r (j + 1) = (1 + ((uQ ε A₁ N (r j) : ℝ) + 1) * D₁) * r j := fun j => by
    rw [hrdef]; rfl
  have r1 : ∀ j, 1 ≤ r j := fun j => by rw [hrdef]; exact ur_ge_one hD₁ N j
  have rpos : ∀ j, 0 < r j := fun j => lt_of_lt_of_le one_pos (r1 j)
  obtain ⟨β, hβdef⟩ : ∃ β : ℕ → ℝ, β = fun j => uβ ε A₁ N (r j) := ⟨_, rfl⟩
  have hβ : ∀ j, β j = uβ ε A₁ N (r j) := fun j => by rw [hβdef]
  have βpos : ∀ j, 0 < β j := fun j => by rw [hβ]; exact uβ_pos hε hA0 (rpos j) N
  have βle : ∀ j, β j ≤ 1 := fun j => by rw [hβ]; exact uβ_le_one _ _ _ _
  have βr : ∀ j, β j * r j ≤ ε / (2 * (N + 1) * A₁ ^ N) := fun j => by
    rw [hβ]; exact uβ_mul_le hε hA0 (rpos j) N
  let Q : ℕ → ℕ := fun j => ⌈1 / β j⌉₊
  have hQ : ∀ j, Q j = ⌈1 / β j⌉₊ := fun j => rfl
  have hQu : ∀ j, uQ ε A₁ N (r j) = Q j := fun j => by rw [hQ, hβ]; rfl
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ j ∈ Finset.range N, r j := ⟨_, rfl⟩
  have hSr0 : 0 ≤ Sr := by rw [hSr]; exact Finset.sum_nonneg fun j _ => (rpos j).le
  have hX : (1 : ℝ) ≤ A₁ ^ N := one_le_pow₀ hA₁
  have hX0 : (0 : ℝ) < A₁ ^ N := by linarith
  -- the threshold
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = max (max Lc Ls) (2 * A₁ ^ N * Cc * Sr / ε) := ⟨_, rfl⟩
  have hLcL : Lc ≤ L := by rw [hLdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hLsL : Ls ≤ L := by rw [hLdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hL0 : 0 < L := by linarith
  have hLε : 2 * A₁ ^ N * Cc * Sr ≤ ε * L := by
    have : 2 * A₁ ^ N * Cc * Sr / ε ≤ L := by rw [hLdef]; exact le_max_right _ _
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = As * L + 1 := ⟨_, rfl⟩
  have hω : 1 ≤ ω := by
    have := mul_nonneg hAs hL0.le
    linarith
  have hRegOK : RegOK p d L ω := hregall L ω hLsL (le_of_eq hωdef.symm)
  have hωp : (0 : ℝ) ≤ ω ^ (d - 2) := pow_nonneg (by linarith) _
  obtain ⟨L₁, hL₁def⟩ : ∃ L₁ : ℝ, L₁ = max (max L 1) (2 ^ (d + 1) * ω ^ (d - 2)) := ⟨_, rfl⟩
  have hLL₁ : L ≤ L₁ := by rw [hL₁def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h1L₁ : 1 ≤ L₁ := by rw [hL₁def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hNL₁ : 2 ^ (d + 1) * ω ^ (d - 2) ≤ L₁ := by rw [hL₁def]; exact le_max_right _ _
  obtain ⟨NA, hNA⟩ : ∃ NA : ℕ, NA = ∑ j ∈ Finset.range N, (Q j + 1) := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ NB : ℕ, NB = ∏ j ∈ Finset.range N, (Q j + 1) := ⟨_, rfl⟩
  have hNB0 : 0 < NB := by rw [hNB]; exact Finset.prod_pos fun j _ => Nat.succ_pos _
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ,
      Wc = ∑ j ∈ Finset.range N, ((Q j : ℝ) + 1) * r j * ω ^ (d - 2) := ⟨_, rfl⟩
  have hWc0 : 0 ≤ Wc := by
    rw [hWc]
    exact Finset.sum_nonneg fun j _ => by have := (rpos j).le; positivity
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = max 1 (max (r N) (2 * Wc)) := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁def]; exact le_max_left _ _
  have hC₁r : r N ≤ C₁ := by rw [hC₁def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hC₁W : 2 * Wc ≤ C₁ := by rw [hC₁def]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L₁, C₁, max NA NB, h1L₁, hC₁1, le_trans hNB0 (le_max_right _ _), ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs₁ ρ hρ
  have hsL : StrongList p L J₀ φ₀ := strongList_anti hLL₁ hs₁
  obtain ⟨R0, hR0def⟩ : ∃ R0 : ℕ, R0 = ⌊ρ⌋₊ := ⟨_, rfl⟩
  have hR0 : (R0 : ℝ) ≤ ρ := by rw [hR0def]; exact Nat.floor_le (by linarith)
  have hR00 : (0 : ℝ) ≤ (R0 : ℝ) := Nat.cast_nonneg _
  obtain ⟨S₀, hlive0, hcap0, hw0, hrow0⟩ := hinit G Λ T hT m₀ J₀ φ₀ L hsL R0
  -- the chain
  obtain ⟨Wj, hWjdef⟩ : ∃ Wj : ℕ → ℝ, Wj = fun j =>
      ∑ i ∈ Finset.range j, ((Q i : ℝ) + 1) * r i * ω ^ (d - 2) * R0 := ⟨_, rfl⟩
  have hWj0 : Wj 0 = 0 := by rw [hWjdef]; simp
  have hWjs : ∀ j, Wj (j + 1) = Wj j + ((Q j : ℝ) + 1) * r j * ω ^ (d - 2) * R0 := fun j => by
    rw [hWjdef]; exact Finset.sum_range_succ _ _
  have hWjN : Wj N = Wc * R0 := by rw [hWjdef, hWc, Finset.sum_mul]
  let has : UState T J₀ φ₀ L → Λ → Prop := fun s h => s.has h
  let cost : UState T J₀ φ₀ L → Λ → ℝ := fun s h => (s.cost h : ℝ)
  let good : Submodule (ZMod p) Λ → Prop := fun 𝒦 => ∀ a ∈ 𝒦, RelRankLE p J₀ φ₀ (T a) R0
  let Lv : ℕ → UState T J₀ φ₀ L → Prop := fun j s => s.live = liveSeq d j ∧ s.cap = r j * R0
  let Iv : ℕ → UState T J₀ φ₀ L → Prop := fun j s => wlen ω s.J ≤ wlen ω J₀ + Wj j
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, δ = fun j => (β j * r j + Cc * r j / L) * R0 := ⟨_, rfl⟩
  have hδ : ∀ j, δ j = (β j * r j + Cc * r j / L) * R0 := fun j => by rw [hδdef]
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    rw [hδ]
    have := (βpos j).le
    have := (rpos j).le
    positivity
  have base : Reach has cost good (Lv 0) (Iv 0) 0 1 0 := by
    refine ⟨fun _ => S₀, fun _ => ⟨hlive0, by rw [hcap0, r0, one_mul]⟩, fun 𝒦 _ h𝒦 => ?_⟩
    refine ⟨(fun i => i.elim0, 0), fun h hh => (hrow0 h (h𝒦 h hh)).1, ?_, ?_⟩
    · show wlen ω S₀.J ≤ wlen ω J₀ + Wj 0
      rw [hw0, hWj0, add_zero]
    · rw [mul_zero]
      refine Finset.sum_nonpos fun h _ => ?_
      show ((S₀.cost h : ℕ) : ℝ) ≤ 0
      rw [(hrow0 h (h𝒦 h h.2)).2]
      simp
  have step : ∀ j, j < N → Step (p := p) has cost (Lv j) (Lv (j + 1)) (Iv j) (Iv (j + 1))
      (Q j + 1) (Q j + 1) A₁ (δ j) := by
    intro j hj s hLvs
    obtain ⟨hlive, hcap⟩ := hLvs
    have hne : (liveSeq d j).Nonempty := liveSeq_nonempty (hN ▸ hj)
    obtain ⟨nxt, hnxt, hgood⟩ := hst (β j) (βpos j) (βle j) L ω hLcL hω hRegOK G Λ T hT m₀ J₀ φ₀
      s (pick (liveSeq d j)) (by rw [hlive]; exact fun P' h => liveSeq_isType h)
      (by rw [hlive]; exact pick_mem hne) (by rw [hlive]; exact pick_min hne)
      (by rw [hlive]; exact fun P'' h1 h2 => liveSeq_up j _ (pick_mem hne) P'' h1 h2)
      (by rw [hcap]; exact mul_nonneg (rpos j).le hR00)
    refine ⟨nxt, fun c => ⟨by rw [(hnxt c).1, hlive]; rfl, ?_⟩, fun 𝒦 _ h𝒦 hinv => ?_⟩
    · rw [(hnxt c).2, hcap, rs, hQu, hQ j]
      ring
    · obtain ⟨c, h1, h2, h3⟩ := hgood 𝒦 h𝒦
      refine ⟨c, h1, ?_, ?_⟩
      · show wlen ω (nxt c).J ≤ wlen ω J₀ + Wj (j + 1)
        have hinv' : wlen ω s.J ≤ wlen ω J₀ + Wj j := hinv
        rw [hWjs]
        rw [hcap, ← hQ j] at h2
        have e : ((Q j : ℝ) + 1) * (r j * R0) * ω ^ (d - 2) =
            ((Q j : ℝ) + 1) * r j * ω ^ (d - 2) * R0 := by ring
        linarith
      · rw [hcap] at h3
        refine h3.trans (le_of_eq ?_)
        rw [hδ]
        show A₁ * ∑ h : 𝒦, (s.cost h : ℝ) + _ = A₁ * ∑ h : 𝒦, (s.cost h : ℝ) + _
        congr 1
        ring
  have hchain := reach_chain (Lv := Lv) (Iv := Iv) hA₁ hδ0 (le_refl (0 : ℝ)) N base step
  rw [zero_add, one_mul, zero_add, ← hNA, ← hNB] at hchain
  obtain ⟨dec, hLv, hdec⟩ := reach_repack (N := max NA NB) (le_max_left _ _) (le_max_right _ _)
    hNB0 hchain
  -- the error
  have herr : A₁ ^ N * ∑ j ∈ Finset.range N, δ j ≤ ε * ρ := by
    have h1 : ∑ j ∈ Finset.range N, β j * r j ≤ N * (ε / (2 * (N + 1) * A₁ ^ N)) := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) => βr j
      simpa using this
    have h2 : ∑ j ∈ Finset.range N, Cc * r j / L = Cc * Sr / L := by
      rw [hSr, Finset.mul_sum, Finset.sum_div]
    have h3 : ∑ j ∈ Finset.range N, δ j =
        (∑ j ∈ Finset.range N, β j * r j + Cc * Sr / L) * R0 := by
      rw [← h2, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => hδ j
    have h4 : A₁ ^ N * ((N : ℝ) * (ε / (2 * (N + 1) * A₁ ^ N))) ≤ ε / 2 := by
      have e : A₁ ^ N * ((N : ℝ) * (ε / (2 * (N + 1) * A₁ ^ N))) = ε / 2 * (N / (N + 1)) := by
        field_simp
      rw [e]
      have : (N : ℝ) / (N + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    have h5 : A₁ ^ N * (Cc * Sr / L) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hL0]
      linarith
    have h6 : A₁ ^ N * (∑ j ∈ Finset.range N, β j * r j + Cc * Sr / L) ≤ ε := by
      have := mul_le_mul_of_nonneg_left h1 hX0.le
      nlinarith
    have h7 : 0 ≤ A₁ ^ N * (∑ j ∈ Finset.range N, β j * r j + Cc * Sr / L) := by
      refine mul_nonneg hX0.le (add_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity))
      exact mul_nonneg (βpos j).le (rpos j).le
    rw [h3, ← mul_assoc]
    calc A₁ ^ N * (∑ j ∈ Finset.range N, β j * r j + Cc * Sr / L) * R0
        ≤ A₁ ^ N * (∑ j ∈ Finset.range N, β j * r j + Cc * Sr / L) * ρ :=
          mul_le_mul_of_nonneg_left hR0 h7
      _ ≤ ε * ρ := mul_le_mul_of_nonneg_right h6 (by linarith)
  -- the output lists
  have hout' : ∀ c, ∃ (n : ℕ) (Jn : Fin n → Finset (Fin d))
      (φn : Fin n → (∀ i, G i) → ZMod p), ProperFactors p Jn φn ∧ (Iv N (dec c) →
        (n : ℝ) ≤ 2 * Wj N ∧ ∀ h, (dec c).has h → ∃ B : Box p G,
          (bcodim B : ℝ) ≤ (dec c).cap ∧
            UHRow (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) B ((dec c).cost h)) := by
    intro c
    by_cases hI : Iv N (dec c)
    · obtain ⟨n, Jn, φn, h1, h2, h3⟩ := hout L₁ L ω (Wj N) hω hNL₁ G Λ T hT m₀ J₀ φ₀ hs₁
        (dec c) (by rw [(hLv c).1, hN]; exact liveSeq_last) hI
      exact ⟨n, Jn, φn, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun h => absurd h hI⟩
  choose n Jn φn hP hgood using hout'
  refine ⟨n, Jn, φn, fun K hK => ?_⟩
  obtain ⟨c, hhas, hinv, hsum⟩ := hdec K (by rw [← hR0def] at hK; exact hK)
  obtain ⟨hn, hrows⟩ := hgood c hinv
  have : Nonempty (Box p G) := ⟨fun _ => ⊤⟩
  choose! B hB using hrows
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  refine ⟨c, ?_, hP c, B, fun a => (dec c).cost a, fun a ha => ⟨?_, (hB a (hhas a ha)).2⟩, ?_⟩
  · rw [hWjN] at hn
    calc (n c : ℝ) ≤ 2 * (Wc * R0) := hn
      _ ≤ 2 * Wc * ρ := by nlinarith
      _ ≤ C₁ * ρ := mul_le_mul_of_nonneg_right hC₁W hρ0
  · refine (hB a (hhas a ha)).1.trans ?_
    rw [(hLv c).2]
    calc r N * R0 ≤ r N * ρ := mul_le_mul_of_nonneg_left hR0 (rpos N).le
      _ ≤ C₁ * ρ := mul_le_mul_of_nonneg_right hC₁r hρ0
  · exact (hsum.trans (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _))).trans
      (le_of_eq (by ring))

end RestrictedKAP.PIT.Gen
