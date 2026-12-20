module

public import RestrictedKAP.PIT.GenUH

/-!
# The mean halving at arity `d` from `UH_d` ([H, Theorem 2.3], the assembly)

`meanHalving_of_components`: `∃ L₀ C₀ N, RawHalvingMean p d L₀ C₀ N` (the statement `H_d` of
[H, Definition 2.1]) follows from

* `UHStmt p d` (the unary reduction, [H, Definition 2.2]),
* `RegStmt p d` (the ledger),
* `HInitStmt p d` (level `0`), `HStageStmt p d` ([H, Corollary 6.4], one shift per slot),
  `HOutStmt p d` (the output).

The proof is [H, §7]: the constants `ε, β, L, ω, L₀, N, C₀` are chosen as in (i)-(iv) there, the
`d` shifts are chained by `reach_chain`, and the mean cost of the last level is `≤ ρ / 4`.
No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.RanSteps.Ledger
  RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14S16 (yBox)

/-- **[H, Theorem 2.3]**: the mean halving at arity `d` from `UH_d`, the ledger, the level `0`,
the shift stage and the output. -/
theorem meanHalving_of_components {p d : ℕ} [Fact p.Prime] (hUH : UHStmt p d)
    (hreg : RegStmt p d) (hinit : HInitStmt p d) (hstage : HStageStmt p d)
    (hout : HOutStmt p d) (hd2 : 2 ≤ d) :
    ∃ (L₀ C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ (N : ℝ) ≤ C₀ ∧ RawHalvingMean p d L₀ C₀ N := by
  classical
  obtain ⟨Ls, As, hLs, hAs, hregall⟩ := hreg
  obtain ⟨A, Cpe, Lpe, hA, hCpe, hLpe, hst⟩ := hstage
  have hA0 : 0 < A := by linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (3 * A) ^ d := ⟨_, rfl⟩
  have hX : 1 ≤ X := by rw [hXdef]; exact one_le_pow₀ (by linarith)
  have hX0 : 0 < X := by linarith
  -- (i)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (12 * X) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    linarith
  have hXε : X * ε = 1 / 12 := by rw [hεdef]; field_simp
  obtain ⟨L₁, C₁, N₁, hL₁, hC₁, hN₁, hUH'⟩ := hUH ε hε hε1
  have hC₁0 : 0 < C₁ := by linarith
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  -- (ii)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min 1 (1 / (12 * X * (d + 1) * A * 2 ^ d * C₁)) := ⟨_, rfl⟩
  have βpos : 0 < β := by rw [hβdef]; exact lt_min one_pos (by positivity)
  have βle : β ≤ 1 := by rw [hβdef]; exact min_le_left _ _
  have hβb : X * (d * (A * β * 2 ^ d * C₁)) ≤ 1 / 12 := by
    have h1 : β ≤ 1 / (12 * X * (d + 1) * A * 2 ^ d * C₁) := by rw [hβdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = X * A * β * 2 ^ d * C₁ := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have h2 : 12 * ((d : ℝ) + 1) * u ≤ 1 := by
      have e : 12 * ((d : ℝ) + 1) * u = β * (12 * X * (d + 1) * A * 2 ^ d * C₁) := by
        rw [hu]; ring
      rw [e]; exact h1
    have e2 : X * (d * (A * β * 2 ^ d * C₁)) = d * u := by rw [hu]; ring
    rw [e2]
    nlinarith [mul_nonneg hd0 hu0]
  let Q : ℕ := ⌈1 / β⌉₊
  have hQdef : Q = ⌈1 / β⌉₊ := rfl
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  -- (iii)
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = 2 ^ d * Cpe *
      (d * (((Q : ℝ) + d) * 2 ^ d * C₁) + ((Q : ℝ) + 4 * d) * (2 ^ d * C₁)) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKcdef]; positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = max (max Lpe Ls) (12 * X * (d + 1) * Kc) := ⟨_, rfl⟩
  have hLpeL : Lpe ≤ L := by rw [hLdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hLsL : Ls ≤ L := by rw [hLdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hL0 : 0 < L := by linarith
  have hLK : X * (d * (Kc / L)) ≤ 1 / 12 := by
    have h1 : 12 * X * (d + 1) * Kc ≤ L := by rw [hLdef]; exact le_max_right _ _
    have e : X * (d * (Kc / L)) = X * d * Kc / L := by ring
    rw [e, div_le_iff₀ hL0]
    have h2 : 0 ≤ X * Kc := by positivity
    nlinarith
  -- (iv)
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = As * L + 1 := ⟨_, rfl⟩
  have hω : 1 ≤ ω := by
    have := mul_nonneg hAs hL0.le
    linarith
  have hRegOK : RegOK p d L ω := hregall L ω hLsL (le_of_eq hωdef.symm)
  have hωp : (0 : ℝ) ≤ ω ^ (d - 2) := pow_nonneg (by linarith) _
  obtain ⟨L₀, hL₀def⟩ : ∃ L₀ : ℝ, L₀ = max (max L₁ L) (2 ^ (d + 1) * ω ^ (d - 2)) := ⟨_, rfl⟩
  have hL₁L₀ : L₁ ≤ L₀ := by rw [hL₀def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hLL₀ : L ≤ L₀ := by rw [hL₀def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hNL₀ : 2 ^ (d + 1) * ω ^ (d - 2) ≤ L₀ := by rw [hL₀def]; exact le_max_right _ _
  obtain ⟨NA, hNA⟩ : ∃ NA : ℕ, NA = N₁ + ∑ _j ∈ Finset.range d, (Q + 1) := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ NB : ℕ, NB = N₁ * ∏ _j ∈ Finset.range d, (Q + 1) := ⟨_, rfl⟩
  have hNB0 : 0 < NB := by
    rw [hNB]
    exact Nat.mul_pos hN₁ (Finset.prod_pos fun j _ => Nat.succ_pos _)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max NA NB := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hNdef]; exact lt_of_lt_of_le hNB0 (le_max_right _ _)
  obtain ⟨Cn, hCndef⟩ : ∃ Cn : ℝ, Cn = 2 * (((d : ℝ) + 1) * (4 ^ d * C₁ * ω ^ (d - 2))) +
      d * (((Q : ℝ) + d) * 2 ^ d * C₁) := ⟨_, rfl⟩
  have hCn0 : 0 ≤ Cn := by rw [hCndef]; positivity
  refine ⟨L₀, max (N : ℝ) Cn + 1, N, by positivity, by linarith [le_max_left (N : ℝ) Cn], ?_⟩
  intro G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs ρ hρ
  by_cases hρ1 : ρ < 1
  · -- small `ρ`: nothing to do
    have hfl : ⌊ρ⌋₊ = 0 := Nat.floor_eq_zero.2 hρ1
    refine ⟨fun _ => 0, fun _ j => j.elim0, fun _ j => j.elim0, fun K hK =>
      ⟨(fun _ => 0, ⟨0, hN0⟩), by simp; positivity, fun j => j.elim0, fun _ => 0,
        fun a ha => ?_, by simp; positivity⟩⟩
    have := hK a ha
    rw [hfl] at this
    exact relRankLE_of_genLE (genLE_append_left _ _ _ _) this
  push Not at hρ1
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  have hs₁ : StrongList p L₁ J₀ φ₀ := strongList_anti hL₁L₀ hs
  obtain ⟨n1, Jn1, φn1, hUHK⟩ := hUH' G Λ T hT m₀ J₀ φ₀ hs₁ ρ hρ1
  obtain ⟨R0, hR0def⟩ : ∃ R0 : ℝ, R0 = C₁ * ρ := ⟨_, rfl⟩
  have hR00 : 0 ≤ R0 := by rw [hR0def]; positivity
  -- the states of level `0`
  have h0 : ∀ u, ∃ S : HState T J₀ φ₀ L, (S.lev = 0 ∧ S.cap = R0) ∧
      (ProperFactors p (Jn1 u) (φn1 u) → S.fcost = 0 ∧
        wlen ω S.J ≤ wlen ω J₀ + n1 u * ω ^ (d - 2) ∧
        ∀ (h : Λ) (B : Box p G) (k : ℕ), (bcodim B : ℝ) ≤ R0 →
          UHRow (Fin.append J₀ (Jn1 u)) (Fin.append φ₀ (φn1 u)) (T h) B k →
            S.has h ∧ S.rcost h ≤ k) := by
    intro u
    by_cases hP : ProperFactors p (Jn1 u) (φn1 u)
    · obtain ⟨S, a, b, c, e, f⟩ := hinit L ω hω hRegOK G Λ T hT m₀ J₀ φ₀ hs.1 (n1 u) (Jn1 u)
        (φn1 u) hP R0
      exact ⟨S, ⟨a, b⟩, fun _ => ⟨c, e, f⟩⟩
    · obtain ⟨S, a, b, -⟩ := hinit L ω hω hRegOK G Λ T hT m₀ J₀ φ₀ hs.1 0 (fun j => j.elim0)
        (fun j => j.elim0) (fun j => j.elim0) R0
      exact ⟨S, ⟨a, b⟩, fun h => absurd h hP⟩
  choose S0 hS0lev hS0 using h0
  -- the chain
  let has : HState T J₀ φ₀ L → Λ → Prop := fun s h => s.has h
  let cost : HState T J₀ φ₀ L → Λ → ℝ := fun s h => (s.rcost h : ℝ)
  let good : Submodule (ZMod p) Λ → Prop := fun 𝒦 => ∀ a ∈ 𝒦, RelRankLE p J₀ φ₀ (T a) ⌊ρ⌋₊
  let Lv : ℕ → HState T J₀ φ₀ L → Prop := fun j s => s.lev = j ∧ s.cap = 2 ^ j * R0
  let Iv : ℕ → HState T J₀ φ₀ L → Prop := fun j s =>
    wlen ω s.J ≤ wlen ω J₀ + ((j : ℝ) + 1) * (4 ^ d * R0 * ω ^ (d - 2)) ∧
      (s.fcost : ℝ) ≤ j * (((Q : ℝ) + d) * 2 ^ d * R0)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (A * β * 2 ^ d * C₁ + Kc / L) * ρ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have base : Reach has cost good (Lv 0) (Iv 0) N₁ N₁ (ε * ρ) := by
    refine ⟨S0, fun u => ⟨(hS0lev u).1, by rw [(hS0lev u).2]; simp⟩, fun 𝒦 inst h𝒦 => ?_⟩
    obtain ⟨t, hn, hP, B, k, hrows, hsum⟩ := hUHK 𝒦 h𝒦
    obtain ⟨hf, hw, hrow⟩ := hS0 t hP
    have key : ∀ a ∈ 𝒦, (S0 t).has a ∧ (S0 t).rcost a ≤ k a := fun a ha =>
      hrow a (B a) (k a) (by rw [hR0def]; exact (hrows a ha).1) (hrows a ha).2
    refine ⟨t, fun a ha => (key a ha).1, ⟨?_, ?_⟩, ?_⟩
    · refine hw.trans ?_
      have h1 : (n1 t : ℝ) * ω ^ (d - 2) ≤ R0 * ω ^ (d - 2) :=
        mul_le_mul_of_nonneg_right (by rw [hR0def]; exact hn) hωp
      have h2 : R0 * ω ^ (d - 2) ≤ 4 ^ d * R0 * ω ^ (d - 2) := by
        have h4 : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        have := mul_nonneg hR00 hωp
        nlinarith
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    · rw [hf]; simp
    · have h1 : ∑ a : 𝒦, cost (S0 t) a ≤ ∑ a : 𝒦, (k a : ℝ) :=
        Finset.sum_le_sum fun a _ => by
          show (((S0 t).rcost a : ℕ) : ℝ) ≤ (k a : ℝ)
          exact_mod_cast (key a a.2).2
      have h2 : ∑ a : 𝒦, (k a : ℝ) ≤ ε * (Fintype.card 𝒦 * ρ) := by
        convert hsum using 2 <;> congr!
      linarith [h1, h2, mul_comm ε ((Fintype.card 𝒦 : ℝ) * ρ)]
  have step : ∀ j, j < d → Step (p := p) has cost (Lv j) (Lv (j + 1)) (Iv j) (Iv (j + 1))
      (Q + 1) (Q + 1) (3 * A) δ := by
    intro j hj s hLvs
    obtain ⟨hlev, hcap⟩ := hLvs
    have hpj : (2 : ℝ) ^ j ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hj.le
    have hpj0 : (0 : ℝ) < 2 ^ j := by positivity
    have hcap0 : 0 ≤ s.cap := by rw [hcap]; positivity
    have hcapb : s.cap ≤ 2 ^ d * R0 := by
      rw [hcap]; exact mul_le_mul_of_nonneg_right hpj hR00
    obtain ⟨nxt, hnxt, hgood⟩ := hst β βpos βle L ω hLpeL hω hRegOK G Λ T hT m₀ J₀ φ₀ s
      (by omega) hcap0
    refine ⟨nxt, fun c => ⟨by rw [(hnxt c).1, hlev], by rw [(hnxt c).2, hcap]; ring⟩,
      fun 𝒦 _ h𝒦 hinv => ?_⟩
    obtain ⟨c, h1, h2, h3, h4⟩ := hgood 𝒦 h𝒦
    obtain ⟨hi1, hi2⟩ := hinv
    have hfb : (s.fcost : ℝ) ≤ d * (((Q : ℝ) + d) * 2 ^ d * R0) :=
      hi2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) (by positivity))
    refine ⟨c, h1, ⟨?_, ?_⟩, ?_⟩
    · rw [hlev, hcap] at h2
      have h44 : (2 : ℝ) ^ j * 2 ^ j ≤ 4 ^ d := by
        have e : (2 : ℝ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
        rw [e]
        exact pow_le_pow_right₀ (by norm_num) hj.le
      have h5 : (2 : ℝ) ^ j * (2 ^ j * R0) * ω ^ (d - 2) ≤ 4 ^ d * R0 * ω ^ (d - 2) := by
        have := mul_le_mul_of_nonneg_right h44 (mul_nonneg hR00 hωp)
        nlinarith
      push_cast
      linarith
    · have h5 : ((Q : ℝ) + d) * s.cap ≤ ((Q : ℝ) + d) * 2 ^ d * R0 := by
        have := mul_le_mul_of_nonneg_left hcapb (show (0 : ℝ) ≤ (Q : ℝ) + d by positivity)
        linarith
      push_cast
      linarith
    · refine h4.trans ?_
      have h5 : A * β * s.cap + 2 ^ d * Cpe / L * (s.fcost + ((Q : ℝ) + 4 * d) * s.cap) ≤ δ := by
        have a1 : A * β * s.cap ≤ A * β * (2 ^ d * R0) :=
          mul_le_mul_of_nonneg_left hcapb (by positivity)
        have a2 : 2 ^ d * Cpe / L * (s.fcost + ((Q : ℝ) + 4 * d) * s.cap) ≤
            2 ^ d * Cpe / L * (d * (((Q : ℝ) + d) * 2 ^ d * R0) +
              ((Q : ℝ) + 4 * d) * (2 ^ d * R0)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hfb (mul_le_mul_of_nonneg_left hcapb (by positivity))) (by positivity)
        have e : A * β * (2 ^ d * R0) + 2 ^ d * Cpe / L * (d * (((Q : ℝ) + d) * 2 ^ d * R0) +
            ((Q : ℝ) + 4 * d) * (2 ^ d * R0)) = δ := by
          rw [hδdef, hKcdef, hR0def]; ring
        linarith
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (Fintype.card 𝒦))
      show _ ≤ 3 * A * ∑ h : 𝒦, (s.rcost h : ℝ) + (Fintype.card 𝒦 : ℝ) * δ
      linarith
  have hchain := reach_chain (Lv := Lv) (Iv := Iv) (a := fun _ => Q + 1) (b := fun _ => Q + 1)
    (δ := fun _ => δ) (show (1 : ℝ) ≤ 3 * A by linarith) (fun _ => hδ0)
    (show (0 : ℝ) ≤ ε * ρ by positivity) d base step
  rw [← hNA, ← hNB, ← hXdef] at hchain
  obtain ⟨dec, hLv, hdec⟩ := reach_repack (N := N) (by rw [hNdef]; exact le_max_left _ _)
    (by rw [hNdef]; exact le_max_right _ _) hNB0 hchain
  -- the error
  have herr : X * (ε * ρ + ∑ _j ∈ Finset.range d, δ) ≤ ρ / 4 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδdef]
    have e : X * (ε * ρ + d * ((A * β * 2 ^ d * C₁ + Kc / L) * ρ)) =
        (X * ε + X * (d * (A * β * 2 ^ d * C₁)) + X * (d * (Kc / L))) * ρ := by ring
    rw [e, hXε]
    have : 1 / 12 + X * (d * (A * β * 2 ^ d * C₁)) + X * (d * (Kc / L)) ≤ 1 / 4 := by linarith
    calc (1 / 12 + X * (d * (A * β * 2 ^ d * C₁)) + X * (d * (Kc / L))) * ρ
        ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right this hρ0
      _ = ρ / 4 := by ring
  -- the output lists
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = ((d : ℝ) + 1) * (4 ^ d * R0 * ω ^ (d - 2)) := ⟨_, rfl⟩
  have hout' : ∀ c, ∃ (n : ℕ) (Jn : Fin n → Finset (Fin d))
      (φn : Fin n → (∀ i, G i) → ZMod p), ProperFactors p Jn φn ∧ (Iv d (dec c) →
        (n : ℝ) ≤ 2 * W + (dec c).fcost ∧ ∀ h, (dec c).has h →
          RelRankLE p (Fin.append J₀ Jn) (Fin.append φ₀ φn) (T h) ((dec c).rcost h)) := by
    intro c
    by_cases hI : Iv d (dec c)
    · obtain ⟨n, Jn, φn, h1, h2, h3⟩ := hout hd2 L₀ L ω W hω hNL₀ G Λ T hT m₀ J₀ φ₀ hs (dec c)
        (hLv c).1 (by rw [hWdef]; exact hI.1)
      exact ⟨n, Jn, φn, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun h => absurd h hI⟩
  choose n Jn φn hP hgood using hout'
  refine ⟨n, Jn, φn, fun K hK => ?_⟩
  obtain ⟨c, hhas, hinv, hsum⟩ := hdec K hK
  obtain ⟨hn, hrows⟩ := hgood c hinv
  refine ⟨c, ?_, hP c, fun a => (dec c).rcost a, fun a ha => hrows a (hhas a ha), ?_⟩
  · have h1 : (n c : ℝ) ≤ Cn * ρ := by
      refine hn.trans ?_
      have := hinv.2
      rw [hWdef, hCndef, hR0def]
      rw [hR0def] at this
      have e : (2 * (((d : ℝ) + 1) * (4 ^ d * C₁ * ω ^ (d - 2))) +
          d * (((Q : ℝ) + d) * 2 ^ d * C₁)) * ρ =
          2 * (((d : ℝ) + 1) * (4 ^ d * (C₁ * ρ) * ω ^ (d - 2))) +
            d * (((Q : ℝ) + d) * 2 ^ d * (C₁ * ρ)) := by ring
      rw [e]
      linarith
    have h2 : Cn * ρ ≤ (max (N : ℝ) Cn + 1) * ρ :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_right (N : ℝ) Cn]) hρ0
    linarith
  · exact (hsum.trans (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)))

end RestrictedKAP.PIT.Gen
