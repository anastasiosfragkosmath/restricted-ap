module

public import RestrictedKAP.PIT.UH4TableD

/-!
# The compression-free proof of the halving at `d = 4`: the assembly

[U] = `halving_UH.tex`, [H] = `halving_general.tex`.  No `sorry`.

* `UReach 𝔗 L ω Z R W e N`: the invariant of the chain of the stages of [U, Theorem 7.1]: a
  decoder from the transcripts `Fin N → Λ` to states of level `Z` with cap `R` such that for every
  subspace `𝒦` of labels with a row of the canonical table there is a transcript in `𝒦` with
  weighted length `≤ W` and mean cost `≤ e`.
* `ureach_base` (level `∅`: `row_zero`, cost `0`), `ureach_step` (one stage, from `UStepAt`).
* `st_of_ust`, `reach_base'`: a state of level `{0, 1, 2}` (the statement `UH_4`: no moving
  terms) is a state of (S5) with the family `U0`, the fixed box `X = Y` (`cY = 0`) and free boxes
  `N_h = ⊤`; so the three stages give the base `Reach … U0 N 0` of the chain of the nine shifts.
  This replaces `reach_base` (which used `init_state`, i.e. the compression (S4)).
* `stageF_exists'`: `StageF` with new constants;  `meanStmtFour'`: **the mean raw halving at
  arity four**, without the compression.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S5 RestrictedKAP.PIT.Thm14.S5.Transfer
open RestrictedKAP.PIT.Thm14.S5.Final RestrictedKAP.PIT.Thm14.S5.Init

/-! ### Numerical lemmas -/

theorem ue_arith {K A g β₁ β₂ β₃ m₁ m₂ R₀ : ℝ} (hK : 0 < K) (hA : 1 ≤ A) (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) (hR₀ : 0 ≤ R₀) (h1 : β₁ = 1 / (48 * K * A ^ 2)) (h2 : β₂ = β₁ / m₁)
    (h3 : β₃ = β₁ / (m₂ * m₁)) (hgb : 16 * K * g * (A ^ 2 + A * m₁ + m₂ * m₁) ≤ 1) :
    K * (A * (A * (A * 0 + (β₁ + g) * R₀) + (β₂ + g) * (m₁ * R₀)) +
      (β₃ + g) * (m₂ * (m₁ * R₀))) ≤ R₀ / 8 := by
  have hA0 : 0 < A := by linarith
  have hm₁0 : 0 < m₁ := by linarith
  have hm₂0 : 0 < m₂ := by linarith
  have e2 : β₂ * m₁ = β₁ := by rw [h2]; field_simp
  have e3 : β₃ * (m₂ * m₁) = β₁ := by rw [h3]; field_simp
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = K * β₁ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu, h1]; positivity
  have hb : u * A ^ 2 = 1 / 48 := by rw [hu, h1]; field_simp
  have h4 : u * A ≤ u * A ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hu0 hA0.le) (sub_nonneg.2 hA)]
  have h5 : u ≤ u * A := by nlinarith [mul_nonneg hu0 (sub_nonneg.2 hA)]
  have hG : K * g * (A ^ 2 + A * m₁ + m₂ * m₁) ≤ 1 / 16 := by linarith
  have E : K * (A * (A * (A * 0 + (β₁ + g) * R₀) + (β₂ + g) * (m₁ * R₀)) +
      (β₃ + g) * (m₂ * (m₁ * R₀))) =
      R₀ * (K * β₁ * A ^ 2 + K * (β₂ * m₁) * A + K * (β₃ * (m₂ * m₁)) +
        K * g * (A ^ 2 + A * m₁ + m₂ * m₁)) := by ring
  rw [E, e2, e3, ← hu]
  calc R₀ * (u * A ^ 2 + u * A + u + K * g * (A ^ 2 + A * m₁ + m₂ * m₁))
      ≤ R₀ * (1 / 8) := mul_le_mul_of_nonneg_left (by linarith) hR₀
    _ = R₀ / 8 := by ring

theorem δ_eq (β C : ℝ) (a R Lf : ℕ) (h : (Lf : ℝ) ≠ 0) :
    β * R + C * (3 * ((a * R : ℕ) : ℝ)) / (Lf : ℝ) = (β + C * (3 * a) / Lf) * R := by
  push_cast
  field_simp

section Chain

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] [Fintype Λ] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {T : Λ → (∀ i, G i) → ZMod p} {R₀ : ℕ}

local notation "B4" => Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)

theorem ustep_cast {L ω ΔW A δ ΔW' A' δ' : ℝ} {Z Z' : Finset (Fin 3)} {R R' R'' q : ℕ}
    {S : USt T J₀ φ₀ L Z R} (h : UStepAt ω q ΔW A δ Z' R' S) (hR : R' = R'') (hW : ΔW = ΔW')
    (hA : A = A') (hδ : δ = δ') : UStepAt ω q ΔW' A' δ' Z' R'' S := by
  subst hR hW hA hδ
  exact h

/-- **The invariant of the chain of the stages of [U, Theorem 7.1]** (see the file docstring). -/
def UReach (𝔗 : Tab4 J₀ φ₀ T R₀) (L ω : ℝ) (Z : Finset (Fin 3)) (R : ℕ) (W e : ℝ) (N : ℕ) :
    Prop :=
  ∃ dec : (Fin N → Λ) → USt T J₀ φ₀ L Z R,
    ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, 𝔗.has h) →
      ∃ t : Fin N → Λ, (∀ i, t i ∈ 𝒦) ∧ (∀ h ∈ 𝒦, (dec t).has h) ∧
        wlen ω (dec t).J ≤ W ∧
        ∑ h : 𝒦, (((dec t).cost h : ℕ) : ℝ) ≤ Fintype.card 𝒦 * e

/-- **Level `∅`** ([U, Theorem 7.1], "Level 0"): the canonical state of the list `𝔏₀`. -/
theorem ureach_base (hT : IsTensorPencil p T) {L ω : ℝ} (hs : StrongList p L J₀ φ₀)
    (𝔗 : Tab4 J₀ φ₀ T R₀) : UReach 𝔗 L ω ∅ R₀ (wlen ω J₀) 0 0 := by
  classical
  refine ⟨fun _ => USt.ofList hs (genLE_refl _) ∅ R₀, fun 𝒦 _ h𝒦 => ?_⟩
  have key : ∀ h ∈ 𝒦, (USt.ofList (T := T) hs (genLE_refl _) ∅ R₀).has h ∧
      (USt.ofList (T := T) hs (genLE_refl _) ∅ R₀).cost h ≤ 0 := by
    intro h hh
    obtain ⟨r, hr⟩ := row_zero hT 𝔗 h (h𝒦 h hh)
    have := USt.ofList_cost_le (T := T) (Z := ∅) hs (genLE_refl _) r
      ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h (Finset.notMem_empty _),
        fun h => absurd h (Finset.notMem_empty _)⟩
    rw [hr] at this
    exact this
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun h hh => (key h hh).1, le_rfl, ?_⟩
  rw [mul_zero]
  refine Finset.sum_nonpos (fun h _ => ?_)
  have := (key h h.2).2
  exact_mod_cast this

/-- **One stage of the chain.** -/
theorem ureach_step {𝔗 : Tab4 J₀ φ₀ T R₀} {L ω : ℝ} {Z Z' : Finset (Fin 3)} {R R' : ℕ}
    {W e ΔW A δ : ℝ} {N q : ℕ} (hA : 0 ≤ A) (h : UReach 𝔗 L ω Z R W e N)
    (hstep : ∀ S : USt T J₀ φ₀ L Z R, UStepAt ω q ΔW A δ Z' R' S) :
    UReach 𝔗 L ω Z' R' (W + ΔW) (A * e + δ) (N + (q + 1)) := by
  classical
  obtain ⟨dec, hdec⟩ := h
  choose nxt hnxt using hstep
  refine ⟨fun t => nxt (dec (fun i => t (Fin.castAdd _ i)))
    (fun k => t (Fin.natAdd N (Fin.castSucc k))) (t (Fin.natAdd N (Fin.last _))),
    fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨t₁, ht₁, hhas, hw, hm⟩ := hdec 𝒦 h𝒦
  obtain ⟨t₂, a, ht₂, ha, hhas', hw', hm'⟩ := hnxt (dec t₁) 𝒦 hhas
  set t : Fin (N + (q + 1)) → Λ := Fin.append t₁ (Fin.snoc (α := fun _ => Λ) t₂ a) with ht
  have e1 : (fun i => t (Fin.castAdd _ i)) = t₁ := funext fun i => by
    rw [ht, Fin.append_left]
  have e2 : (fun k => t (Fin.natAdd N (Fin.castSucc k))) = t₂ := funext fun k => by
    rw [ht, Fin.append_right, Fin.snoc_castSucc]
  have e3 : t (Fin.natAdd N (Fin.last _)) = a := by
    rw [ht, Fin.append_right, Fin.snoc_last]
  refine ⟨t, fun i => ?_, ?_⟩
  · rw [ht]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact ht₁ i
    · rw [Fin.append_right]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last]; exact ha
      · rw [Fin.snoc_castSucc]; exact ht₂ k
  · beta_reduce
    rw [e1, e2, e3]
    refine ⟨hhas', by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left hm hA
    calc ∑ h : 𝒦, (((nxt (dec t₁) t₂ a).cost h : ℕ) : ℝ)
        ≤ A * ∑ h : 𝒦, (((dec t₁).cost h : ℕ) : ℝ) + Fintype.card 𝒦 * δ := hm'
      _ ≤ A * (Fintype.card 𝒦 * e) + Fintype.card 𝒦 * δ := by linarith
      _ = Fintype.card 𝒦 * (A * e + δ) := by ring

/-- **The statement `UH_4` gives a state of (S5)**: a state of level `{0, 1, 2}` has no moving
terms, so its rows are rows of (S5) for the family `U0` with the fixed box `X = Y` and the free
boxes `N_h = ⊤`. -/
theorem st_of_ust (hT : IsTensorPencil p T) {L : ℝ} {Z : Finset (Fin 3)} {R : ℕ}
    (S : USt T J₀ φ₀ L Z R) (h0 : 0 ∈ Z) (h1 : 1 ∈ Z) (h2 : 2 ∈ Z) :
    ∃ S' : St T J₀ φ₀ L U0, S'.R = R ∧ (∀ ω : ℝ, wlen ω S'.J = wlen ω S.J) ∧ S'.cY = 0 ∧
      ∀ h, S.has h → S'.tab.has h ∧ S'.tab.cost h = S.cost h := by
  classical
  haveI : Nonempty B4 := ⟨⟨⊤, ⊤, ⊤, ⊤⟩⟩
  haveI : Nonempty (Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
  haveI : Nonempty (Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) := ⟨⟨0, 0, 0, 0⟩⟩
  have key : ∀ h, S.has h → ∃ (c : Coef4 (ZMod p) (G 0) (G 1) (G 2) (G 3))
      (θ : Tern4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) (E : G 0 → G 1 → G 2 → G 3 → ZMod p)
      (K : B4) (k2 k3 k4 : ℕ), CoefL S.J S.φ c ∧ TernL S.J S.φ θ ∧ BB E k2 k3 k4 ∧
        Holds (tenOf (T h)) c θ E (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) K
          (toBox4 (yBox S.J S.φ)) U0 ∧ Cap (toBox4 (yBox S.J S.φ)) K R ∧
        k2 + k3 + k4 = S.cost h := by
    intro h hh
    refine ⟨(S.row h hh).c, (S.row h hh).θ, (S.row h hh).E, (S.row h hh).K, (S.row h hh).k2,
      (S.row h hh).k3, (S.row h hh).k4, (S.row h hh).hc, (S.row h hh).hθ, (S.row h hh).hE, ?_,
      ?_, (S.cost_eq hh).symm⟩
    · intro x1 q1 x2 q2 x3 q3 x4 q4 hU
      have := (S.row h hh).row x1 q1.2 x2 q2.2 x3 q3.2 x4 q4.2 hU.1 hU.2.1 hU.2.2.1 hU.2.2.2
      obtain ⟨z2, z3, z4⟩ := S.hZ h hh
      rw [z2 h0, z3 h1, z4 h2] at this
      simpa using this
    · have := (S.row h hh).hK
      unfold cd4 at this
      exact ⟨by omega, by omega, by omega, by omega⟩
  choose! cf θf Ef Kf k2f k3f k4f a1 a2 a3 a4 a5 a6 using key
  refine ⟨{ m := S.m, J := S.J, φ := S.φ, hs := S.hs, hle := S.hle
            X := toBox4 (yBox S.J S.φ), hX := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, R := R
            tab := { has := S.has, c := cf, θ := θf, E := Ef
                     N := fun _ => topBox (ZMod p) (G 0) (G 1) (G 2) (G 3), K := Kf
                     k2 := k2f, k3 := k3f, k4 := k4f, hc := a1, hθ := a2, hE := a3, row := a4
                     hK := a5 } }, rfl, fun ω => rfl, ?_, fun h hh => ⟨hh, ?_⟩⟩
  · show cd4 (toBox4 (yBox S.J S.φ)) (toBox4 (yBox S.J S.φ)) = 0
    exact cd4_self _
  · show cd4 (toBox4 (yBox S.J S.φ)) (topBox (ZMod p) (G 0) (G 1) (G 2) (G 3)) +
      (k2f h + k3f h + k4f h) = S.cost h
    rw [cd4_topBox, a6 h hh, zero_add]

/-- **The base of the chain of the nine shifts, from the three stages** (replaces `reach_base`).
-/
theorem reach_base' (hT : IsTensorPencil p T) {𝔗 : Tab4 J₀ φ₀ T R₀} {L ω β : ℝ}
    {Z : Finset (Fin 3)} {R₁ : ℕ} {W e : ℝ} {N : ℕ} (h0 : 0 ∈ Z) (h1 : 1 ∈ Z) (h2 : 2 ∈ Z)
    (h : UReach 𝔗 L ω Z R₁ W e N) : Reach 𝔗 L ω β R₁ W e U0 N 0 := by
  classical
  obtain ⟨dec, hdec⟩ := h
  choose S' b1 b2 b3 b4 using fun S : USt T J₀ φ₀ L Z R₁ => st_of_ust hT S h0 h1 h2
  refine ⟨fun t => S' (dec t), fun 𝒦 _ h𝒦 => ?_⟩
  obtain ⟨t, ht, hhas, hw, hm⟩ := hdec 𝒦 h𝒦
  refine ⟨t, ht, fun h hh => (b4 _ h (hhas h hh)).1, by rw [b1]; simp, ?_, ?_, ?_⟩
  · rw [b2]
    have : (0 : ℝ) ≤ (3 : ℝ) ^ 0 * (R₁ : ℝ) * ω ^ 2 := by positivity
    linarith
  · rw [b3]
    simp only [Nat.cast_zero]
    positivity
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_)) (hm.trans (le_of_eq ?_))
    · rw [(b4 _ h (hhas h h.2)).2]
    · simp

end Chain

/-! ### The statement of the stages -/

open Classical in
/-- **The stages up to the terminal state, without the compression**: the statement `StageF`
holds with suitable constants, `ω ≥ 1` and `L₀ ≥ 12 ω²`.  The base of the chain of the nine
shifts is the output of the three stages of [U, Theorem 7.1] (`reach_base'`). -/
theorem stageF_exists' (p : ℕ) [Fact p.Prime] :
    ∃ (L₀ ω Cw Cx : ℝ) (N₁ : ℕ), 1 ≤ ω ∧ 12 * ω ^ 2 ≤ L₀ ∧ StageF p L₀ ω Cw Cx N₁ := by
  by_cases hp : 3 ≤ p
  swap
  · exact ⟨12, 1, 0, 0, 0, le_rfl, by norm_num, fun h => absurd h hp⟩
  obtain ⟨Ls0, As, hLs0, hAs, hregall⟩ := regOK_four p hp
  have hκ := one_le_κc
  have hκ0 : 0 < κc := by linarith
  have hK9 : (0 : ℝ) < κc ^ 9 := by positivity
  -- the cleaning threshold
  obtain ⟨Ls, hLsd⟩ : ∃ Ls : ℝ, Ls = Ls0 + 866602 := ⟨_, rfl⟩
  have hLs : (866602 : ℝ) ≤ Ls := by linarith
  have hLs0' : (0 : ℝ) ≤ Ls := by linarith
  obtain ⟨ωs, hωsd⟩ : ∃ ωs : ℝ, ωs = As * Ls + 1 := ⟨_, rfl⟩
  have hωs : 1 ≤ ωs := by
    have := mul_nonneg hAs hLs0'
    linarith
  have hregs : RegOK p 4 Ls ωs := hregall _ _ (by linarith) (le_of_eq hωsd.symm)
  obtain ⟨a, had⟩ : ∃ a : ℕ, a = ⌈36 * ωs + 24⌉₊ := ⟨_, rfl⟩
  have ha : 36 * ωs + 24 ≤ (a : ℝ) := by rw [had]; exact Nat.le_ceil _
  -- the constants of the three stages
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 110770570550875 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; norm_num
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = 1 + 3 * C := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨β₁, hβ₁d⟩ : ∃ β₁ : ℝ, β₁ = 1 / (48 * κc ^ 9 * A ^ 2) := ⟨_, rfl⟩
  have hβ₁ : 0 < β₁ := by rw [hβ₁d]; positivity
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℕ, q₁ = ⌈1 / β₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, m₁ = 1 + (q₁ + 1) * (4 * a) := ⟨_, rfl⟩
  have hm₁1 : (1 : ℝ) ≤ (m₁ : ℝ) := by
    have : 1 ≤ m₁ := by omega
    exact_mod_cast this
  obtain ⟨β₂, hβ₂d⟩ : ∃ β₂ : ℝ, β₂ = β₁ / (m₁ : ℝ) := ⟨_, rfl⟩
  have hβ₂ : 0 < β₂ := by rw [hβ₂d]; positivity
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : ℕ, q₂ = ⌈1 / β₂⌉₊ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, m₂ = 1 + (q₂ + 1) * (4 * a) := ⟨_, rfl⟩
  have hm₂1 : (1 : ℝ) ≤ (m₂ : ℝ) := by
    have : 1 ≤ m₂ := by omega
    exact_mod_cast this
  obtain ⟨β₃, hβ₃d⟩ : ∃ β₃ : ℝ, β₃ = β₁ / ((m₂ : ℝ) * (m₁ : ℝ)) := ⟨_, rfl⟩
  have hβ₃ : 0 < β₃ := by rw [hβ₃d]; positivity
  obtain ⟨q₃, hq₃⟩ : ∃ q₃ : ℕ, q₃ = ⌈1 / β₃⌉₊ := ⟨_, rfl⟩
  obtain ⟨m₃, hm₃⟩ : ∃ m₃ : ℕ, m₃ = 1 + (q₃ + 1) * (4 * a) := ⟨_, rfl⟩
  have hm₃1 : 1 ≤ m₃ := by omega
  obtain ⟨Bn, hBnd⟩ : ∃ Bn : ℕ, Bn = m₃ * m₂ * m₁ := ⟨_, rfl⟩
  have hBn1 : (1 : ℝ) ≤ (Bn : ℝ) := by
    have h1 : 1 ≤ m₁ := by omega
    have h2 : 1 ≤ m₂ := by omega
    have : 1 ≤ Bn := by
      rw [hBnd]
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  -- the constants of the nine shifts
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = 1 / (16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ))) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; positivity
  obtain ⟨Lf, hLfd⟩ : ∃ Lf : ℕ, Lf = 866602 + ⌈Ls0⌉₊ + ⌈12 * ωs ^ 2⌉₊ +
      ⌈16 * κc ^ 9 * (C * (3 * (a : ℝ))) * (A ^ 2 + A * (m₁ : ℝ) + (m₂ : ℝ) * (m₁ : ℝ))⌉₊ +
      ⌈16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15)⌉₊ := ⟨_, rfl⟩
  have hfl : ⌊(Lf : ℝ)⌋₊ = Lf := Nat.floor_natCast Lf
  have hL : (0 : ℝ) ≤ (Lf : ℝ) := Nat.cast_nonneg _
  have hLf : 866602 ≤ ⌊(Lf : ℝ)⌋₊ := by rw [hfl]; omega
  have ceil_le : ∀ x : ℝ, ⌈x⌉₊ ≤ Lf → x ≤ (Lf : ℝ) := fun x h =>
    (Nat.le_ceil x).trans (by exact_mod_cast h)
  have hLs' : Ls0 ≤ (Lf : ℝ) := ceil_le _ (by omega)
  have hL12 : 12 * ωs ^ 2 ≤ (Lf : ℝ) := ceil_le _ (by omega)
  have hLfU : 16 * κc ^ 9 * (C * (3 * (a : ℝ))) * (A ^ 2 + A * (m₁ : ℝ) + (m₂ : ℝ) * (m₁ : ℝ)) ≤
      (Lf : ℝ) := ceil_le _ (by omega)
  have hLf2 : 16 * (9 * κc ^ 9 * 3 ^ 9 * (Bn : ℝ)) * Dc * (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 15) ≤
      (Lf : ℝ) := ceil_le _ (by omega)
  have hLf0 : (0 : ℝ) < (Lf : ℝ) := by
    have : 0 < Lf := by omega
    exact_mod_cast this
  obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = C * (3 * (a : ℝ)) / (Lf : ℝ) := ⟨_, rfl⟩
  have hgb : 16 * κc ^ 9 * g * (A ^ 2 + A * (m₁ : ℝ) + (m₂ : ℝ) * (m₁ : ℝ)) ≤ 1 := by
    have e : 16 * κc ^ 9 * g * (A ^ 2 + A * (m₁ : ℝ) + (m₂ : ℝ) * (m₁ : ℝ)) =
        16 * κc ^ 9 * (C * (3 * (a : ℝ))) * (A ^ 2 + A * (m₁ : ℝ) + (m₂ : ℝ) * (m₁ : ℝ)) /
          (Lf : ℝ) := by rw [hgd]; ring
    rw [e, div_le_one hLf0]
    exact hLfU
  obtain ⟨ω, hωd⟩ : ∃ ω : ℝ, ω = As * (Lf : ℝ) + 1 := ⟨_, rfl⟩
  have hω : 1 ≤ ω := by
    have := mul_nonneg hAs hL
    linarith
  have hreg : RegOK p 4 (Lf : ℝ) ω := hregall _ _ hLs' (le_of_eq hωd.symm)
  refine ⟨12 * ω ^ 2 + Lf, ω,
    ((q₁ : ℝ) + 1) * 6 * ω + ((q₂ : ℝ) + 1) * 6 * ω * m₁ + ((q₃ : ℝ) + 1) * 6 * ω * (m₂ * m₁) +
      3 ^ 9 * Bn * ω ^ 2,
    (((⌈1 / β⌉₊ + 1 : ℕ) : ℝ) + 3) * 3 ^ 9 * Bn,
    0 + (q₁ + 1) + (q₂ + 1) + (q₃ + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
      (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) +
      (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1) + (⌈1 / β⌉₊ + 1 + 1), hω, by linarith, ?_⟩
  intro _ G _ _ _ Λ _ _ _ T hT m₀ J₀ φ₀ hs₀ R₀ 𝔗
  have hsLf : StrongList p (Lf : ℝ) J₀ φ₀ :=
    strong_anti (by nlinarith [sq_nonneg ω]) hs₀
  have s2 : ∀ {Z : Finset (Fin 3)} {R : ℕ} (β' : ℝ) (hβ' : 0 < β') (q : ℕ)
      (hq : q = ⌈1 / β'⌉₊) (m : ℕ) (hm : m = 1 + (q + 1) * (4 * a))
      (S : USt T J₀ φ₀ (Lf : ℝ) Z R),
      UStepAt ω q (((q : ℝ) + 1) * 6 * ω * R) A ((β' + g) * R) (insert 0 Z) (m * R) S := by
    intro Z R β' hβ' q hq m hm S
    subst hq hm
    exact ustep_cast (ustage2 hp hT hregs hLs hωs hL12 hreg a ha β' hβ' S) (by ring)
      (by push_cast; ring) (by rw [hAd, hC]) (by rw [hfl, hgd, hC]; exact δ_eq _ _ _ _ _ hLf0.ne')
  have s3 : ∀ {Z : Finset (Fin 3)} {R : ℕ} (β' : ℝ) (hβ' : 0 < β') (q : ℕ)
      (hq : q = ⌈1 / β'⌉₊) (m : ℕ) (hm : m = 1 + (q + 1) * (4 * a))
      (S : USt T J₀ φ₀ (Lf : ℝ) Z R),
      UStepAt ω q (((q : ℝ) + 1) * 6 * ω * R) A ((β' + g) * R) (insert 1 Z) (m * R) S := by
    intro Z R β' hβ' q hq m hm S
    subst hq hm
    exact ustep_cast (ustage3 hp hT hregs hLs hωs hL12 hreg a ha β' hβ' S) (by ring)
      (by push_cast; ring) (by rw [hAd, hC]) (by rw [hfl, hgd, hC]; exact δ_eq _ _ _ _ _ hLf0.ne')
  have s4 : ∀ {Z : Finset (Fin 3)} {R : ℕ} (β' : ℝ) (hβ' : 0 < β') (q : ℕ)
      (hq : q = ⌈1 / β'⌉₊) (m : ℕ) (hm : m = 1 + (q + 1) * (4 * a))
      (S : USt T J₀ φ₀ (Lf : ℝ) Z R),
      UStepAt ω q (((q : ℝ) + 1) * 6 * ω * R) A ((β' + g) * R) (insert 2 Z) (m * R) S := by
    intro Z R β' hβ' q hq m hm S
    subst hq hm
    exact ustep_cast (ustage4 hp hT hregs hLs hωs hL12 hreg a ha β' hβ' S) (by ring)
      (by push_cast; ring) (by rw [hAd, hC]) (by rw [hfl, hgd, hC]; exact δ_eq _ _ _ _ _ hLf0.ne')
  have r0 := ureach_base (ω := ω) hT hsLf 𝔗
  have r1 := ureach_step hA0 r0 (fun S => s2 β₁ hβ₁ q₁ hq₁ m₁ hm₁ S)
  have r2 := ureach_step hA0 r1 (fun S => s3 β₂ hβ₂ q₂ hq₂ m₂ hm₂ S)
  have r3 := ureach_step hA0 r2 (fun S => s4 β₃ hβ₃ q₃ hq₃ m₃ hm₃ S)
  have base := reach_base' (β := β) hT (Z := insert 2 (insert 1 (insert 0 ∅))) (by simp)
    (by simp) (by simp) r3
  obtain ⟨dec, hdec⟩ := fin4S_of_reach hT (reach_nine hT hp hL hLf hreg hβ base)
  refine ⟨dec, fun 𝒦 h𝒦 => ?_⟩
  obtain ⟨t, ht, hg, hw, hx, hm⟩ := hdec 𝒦 h𝒦
  have hR₀0 : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
  have hR₁ : ((m₃ * (m₂ * (m₁ * R₀)) : ℕ) : ℝ) ≤ (Bn : ℝ) * R₀ := by
    rw [hBnd]
    push_cast
    exact le_of_eq (by ring)
  refine ⟨t, ht, hg, ?_, ?_, ?_⟩
  · refine hw.trans (le_of_eq ?_)
    rw [hBnd]
    push_cast
    ring
  · refine hx.trans (le_of_eq ?_)
    rw [hBnd]
    push_cast
    ring
  · refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [hfl]
    refine RestrictedKAP.PIT.Thm14.S5.Final.final_arith hκ Dc_nonneg (Nat.cast_nonneg _) hR₀0 hR₁ hBn1 hβd hLf2 hLf0 ?_
    have := ue_arith (g := g) (R₀ := (R₀ : ℝ)) hK9 hA1 hm₁1 hm₂1 hR₀0 hβ₁d hβ₂d hβ₃d hgb
    refine le_trans (le_of_eq ?_) this
    push_cast
    ring

/-- **The mean raw halving at arity four, for every prime `p ≥ 3`, without the compression**
(the second proof: [U, Theorem 7.1] at `d = 4` followed by the nine shifts). -/
theorem meanStmtFour' (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) : RanSteps.Cross.MeanStmtFour p := by
  obtain ⟨L₀, ω, Cw, Cx, N₁, hω, hL, h⟩ := stageF_exists' p
  exact meanStmtFour_of_stageF p hp hω hL h

end RestrictedKAP.PIT.Thm14.UH4
