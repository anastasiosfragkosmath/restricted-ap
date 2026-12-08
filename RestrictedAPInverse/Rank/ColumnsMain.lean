module

public import RestrictedAPInverse.Rank.ColumnsAssemble

/-!
# `Inner(j) ⇒ Columns(j+1)` ([LukaRank] L570-L607)
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

/-- `Inner(j+1)` with the explicit constants `C, D` (the body of `InnerInv`). -/
def InnerWith (k : ℕ) (C D : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] [Fintype H] (ε : ℝ), 0 < ε →
    ∀ (r : ℕ) (B : Fin r → (∀ i, G i) → H), (∀ j, IsMultiaffine (B j)) →
      ∃ s : ℕ, (s : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
        ∃ β : (∀ i, G i) → Fin s → ZMod p, IsMultiaffine β ∧
          ∀ lam : Fin r → ZMod p,
            IntApprox β {x | ∑ j, lam j • B j x = 0} ε

theorem innerInv_iff (k : ℕ) : InnerInv k ↔ ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ InnerWith k C D := Iff.rfl

/-- The main case of `Inner ⇒ Columns`: `r ≥ 1` and `ε ≤ 1`. -/
theorem columnsAt_main {j : ℕ} {Ci Di : ℝ} (hCi : 0 < Ci) (hDi : 0 < Di) (hI : InnerWith j Ci Di) {p : ℕ}
    [Fact p.Prime] {G : Fin (j + 1 + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {r : ℕ} (hr : 1 ≤ r)
    (α : (∀ i, G i) → Fin r → ZMod p) (hα : IsMultiaffine α) (S : Set (Fin r → ZMod p)) :
    ColumnsAt p G (7 + Ci * 4 ^ Di) ((2 * (⌈3 * Di⌉₊ + 3) : ℕ) : ℝ) ε r α S := by
  rw [ColumnsAt, Real.rpow_natCast]
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have : Fintype (Module.Dual (ZMod p) (G (Fin.last (j + 1)))) := Fintype.ofFinite _
  let A : Fin r → (∀ i : Fin (j + 1), G i.castSucc) → Module.Dual (ZMod p) (G (Fin.last (j + 1))) :=
    fun m x' => lastAffine α hα x' m
  have hAm : ∀ m, IsMultiaffine (A m) := isMultiaffine_lastAffine α hα
  set ε₀ : ℝ := ε / (2 * (p : ℝ) ^ (r ^ 2 + r)) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (r ^ 2 + r) := one_le_pow₀ (by linarith)
    rw [hε₀def, div_le_one (by positivity)]; linarith
  obtain ⟨s, hs, β, hβ, hint⟩ := hI p (fun i : Fin (j + 1) => G i.castSucc)
    (Module.Dual (ZMod p) (G (Fin.last (j + 1)))) ε₀ hε₀ r A hAm
  obtain ⟨t, ht, Γ, hΓ, hsim⟩ := bohrApproxSim (p := p) (G := fun i : Fin (j + 1) => G i.castSucc) r A hAm ε₀ hε₀ hε₀1
  have hint' : ∀ lam : Fin r → ZMod p, ∃ L : Finset (Fin s → ZMod p),
      (∀ x, β x ∈ L → ∑ m, lam m • A m x = 0) ∧
      ((Finset.univ.filter fun x : (∀ i : Fin (j + 1), G i.castSucc) =>
        ∑ m, lam m • A m x = 0 ∧ β x ∉ L).card : ℝ) ≤ ε₀ * Fintype.card (∀ i : Fin (j + 1), G i.castSucc) :=
    fun lam => hint lam
  choose L hL1 hL2 using hint'
  have hε2 : ε = ε₀ * (2 * (p : ℝ) ^ (r ^ 2 + r)) := by
    rw [hε₀def]; field_simp
  obtain ⟨S1, S2, hS1, hS2, hc1, hc2⟩ := columns_sets (Y := G (Fin.last (j + 1))) A
    (fun x => α (Fin.snoc x 0)) S ε ε₀ hε₀.le hε2 β L hL1 hL2 Γ hsim
  -- the sets `X` of the two descriptions agree
  have hXe : ∀ x : (∀ i : Fin (j + 1), G i.castSucc),
      (Finset.univ.filter fun y : G (Fin.last (j + 1)) => α (Fin.snoc x y) ∈ S) =
        Finset.univ.filter fun y : G (Fin.last (j + 1)) => α (Fin.snoc x 0) + (fun m => A m x y) ∈ S := by
    intro x
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← alpha_decomp α hα x y]
  have hXs : {x' : (∀ i : Fin (j + 1), G i.castSucc) | ε * Fintype.card (G (Fin.last (j + 1))) ≤
      ((Finset.univ.filter fun y : G (Fin.last (j + 1)) => α (Fin.snoc x' y) ∈ S).card : ℝ)} =
      {x' | ε * Fintype.card (G (Fin.last (j + 1))) ≤
        ((Finset.univ.filter fun y : G (Fin.last (j + 1)) => α (Fin.snoc x' 0) + (fun m => A m x' y) ∈ S).card : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hXe x]
  obtain ⟨Φ', hΦ, hint2, hext2⟩ := columns_assemble (fun x => α (Fin.snoc x 0)) β Γ
    (isMultiaffine_alpha0 α hα) hβ hΓ
    {x' : (∀ i : Fin (j + 1), G i.castSucc) | ε * Fintype.card (G (Fin.last (j + 1))) ≤
      ((Finset.univ.filter fun y : G (Fin.last (j + 1)) => α (Fin.snoc x' 0) + (fun m => A m x' y) ∈ S).card : ℝ)} ε S1 S2
    hS1 hS2 (by convert hc1 using 3) (by convert hc2 using 3)
  -- the size bound
  have hℓ : 1 ≤ Real.logb p (p / ε) := one_le_logb_div hε hε1
  have hlog := logb_eps0 (p := p) hε (r ^ 2 + r)
  have hlog2 : Real.logb p 2 ≤ 1 := by
    have := Real.logb_le_logb_of_le (b := (p : ℝ)) (by linarith) (by norm_num : (0 : ℝ) < 2) hp
    rwa [Real.logb_self_eq_one (by linarith)] at this
  have hlog20 : 0 ≤ Real.logb p 2 := Real.logb_nonneg (by linarith) (by norm_num)
  have hℓ₀' : Real.logb p ((p : ℝ) / ε₀) ≤ 4 * (r : ℝ) ^ 2 * Real.logb p (p / ε) := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [hε₀def, hlog]
    push_cast
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have h1 : Real.logb p (p / ε) ≤ (r : ℝ) ^ 2 * Real.logb p (p / ε) := by nlinarith
    have h2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 * Real.logb p (p / ε) := by nlinarith
    have h3 : (r : ℝ) ≤ (r : ℝ) ^ 2 * Real.logb p (p / ε) := by nlinarith
    have h4 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * Real.logb p (p / ε) := by nlinarith
    nlinarith
  have hℓ₀0 : 0 ≤ Real.logb p ((p : ℝ) / ε₀) := by
    rw [hε₀def, hlog]
    have : (0 : ℝ) ≤ ((r ^ 2 + r : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have ht' : (t : ℝ) < r + Real.logb p ((p : ℝ) / ε₀) + 1 := by
    have : Real.logb p ε₀⁻¹ ≤ Real.logb p ((p : ℝ) / ε₀) := by
      refine Real.logb_le_logb_of_le (by linarith) (by positivity) ?_
      rw [div_eq_mul_inv]
      have : (0 : ℝ) < ε₀⁻¹ := by positivity
      nlinarith
    linarith
  have hc : ((Fintype.card (Fin r ⊕ Fin s ⊕ (Fin r × Fin t)) : ℕ) : ℝ) = r + s + r * t := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    push_cast; ring
  refine ⟨Fintype.card (Fin r ⊕ Fin s ⊕ (Fin r × Fin t)), ?_, Φ', hΦ, ?_, ?_⟩
  · rw [hc]
    refine columns_size_bound hCi hDi hr hℓ hℓ₀0 hℓ₀' hs ht' ?_ (by omega)
    have := Nat.le_ceil (3 * Di)
    calc 3 * Di ≤ (⌈3 * Di⌉₊ : ℝ) := this
      _ ≤ ((2 * (⌈3 * Di⌉₊ + 3) : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ⌈3 * Di⌉₊]
  · rw [hXs]; exact hint2
  · rw [hXs]; exact hext2

/-- **`Inner ⇒ Columns`** ([LukaRank] L570-L607): `Inner(k-1) ⇒ Columns(k)`, in Lean indices `InnerInv j → ColumnsInv (j+1)`
(`Columns(j+2)`: the columns live in `G_{[j+1]}`, the maps `A_i` are multiaffine on `G_{[j+1]}`, and `Inner(j+1)` is `InnerInv j`).

Deviations from the printed statement: the error budget is `ε₀ = ε / (2 p^{r²+r})` (the printed `ε p^{-(4r²+3r)}`
and `|F|^{-5r²-2r}` budgets are not used); the number of subspaces of `F_p^r` is bounded by `p^{r²}` and the decomposition
`W_M = ⋂_{μ ∈ M} W_{⟨μ⟩}` is taken over all `μ ∈ M` (not over a basis); `BohrApproxSim` is used with `t < r + log_p ε₀⁻¹ + 1` maps for each
of the `r` coordinates, so the layer map has codimension `r + s + r t` (the printed count `r + s + t` forgets the factor `r`);
the constants are `C = 7 + Ci 4^{Di}` and the even exponent `D = 2(⌈3 Di⌉ + 3)` (printed: `20 Ci`, `3 Di`). -/
theorem columnsInv_succ (j : ℕ) (h : InnerInv j) : ColumnsInv (j + 1) := by
  obtain ⟨Ci, Di, hCi, hDi, hI⟩ := h
  refine ⟨7 + Ci * 4 ^ Di, ((2 * (⌈3 * Di⌉₊ + 3) : ℕ) : ℝ), by positivity,
    by exact_mod_cast (by omega : 0 < 2 * (⌈3 * Di⌉₊ + 3)), ?_⟩
  intro p _ G _ _ _ ε hε r α hα S
  by_cases hA : 1 < ε ∨ r = 0
  · exact columnsAt_trivial (by positivity) _ (even_two_mul _) hε α S hA
  · push Not at hA
    exact columnsAt_main hCi hDi hI hε hA.1 (Nat.pos_of_ne_zero hA.2) α hα S

end RestrictedAPInverse.Rank
