module

public import RestrictedAPInverse.Mil26F.RandomProduct

/-!
# [Mil26] Phase 2: the random subspaces

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419):
`random_subspaces_exists` (the averaging over the choice `e = (e_{i,j})`, with `randomproductintersection` for each pair
`(q, λ)`, a union bound over `λ ∈ Λ_q` and over `q`) and `failProb_numeric` (the numerical choice of `s`).

**Does the step need the spans to have full dimension? No.** The conclusion is `Y_{q,λ} ∩ ∏ E_i ≠ ∅` and the consumer uses only
that the point `y` has `y_i ∈ E_i = span(e_{i,1}, …, e_{i,s})`; `randomproductintersection` already counts the choices `e` for
which some `x ∈ X` has `x_i ∈ span(e_i)` for all `i` (the point `0` is a member of every such product, and a layer containing `0`
is met by the degenerate choice, which is a legitimate member of the count). No independence of the `e_{i,j}` is used, so no
deviation (contrast with `Phase1Step2VerifyIndep`, where the verification step needs a point of `W ∩ P ∖ 𝖹`).

Deviations from the printed statement: the exponent of the density of `Y_{q,λ}` is `(k+1)(t'+nr)` (`Phase2Claim`) and the number of
coordinates is `|κ| = k + 1` (the product over `Option ι`, with `h` as the last coordinate and the coordinates of `I` also random but
unused), so `s` is taken as `κ D + r + 1 + c₀ + ⌈log₂ ε'⁻¹⌉` with `D ≥ t' + n r`; the failure probability bound is that of
`randomproductintersection` (`4 p κ α⁻¹/(p^s - 1)`, not the printed `8 k p^{k(2d+1)r + 1 - s}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Random

variable (p : ℕ) [Fact p.Prime] {κ : Type} [DecidableEq κ] [Fintype κ] (G : κ → Type) [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Q Λt : Type} [Fintype Q]

/-- The failure probability bound `θ = 4 p κ α⁻¹/(p^s - 1)` of `randomproductintersection`. -/
noncomputable def failProb (κc : ℕ) (α : ℝ) (s : ℕ) : ℝ := 4 * p * κc * α⁻¹ / ((p : ℝ) ^ s - 1)

lemma failProb_nonneg (κc : ℕ) {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 1 ≤ s) : 0 ≤ failProb p κc α s := by
  unfold failProb
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hps : (2 : ℝ) ≤ (p : ℝ) ^ s :=
    hp2.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) hs)
  have : 0 < (p : ℝ) ^ s - 1 := by linarith
  positivity

open Classical in
/-- **The random subspaces in `changecategorystep`** ([Mil26] L1417-L1419), the averaging step. Let `Y_{q,λ} ⊆ G_κ`
(`q ∈ Q`, `λ ∈ Λ_q`) be sets of density at least `α`, with `|Λ_q| ≤ N`. For `e_{i,j} ∈ G_i` (`i ∈ κ`, `j ∈ [s]`, `s ≥ 1`)
chosen uniformly, `E_i = ⟨e_{i,1}, …, e_{i,s}⟩`, there is a choice `e` such that the set `𝒬 ∖ 𝒬'` of those `q` for which some
`Y_{q,λ}` misses `∏ E_i` has size at most `N θ |Q|`, `θ = 4pκα⁻¹/(p^s - 1)` (the failure probability of
`randomproductintersection`), hence `|𝒬'| ≥ |Q| - N θ |Q|`. -/
theorem random_subspaces_exists (Λ : Q → Finset Λt) (Y : Q → Λt → Finset (∀ i, G i)) (α : ℝ) (hα : 0 < α)
    (hY : ∀ q, ∀ l ∈ Λ q, α * (Fintype.card (∀ i, G i) : ℝ) ≤ (Y q l).card) (s : ℕ) (hs : 1 ≤ s) (N : ℝ)
    (hΛ : ∀ q, ((Λ q).card : ℝ) ≤ N) :
    ∃ e : ∀ i, Fin s → G i,
      ((Finset.univ.filter fun q : Q => ∃ l ∈ Λ q, ¬ ∃ y ∈ Y q l,
          ∀ i, y i ∈ Submodule.span (ZMod p) (Set.range (e i))).card : ℝ) ≤
        N * failProb p (Fintype.card κ) α s * Fintype.card Q := by
  set θ := failProb p (Fintype.card κ) α s with hθ
  have hθ0 : 0 ≤ θ := failProb_nonneg p _ hα hs
  set Ω : Type := ∀ i, Fin s → G i
  let good : Q → Λt → Ω → Prop := fun q l e => ∃ y ∈ Y q l, ∀ i, y i ∈ Submodule.span (ZMod p) (Set.range (e i))
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  -- the number of bad choices for a fixed `(q, l)`
  have hbad : ∀ q, ∀ l ∈ Λ q, ((Finset.univ.filter fun e : Ω => ¬ good q l e).card : ℝ) ≤
      θ * Fintype.card Ω := by
    intro q l hl
    have h := randomproductintersection p G s hs α hα (Y q l) (hY q l hl)
    have hsplit : ((Finset.univ.filter fun e : Ω => good q l e).card : ℝ) +
        (Finset.univ.filter fun e : Ω => ¬ good q l e).card = Fintype.card Ω := by
      rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have h' : ((Finset.univ.filter fun e : Ω => good q l e).card : ℝ) =
        ((Finset.univ.filter fun e : Ω => ∃ x ∈ Y q l, ∀ i, x i ∈ Submodule.span (ZMod p) (Set.range (e i))).card :
          ℝ) := rfl
    rw [hθ, failProb]
    nlinarith [h, hsplit, h']
  -- averaging over `e`
  have hsum : ∑ e : Ω, ((Finset.univ.filter fun q : Q => ∃ l ∈ Λ q, ¬ good q l e).card : ℝ) ≤
      ∑ _e : Ω, N * θ * Fintype.card Q := by
    calc ∑ e : Ω, ((Finset.univ.filter fun q : Q => ∃ l ∈ Λ q, ¬ good q l e).card : ℝ)
        ≤ ∑ e : Ω, ∑ q : Q, ∑ l ∈ Λ q, (if ¬ good q l e then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases h : ∃ l ∈ Λ q, ¬ good q l e
          · obtain ⟨l, hl, hn⟩ := h
            have hp : ∃ l ∈ Λ q, ¬ good q l e := ⟨l, hl, hn⟩
            simp only [hp, ↓reduceIte]
            have : (1 : ℝ) ≤ ∑ l ∈ Λ q, (if ¬ good q l e then (1 : ℝ) else 0) := by
              calc (1 : ℝ) = if ¬ good q l e then (1 : ℝ) else 0 := by simp [hn]
                _ ≤ _ := Finset.single_le_sum (f := fun l => if ¬ good q l e then (1 : ℝ) else 0)
                    (fun l _ => by split_ifs <;> norm_num) hl
            exact this
          · simp only [h, ↓reduceIte]
            exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
      _ = ∑ q : Q, ∑ l ∈ Λ q, ∑ e : Ω, (if ¬ good q l e then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ q : Q, ∑ l ∈ Λ q, θ * Fintype.card Ω := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun l hl => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact hbad q l hl
      _ ≤ ∑ q : Q, N * (θ * Fintype.card Ω) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hΛ q) (by positivity)
      _ = ∑ _e : Ω, N * θ * Fintype.card Q := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  obtain ⟨e, -, he⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨e, he⟩

/-- The numerical choice of `s` ([Mil26] L1419: `s = k(4d+2)r + 10k + r + log_p ε⁻¹`, here with the exponents of the sets
`Y_{q,λ}` of density `p^{-κ D}` and `|Λ_q| ≤ p^r`): with `s = κ D + r + 1 + c₀ + L`, `2^{c₀} ≥ 8κ`, `2^L ≥ 1/ε'`, the total
failure `|Λ_q| θ` is at most `ε'`. -/
lemma failProb_numeric (κc D r c0 L : ℕ) {ε' : ℝ} (hε : 0 < ε') (hL : 1 / ε' ≤ (2 : ℝ) ^ L)
    (hc0 : (8 * κc : ℝ) ≤ 2 ^ c0) :
    (p : ℝ) ^ r * failProb p κc (((p : ℝ) ^ (κc * D))⁻¹) (κc * D + r + 1 + c0 + L) ≤ ε' := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set X : ℝ := (p : ℝ) ^ (κc * D + r + 1) with hX
  set P : ℝ := (p : ℝ) ^ (c0 + L) with hP
  have hX0 : 0 < X := by positivity
  have hXge : (2 : ℝ) ≤ X := by
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ X := pow_le_pow_right₀ (by linarith) (by omega)
  have hP2 : (2 : ℝ) ^ (c0 + L) ≤ P := pow_le_pow_left₀ (by norm_num) hp2 _
  have hY : 8 * (κc : ℝ) ≤ ε' * P := by
    have h1 : (8 * κc : ℝ) * (1 / ε') ≤ 2 ^ c0 * 2 ^ L :=
      mul_le_mul hc0 hL (by positivity) (by positivity)
    rw [← pow_add] at h1
    have h2 : (8 * κc : ℝ) * (1 / ε') ≤ P := h1.trans hP2
    have := mul_le_mul_of_nonneg_left h2 hε.le
    calc 8 * (κc : ℝ) = ε' * ((8 * κc) * (1 / ε')) := by field_simp
      _ ≤ ε' * P := this
  have hs : (p : ℝ) ^ (κc * D + r + 1 + c0 + L) = X * P := by
    rw [hX, hP, ← pow_add]
    congr 1
    omega
  unfold failProb
  rw [inv_inv, hs]
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by linarith)
  have hXP : (2 : ℝ) ≤ X * P := by nlinarith
  have hden : 0 < X * P - 1 := by linarith
  rw [mul_div_assoc', div_le_iff₀ hden]
  have e1 : (p : ℝ) ^ r * (4 * p * κc * (p : ℝ) ^ (κc * D)) = 4 * κc * X := by
    rw [hX]
    ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hY hX0.le, mul_pos hε hX0]

end Random

end RestrictedAPInverse.Mil26F
