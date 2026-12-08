module

public import RestrictedAPInverse.Mil26F.Phase3AvgCount
public import RestrictedAPInverse.Mil26F.Phase3TauExists
public import RestrictedAPInverse.Mil26F.Phase1Step1Prop

/-!
# [Mil26] `inductivemlbogstep`, `τ` extension claim: counting the tuple events

Counting step behind the second part of the τ-claim and the agreement claim (arXiv:2609.33733v2/multihom2.tex L1590-L1611).

* `MLBogData.card_not_resp_mul`: from `RespHyp`, at most `ε|G₀|^{2d'-1}` additive `2d'`-tuples of points of `X` are not
  variety-respected (stated multiplied by `|G₀|`);
* `MLBogData.xTup_inj`, `xTup_mem`, `yTup_mem`, `avgSwapT`: the `x`-side tuple `xTup q` determines `(a_i, x_i)`, and its
  entries are roles;
* `MLBogData.card_not_respX_mul`, `card_not_respY_mul`: the `x`-side and `y`-side tuples of a tuple
  `q = (a_i,x_i,y_i)_{i<2dd}` with `∑ (-1)^i a_i = 0` are unrespected for at most `ε|G₀|^{6dd-1}` of the `q` (needs `RespHyp`
  at `d' = 2dd ≤ 2D₀`);
* `MLBogData.card_not_tupGood`: all but `(η + 2ε)|G₀|^{6dd-1}` additive tuples `q` with all roles in `X` satisfy the three
  hypotheses of `tau_alt_sum_zero` (`GoodTuple`, `Resp (xTup q)`, `Resp (yTup q)`) for `1 ≤ dd ≤ D₀`. At `dd = 1` and
  `q = ((a,x₀,y₀),(a,x₁,y₁))` this is exactly the hypothesis set of `tau_agree` (`xTup q = ![x₀+a, x₀, x₁, x₁+a]`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Tuple

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

lemma avg_card_G0_pos : (0 : ℝ) < (Fintype.card G₀ : ℝ) := by
  have : 0 < Fintype.card G₀ := Fintype.card_pos
  exact_mod_cast this

open Classical in
/-- **Counting the unrespected `2d'`-tuples** (from `RespHyp`): at most `ε |G₀|^{2d'-1}` additive `2d'`-tuples of points of `X`
are not variety-respected (stated multiplied by `|G₀|`). -/
theorem MLBogData.card_not_resp_mul (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) {ε : ℝ}
    {D₀ : ℕ} {d' n : ℕ} (hn : n = 2 * d') (h2 : 2 ≤ d') (h3 : d' ≤ 2 * D₀) (h : d.RespHyp φ X ε D₀) :
    (((Finset.univ : Finset (Fin n → G₀)).filter fun u =>
        altSum u = 0 ∧ (∀ j, u j ∈ X) ∧ ¬ d.Resp φ u).card : ℝ) * (Fintype.card G₀ : ℝ) ≤
      ε * (Fintype.card G₀ : ℝ) ^ n := by
  subst hn
  have hR := h d' h2 h3
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  set S := (Finset.univ : Finset (Fin (2 * d') → G₀)).filter fun u => altSum u = 0 ∧ (∀ j, u j ∈ X) with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun u => d.Resp φ u)
  have hgood : (Finset.univ.filter fun u : Fin (2 * d') → G₀ => altSum u = 0 ∧ (∀ j, u j ∈ X) ∧ d.Resp φ u) =
      S.filter (fun u => d.Resp φ u) := by
    ext u; simp [hS, and_assoc]
  have hbad : (Finset.univ.filter fun u : Fin (2 * d') → G₀ => altSum u = 0 ∧ (∀ j, u j ∈ X) ∧ ¬ d.Resp φ u) =
      S.filter (fun u => ¬ d.Resp φ u) := by
    ext u; simp [hS, and_assoc]
  rw [hbad]
  rw [hgood] at hR
  have hadd := card_additiveTuples (G₀ := G₀) (n := 2 * d') (by omega)
  have hSle : S.card ≤ (Finset.univ.filter fun x : Fin (2 * d') → G₀ => IsAdditiveTuple x).card := by
    refine Finset.card_le_card fun u hu => ?_
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hu.1⟩
  have hN0 : 0 < N := avg_card_G0_pos
  have h1 : (S.card : ℝ) * N ≤ N ^ (2 * d') := by
    have : (S.card : ℝ) ≤ (Finset.univ.filter fun x : Fin (2 * d') → G₀ => IsAdditiveTuple x).card := by
      exact_mod_cast hSle
    have hadd' : ((Finset.univ.filter fun x : Fin (2 * d') → G₀ => IsAdditiveTuple x).card : ℝ) * N = N ^ (2 * d') := by
      rw [hN]; exact_mod_cast hadd
    calc (S.card : ℝ) * N ≤ _ * N := by gcongr
      _ = _ := hadd'
  have hsplit' : ((S.filter fun u => d.Resp φ u).card : ℝ) + ((S.filter fun u => ¬ d.Resp φ u).card : ℝ) = S.card := by
    exact_mod_cast hsplit
  have hpow : N ^ (2 * d') = N ^ (2 * d' - 1) * N := by
    rw [← pow_succ]; congr 1; omega
  have hR' : (1 - ε) * N ^ (2 * d') ≤ ((S.filter fun u => d.Resp φ u).card : ℝ) * N := by
    rw [hpow]
    have := mul_le_mul_of_nonneg_right hR hN0.le
    linarith
  nlinarith

namespace MLBogData

lemma xTup_pos0 {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (i : Fin n) :
    xTup q (finProdFinEquiv (i, 0)) = if (i : ℕ) % 2 = 0 then (q i).2.1 + (q i).1 else (q i).2.1 := by
  by_cases h : (i : ℕ) % 2 = 0 <;> simp [xTup, h]

lemma xTup_pos1 {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (i : Fin n) :
    xTup q (finProdFinEquiv (i, 1)) = if (i : ℕ) % 2 = 0 then (q i).2.1 else (q i).2.1 + (q i).1 := by
  by_cases h : (i : ℕ) % 2 = 0 <;> simp [xTup, h]

/-- The `x`-side tuple determines the `(a_i, x_i)`. -/
lemma xTup_inj {n : ℕ} {q q' : Fin n → G₀ × G₀ × G₀} (h : xTup q = xTup q') (i : Fin n) :
    (q i).1 = (q' i).1 ∧ (q i).2.1 = (q' i).2.1 := by
  have h0 := congrFun h (finProdFinEquiv (i, 0))
  have h1 := congrFun h (finProdFinEquiv (i, 1))
  rw [xTup_pos0, xTup_pos0] at h0
  rw [xTup_pos1, xTup_pos1] at h1
  by_cases hi : (i : ℕ) % 2 = 0
  · simp only [hi, ite_true] at h0 h1
    rw [h1] at h0
    exact ⟨add_left_cancel h0, h1⟩
  · simp only [hi, ite_false] at h0 h1
    rw [h0] at h1
    exact ⟨add_left_cancel h1, h0⟩

lemma xTup_mem {n : ℕ} {q : Fin n → G₀ × G₀ × G₀} {X : Finset G₀} (hX : ∀ ρ, rolePt q ρ ∈ X) (j : Fin (n * 2)) :
    xTup q j ∈ X := by
  unfold xTup
  split_ifs
  · simpa [rolePt, iiiXs] using hX ((finProdFinEquiv.symm j).1, 0)
  · simpa [rolePt, iiiXs] using hX ((finProdFinEquiv.symm j).1, 1)

lemma yTup_mem {n : ℕ} {q : Fin n → G₀ × G₀ × G₀} {X : Finset G₀} (hX : ∀ ρ, rolePt q ρ ∈ X) (j : Fin (n * 2)) :
    yTup q j ∈ X := by
  unfold yTup
  split_ifs
  · simpa [rolePt, iiiXs] using hX ((finProdFinEquiv.symm j).1, 2)
  · simpa [rolePt, iiiXs] using hX ((finProdFinEquiv.symm j).1, 3)

/-- Swapping the roles of `x` and `y` in every triple. -/
def avgSwapT {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) : Fin n → G₀ × G₀ × G₀ := fun i => ((q i).1, (q i).2.2, (q i).2.1)

lemma xTup_avgSwapT {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) : xTup (avgSwapT q) = yTup q := rfl

lemma yTup_avgSwapT {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) : yTup (avgSwapT q) = xTup q := rfl

lemma avgSwapT_avgSwapT {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) : avgSwapT (avgSwapT q) = q := rfl

open Classical in
/-- The unrespected `x`-side tuples (stated multiplied by `|G₀|`). -/
theorem card_not_respX_mul (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) {ε : ℝ}
    {D₀ dd : ℕ} (h1 : 1 ≤ dd) (h2 : dd ≤ D₀) (h : d.RespHyp φ X ε D₀) :
    (((Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ j, xTup q j ∈ X) ∧ ¬ d.Resp φ (xTup q)).card : ℝ) *
        (Fintype.card G₀ : ℝ) ≤ ε * (Fintype.card G₀ : ℝ) ^ (6 * dd) := by
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  set U := (Finset.univ : Finset (Fin (2 * dd * 2) → G₀)).filter fun u =>
    altSum u = 0 ∧ (∀ j, u j ∈ X) ∧ ¬ d.Resp φ u with hU
  have hUc := d.card_not_resp_mul φ X (n := 2 * dd * 2) (d' := 2 * dd) (D₀ := D₀) (by ring) (by omega) (by omega) h
  rw [← hU] at hUc
  have hle : (Finset.univ.filter fun q : Fin (2 * dd) → G₀ × G₀ × G₀ =>
      altSum (fun i => (q i).1) = 0 ∧ (∀ j, xTup q j ∈ X) ∧ ¬ d.Resp φ (xTup q)).card ≤
      (U ×ˢ (Finset.univ : Finset (Fin (2 * dd) → G₀))).card := by
    refine Finset.card_le_card_of_injOn (fun q => (xTup q, fun i => (q i).2.2)) (fun q hq => ?_) (fun q hq q' hq' he => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨-, ha, hx, hr⟩ := hq
      rw [Finset.mem_coe, Finset.mem_product, hU, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, isAdditiveTuple_xTup q ha, hx, hr⟩, Finset.mem_univ _⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨hx, hy⟩ := he
      funext i
      obtain ⟨e1, e2⟩ := xTup_inj hx i
      exact Prod.ext e1 (Prod.ext e2 (congrFun hy i))
  have hcard : ((U ×ˢ (Finset.univ : Finset (Fin (2 * dd) → G₀))).card : ℝ) = (U.card : ℝ) * N ^ (2 * dd) := by
    rw [Finset.card_product]; simp [hN]
  have hle' : ((Finset.univ.filter fun q : Fin (2 * dd) → G₀ × G₀ × G₀ =>
      altSum (fun i => (q i).1) = 0 ∧ (∀ j, xTup q j ∈ X) ∧ ¬ d.Resp φ (xTup q)).card : ℝ) ≤
      (U.card : ℝ) * N ^ (2 * dd) := by
    rw [← hcard]; exact_mod_cast hle
  have hN0 : 0 < N := avg_card_G0_pos
  calc _ ≤ ((U.card : ℝ) * N ^ (2 * dd)) * N := by gcongr
    _ = ((U.card : ℝ) * N) * N ^ (2 * dd) := by ring
    _ ≤ (ε * N ^ (2 * dd * 2)) * N ^ (2 * dd) := by gcongr
    _ = ε * N ^ (6 * dd) := by rw [mul_assoc, ← pow_add]; congr 2; ring

open Classical in
/-- The unrespected `y`-side tuples (stated multiplied by `|G₀|`). -/
theorem card_not_respY_mul (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) {ε : ℝ}
    {D₀ dd : ℕ} (h1 : 1 ≤ dd) (h2 : dd ≤ D₀) (h : d.RespHyp φ X ε D₀) :
    (((Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ j, yTup q j ∈ X) ∧ ¬ d.Resp φ (yTup q)).card : ℝ) *
        (Fintype.card G₀ : ℝ) ≤ ε * (Fintype.card G₀ : ℝ) ^ (6 * dd) := by
  have := card_not_respX_mul d φ X h1 h2 h
  convert this using 3
  refine Finset.card_nbij' avgSwapT avgSwapT (fun q hq => ?_) (fun q hq => ?_) (fun q _ => avgSwapT_avgSwapT q) (fun q _ => avgSwapT_avgSwapT q)
  · simpa [xTup_avgSwapT, yTup_avgSwapT, avgSwapT] using hq
  · simpa [xTup_avgSwapT, yTup_avgSwapT, avgSwapT] using hq

open Classical in
/-- **The `2dd`-tuple lifting** ([Mil26] L1590-L1600): for `1 ≤ dd ≤ D₀`, all but `(η + 2ε)|G₀|^{6dd-1}` of the
tuples `(a_i, x_i, y_i)_{i ∈ [2dd]}` with `∑ (-1)^i a_i = 0` and all the points in `X` satisfy the three hypotheses of
`tau_alt_sum_zero` (`GoodTuple`, `Resp` of the `x`-side tuple, `Resp` of the `y`-side tuple). -/
theorem card_not_tupGood (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {ε η : ℝ} {D₀ dd : ℕ} (h1 : 1 ≤ dd) (h2 : dd ≤ D₀)
    (hR : d.RespHyp φ X ε D₀) (hIII : d.CondIII X Λ η D₀) :
    (((Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧
          ¬ (d.GoodTuple η Λ q ∧ d.Resp φ (xTup q) ∧ d.Resp φ (yTup q))).card : ℝ) ≤
      (η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (6 * dd - 1) := by
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hN0 : 0 < N := avg_card_G0_pos
  set B3 := (Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
    altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧ ¬ d.GoodTuple η Λ q with hB3
  set Bx := (Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
    altSum (fun i => (q i).1) = 0 ∧ (∀ j, xTup q j ∈ X) ∧ ¬ d.Resp φ (xTup q) with hBx
  set By := (Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
    altSum (fun i => (q i).1) = 0 ∧ (∀ j, yTup q j ∈ X) ∧ ¬ d.Resp φ (yTup q) with hBy
  have hsub : (Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter (fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧
          ¬ (d.GoodTuple η Λ q ∧ d.Resp φ (xTup q) ∧ d.Resp φ (yTup q))) ⊆ B3 ∪ Bx ∪ By := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨ha, hX, hn⟩ := hq
    simp only [hB3, hBx, hBy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hg : d.GoodTuple η Λ q
    · by_cases hx : d.Resp φ (xTup q)
      · right
        exact ⟨ha, yTup_mem hX, fun hy => hn ⟨hg, hx, hy⟩⟩
      · left; right
        exact ⟨ha, xTup_mem hX, hx⟩
    · left; left
      exact ⟨ha, hX, hg⟩
  have c3 : (B3.card : ℝ) ≤ η * N ^ (6 * dd - 1) := hIII dd h1 h2
  have cx := card_not_respX_mul d φ X h1 h2 hR
  have cy := card_not_respY_mul d φ X h1 h2 hR
  have hpow : N ^ (6 * dd) = N ^ (6 * dd - 1) * N := by
    rw [← pow_succ]; congr 1; omega
  have cx' : (Bx.card : ℝ) ≤ ε * N ^ (6 * dd - 1) := by
    rw [hpow, ← mul_assoc] at cx
    exact le_of_mul_le_mul_right cx hN0
  have cy' : (By.card : ℝ) ≤ ε * N ^ (6 * dd - 1) := by
    rw [hpow, ← mul_assoc] at cy
    exact le_of_mul_le_mul_right cy hN0
  have hu : ((B3 ∪ Bx ∪ By).card : ℝ) ≤ B3.card + Bx.card + By.card := by
    have := Finset.card_union_le (B3 ∪ Bx) By
    have h' := Finset.card_union_le B3 Bx
    exact_mod_cast this.trans (Nat.add_le_add_right h' _)
  have := Finset.card_le_card hsub
  have hh : (((Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter (fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧
          ¬ (d.GoodTuple η Λ q ∧ d.Resp φ (xTup q) ∧ d.Resp φ (yTup q)))).card : ℝ) ≤ ((B3 ∪ Bx ∪ By).card : ℝ) := by
    exact_mod_cast this
  linarith

end MLBogData

end Tuple

end RestrictedAPInverse.Mil26F
