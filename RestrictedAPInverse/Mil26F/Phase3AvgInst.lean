module

public import RestrictedAPInverse.Mil26F.Phase3AvgChoice
public import RestrictedAPInverse.Mil26F.Phase3AvgPartner
public import RestrictedAPInverse.Mil26F.Phase3AvgTuple

/-!
# [Mil26] `inductivemlbogstep`, averaging choice: the choice for the data of the proposition

Instantiates the abstract averaging `avg_choice` (`Phase3AvgChoice`) with the bad events of the τ-claims and the counting lemmas
of `Phase3AvgPartner`, `Phase3AvgTuple`, `Phase3AvgCount` (arXiv:2609.33733v2/multihom2.tex L1612-L1617, repaired).

* `MLBogData.AvgBs`, `AvgBp`, `AvgBT`: the single-triple event (failure of the hypotheses of `tau_exists`, with the goodness
  clause at `I = [k]`), the pair event (`tau_agree`) and the tuple event (`tau_alt_sum_zero`);
* `MLBogData.avg_card_X`: `|X| ≥ (7/8)|G₀|` from `RespHyp` at `d' = 2` for `ε ≤ 1/8`;
* `MLBogData.avg_count_Bs`, `avg_count_Bp`, `avg_count_BT`: the counts `(ε + 3η)|G₀|³`, `(η + 2ε)|G₀|⁵`, `(η + 2ε)|G₀|^{6dd-1}`;
* `MLBogData.avg_choice_main`: the point `ω = (x_i, y_i)_{i < 2D₀}` with the three simultaneous bounds (the sets of bad `a`,
  of bad pairs `(a, x)` of the per-step event, and of bad additive `a`-tuples for each `dd ∈ [2, D₀]`);
* `MLBogData.not_AvgBs`, `not_AvgBp`, `not_AvgBT`: a non-bad object satisfies the hypotheses of `tau_exists`, `tau_agree`,
  `tau_alt_sum_zero` respectively.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Inst

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

namespace MLBogData

variable (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
  (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ)

/-- **The single-triple bad event** `Bs`: the hypotheses of `tau_exists` fail for `(a, x, y)`: the quadruple is not
respected (or a point is outside `X`), or (`I ≠ [k]`) the triple is not good, or (`I = [k]`) it has no good partner. -/
def AvgBs (a : G₀) (u : G₀ × G₀) : Prop :=
  ¬ d.RespTriple φ X (a, u) ∨ (d.I ≠ Finset.univ ∧ ¬ d.GoodTriple η Λ a u.1 u.2) ∨
    (d.I = Finset.univ ∧ ¬ d.HasPartner X Λ η (a, u))

/-- **The pair bad event** `Bp`: for the two triples `(a, u), (a, v)` with all roles in `X`, the hypotheses of `tau_agree` fail. -/
def AvgBp (a : G₀) (u v : G₀ × G₀) : Prop :=
  (∀ ρ, rolePt (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀) ρ ∈ X) ∧
    ¬ (d.GoodTuple η Λ (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀) ∧
      d.Resp φ (xTup (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀)) ∧
      d.Resp φ (yTup (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀)))

/-- **The tuple bad event** `BT` for the `2dd`-tuple `(a_i, u_i)`: the hypotheses of `tau_alt_sum_zero` fail. -/
def AvgBT (dd : ℕ) (a : Fin (2 * dd) → G₀) (u : Fin (2 * dd) → G₀ × G₀) : Prop :=
  (∀ ρ, rolePt (fun i => (a i, u i)) ρ ∈ X) ∧
    ¬ (d.GoodTuple η Λ (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀) ∧
      d.Resp φ (xTup (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀)) ∧
      d.Resp φ (yTup (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀)))

end MLBogData

/-- `|X| ≥ (7/8)|G₀|` from `RespHyp` at `d' = 2` (needs `ε ≤ 1/8`). -/
theorem MLBogData.avg_card_X (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀) {ε : ℝ} {D₀ : ℕ}
    (hD : 1 ≤ D₀) (hε : ε ≤ 1 / 8) (h : d.RespHyp φ X ε D₀) :
    (7 : ℝ) / 8 * (Fintype.card G₀ : ℝ) ≤ X.card := by
  classical
  have h2 := h 2 le_rfl (by omega)
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hN0 : 0 < N := avg_card_G0_pos
  set Q := (Finset.univ : Finset (Fin (2 * 2) → G₀)).filter fun q =>
    altSum q = 0 ∧ (∀ j, q j ∈ X) ∧ d.Resp φ q with hQ
  have h3 : ∀ q : Fin (2 * 2) → G₀, altSum q = 0 → q 3 = q 0 - q 1 + q 2 := by
    intro q hs
    have : altSum q = q 0 - q 1 + q 2 - q 3 := by
      simp [altSum, Fin.sum_univ_succ, pow_succ]
      abel
    rw [this] at hs
    exact (sub_eq_zero.1 hs).symm
  have hle : Q.card ≤ (X ×ˢ X ×ˢ X).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q 0, q 1, q 2)) (fun q hq => ?_) (fun q hq q' hq' he => ?_)
    · rw [hQ, Finset.mem_coe, Finset.mem_filter] at hq
      simp only [Finset.mem_coe, Finset.mem_product]
      exact ⟨hq.2.2.1 0, hq.2.2.1 1, hq.2.2.1 2⟩
    · rw [hQ, Finset.mem_coe, Finset.mem_filter] at hq hq'
      simp only [Prod.mk.injEq] at he
      obtain ⟨e0, e1, e2⟩ := he
      funext j
      fin_cases j
      · exact e0
      · exact e1
      · exact e2
      · simp only [Fin.reduceFinMk]
        rw [h3 q hq.2.1, h3 q' hq'.2.1, e0, e1, e2]
  have hcube : (Q.card : ℝ) ≤ (X.card : ℝ) ^ 3 := by
    have : (Q.card : ℝ) ≤ ((X ×ˢ X ×ˢ X).card : ℝ) := by exact_mod_cast hle
    simpa [Finset.card_product, pow_succ, mul_assoc] using this
  have h2' : (1 - ε) * N ^ 3 ≤ Q.card := by
    have : (2 * 2 - 1 : ℕ) = 3 := rfl
    rw [this] at h2
    exact h2
  by_contra hcon
  push Not at hcon
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have h4 : (X.card : ℝ) ^ 3 < (7 / 8 * N) ^ 3 := pow_lt_pow_left₀ hcon hX0 (by norm_num)
  have h5 : (7 / 8 * N) ^ 3 ≤ 7 / 8 * N ^ 3 := by
    have : (7 / 8 * N) ^ 3 = (7 / 8) ^ 3 * N ^ 3 := by ring
    rw [this]
    have : (0 : ℝ) ≤ N ^ 3 := by positivity
    nlinarith
  have : (7 : ℝ) / 8 * N ^ 3 ≤ (1 - ε) * N ^ 3 := by
    have : (0 : ℝ) ≤ N ^ 3 := by positivity
    nlinarith
  linarith

namespace MLBogData

lemma xTup_pair (a : G₀) (u v : G₀ × G₀) :
    xTup (![(a, u), (a, v)] : Fin 2 → G₀ × G₀ × G₀) = ![u.1 + a, u.1, v.1, v.1 + a] := by
  funext j
  fin_cases j <;> simp [xTup, finProdFinEquiv, Fin.divNat, Fin.modNat]

lemma yTup_pair (a : G₀) (u v : G₀ × G₀) :
    yTup (![(a, u), (a, v)] : Fin 2 → G₀ × G₀ × G₀) = ![u.2 + a, u.2, v.2, v.2 + a] := by
  funext j
  fin_cases j <;> simp [yTup, finProdFinEquiv, Fin.divNat, Fin.modNat]

lemma rolePt_mem_pair {X : Finset G₀} {a : G₀} {u v : G₀ × G₀}
    (hu : u.1 + a ∈ X ∧ u.1 ∈ X ∧ u.2 + a ∈ X ∧ u.2 ∈ X) (hv : v.1 + a ∈ X ∧ v.1 ∈ X ∧ v.2 + a ∈ X ∧ v.2 ∈ X) :
    ∀ ρ, rolePt (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀) ρ ∈ X := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [rolePt, iiiXs] <;> tauto

open Classical in
/-- **Counting `Bs`**: at most `(ε + 3η)|G₀|³` triples fail the hypotheses of `tau_exists`. -/
theorem avg_count_Bs (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {ε η : ℝ} {D₀ : ℕ} (hD : 1 ≤ D₀)
    (hX : (7 : ℝ) / 8 * (Fintype.card G₀ : ℝ) ≤ X.card) (hR : d.RespHyp φ X ε D₀) (hII : d.CondII X Λ η)
    (hIII : d.CondIII X Λ η D₀) :
    (((Finset.univ : Finset (G₀ × (G₀ × G₀))).filter fun e => d.AvgBs φ X Λ η e.1 e.2).card : ℝ) ≤
      (ε + 3 * η) * (Fintype.card G₀ : ℝ) ^ 3 := by
  have h1 := d.card_not_respTriple φ X hD hR
  have h3 := d.card_not_hasPartner X Λ hD hX hIII
  have hsub : ((Finset.univ : Finset (G₀ × (G₀ × G₀))).filter fun e => d.AvgBs φ X Λ η e.1 e.2) ⊆
      ((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t => ¬ d.RespTriple φ X t) ∪
      (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun τ =>
        τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧ ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2) ∪
      ((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t =>
        t.2.1 ∈ shiftSet X t.1 ∧ t.2.2 ∈ shiftSet X t.1 ∧ ¬ d.HasPartner X Λ η t)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    by_cases hr : d.RespTriple φ X e
    · right
      obtain ⟨hx1, hx2, hy1, hy2, hrr⟩ := hr
      rcases he with he | ⟨-, he⟩ | ⟨-, he⟩
      · exact absurd ⟨hx1, hx2, hy1, hy2, hrr⟩ he
      · left; exact ⟨hx1, hx2, hy1, hy2, he⟩
      · right; exact ⟨mem_shiftSet.2 ⟨hx1, hx2⟩, mem_shiftSet.2 ⟨hy1, hy2⟩, he⟩
    · left; exact hr
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le ((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t => ¬ d.RespTriple φ X t)
    ((((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun τ =>
        τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧ ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2) ∪
      ((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t =>
        t.2.1 ∈ shiftSet X t.1 ∧ t.2.2 ∈ shiftSet X t.1 ∧ ¬ d.HasPartner X Λ η t)))
  have hu2 := Finset.card_union_le
    ((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun τ =>
        τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧ ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2)
    ((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t =>
        t.2.1 ∈ shiftSet X t.1 ∧ t.2.2 ∈ shiftSet X t.1 ∧ ¬ d.HasPartner X Λ η t)
  have hc : ((((Finset.univ : Finset (G₀ × (G₀ × G₀))).filter fun e => d.AvgBs φ X Λ η e.1 e.2).card : ℕ) : ℝ) ≤
      (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t => ¬ d.RespTriple φ X t).card : ℝ) +
      ((((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun τ =>
        τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧ ¬ d.GoodTriple η Λ τ.1 τ.2.1 τ.2.2).card : ℝ) +
      (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t =>
        t.2.1 ∈ shiftSet X t.1 ∧ t.2.2 ∈ shiftSet X t.1 ∧ ¬ d.HasPartner X Λ η t).card : ℝ)) := by
    have : _ ≤ _ := hcard.trans (hu.trans (Nat.add_le_add_left hu2 _))
    exact_mod_cast this
  have hII' := hII
  unfold CondII at hII'
  linarith

open Classical in
/-- **Counting `Bp`**: at most `(η + 2ε)|G₀|⁵` pairs of triples `((a,u),(a,v))` fail the hypotheses of `tau_agree`. -/
theorem avg_count_Bp (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {ε η : ℝ} {D₀ : ℕ} (hD : 1 ≤ D₀)
    (hR : d.RespHyp φ X ε D₀) (hIII : d.CondIII X Λ η D₀) :
    (((Finset.univ : Finset (G₀ × (G₀ × G₀) × (G₀ × G₀))).filter fun e =>
        d.AvgBp φ X Λ η e.1 e.2.1 e.2.2).card : ℝ) ≤ (η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ 5 := by
  have h := card_not_tupGood d φ X Λ (dd := 1) le_rfl hD hR hIII
  refine le_trans ?_ h
  have hle : ((Finset.univ : Finset (G₀ × (G₀ × G₀) × (G₀ × G₀))).filter fun e =>
        d.AvgBp φ X Λ η e.1 e.2.1 e.2.2).card ≤ ((Finset.univ : Finset (Fin (2 * 1) → G₀ × G₀ × G₀)).filter fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧
          ¬ (d.GoodTuple η Λ q ∧ d.Resp φ (xTup q) ∧ d.Resp φ (yTup q))).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => (![(e.1, e.2.1), (e.1, e.2.2)] : Fin (2 * 1) → G₀ × G₀ × G₀)) (fun e he => ?_) (fun e he e' he' hee => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at he
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, he.2.1, he.2.2⟩
      rw [avg_altSum_two]; simp
    · have h0 := congrFun hee 0
      have h1 := congrFun hee 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [Prod.mk.injEq] at h0 h1
      exact Prod.ext h0.1 (Prod.ext h0.2 h1.2)
  exact_mod_cast hle

open Classical in
/-- **Counting `BT`**: for `1 ≤ dd ≤ D₀`, at most `(η + 2ε)|G₀|^{6dd-1}` additive `2dd`-tuples fail the hypotheses of
`tau_alt_sum_zero`. -/
theorem avg_count_BT (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {ε η : ℝ} {D₀ dd : ℕ} (h1 : 1 ≤ dd) (h2 : dd ≤ D₀)
    (hR : d.RespHyp φ X ε D₀) (hIII : d.CondIII X Λ η D₀) :
    (((Finset.univ : Finset ((Fin (2 * dd) → G₀) × (Fin (2 * dd) → G₀ × G₀))).filter fun e =>
        altSum e.1 = 0 ∧ d.AvgBT φ X Λ η dd e.1 e.2).card : ℝ) ≤ (η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (6 * dd - 1) := by
  have h := card_not_tupGood d φ X Λ h1 h2 hR hIII
  refine le_trans ?_ h
  have hle : ((Finset.univ : Finset ((Fin (2 * dd) → G₀) × (Fin (2 * dd) → G₀ × G₀))).filter fun e =>
        altSum e.1 = 0 ∧ d.AvgBT φ X Λ η dd e.1 e.2).card ≤
      ((Finset.univ : Finset (Fin (2 * dd) → G₀ × G₀ × G₀)).filter fun q =>
        altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧
          ¬ (d.GoodTuple η Λ q ∧ d.Resp φ (xTup q) ∧ d.Resp φ (yTup q))).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => (fun i => (e.1 i, e.2 i) : Fin (2 * dd) → G₀ × G₀ × G₀)) (fun e he => ?_) (fun e he e' he' hee => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at he
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, he.2.1, he.2.2.1, he.2.2.2⟩
    · have h0 : ∀ i, (e.1 i, e.2 i) = (e'.1 i, e'.2 i) := fun i => congrFun hee i
      exact Prod.ext (funext fun i => (Prod.mk.inj (h0 i)).1) (funext fun i => (Prod.mk.inj (h0 i)).2)
  exact_mod_cast hle

open Classical in
/-- **The averaging choice with the data of `inductivemlbogstep`**: some `ω = (x_i, y_i)_{i<2D₀}` has
simultaneously (i) few `a` for which a triple `(a, ω_i)` fails `tau_exists` or a pair `((a, ω_0), (a, ω_j))` fails `tau_agree`,
(ii) few pairs `(a, x)` for which the quadruple `(x + a, x, x₁, x₁ + a)` with `x₁ = (ω_0).1` is not respected (the per-step event),
(iii) for each `dd ∈ [2, D₀]` few additive `2dd`-tuples `a` for which the tuple `(a_i, ω_i)_{i<2dd}` fails `tau_alt_sum_zero`. -/
theorem avg_choice_main (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {ε η : ℝ} {D₀ : ℕ} (hD : 1 ≤ D₀) (hε0 : 0 < ε) (hη0 : 0 < η)
    (hε8 : ε ≤ 1 / 8) (hR : d.RespHyp φ X ε D₀) (hII : d.CondII X Λ η) (hIII : d.CondIII X Λ η D₀) :
    ∃ ω : Fin (2 * D₀) → G₀ × G₀,
      ((Finset.univ.filter fun a : G₀ => (∃ i, d.AvgBs φ X Λ η a (ω i)) ∨
          ∃ j : Fin (2 * D₀), j.val ≠ 0 ∧ d.AvgBp φ X Λ η a (ω ⟨0, by omega⟩) (ω j)).card : ℝ) ≤
        (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * (Fintype.card G₀ : ℝ)) ∧
      ((Finset.univ.filter fun e : G₀ × G₀ => ¬ d.RespTriple φ X (e.1, e.2, (ω ⟨0, by omega⟩).1)).card : ℝ) ≤
        (D₀ + 1) * (ε * (Fintype.card G₀ : ℝ) ^ 2) ∧
      ∀ (dd : ℕ) (_h2 : 2 ≤ dd) (_h3 : dd ≤ D₀),
        ((Finset.univ.filter fun a : Fin (2 * dd) → G₀ => altSum a = 0 ∧
            d.AvgBT φ X Λ η dd a (fun i => ω (Fin.castLE (by omega) i))).card : ℝ) ≤
          (D₀ + 1) * ((η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (2 * dd - 1)) := by
  have hX := d.avg_card_X φ X hD hε8 hR
  obtain ⟨ω, h1, h2, h3⟩ := avg_choice hD (fun a u => d.AvgBs φ X Λ η a u) (fun a u v => d.AvgBp φ X Λ η a u v)
    (fun a x x1 => ¬ d.RespTriple φ X (a, x, x1)) (fun dd a u => d.AvgBT φ X Λ η dd a u)
    (βs := ε + 3 * η) (βp := η + 2 * ε) (βP := ε) (βT := η + 2 * ε) (by positivity) (by positivity) hε0
    (by positivity) (avg_count_Bs d φ X Λ hD hX hR hII hIII) (avg_count_Bp d φ X Λ hD hR hIII)
    (by have := d.card_not_respTriple φ X hD hR; convert this using 3; ext e; simp)
    (fun dd h2 h3 => avg_count_BT d φ X Λ (by omega) h3 hR hIII)
  refine ⟨ω, ?_, ?_, fun dd a b => ?_⟩
  · convert h1
  · convert h2
  · convert h3 dd a b

section Consume

variable (d : MLBogData p k m r G₀ G) (φ : G₀ → (∀ i, G i) → H) (X : Finset G₀)
  (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ)

/-- A triple that is not `Bs`-bad satisfies the case hypotheses of `tau_exists`. -/
lemma not_AvgBs {a : G₀} {u : G₀ × G₀} (h : ¬ d.AvgBs φ X Λ η a u) :
    d.RespTriple φ X (a, u) ∧ (d.I ≠ Finset.univ → d.GoodTriple η Λ a u.1 u.2) ∧
      (d.I = Finset.univ → ∃ t₂ : G₀ × G₀ × G₀, d.GoodTuple η Λ ![(a, u), t₂]) := by
  classical
  unfold AvgBs at h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun hI => ?_⟩
  obtain ⟨t₂, -, -, -, ht⟩ := h3 hI
  exact ⟨t₂, ht⟩

/-- A pair of valid triples that is not `Bp`-bad satisfies the hypotheses of `tau_agree`. -/
lemma not_AvgBp {a : G₀} {u v : G₀ × G₀} (hu : d.RespTriple φ X (a, u)) (hv : d.RespTriple φ X (a, v))
    (h : ¬ d.AvgBp φ X Λ η a u v) :
    d.GoodTuple η Λ ![(a, u), (a, v)] ∧ d.Resp φ ![u.1 + a, u.1, v.1, v.1 + a] ∧
      d.Resp φ ![u.2 + a, u.2, v.2, v.2 + a] := by
  have hroles := rolePt_mem_pair (X := X) (a := a) (u := u) (v := v) ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1⟩
    ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
  have h' : d.GoodTuple η Λ (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀) ∧
      d.Resp φ (xTup (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀)) ∧
      d.Resp φ (yTup (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀)) := by
    by_contra hc
    exact h ⟨hroles, hc⟩
  have ex : xTup (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀) = ![u.1 + a, u.1, v.1, v.1 + a] := xTup_pair a u v
  have ey : yTup (![(a, u), (a, v)] : Fin (2 * 1) → G₀ × G₀ × G₀) = ![u.2 + a, u.2, v.2, v.2 + a] := yTup_pair a u v
  rw [ex, ey] at h'
  exact h'

/-- An additive tuple of valid triples that is not `BT`-bad satisfies the hypotheses of `tau_alt_sum_zero`. -/
lemma not_AvgBT {dd : ℕ} {a : Fin (2 * dd) → G₀} {u : Fin (2 * dd) → G₀ × G₀}
    (hu : ∀ i, d.RespTriple φ X (a i, u i)) (h : ¬ d.AvgBT φ X Λ η dd a u) :
    d.GoodTuple η Λ (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀) ∧
      d.Resp φ (xTup (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀)) ∧
      d.Resp φ (yTup (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀)) := by
  have hroles : ∀ ρ, rolePt (fun i => (a i, u i) : Fin (2 * dd) → G₀ × G₀ × G₀) ρ ∈ X := by
    rintro ⟨i, j⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hu i
    fin_cases j <;> simp [rolePt, iiiXs] <;> assumption
  by_contra hc
  exact h ⟨hroles, hc⟩

end Consume

end MLBogData

end Inst

end RestrictedAPInverse.Mil26F
