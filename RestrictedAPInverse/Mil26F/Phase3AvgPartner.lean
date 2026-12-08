module

public import RestrictedAPInverse.Mil26F.Phase3AvgCount
public import RestrictedAPInverse.Mil26F.Phase3TauExists

/-!
# [Mil26] `inductivemlbogstep`, `τ` extension claim, goodness at `I = [k]`: pair counting

Counting step for the case `I = [k]`, which needs its own argument because condition (ii) is vacuous there: condition (iii) of `mlbogregularization` at `d = 1` supplies, for all but
`2 η |G₀|³` triples `(a, x, y)` with `x + a, x, y + a, y ∈ X`, a good partner `(a, x₂, y₂)`, which is the goodness hypothesis
of `tau_exists` at `I = [k]`.

* `shiftSet X a = {x : x + a ∈ X ∧ x ∈ X}`, of size `≥ (3/4)|G₀|` when `|X| ≥ (7/8)|G₀|`;
* `MLBogData.HasPartner`: some `(a, x₂, y₂)` with `x₂, y₂ ∈ shiftSet X a` makes `((a,x,y),(a,x₂,y₂))` a `GoodTuple`;
* `MLBogData.card_not_hasPartner`: all but `2η|G₀|³` admissible triples have a good partner.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Partner

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- The admissible shifts `x` for the step `a`: `x + a, x ∈ X`. -/
def shiftSet (X : Finset G₀) (a : G₀) : Finset G₀ := (Finset.univ : Finset G₀).filter fun x => x + a ∈ X ∧ x ∈ X

lemma mem_shiftSet {X : Finset G₀} {a x : G₀} : x ∈ shiftSet X a ↔ x + a ∈ X ∧ x ∈ X := by
  classical
  simp [shiftSet]

lemma card_shiftSet {X : Finset G₀} (a : G₀) (hX : (7 : ℝ) / 8 * (Fintype.card G₀ : ℝ) ≤ X.card) :
    (3 : ℝ) / 4 * (Fintype.card G₀ : ℝ) ≤ (shiftSet X a).card := by
  classical
  set B : Finset G₀ := X.map (addRightEmbedding (-a)) with hB
  have hmem : ∀ x, x ∈ B ↔ x + a ∈ X := by
    intro x
    simp only [hB, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨x + a, h, by simp⟩
  have hBc : B.card = X.card := Finset.card_map _
  have hS : shiftSet X a = B ∩ X := by
    ext x
    rw [mem_shiftSet, Finset.mem_inter, hmem]
  have h1 := Finset.card_union_add_card_inter B X
  have h2 : (B ∪ X).card ≤ Fintype.card G₀ := Finset.card_le_univ _
  rw [hS]
  have h1' : ((B ∪ X).card : ℝ) + ((B ∩ X).card : ℝ) = B.card + X.card := by exact_mod_cast h1
  have h2' : ((B ∪ X).card : ℝ) ≤ Fintype.card G₀ := by exact_mod_cast h2
  have hBc' : (B.card : ℝ) = X.card := by exact_mod_cast hBc
  linarith

open Classical in
/-- A triple `(a, x, y)` has a **good partner** if some `(a, x₂, y₂)` with `x₂ + a, x₂, y₂ + a, y₂ ∈ X` makes the pair of
triples a good `2`-tuple (condition (iii) at `d = 1`). -/
def MLBogData.HasPartner (d : MLBogData p k m r G₀ G) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (η : ℝ) (t : G₀ × G₀ × G₀) : Prop :=
  ∃ t₂ : G₀ × G₀ × G₀, t₂.1 = t.1 ∧ t₂.2.1 ∈ shiftSet X t.1 ∧ t₂.2.2 ∈ shiftSet X t.1 ∧
    d.GoodTuple η Λ ![t, t₂]

lemma avg_altSum_two (q : Fin 2 → G₀) : altSum q = q 0 - q 1 := by
  simp [altSum, Fin.sum_univ_two]
  abel

open Classical in
/-- **Pair counting from (iii) at `d = 1`** : if `|X| ≥ (7/8)|G₀|` and condition (iii) holds at `d = 1`,
then all but `2 η |G₀|³` triples `(a, x, y)` with `x + a, x, y + a, y ∈ X` have a good partner. -/
theorem MLBogData.card_not_hasPartner (d : MLBogData p k m r G₀ G) (X : Finset G₀)
    (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) {η : ℝ} {D : ℕ} (hD : 1 ≤ D)
    (hX : (7 : ℝ) / 8 * (Fintype.card G₀ : ℝ) ≤ X.card) (hIII : d.CondIII X Λ η D) :
    (((Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t =>
        t.2.1 ∈ shiftSet X t.1 ∧ t.2.2 ∈ shiftSet X t.1 ∧ ¬ d.HasPartner X Λ η t).card : ℝ) ≤
      2 * η * (Fintype.card G₀ : ℝ) ^ 3 := by
  have h1 := hIII 1 le_rfl hD
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  set T := (Finset.univ : Finset (G₀ × G₀ × G₀)).filter fun t =>
    t.2.1 ∈ shiftSet X t.1 ∧ t.2.2 ∈ shiftSet X t.1 ∧ ¬ d.HasPartner X Λ η t with hT
  set Bad := (Finset.univ : Finset (Fin (2 * 1) → G₀ × G₀ × G₀)).filter fun q =>
    altSum (fun i => (q i).1) = 0 ∧ (∀ ρ, rolePt q ρ ∈ X) ∧ ¬ d.GoodTuple η Λ q with hBad
  set E := T.sigma fun t => (shiftSet X t.1) ×ˢ (shiftSet X t.1) with hE
  have hEcard : (E.card : ℝ) = ∑ t ∈ T, ((shiftSet X t.1).card : ℝ) ^ 2 := by
    rw [hE, Finset.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_product]; push_cast; ring
  have hEBad : E.card ≤ Bad.card := by
    refine Finset.card_le_card_of_injOn
      (fun e => (![e.1, (e.1.1, e.2.1, e.2.2)] : Fin (2 * 1) → G₀ × G₀ × G₀)) (fun e he => ?_) (fun e he e' he' hee => ?_)
    · rw [hE, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product] at he
      obtain ⟨heT, hx2, hy2⟩ := he
      rw [hT, Finset.mem_filter] at heT
      obtain ⟨-, hx, hy, hnp⟩ := heT
      rw [mem_shiftSet] at hx hy hx2 hy2
      rw [hBad, Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [avg_altSum_two]; simp
      · rintro ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [rolePt, iiiXs] <;> tauto
      · intro hg
        exact hnp ⟨(e.1.1, e.2.1, e.2.2), rfl, by simpa [mem_shiftSet] using hx2, by simpa [mem_shiftSet] using hy2,
          by simpa using hg⟩
    · have h0 := congrFun hee 0
      have h1 := congrFun hee 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      obtain ⟨e1, e2⟩ := e
      obtain ⟨e1', e2'⟩ := e'
      simp only at h0 h1
      simp only [Prod.mk.injEq] at h1
      subst h0
      obtain ⟨-, h2, h3⟩ := h1
      rw [Prod.ext h2 h3]
  -- the bound
  have hS : ∀ t ∈ T, (9 : ℝ) / 16 * N ^ 2 ≤ ((shiftSet X t.1).card : ℝ) ^ 2 := by
    intro t _
    have := card_shiftSet (X := X) t.1 hX
    have h0 : (0 : ℝ) ≤ 3 / 4 * N := by positivity
    nlinarith
  have hlow : (T.card : ℝ) * ((9 : ℝ) / 16 * N ^ 2) ≤ E.card := by
    rw [hEcard]
    calc (T.card : ℝ) * ((9 : ℝ) / 16 * N ^ 2) = ∑ _t ∈ T, ((9 : ℝ) / 16 * N ^ 2) := by simp
      _ ≤ _ := Finset.sum_le_sum hS
  have hup : (E.card : ℝ) ≤ Bad.card := by exact_mod_cast hEBad
  have hBadle : (Bad.card : ℝ) ≤ η * N ^ (6 * 1 - 1) := h1
  have hN0 : 0 ≤ N := by positivity
  have hpow : N ^ (6 * 1 - 1) = N ^ 5 := rfl
  rw [hpow] at hBadle
  have hmain : (T.card : ℝ) * ((9 : ℝ) / 16 * N ^ 2) ≤ η * N ^ 5 := by linarith
  by_cases hNz : N = 0
  · have hTle : (T.card : ℝ) ≤ N ^ 3 := by
      have h := Finset.card_le_univ T
      have h' : (T.card : ℝ) ≤ (Fintype.card (G₀ × G₀ × G₀) : ℝ) := by exact_mod_cast h
      simpa [Fintype.card_prod, hN, pow_succ, mul_assoc] using h'
    have hT0 : (T.card : ℝ) ≤ 2 * η * N ^ 3 := by
      rw [hNz] at hTle ⊢
      have : (T.card : ℝ) ≤ 0 := by simpa using hTle
      simpa using this
    exact hT0
  · have hNp : 0 < N ^ 2 := by positivity
    have : (T.card : ℝ) * (9 / 16) ≤ η * N ^ 3 := by
      have h5 : η * N ^ 5 = (η * N ^ 3) * N ^ 2 := by ring
      have h6 : (T.card : ℝ) * ((9 : ℝ) / 16 * N ^ 2) = ((T.card : ℝ) * (9 / 16)) * N ^ 2 := by ring
      rw [h5, h6] at hmain
      exact le_of_mul_le_mul_right hmain hNp
    have hη : 0 ≤ η * N ^ 3 := by
      have := Nat.cast_nonneg (α := ℝ) T.card
      linarith
    linarith

end Partner

end RestrictedAPInverse.Mil26F
