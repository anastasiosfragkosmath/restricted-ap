module

public import RestrictedAPInverse.Mil26F.Phase1Step1Prop

/-!
# [Mil26] `multbogstep`: the counting for the iteration

The iteration of `inductivemlbogstep_prop` ([Mil26] L1432-L1436, L1642-L1648) passes the respectedness hypothesis of one round
(`MLBogData.RespHyp`, for `d' ∈ {2, …, 2 D₀}`) to the next through the conclusion of the proposition
(at most `(D₀ + 1)(η + 2ε)|G₀|^{2dd-1}` non-respected additive `2dd`-tuples of `A`, `|G₀| - |A| = O(D₀² ε)|G₀|`).
This file contains the elementary counting that converts it:

* `card_fiber_eval`: for `n ≥ 2` there are `|G₀|^{n-2}` additive `n`-tuples with `q j = g` (all `j, g`);
* `card_not_mem_le`: the additive `n`-tuples with an entry outside `A` number at most `n |A^c| |G₀|^{n-2}`;
* `resp_next`: the arithmetic of `ε ↦ 70 D₀³ ε`: if the output of a round has at most `(D₀+1)(η+2ε)|G₀|^{2dd-1}` non-respected
  additive tuples of `A` and `|G₀| - |A| ≤ δ|G₀|`, then at least `(1 - 70 D₀³ ε)|G₀|^{2d'-1}` additive `2d'`-tuples of `A` are
  respected (`2 ≤ d' ≤ D₀`), which is the respectedness hypothesis of the next round with `D₀ / 2`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F.MultBogR

open Finset RestrictedAPInverse Mil26E Module

section Count

variable {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

/-- The homomorphism `q ↦ (altSum q, q j)`. -/
def evalHom (n : ℕ) (j : Fin n) : (Fin n → G₀) →+ G₀ × G₀ :=
  (altSumHom (G₀ := G₀) n).prod (Pi.evalAddMonoidHom (fun _ : Fin n => G₀) j)

lemma altSum_single {n : ℕ} (i : Fin n) (x : G₀) :
    altSum (Pi.single i x : Fin n → G₀) = ((-1 : ℤ) ^ (i : ℕ)) • x := by
  unfold altSum
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma evalHom_surjective {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : Function.Surjective (evalHom (G₀ := G₀) n j) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j', hj'⟩ := exists_ne j
  rintro ⟨u, g⟩
  have hsq : ∀ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := fun i => by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  refine ⟨Pi.single j g + Pi.single j' (((-1 : ℤ) ^ (j' : ℕ)) • (u - ((-1 : ℤ) ^ (j : ℕ)) • g)), ?_⟩
  have hadd : ∀ a b : Fin n → G₀, altSum (a + b) = altSum a + altSum b := fun a b =>
    (altSumHom (G₀ := G₀) n).map_add a b
  simp only [evalHom, AddMonoidHom.prod_apply, Pi.evalAddMonoidHom_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · show altSum _ = u
    rw [hadd, altSum_single, altSum_single, smul_smul, hsq, one_smul]
    abel
  · show (Pi.single j g + Pi.single j' _ : Fin n → G₀) j = g
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj'.symm, add_zero]

open Classical in
/-- There are `|G₀|^{n-2}` additive `n`-tuples with `q j = g`. -/
lemma card_fiber_eval {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (g : G₀) :
    (Finset.univ.filter fun q : Fin n → G₀ => altSum q = 0 ∧ q j = g).card = Fintype.card G₀ ^ (n - 2) := by
  have h := card_fiber_mul_card (evalHom (G₀ := G₀) n j) (evalHom_surjective hn j) (0, g)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at h
  have hf : (Finset.univ.filter fun q : Fin n → G₀ => altSum q = 0 ∧ q j = g) =
      Finset.univ.filter fun q : Fin n → G₀ => evalHom (G₀ := G₀) n j q = (0, g) := by
    ext q
    simp [evalHom, altSumHom, Prod.ext_iff]
  rw [hf]
  have hpos : 0 < Fintype.card G₀ ^ 2 := pow_pos Fintype.card_pos 2
  have : Fintype.card G₀ ^ n = Fintype.card G₀ ^ (n - 2) * Fintype.card G₀ ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h' : (Finset.univ.filter fun q : Fin n → G₀ => evalHom (G₀ := G₀) n j q = (0, g)).card *
      Fintype.card G₀ ^ 2 = Fintype.card G₀ ^ n := by
    rw [sq]
    convert h using 3
    ext q
    simp
  exact Nat.eq_of_mul_eq_mul_right hpos (h'.trans this)

open Classical in
/-- The additive `n`-tuples with an entry outside `A` number at most `n |A^c| |G₀|^{n-2}`. -/
lemma card_not_mem_le {n : ℕ} (hn : 2 ≤ n) (A : Finset G₀) :
    (Finset.univ.filter fun q : Fin n → G₀ => altSum q = 0 ∧ ∃ j, q j ∉ A).card ≤
      n * (Aᶜ.card * Fintype.card G₀ ^ (n - 2)) := by
  have hsub : (Finset.univ.filter fun q : Fin n → G₀ => altSum q = 0 ∧ ∃ j, q j ∉ A) ⊆
      (Finset.univ : Finset (Fin n)).biUnion fun j => Aᶜ.biUnion fun g =>
        Finset.univ.filter fun q : Fin n → G₀ => altSum q = 0 ∧ q j = g := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨h0, j, hj⟩ := hq
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_filter]
    exact ⟨j, q j, hj, h0, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h1 : ∀ j : Fin n, (Aᶜ.biUnion fun g =>
      Finset.univ.filter fun q : Fin n → G₀ => altSum q = 0 ∧ q j = g).card ≤ Aᶜ.card * Fintype.card G₀ ^ (n - 2) :=
    fun j => Finset.card_biUnion_le.trans (by simp only [card_fiber_eval hn j]; simp)
  calc _ ≤ ∑ j : Fin n, Aᶜ.card * Fintype.card G₀ ^ (n - 2) := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by simp

open Classical in
/-- **Transfer of respectedness through one round.**  Let `Rs` be a family of predicates on tuples (the respectedness of the
output).  If `|G₀| - |A| ≤ δ |G₀|` with `δ` as in the proposition and at most `(D₀ + 1)(η + 2ε)|G₀|^{2dd-1}` additive `2dd`-tuples
of `A` are not in `Rs` (`2 ≤ dd ≤ D₀`, `η ≤ ε`), then at least `(1 - 70 D₀³ ε)|G₀|^{2d'-1}` additive `2d'`-tuples of `A` are in `Rs`
(`2 ≤ d' ≤ D₀`). -/
lemma resp_next (Rs : ∀ n : ℕ, (Fin n → G₀) → Prop) {D₀ : ℕ} (hD : 1 ≤ D₀) {ε η : ℝ} (hε : 0 < ε) (hη : η ≤ ε)
    (A : Finset G₀)
    (hA : (Fintype.card G₀ : ℝ) - A.card ≤
      (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * (Fintype.card G₀ : ℝ)) +
        2 * ((D₀ + 1) * ε * (Fintype.card G₀ : ℝ)))
    (hbad : ∀ dd : ℕ, 2 ≤ dd → dd ≤ D₀ →
      ((Finset.univ.filter fun a : Fin (2 * dd) → G₀ => altSum a = 0 ∧ (∀ i, a i ∈ A) ∧ ¬ Rs _ a).card : ℝ) ≤
        (D₀ + 1) * ((η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (2 * dd - 1)))
    (d' : ℕ) (h2 : 2 ≤ d') (h3 : d' ≤ D₀) :
    (1 - 70 * (D₀ : ℝ) ^ 3 * ε) * (Fintype.card G₀ : ℝ) ^ (2 * d' - 1) ≤
      ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ Rs _ q).card : ℝ) := by
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hn2 : 2 ≤ 2 * d' := by omega
  -- the three counts
  have hc1 : ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0).card : ℝ) = N ^ (2 * d' - 1) := by
    have h := card_additiveTuples (G₀ := G₀) (n := 2 * d') (by omega)
    have h' : (Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0).card = Fintype.card G₀ ^ (2 * d' - 1) := by
      refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G₀)) ?_
      rw [← pow_succ, show 2 * d' - 1 + 1 = 2 * d' by omega]
      exact h
    rw [h', Nat.cast_pow, hN]
  have hc2 := card_not_mem_le (G₀ := G₀) hn2 A
  have hAc : (Aᶜ.card : ℝ) = N - A.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]
  have hS1 : (Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0) ⊆
      (Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ Rs _ q) ∪
      ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ ∃ j, q j ∉ A) ∪
        (Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ ¬ Rs _ q)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hq ⊢
    by_cases hA' : ∀ j, q j ∈ A
    · by_cases hR : Rs _ q
      · exact Or.inl ⟨hq, hA', hR⟩
      · exact Or.inr (Or.inr ⟨hq, hA', hR⟩)
    · push Not at hA'
      exact Or.inr (Or.inl ⟨hq, hA'⟩)
  have hcard := (Finset.card_le_card hS1).trans
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hcardR : (N ^ (2 * d' - 1)) ≤
      ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ Rs _ q).card : ℝ) +
        ((2 * d' : ℕ) * ((N - A.card) * N ^ (2 * d' - 2)) +
          (D₀ + 1) * ((η + 2 * ε) * N ^ (2 * d' - 1))) := by
    have hb := hbad d' h2 h3
    have hc2' : ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ ∃ j, q j ∉ A).card : ℝ) ≤
        (2 * d' : ℕ) * ((N - A.card) * N ^ (2 * d' - 2)) := by
      have := (Nat.cast_le (α := ℝ)).2 hc2
      push_cast at this ⊢
      rw [hAc] at this
      exact this
    have hcard' : ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0).card : ℝ) ≤
        ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ Rs _ q).card : ℝ) +
        (((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ ∃ j, q j ∉ A).card : ℝ) +
         ((Finset.univ.filter fun q : Fin (2 * d') → G₀ => altSum q = 0 ∧ (∀ j, q j ∈ A) ∧ ¬ Rs _ q).card : ℝ)) := by
      exact_mod_cast hcard
    linarith
  -- arithmetic
  have hD1 : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hd'D : (2 * d' : ℕ) ≤ 2 * D₀ := by omega
  have hd'R : ((2 * d' : ℕ) : ℝ) ≤ 2 * D₀ := by exact_mod_cast hd'D
  have hpow : N ^ (2 * d' - 1) = N * N ^ (2 * d' - 2) := by
    rw [show 2 * d' - 1 = (2 * d' - 2) + 1 by omega, pow_succ]; ring
  have hP : 0 < N ^ (2 * d' - 2) := pow_pos hNpos _
  set P : ℝ := N ^ (2 * d' - 2) with hPdef
  set δ : ℝ := (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * N) + 2 * ((D₀ + 1) * ε * N) with hδ
  have hδ' : δ ≤ (D₀ + 1) * (14 * D₀ + 2) * ε * N := by
    rw [hδ]
    have : (D₀ + 1 : ℝ) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * N) ≤ (D₀ + 1) * (2 * D₀ * (7 * ε) * N) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hNpos.le
    nlinarith
  have hsub1 : ((2 * d' : ℕ) : ℝ) * ((N - A.card) * P) ≤ 2 * D₀ * ((D₀ + 1) * (14 * D₀ + 2) * ε * N) * P := by
    have h1 : (N - A.card) * P ≤ δ * P := mul_le_mul_of_nonneg_right hA hP.le
    have h2 : δ * P ≤ ((D₀ + 1) * (14 * D₀ + 2) * ε * N) * P := mul_le_mul_of_nonneg_right hδ' hP.le
    calc ((2 * d' : ℕ) : ℝ) * ((N - A.card) * P) ≤ (2 * D₀) * (((D₀ + 1) * (14 * D₀ + 2) * ε * N) * P) :=
          mul_le_mul hd'R (h1.trans h2) (by nlinarith [mul_pos hNpos hP]) (by positivity)
      _ = _ := by ring
  have hpoly : (D₀ + 1 : ℝ) * (28 * D₀ ^ 2 + 4 * D₀ + 3) ≤ 70 * D₀ ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hD1) (by positivity : (0 : ℝ) ≤ 42 * D₀ ^ 2 + 10 * D₀ + 3)]
  have hη' : (D₀ + 1 : ℝ) * ((η + 2 * ε) * N ^ (2 * d' - 1)) ≤ (D₀ + 1) * (3 * ε) * (N * P) := by
    rw [hpow]
    have : (η + 2 * ε) ≤ 3 * ε := by linarith
    have h0 : 0 ≤ N * P := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h0, show (0 : ℝ) ≤ D₀ + 1 by positivity]
  have hfin : 2 * (D₀ : ℝ) * ((D₀ + 1) * (14 * D₀ + 2) * ε * N) * P + (D₀ + 1) * (3 * ε) * (N * P) ≤
      70 * (D₀ : ℝ) ^ 3 * ε * (N * P) := by
    have h0 : 0 ≤ ε * (N * P) := by positivity
    have := mul_le_mul_of_nonneg_right hpoly h0
    nlinarith [this]
  rw [hpow] at hcardR ⊢
  nlinarith [hcardR, hsub1, hη', hfin]

end Count

end RestrictedAPInverse.Mil26F.MultBogR
