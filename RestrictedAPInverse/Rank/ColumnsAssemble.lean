module

public import RestrictedAPInverse.Rank.ColumnsSets

/-!
# `Inner ⇒ Columns`: reindexing and the trivial cases
* `columns_assemble`: the sandwich by `(a, β, Γ)`-measurable sets gives layers of one multiaffine map into `F_p^q`;
* `ColumnsAt`: the conclusion of `ColumnsInv k` for given data;
* `columnsAt_trivial`: the cases `ε > 1` and `r = 0`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Assemble

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r s t : ℕ}

/-- Reindexing `(a, β, Γ) : G → F^r × F^s × (F^t)^r` to a single map into `F^q`, `q = card (r ⊕ s ⊕ (r × t))`. -/
theorem columns_assemble (a : (∀ i, G i) → Fin r → ZMod p) (β : (∀ i, G i) → Fin s → ZMod p)
    (Γ : Fin r → (∀ i, G i) → Fin t → ZMod p) (ha : IsMultiaffine a) (hβ : IsMultiaffine β)
    (hΓ : ∀ m, IsMultiaffine (Γ m)) (X : Set (∀ i, G i)) (ε : ℝ)
    (S1 S2 : Set ((Fin r → ZMod p) × (Fin s → ZMod p) × (Fin r → Fin t → ZMod p)))
    (h1 : ∀ x, (a x, β x, fun m => Γ m x) ∈ S1 → x ∈ X) (h2 : ∀ x, x ∈ X → (a x, β x, fun m => Γ m x) ∈ S2)
    (hc1 : ((Finset.univ.filter fun x => x ∈ X ∧ (a x, β x, fun m => Γ m x) ∉ S1).card : ℝ) ≤
      ε * Fintype.card (∀ i, G i))
    (hc2 : ((Finset.univ.filter fun x => (a x, β x, fun m => Γ m x) ∈ S2 ∧ x ∉ X).card : ℝ) ≤
      ε * Fintype.card (∀ i, G i)) :
    ∃ Φ' : (∀ i, G i) → Fin (Fintype.card (Fin r ⊕ Fin s ⊕ (Fin r × Fin t))) → ZMod p,
      IsMultiaffine Φ' ∧ IntApprox Φ' X ε ∧ ExtApprox Φ' X ε := by
  let eqv : (Fin r ⊕ Fin s ⊕ (Fin r × Fin t)) ≃ Fin (Fintype.card (Fin r ⊕ Fin s ⊕ (Fin r × Fin t))) :=
    Fintype.equivFin _
  let Φ : (∀ i, G i) → (Fin r ⊕ Fin s ⊕ (Fin r × Fin t)) → ZMod p := fun x =>
    Sum.elim (a x) (Sum.elim (β x) (fun mj => Γ mj.1 x mj.2))
  let Φ' : (∀ i, G i) → Fin (Fintype.card (Fin r ⊕ Fin s ⊕ (Fin r × Fin t))) → ZMod p :=
    fun x i => Φ x (eqv.symm i)
  let hh : (Fin (Fintype.card (Fin r ⊕ Fin s ⊕ (Fin r × Fin t))) → ZMod p) →
      (Fin r → ZMod p) × (Fin s → ZMod p) × (Fin r → Fin t → ZMod p) := fun w =>
    (fun m => w (eqv (Sum.inl m)), fun k => w (eqv (Sum.inr (Sum.inl k))),
      fun m jj => w (eqv (Sum.inr (Sum.inr (m, jj)))))
  have hΦ : ∀ x, hh (Φ' x) = (a x, β x, fun m => Γ m x) := by
    intro x
    simp [hh, Φ', Φ]
  refine ⟨Φ', ?_, ?_, ?_⟩
  · refine isMultiaffine_of_components fun i => ?_
    show IsMultiaffine fun x => Φ x (eqv.symm i)
    generalize eqv.symm i = c
    rcases c with m | k | ⟨m, jj⟩
    · exact isMultiaffine_component ha m
    · exact isMultiaffine_component hβ k
    · exact isMultiaffine_component (hΓ m) jj
  · refine intApprox_of_sets Φ' X {w | hh w ∈ S1} ε (fun x hx => ?_) ?_
    · have : hh (Φ' x) ∈ S1 := hx
      rw [hΦ x] at this
      exact h1 x this
    · have heq : (Finset.univ.filter fun x => x ∈ X ∧ Φ' x ∉ {w | hh w ∈ S1}) =
          Finset.univ.filter fun x => x ∈ X ∧ (a x, β x, fun m => Γ m x) ∉ S1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hΦ]
      rw [heq]
      convert hc1 using 3
  · refine extApprox_of_sets Φ' X {w | hh w ∈ S2} ε (fun x hx => ?_) ?_
    · show hh (Φ' x) ∈ S2
      rw [hΦ x]
      exact h2 x hx
    · have heq : (Finset.univ.filter fun x => Φ' x ∈ {w | hh w ∈ S2} ∧ x ∉ X) =
          Finset.univ.filter fun x => (a x, β x, fun m => Γ m x) ∈ S2 ∧ x ∉ X := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hΦ]
      rw [heq]
      convert hc2 using 3

end Assemble

/-- The conclusion of `ColumnsInv k` for given data. -/
def ColumnsAt (p : ℕ) [Fact p.Prime] {k : ℕ} (G : Fin (k + 1) → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (C D ε : ℝ) (r : ℕ) (α : (∀ i, G i) → Fin r → ZMod p)
    (S : Set (Fin r → ZMod p)) : Prop :=
  ∃ s : ℕ, (s : ℝ) ≤ C * ((r : ℝ) * Real.logb p (p / ε)) ^ D ∧
    ∃ β : (∀ i : Fin k, G i.castSucc) → Fin s → ZMod p, IsMultiaffine β ∧
      IntApprox β {x' | ε * Fintype.card (G (Fin.last k)) ≤
        ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)} ε ∧
      ExtApprox β {x' | ε * Fintype.card (G (Fin.last k)) ≤
        ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)} ε

section Trivial

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {G : Fin (k + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The cases `ε > 1` (no dense columns) and `r = 0` (the columns do not depend on `x'`): `s = 0` and an even exponent. -/
theorem columnsAt_trivial {C : ℝ} (hC : 0 ≤ C) (e : ℕ) (he : Even e) {ε : ℝ} (hε : 0 < ε) {r : ℕ}
    (α : (∀ i, G i) → Fin r → ZMod p) (S : Set (Fin r → ZMod p)) (hA : 1 < ε ∨ r = 0) :
    ColumnsAt p G C (e : ℝ) ε r α S := by
  have hconst : ∀ x y : (∀ i : Fin k, G i.castSucc),
      (x ∈ {x' : (∀ i : Fin k, G i.castSucc) | ε * Fintype.card (G (Fin.last k)) ≤
        ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)} ↔
      y ∈ {x' : (∀ i : Fin k, G i.castSucc) | ε * Fintype.card (G (Fin.last k)) ≤
        ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)}) := by
    intro x y
    rcases hA with h1 | h0
    · have hY : (0 : ℝ) < Fintype.card (G (Fin.last k)) := by exact_mod_cast Fintype.card_pos
      have hle : ∀ x' : (∀ i : Fin k, G i.castSucc),
          ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ) ≤
            Fintype.card (G (Fin.last k)) := fun x' => by
        exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_univ.le
      have hno : ∀ x' : (∀ i : Fin k, G i.castSucc), x' ∉ {x' : (∀ i : Fin k, G i.castSucc) |
          ε * Fintype.card (G (Fin.last k)) ≤
            ((Finset.univ.filter fun y : G (Fin.last k) => α (Fin.snoc x' y) ∈ S).card : ℝ)} := by
        intro x' hx'
        have := hx'.trans (hle x')
        nlinarith
      exact ⟨fun hx => absurd hx (hno x), fun hy => absurd hy (hno y)⟩
    · subst h0
      have : ∀ z, α (Fin.snoc x z) = α (Fin.snoc y z) := fun z => Subsingleton.elim _ _
      simp only [Set.mem_ofPred_eq, this]
  refine ⟨0, ?_, fun _ i => i.elim0, fun d x a b c => Subsingleton.elim _ _,
    intApprox_of_const _ _ hconst hε.le, extApprox_of_const _ _ hconst hε.le⟩
  simp only [Nat.cast_zero]
  rw [Real.rpow_natCast]
  exact mul_nonneg hC (Even.pow_nonneg he _)

end Trivial

end RestrictedAPInverse.Rank
