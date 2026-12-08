module

public import RestrictedAPInverse.Mil26E.LinSysExtCore
public import RestrictedAPInverse.Combinatorics.AbsgRich

/-!
# [Mil26] §3: `linsystextns-induction`, cliques for the agreement

Step `cliques-via-gowerspaths` of `linsystextns-induction` (arXiv:2609.33733v2/multihom2.tex L1060-L1062): `ext_clique`,
at the level of sets. The graph `Γ` on `X` of the agreeing pairs has at least `(c/4)|G_0|²` edges when `c|G_0| ≥ 2`
(the diagonal is removed; for `c|G_0| < 2` one vertex is a clique of density `> c/2`), `gowerspathssingle` gives `X'` with
`|X'| ≥ (c/128)|G_0|` and `2^{-37}(c/4)^{11}|G_0|^5` walks of length 6 between any two of its vertices, and the `5`-tuple
form of `lin-sys-vanishing` (the hypothesis `hV`) gives `φ_x = φ_y` on `W ∩ Z₁ ∩ V_x ∩ V_y` for all `x, y ∈ X'`.

Deviation from the printed step: the density of `X'` is `c/128` and the number of walks is `2^{-37}(c/4)^{11}|G_0|^5`
(the constants after removing the diagonal); the printed "`(c/2)^{O(1)}`" covers both.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

open scoped Classical

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Clique

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {A : Type}
  [AddCommGroup A] [Fintype A]

/-- The graph of the agreeing pairs of `X` (display `agreeing-triangles-cond`), without loops. -/
def agreeGraph {H : Type} (W : Set (∀ i, G i)) (V : A → Set (∀ i, G i)) (X : Finset A)
    (φ : A → (∀ i, G i) → H) : SimpleGraph A where
  Adj x y := x ≠ y ∧ x ∈ X ∧ y ∈ X ∧ AgreeingPair W V φ x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **`linsystextns-induction` (`cliques-via-gowerspaths`)** ([Mil26] L1060-L1062), at the level of sets. -/
theorem ext_clique {p : ℕ} (W Z1 : Set (∀ i, G i)) (V : A → Set (∀ i, G i)) (c : ℝ) (hc : 0 < c)
    (hV : ∀ x y : A, ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H] (φ : (∀ i, G i) → H),
      IsMultilinearOn (W ∩ V x ∩ V y) φ →
      1 / 2 ^ 37 * (c / 4) ^ 11 * (Fintype.card A : ℝ) ^ 5 ≤
        ((univ.filter fun τ : Fin 5 → A => ∀ u, u ∈ W ∩ V x ∩ V y → (∀ j, u ∈ V (τ j)) → φ u = 0).card : ℝ) →
      ∀ u, u ∈ W ∩ V x ∩ V y → u ∈ Z1 → φ u = 0)
    (H : Type) [AddCommGroup H] [Module (ZMod p) H] (X : Finset A) (φ : A → (∀ i, G i) → H)
    (hφ : ∀ a ∈ X, IsMultilinearOn (W ∩ V a) (φ a)) (hag : AgreeingPairs X c W V φ) :
    ∃ X' : Finset A, X' ⊆ X ∧ c / 128 * (Fintype.card A : ℝ) ≤ X'.card ∧
      ∀ x ∈ X', ∀ y ∈ X', ∀ u, u ∈ W → u ∈ Z1 → u ∈ V x → u ∈ V y → φ x u = φ y u := by
  set N : ℝ := (Fintype.card A : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  unfold AgreeingPairs at hag
  by_cases hsmall : c * N < 2
  · -- one vertex
    have hpos : (0 : ℝ) < (((X ×ˢ X).filter fun q : A × A => AgreeingPair W V φ q.1 q.2).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hag
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
    have hqX := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
    refine ⟨{q.1}, Finset.singleton_subset_iff.2 hqX, ?_, ?_⟩
    · rw [Finset.card_singleton]
      push_cast
      linarith
    · intro x hx y hy u _ _ _ _
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  · push Not at hsmall
    set Γ : SimpleGraph A := agreeGraph W V X φ with hΓ
    -- the number of edges
    have hedge : c / 4 * (Fintype.card A : ℝ) ^ 2 ≤ #Γ.edgeFinset := by
      have h2 := Γ.two_mul_card_edgeFinset
      have hsub : ((X ×ˢ X).filter fun q : A × A => AgreeingPair W V φ q.1 q.2) ⊆
          (univ.filter fun q : A × A => Γ.Adj q.1 q.2) ∪ (univ : Finset A).diag := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
        obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq1
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_diag]
        by_cases hqq : q.1 = q.2
        · right; exact hqq
        · left; exact ⟨hqq, hx, hy, hq2⟩
      have hcard : (((X ×ˢ X).filter fun q : A × A => AgreeingPair W V φ q.1 q.2).card : ℝ) ≤
          (#(univ.filter fun q : A × A => Γ.Adj q.1 q.2) : ℝ) + N := by
        have h := (card_le_card hsub).trans (card_union_le _ _)
        rw [diag_card, card_univ] at h
        rw [hN]
        exact_mod_cast h
      have h2R : 2 * (#Γ.edgeFinset : ℝ) = #(univ.filter fun q : A × A => Γ.Adj q.1 q.2) := by
        exact_mod_cast h2
      have : N * 2 ≤ c * N ^ 2 := by nlinarith
      rw [← hN]
      nlinarith
    obtain ⟨X₀, hX₀c, hX₀w⟩ := gowerspathssingle Γ (Fintype.card A) rfl (c / 4) (by positivity) hedge
    set θw : ℝ := 1 / 2 ^ 37 * (c / 4) ^ 11 with hθw
    have hθ0 : 0 < θw := by positivity
    have hchain : ∀ x ∈ X₀, ∀ y ∈ X₀, θw * N ^ 5 ≤ (#(Combinatorics.chainSet Γ.Adj 6 x y) : ℝ) := by
      intro x hx y hy
      have h := hX₀w x hx y hy
      rw [Combinatorics.card_walks_eq_chain] at h
      exact h
    have hXsub : ∀ a ∈ X₀, a ∈ X := by
      intro a ha
      have hpos : (0 : ℝ) < (#(Combinatorics.chainSet Γ.Adj 6 a a) : ℝ) :=
        lt_of_lt_of_le (by positivity) (hchain a ha a ha)
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
      obtain ⟨hz0, -, hzE⟩ := (Finset.mem_filter.1 hz).2
      have := (hzE 0).2.1
      rw [← hz0]
      exact this
    refine ⟨X₀, hXsub, ?_, ?_⟩
    · have : c / 128 * N = 1 / 2 ^ 5 * (c / 4) * N := by ring
      rw [this]
      exact hX₀c
    · intro x hx y hy u hW hZ1 hVx hVy
      have key := hV x y H (fun u => φ x u - φ y u)
        (extMl_sub ((hφ x (hXsub x hx)).mono (fun v hv => ⟨hv.1.1, hv.1.2⟩))
          ((hφ y (hXsub y hy)).mono (fun v hv => ⟨hv.1.1, hv.2⟩)))
        (by
          refine (hchain x hx y hy).trans (Nat.cast_le.2 ?_)
          refine Finset.card_le_card_of_injOn (fun z => fun j : Fin 5 => z j.succ.castSucc) ?_ ?_
          · intro z hz
            obtain ⟨hz0, hz6, hzE⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
            refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            rintro v ⟨⟨hvW, hvx⟩, hvy⟩ hvτ
            have hVz : ∀ i : Fin 7, v ∈ V (z i) := by
              intro i
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · rw [hz6]; exact hvy
              · refine Fin.cases ?_ (fun j => ?_) i'
                · show v ∈ V (z 0)
                  rw [hz0]; exact hvx
                · exact hvτ j
            have htel : ∀ i : Fin 7, φ (z 0) v = φ (z i) v := by
              intro i
              refine Fin.induction rfl (fun i ih => ?_) i
              rw [ih]
              exact (hzE i).2.2.2 v hvW (hVz _) (hVz _)
            have := htel (Fin.last 6)
            rw [hz0, hz6] at this
            show φ x v - φ y v = 0
            rw [this, sub_self]
          · intro z hz z' hz' hzz
            obtain ⟨hz0, hz6, -⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
            obtain ⟨hz0', hz6', -⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2
            funext i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · rw [hz6, hz6']
            · refine Fin.cases ?_ (fun j => ?_) i'
              · show z 0 = z' 0
                rw [hz0, hz0']
              · exact congrFun hzz j)
        u ⟨⟨hW, hVx⟩, hVy⟩ hZ1
      exact sub_eq_zero.1 key

end Clique

end RestrictedAPInverse.Mil26E
