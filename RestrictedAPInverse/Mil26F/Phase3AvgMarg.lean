module

public import RestrictedAPInverse.Mil26F.Phase3AvgMarkov

/-!
# [Mil26] `inductivemlbogstep`, averaging choice: marginals of the chosen tuple

Complements `avgSum_castLE` (marginal of the first `n` coordinates) by the marginals of one coordinate and of the pair
`(0, j)` of coordinates of `f : Fin n' → G` (needed for the agreement events of the pairs `(x_0, y_0), (x_j, y_j)`), by
permuting the coordinates.

* `avgSum_perm`: reindexing by a permutation of the coordinates;
* `avgSum_coord`: `∑_f g (f j) = |G|^{n'-1} ∑_x g x`;
* `avgSum_pair`: `∑_f g (f 0) (f j) = |G|^{n'-2} ∑_{x,y} g x y` for `j ≠ 0`.
-/

@[expose] public noncomputable section

open Finset BigOperators

namespace RestrictedAPInverse.Mil26F

section Marg

variable {G : Type} [Fintype G] {n' : ℕ}

/-- Reindexing a sum over `Fin n' → G` by a permutation of the coordinates. -/
lemma avgSum_perm (σ : Equiv.Perm (Fin n')) (F : (Fin n' → G) → ℝ) :
    ∑ f : Fin n' → G, F (f ∘ σ) = ∑ f : Fin n' → G, F f :=
  Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl G)) (fun f => F (f ∘ σ)) F (fun f => by
    congr 1)

/-- The marginal of one coordinate. -/
theorem avgSum_coord (hn : 1 ≤ n') (j : Fin n') (g : G → ℝ) :
    ∑ f : Fin n' → G, g (f j) = (Fintype.card G : ℝ) ^ (n' - 1) * ∑ x, g x := by
  set z : Fin n' := ⟨0, by omega⟩ with hz
  set σ : Equiv.Perm (Fin n') := Equiv.swap z j with hσ
  have h1 : ∑ f : Fin n' → G, g (f j) = ∑ f : Fin n' → G, g ((f ∘ σ) z) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [hσ]
  rw [h1, avgSum_perm σ (fun f => g (f z))]
  have h2 := avgSum_castLE (G := G) (n := 1) (n' := n') hn (fun u => g (u 0))
  have h3 : ∀ f : Fin n' → G, g (f (Fin.castLE hn 0)) = g (f z) := fun f => rfl
  simp only [h3] at h2
  rw [h2]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _ _ (fun u => rfl)

/-- The marginal of the coordinates `0` and `j ≠ 0`. -/
theorem avgSum_pair (hn : 2 ≤ n') (j : Fin n') (hj : j.val ≠ 0) (g : G → G → ℝ) :
    ∑ f : Fin n' → G, g (f ⟨0, by omega⟩) (f j) = (Fintype.card G : ℝ) ^ (n' - 2) * ∑ x, ∑ y, g x y := by
  set z : Fin n' := ⟨0, by omega⟩ with hz
  set o : Fin n' := ⟨1, by omega⟩ with ho
  set σ : Equiv.Perm (Fin n') := Equiv.swap o j with hσ
  have hzo : z ≠ o := by simp [hz, ho, Fin.ext_iff]
  have hzj : z ≠ j := fun h => hj (by rw [← h])
  have h1 : ∑ f : Fin n' → G, g (f z) (f j) = ∑ f : Fin n' → G, g ((f ∘ σ) z) ((f ∘ σ) o) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [hσ, Equiv.swap_apply_of_ne_of_ne hzo hzj]
  rw [h1, avgSum_perm σ (fun f => g (f z) (f o))]
  have h2 := avgSum_castLE (G := G) (n := 2) (n' := n') hn (fun u => g (u 0) (u 1))
  have h3 : ∀ f : Fin n' → G, g (f (Fin.castLE hn 0)) (f (Fin.castLE hn 1)) = g (f z) (f o) := fun f => rfl
  simp only [h3] at h2
  rw [h2]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv (fun _ : Fin 2 => G)) _ _ (fun u => rfl)

end Marg

end RestrictedAPInverse.Mil26F
