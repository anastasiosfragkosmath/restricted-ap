module

public import RestrictedAPInverse.Mil26F.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# [Mil26] §8: flattening the combined tuples to one alternating tuple
Part of combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019-L2021): the combined tuple has
`16 · n₃ · 4` leaves `q_{j,i,u}` with sign `(-1)^{j+i} ε_u`, `ε = (+,+,-,-)` (the signs of (eqn4), (eqn3) and (eqn2)), and the
statement of `combine-equalities` wants `x_{[2ℓ]}` with the sign `(-1)^m` at position `m`. The flattening
`m ↦ (j, i, u)` is `finProdFinEquiv` twice followed by the parity-dependent permutation of `Fin 4` which is `swap 1 2` for even
`j + i` and the 4-cycle `0 → 2 → 3 → 1 → 0` (as `u' ↦ u`) for odd `j + i`.

* `flat n₃ n hn t : Fin n → V` the flattened tuple (`n = 16 * n₃ * 4`); `flat_injective`;
* `sum_flat`: `∑_m (-1)^m f(x_m) = ∑_j (-1)^j ∑_i (-1)^i (f q_{ji0} + f q_{ji1} - f q_{ji2} - f q_{ji3})` for every `f` into an
  abelian group (so for `altSum`, `altMap`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

namespace CombineFlat

/-- The parity-dependent permutation of the four leaves of a block (position `u'` holds the leaf `perm4 m u'`). -/
def perm4 (m : ℕ) : Equiv.Perm (Fin 4) :=
  if m % 2 = 0 then ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
  else ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

/-- The positions `m : Fin n` as `((j, i), u')`: `m = u' + 4 (i + n₃ j)`. -/
def posEquiv (n₃ n : ℕ) (hn : n = 16 * n₃ * 4) : Fin n ≃ (Fin 16 × Fin n₃) × Fin 4 :=
  (finCongr hn).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin 4))))

/-- The enumeration of the leaves by the positions `m : Fin n` of the flattened tuple. -/
def leafEquiv (n₃ n : ℕ) (hn : n = 16 * n₃ * 4) : Fin n ≃ (Fin 16 × Fin n₃) × Fin 4 :=
  (posEquiv n₃ n hn).trans (Equiv.prodShear (Equiv.refl _) (fun ji => perm4 (ji.1.val + ji.2.val)))

lemma posEquiv_symm_val (n₃ n : ℕ) (hn : n = 16 * n₃ * 4) (j : Fin 16) (i : Fin n₃) (u : Fin 4) :
    ((posEquiv n₃ n hn).symm ((j, i), u) : ℕ) = u + 4 * (i + n₃ * j) := by
  simp [posEquiv, finProdFinEquiv]

variable {V : Type*}

/-- The flattened tuple. -/
def flat (n₃ n : ℕ) (hn : n = 16 * n₃ * 4) (t : Fin 16 → Fin n₃ → Fin 4 → V) : Fin n → V :=
  fun m => t (leafEquiv n₃ n hn m).1.1 (leafEquiv n₃ n hn m).1.2 (leafEquiv n₃ n hn m).2

lemma flat_injective (n₃ n : ℕ) (hn : n = 16 * n₃ * 4) :
    Function.Injective (flat (V := V) n₃ n hn) := by
  intro t t' h
  funext j i u
  have := congrFun h ((leafEquiv n₃ n hn).symm ((j, i), u))
  simpa [flat] using this

variable [AddCommGroup V]

lemma sum_flat {M : Type*} [AddCommGroup M] (f : V → M) (n₃ n : ℕ) (hn : n = 16 * n₃ * 4)
    (t : Fin 16 → Fin n₃ → Fin 4 → V) :
    ∑ m : Fin n, ((-1 : ℤ) ^ (m : ℕ)) • f (flat n₃ n hn t m) =
      ∑ j : Fin 16, ((-1 : ℤ) ^ (j : ℕ)) • ∑ i : Fin n₃, ((-1 : ℤ) ^ (i : ℕ)) •
        (f (t j i 0) + f (t j i 1) - f (t j i 2) - f (t j i 3)) := by
  have hflat : ∀ x : (Fin 16 × Fin n₃) × Fin 4, flat n₃ n hn t ((posEquiv n₃ n hn).symm x) =
      t x.1.1 x.1.2 (perm4 (x.1.1.val + x.1.2.val) x.2) := by
    intro x
    simp [flat, leafEquiv]
  rw [← Equiv.sum_comp (posEquiv n₃ n hn).symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hflat]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : ∀ (u : ℕ) (x : ℕ), ((-1 : ℤ) ^ (u + 4 * x)) = (-1) ^ u := by
    intro u x
    rw [pow_add, pow_mul]
    norm_num
  simp only [posEquiv_symm_val, h4, Fin.sum_univ_four, smul_smul, ← pow_add]
  rcases Nat.even_or_odd (j.val + i.val) with he | ho
  · have h2 : (j.val + i.val) % 2 = 0 := Nat.even_iff.1 he
    simp [perm4, h2, he.neg_one_pow]
    abel
  · have h2 : ¬ (j.val + i.val) % 2 = 0 := by rw [← Nat.even_iff]; exact Nat.not_even_iff_odd.2 ho
    simp [perm4, h2, ho.neg_one_pow]
    abel

end CombineFlat

end RestrictedAPInverse.Mil26F
