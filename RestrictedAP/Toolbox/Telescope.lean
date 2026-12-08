module

public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Toolbox: telescoping for multilinear forms

Lemma 2.11 of the source (`lem:telescope`, lines 559-575). A `k`-linear form is modelled as a
`MultilinearMap R (fun _ : Fin k => V) W`. In the `i`-th summand, the slots `j < i` carry `f`,
slot `i` carries `g`, and the slots `j > i` carry `h`.
-/

public section

namespace RestrictedAP

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [AddCommGroup W] [Module R V]
  [Module R W]

/-- **Lemma 2.11 (telescoping).** If `f = g + h` and `Λ` is `k`-linear then
`Λ(f,…,f) - Λ(h,…,h) = ∑_{i<k} Λ(f,…,f, g, h,…,h)` with `i` copies of `f` before `g`
and `k-1-i` copies of `h` after it. -/
theorem multilinear_telescope {k : ℕ} (Λ : MultilinearMap (RingHom.id R) (fun _ : Fin k => V) W) {f g h : V}
    (hfgh : f = g + h) :
    Λ (fun _ => f) - Λ (fun _ => h) =
      ∑ i : Fin k, Λ (fun j => if j < i then f else if j = i then g else h) := by
  classical
  -- the vector with `f` in slots `< m` and `h` elsewhere
  set a : ℕ → W := fun m => Λ (fun j : Fin k => if (j : ℕ) < m then f else h) with ha
  have hstep : ∀ i : Fin k, Λ (fun j => if j < i then f else if j = i then g else h) =
      a (i + 1) - a i := by
    intro i
    have hu : ∀ x : V, Λ (Function.update (fun j : Fin k => if j < i then f else h) i x) =
        Λ (fun j : Fin k => if j < i then f else if j = i then x else h) := by
      intro x
      congr 1
      funext j
      by_cases h1 : j < i
      · simp [h1, Function.update_of_ne (ne_of_lt h1)]
      · by_cases h2 : j = i
        · subst h2; simp
        · simp [h1, h2]
    have hfi : Λ (fun j : Fin k => if (j : ℕ) < (i : ℕ) + 1 then f else h) =
        Λ (Function.update (fun j : Fin k => if j < i then f else h) i f) := by
      congr 1
      funext j
      by_cases h2 : j = i
      · subst h2; simp
      · have : ((j : ℕ) < (i : ℕ) + 1 ↔ j < i) := by
          rw [Fin.lt_def]
          have : (j : ℕ) ≠ i := fun h => h2 (Fin.ext h)
          omega
        simp [this, Function.update_of_ne h2]
    have hhi : a i = Λ (Function.update (fun j : Fin k => if j < i then f else h) i h) := by
      rw [ha]
      simp only
      congr 1
      funext j
      by_cases h2 : j = i
      · subst h2; simp
      · have : ((j : ℕ) < (i : ℕ) ↔ j < i) := Iff.rfl
        simp [this, Function.update_of_ne h2]
    rw [← hu g, show a (i + 1) = Λ (Function.update (fun j : Fin k => if j < i then f else h) i f)
      from hfi, hhi, hfgh, MultilinearMap.map_update_add]
    abel
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun i => a (i + 1) - a i) k, Finset.sum_range_sub]
  have h0 : a 0 = Λ (fun _ => h) := by simp [ha]
  have hk : a k = Λ (fun _ => f) := by
    rw [ha]; simp only; congr 1; funext j; simp [j.2]
  rw [h0, hk]

end RestrictedAP
