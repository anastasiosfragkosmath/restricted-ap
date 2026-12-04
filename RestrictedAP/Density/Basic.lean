module

public import RestrictedAP.Frozen.RestrictedAPDensity
import Mathlib.Algebra.Field.ZMod

/-!
# Basic API for `restrictedAPDensity`

Elementary facts about `stepAlphabet`, `IsRestrictedAPFree` and `restrictedAPDensity`
(source lines 86-102): the empty set and singletons are free, the points of a nontrivial
restricted progression are pairwise distinct (lines 96-99), the maximal density is attained and
lies in `(0, 1]`, and the set `apAchievable p k` of achievable `(n, density)` pairs.
-/

@[expose] public section

namespace RestrictedAP

open Finset

/-- The empty set is restricted-`k`-AP-free when `k ≥ 1` (it contains no progression). -/
theorem IsRestrictedAPFree.empty {p k n : ℕ} (hk : 1 ≤ k) :
    IsRestrictedAPFree p k n (∅ : Finset (Fin n → ZMod p)) := by
  intro x d _ _ h
  simpa using h ⟨0, hk⟩

/-- Points of a nontrivial progression are pairwise distinct (source lines 96-99):
for `p` prime, `k ≤ p`, `d ≠ 0`, the points `x + j • d` with `j < k` are distinct. -/
theorem progression_point_injective {p k n : ℕ} [Fact p.Prime] (hkp : k ≤ p)
    (x d : Fin n → ZMod p) (hd : d ≠ 0) :
    Function.Injective fun j : Fin k => x + ((j : ℕ) : ZMod p) • d := by
  intro i j hij
  have h1 : ((i : ℕ) : ZMod p) • d = ((j : ℕ) : ZMod p) • d := add_left_cancel (a := x) (by simpa using hij)
  have h2 : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := by
    have h3 : (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) • d = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hd
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hi : (i : ℕ) < p := lt_of_lt_of_le i.2 hkp
  have hj : (j : ℕ) < p := lt_of_lt_of_le j.2 hkp
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact Fin.ext h2

/-- Every singleton is restricted-`k`-AP-free for `k ≥ 2` (the points `x` and `x + d` of a
progression would coincide, forcing `d = 0`). No primality is needed. -/
theorem IsRestrictedAPFree.singleton {p k n : ℕ} (hk : 2 ≤ k) (a : Fin n → ZMod p) :
    IsRestrictedAPFree p k n {a} := by
  intro x d _ hd h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  simp only [Finset.mem_singleton, Nat.cast_zero, zero_smul, add_zero, Nat.cast_one, one_smul]
    at h0 h1
  exact hd (by simpa [h0] using h1)

/-- Upper bound: the density of a free set is at most `restrictedAPDensity`. -/
theorem card_div_le_restrictedAPDensity {p k n : ℕ} [NeZero p]
    {A : Finset (Fin n → ZMod p)} (hA : IsRestrictedAPFree p k n A) :
    (A.card : ℝ) / (p : ℝ) ^ n ≤ restrictedAPDensity p k n := by
  classical
  unfold restrictedAPDensity
  have hp : (0 : ℝ) < (p : ℝ) ^ n := by
    have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    positivity
  apply div_le_div_of_nonneg_right _ hp.le
  exact_mod_cast Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩)

/-- Attainment: the maximum defining `restrictedAPDensity` is realised by a free set
(`∅` is free, so the family is nonempty; requires `p ≠ 0`, a `NeZero` instance). -/
theorem exists_isRestrictedAPFree_eq_restrictedAPDensity (p k n : ℕ) [NeZero p] (hk : 1 ≤ k) :
    ∃ A : Finset (Fin n → ZMod p), IsRestrictedAPFree p k n A ∧
      restrictedAPDensity p k n = (A.card : ℝ) / (p : ℝ) ^ n := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Fin n → ZMod p))).filter
      (IsRestrictedAPFree p k n)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, IsRestrictedAPFree.empty hk⟩⟩
  obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨A, (Finset.mem_filter.1 hA).2, ?_⟩
  unfold restrictedAPDensity
  rw [hsup]

/-- `restrictedAPDensity` is nonnegative. -/
theorem restrictedAPDensity_nonneg (p k n : ℕ) [NeZero p] : 0 ≤ restrictedAPDensity p k n := by
  unfold restrictedAPDensity
  positivity

/-- `restrictedAPDensity` is at most `1`. -/
theorem restrictedAPDensity_le_one (p k n : ℕ) [NeZero p] : restrictedAPDensity p k n ≤ 1 := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ n := by
    have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    positivity
  unfold restrictedAPDensity
  rw [div_le_one hp]
  have : ((Finset.univ : Finset (Finset (Fin n → ZMod p))).filter
      (IsRestrictedAPFree p k n)).sup Finset.card ≤ p ^ n := by
    refine Finset.sup_le fun A _ => ?_
    have := Finset.card_le_univ A
    simpa [Fintype.card_fun, ZMod.card] using this
  exact_mod_cast this

/-- Positivity for `k ≥ 2` (in particular `p` prime, `2 ≤ k ≤ p`), including `n = 0`:
a singleton gives density at least `1 / p ^ n`. -/
theorem restrictedAPDensity_pos (p k n : ℕ) [NeZero p] (hk : 2 ≤ k) :
    0 < restrictedAPDensity p k n := by
  have hp : (0 : ℝ) < (p : ℝ) ^ n := by
    have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    positivity
  refine lt_of_lt_of_le ?_ (card_div_le_restrictedAPDensity
    (IsRestrictedAPFree.singleton hk (0 : Fin n → ZMod p)))
  simp only [Finset.card_singleton, Nat.cast_one]
  positivity

/-- The set of achievable pairs `(n, |A| / p^n)` over restricted-`k`-AP-free
`A ⊆ 𝔽_p^n` (source line 102). -/
def apAchievable (p k : ℕ) : Set (ℕ × ℝ) :=
  {q | ∃ A : Finset (Fin q.1 → ZMod p), IsRestrictedAPFree p k q.1 A ∧
    q.2 = A.card / (p : ℝ) ^ q.1}

/-- The extremal density is achievable. -/
theorem restrictedAPDensity_mem_apAchievable (p k n : ℕ) [NeZero p] (hk : 1 ≤ k) :
    (n, restrictedAPDensity p k n) ∈ apAchievable p k := by
  obtain ⟨A, hA, h⟩ := exists_isRestrictedAPFree_eq_restrictedAPDensity p k n hk
  exact ⟨A, hA, h⟩

/-- Members of `apAchievable p k` have second coordinate in `[0, 1]` (`p ≠ 0`). -/
theorem apAchievable_mem_Icc {p k : ℕ} [NeZero p] {q : ℕ × ℝ} (hq : q ∈ apAchievable p k) :
    0 ≤ q.2 ∧ q.2 ≤ 1 := by
  obtain ⟨A, _, h⟩ := hq
  have hp : (0 : ℝ) < (p : ℝ) ^ q.1 := by
    have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    positivity
  rw [h]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hp]
  have := Finset.card_le_univ A
  have h' : A.card ≤ p ^ q.1 := by simpa [Fintype.card_fun, ZMod.card] using this
  exact_mod_cast h'

end RestrictedAP
