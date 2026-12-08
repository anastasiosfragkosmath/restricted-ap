module

public import RestrictedAPInverse.Combinatorics.SixPath

/-!
# Chains of a relation and the chain (weak transitivity) lemma

Support for the abstract Balog-Szemeredi-Gowers theorem ([QPU4genab] Theorem 4.1, arXiv:2601.01682/genu4.tex
L1265-L1400), specialised to `X = G`, `K = 1`. A *chain* of length `k` from `u` to `v` for a relation `E` is a
tuple `z : Fin (k+1) → G` with `z 0 = u`, `z k = v` and `E (z i) (z (i+1))` for all `i`. Their number is the
`(u, v)` entry of the `k`-th power of the 0/1 matrix `relMat E` (`relMat_pow_apply`).

`chain_lemma` is the iterated weak transitivity argument of [QPU4genab] L1313-L1320 (Claim `sixtupleschainclaim`)
and of the proof of Claim `absBSGarithrich`: if there are at least `(θ + j c') N^j` chains of length `j + 1`, then
the relation `S (j + 1)` holds, given weak transitivity at threshold `c'`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Combinatorics

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The 0/1 matrix of a relation. -/
def relMat (E : G → G → Prop) [DecidableRel E] : Matrix G G ℕ := fun u v => if E u v then 1 else 0

/-- Chains of length `k` from `u` to `v` for the relation `E`. -/
def chainSet (E : G → G → Prop) [DecidableRel E] (k : ℕ) (u v : G) : Finset (Fin (k + 1) → G) :=
  univ.filter fun z => z 0 = u ∧ z (Fin.last k) = v ∧ ∀ i : Fin k, E (z i.castSucc) (z i.succ)

lemma relMat_pow_apply (E : G → G → Prop) [DecidableRel E] (k : ℕ) (u v : G) :
    (relMat E ^ k) u v = #(chainSet E k u v) := by
  induction k generalizing u with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : u = v
    · subst h
      have : chainSet E 0 u u = {fun _ => u} := by
        ext z
        simp only [chainSet, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, -, -⟩
          funext i
          have : i = 0 := Fin.ext (by have := i.2; simp at this ⊢)
          subst this; exact h1
        · rintro rfl
          simp
      rw [this]; simp
    · rw [if_neg h]
      symm
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      simp only [chainSet, mem_filter, mem_univ, true_and] at hz
      exact h (hz.1.symm.trans hz.2.1)
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hsplit : #(chainSet E (k + 1) u v) =
        ∑ w, #((chainSet E (k + 1) u v).filter fun z => z (Fin.succ 0) = w) :=
      card_eq_sum_card_fiberwise (s := chainSet E (k + 1) u v) (t := univ)
        (f := fun z : Fin (k + 2) → G => z (Fin.succ 0)) (fun _ _ => mem_univ _)
    rw [hsplit]
    refine sum_congr rfl fun w _ => ?_
    rw [ih]
    by_cases hw : E u w
    · simp only [relMat, if_pos hw, one_mul]
      refine card_nbij' (fun z' => Fin.cons u z') (fun z => Fin.tail z) ?_ ?_ ?_ ?_
      · intro z' hz'
        simp only [Finset.mem_coe, mem_filter, chainSet, mem_univ, true_and] at hz' ⊢
        obtain ⟨h0, hl, hs⟩ := hz'
        refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ]; exact hl
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [h0] using hw
          · simpa using hs j
        · simpa using h0
      · intro z hz
        simp only [Finset.mem_coe, mem_filter, chainSet, mem_univ, true_and] at hz ⊢
        obtain ⟨⟨h0, hl, hs⟩, hw'⟩ := hz
        refine ⟨?_, ?_, ?_⟩
        · simpa [Fin.tail] using hw'
        · simpa [Fin.tail, Fin.last] using hl
        · intro i
          have := hs i.succ
          simpa [Fin.tail] using this
      · intro z' _
        exact Fin.tail_cons _ _
      · intro z hz
        simp only [Finset.mem_coe, mem_filter, chainSet, mem_univ, true_and] at hz
        rw [← hz.1.1]
        exact Fin.cons_self_tail z
    · simp only [relMat, if_neg hw, zero_mul]
      symm
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      simp only [mem_filter, chainSet, mem_univ, true_and] at hz
      obtain ⟨⟨h0, hl, hs⟩, hw'⟩ := hz
      have := hs 0
      simp only [Fin.castSucc_zero, h0] at this
      rw [hw'] at this
      exact hw this

lemma relMat_apply_le_one (E : G → G → Prop) [DecidableRel E] (u v : G) : relMat E u v ≤ 1 := by
  unfold relMat; split_ifs <;> simp

lemma relMat_pow_succ_le (E : G → G → Prop) [DecidableRel E] (k : ℕ) (u v : G) :
    (relMat E ^ (k + 1)) u v ≤ Fintype.card G ^ k := by
  induction k generalizing u with
  | zero => simpa using relMat_apply_le_one E u v
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    calc ∑ w, relMat E u w * (relMat E ^ (k + 1)) w v ≤ ∑ _w : G, Fintype.card G ^ k := by
          refine sum_le_sum fun w _ => ?_
          calc relMat E u w * (relMat E ^ (k + 1)) w v ≤ 1 * Fintype.card G ^ k :=
                Nat.mul_le_mul (relMat_apply_le_one E u w) (ih w)
            _ = _ := one_mul _
      _ = Fintype.card G ^ (k + 1) := by simp [pow_succ, mul_comm]

lemma relMat_pow_mono (E F : G → G → Prop) [DecidableRel E] [DecidableRel F] (h : ∀ u v, E u v → F u v)
    (k : ℕ) (u v : G) : (relMat E ^ k) u v ≤ (relMat F ^ k) u v := by
  rw [relMat_pow_apply, relMat_pow_apply]
  refine card_le_card fun z hz => ?_
  simp only [chainSet, mem_filter, mem_univ, true_and] at hz ⊢
  exact ⟨hz.1, hz.2.1, fun i => h _ _ (hz.2.2 i)⟩

/-- A positive chain count gives a first step. -/
lemma exists_step_left (E : G → G → Prop) [DecidableRel E] (k : ℕ) (u v : G)
    (h : 0 < (relMat E ^ (k + 1)) u v) : ∃ w, E u w := by
  rw [pow_succ', Matrix.mul_apply] at h
  obtain ⟨w, _, hw⟩ := exists_lt_of_sum_lt (by simpa using h : (∑ _w : G, (0 : ℕ)) < _)
  refine ⟨w, ?_⟩
  by_contra hE
  simp [relMat, hE] at hw

/-- A positive chain count gives a last step. -/
lemma exists_step_right (E : G → G → Prop) [DecidableRel E] (k : ℕ) (u v : G)
    (h : 0 < (relMat E ^ (k + 1)) u v) : ∃ w, E w v := by
  rw [pow_succ, Matrix.mul_apply] at h
  obtain ⟨w, _, hw⟩ := exists_lt_of_sum_lt (by simpa using h : (∑ _w : G, (0 : ℕ)) < _)
  refine ⟨w, ?_⟩
  by_contra hE
  simp [relMat, hE] at hw

open scoped Classical in
/-- **Chain lemma** (iterated weak transitivity; [QPU4genab] L1313-L1320). If `S 1` contains `E`, and `S k` plus
one `E`-step gives `S (k+1)` as soon as at least `c' N` intermediate points exist, then at least
`(θ + j c') N^j` chains of length `j+1` between `u` and `v` force `S (j+1) u v` (`j + 1 ≤ K`). -/
lemma chain_lemma (E : G → G → Prop) [DecidableRel E] (S : ℕ → G → G → Prop) (c' : ℝ) (hc' : 0 ≤ c')
    (hN : 0 < Fintype.card G) (K : ℕ)
    (hbase : ∀ u v, E u v → S 1 u v)
    (htrans : ∀ k, 1 ≤ k → k < K → ∀ u v, 0 < (relMat E ^ (k + 1)) u v →
      c' * (Fintype.card G : ℝ) ≤ #(univ.filter fun w => S k u w ∧ E w v) → S (k + 1) u v)
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ j : ℕ, j + 1 ≤ K → ∀ u v,
      (θ + j * c') * (Fintype.card G : ℝ) ^ j ≤ (relMat E ^ (j + 1)) u v → S (j + 1) u v := by
  intro j
  induction j with
  | zero =>
    intro _ u v h
    apply hbase
    by_contra hE
    simp [relMat, hE] at h
    linarith
  | succ j ih =>
    intro hjK u v h
    set Nn : ℝ := (Fintype.card G : ℝ) with hNn
    have hNpos : 0 < Nn := by rw [hNn]; exact_mod_cast hN
    have hθj : 0 ≤ θ + j * c' := by positivity
    have hpos : 0 < ((relMat E ^ (j + 1 + 1)) u v : ℝ) := by
      refine lt_of_lt_of_le ?_ h
      have : 0 < θ + ((j + 1 : ℕ) : ℝ) * c' := by positivity
      positivity
    apply htrans (j + 1) (by omega) (by omega) u v (by exact_mod_cast hpos)
    by_contra hcount
    push_neg at hcount
    have key : ((relMat E ^ (j + 1 + 1)) u v : ℝ) =
        ∑ w, ((relMat E ^ (j + 1)) u w : ℝ) * (relMat E w v : ℝ) := by
      rw [pow_succ, Matrix.mul_apply]; push_cast; rfl
    have hbound : ∀ w, ((relMat E ^ (j + 1)) u w : ℝ) * (relMat E w v : ℝ) ≤
        (θ + j * c') * Nn ^ j + (if S (j + 1) u w ∧ E w v then (1 : ℝ) else 0) * Nn ^ j := by
      intro w
      have hNj : 0 ≤ Nn ^ j := by positivity
      have hle : ((relMat E ^ (j + 1)) u w : ℝ) ≤ Nn ^ j := by
        calc ((relMat E ^ (j + 1)) u w : ℝ) ≤ ((Fintype.card G ^ j : ℕ) : ℝ) :=
              Nat.cast_le.2 (relMat_pow_succ_le E j u w)
          _ = Nn ^ j := by rw [hNn]; push_cast; ring
      have hm1 : (relMat E w v : ℝ) ≤ 1 := by exact_mod_cast relMat_apply_le_one E w v
      have hm0 : (0 : ℝ) ≤ relMat E w v := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ ((relMat E ^ (j + 1)) u w : ℝ) := Nat.cast_nonneg _
      by_cases hS : S (j + 1) u w
      · by_cases hE : E w v
        · have : (relMat E w v : ℝ) = 1 := by simp [relMat, hE]
          rw [this, if_pos ⟨hS, hE⟩]
          have : 0 ≤ (θ + j * c') * Nn ^ j := mul_nonneg hθj hNj
          nlinarith
        · have : (relMat E w v : ℝ) = 0 := by simp [relMat, hE]
          rw [this, mul_zero]
          have : 0 ≤ (θ + j * c') * Nn ^ j := mul_nonneg hθj hNj
          split_ifs <;> nlinarith
      · have hlt : ((relMat E ^ (j + 1)) u w : ℝ) < (θ + j * c') * Nn ^ j := by
          by_contra hge
          push_neg at hge
          exact hS (ih (by omega) u w (by exact_mod_cast hge))
        have h1 : ((relMat E ^ (j + 1)) u w : ℝ) * (relMat E w v : ℝ) ≤
            ((relMat E ^ (j + 1)) u w : ℝ) * 1 := mul_le_mul_of_nonneg_left hm1 hp0
        have : 0 ≤ (if S (j + 1) u w ∧ E w v then (1 : ℝ) else 0) * Nn ^ j := by
          split_ifs <;> simp [hNj]
        nlinarith
    have hsum : ((relMat E ^ (j + 1 + 1)) u v : ℝ) ≤
        Nn * ((θ + j * c') * Nn ^ j) + (#(univ.filter fun w => S (j + 1) u w ∧ E w v) : ℝ) * Nn ^ j := by
      rw [key]
      refine (sum_le_sum fun w _ => hbound w).trans ?_
      rw [sum_add_distrib, sum_const, ← sum_mul, sum_boole]
      simp [hNn]
    have hNj : 0 < Nn ^ j := by positivity
    have h2 : (#(univ.filter fun w => S (j + 1) u w ∧ E w v) : ℝ) * Nn ^ j < c' * Nn * Nn ^ j :=
      mul_lt_mul_of_pos_right hcount hNj
    have h3 : (θ + ((j + 1 : ℕ) : ℝ) * c') * Nn ^ (j + 1) ≤ ((relMat E ^ (j + 1 + 1)) u v : ℝ) := h
    have h4 : (θ + ((j + 1 : ℕ) : ℝ) * c') * Nn ^ (j + 1) =
        Nn * ((θ + j * c') * Nn ^ j) + c' * Nn * Nn ^ j := by push_cast; ring
    linarith

end RestrictedAPInverse.Combinatorics
