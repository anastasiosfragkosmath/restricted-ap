module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Degree descent for substitutions by affine forms

If `P` has total degree at most `e + 1`, and substituting the affine forms `f i = C (a i) + g i`
(with `g i` of total degree at most `1`) into the homogeneous degree-`(e+1)` component of `P` and
replacing `f` by the linear parts `g` gives zero, then `bind₁ f P` has total degree at most `e`.
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP.Partition

variable {K : Type*} [CommRing K] {σ τ : Type*}

/-- `D` is zero or of total degree `< k`. -/
def Low (k : ℕ) (D : MvPolynomial τ K) : Prop := D = 0 ∨ D.totalDegree < k

/-- `A` and `B` have degree at most `k` and differ by a term of degree `< k`. -/
def Close (k : ℕ) (A B : MvPolynomial τ K) : Prop :=
  A.totalDegree ≤ k ∧ B.totalDegree ≤ k ∧ Low k (A - B)

theorem Low.add {j : ℕ} {D₁ D₂ : MvPolynomial τ K} (h₁ : Low j D₁) (h₂ : Low j D₂) :
    Low j (D₁ + D₂) := by
  rcases h₁ with h₁ | h₁
  · subst h₁; simpa using h₂
  rcases h₂ with h₂ | h₂
  · subst h₂; rw [add_zero]; exact Or.inr h₁
  · exact Or.inr (lt_of_le_of_lt (totalDegree_add _ _) (max_lt h₁ h₂))

theorem Low.mul_right {k l : ℕ} {D A : MvPolynomial τ K} (h : Low k D) (hA : A.totalDegree ≤ l) :
    Low (k + l) (D * A) := by
  rcases h with h | h
  · subst h; simp [Low]
  · exact Or.inr (lt_of_le_of_lt (totalDegree_mul _ _) (by omega))

theorem Low.mul_left {k l : ℕ} {D A : MvPolynomial τ K} (h : Low l D) (hA : A.totalDegree ≤ k) :
    Low (k + l) (A * D) := by
  rw [mul_comm, add_comm]; exact h.mul_right hA

theorem Close.mul {k l : ℕ} {A B A' B' : MvPolynomial τ K} (h : Close k A B) (h' : Close l A' B') :
    Close (k + l) (A * A') (B * B') := by
  obtain ⟨hA, hB, hD⟩ := h
  obtain ⟨hA', hB', hD'⟩ := h'
  refine ⟨le_trans (totalDegree_mul _ _) (by omega), le_trans (totalDegree_mul _ _) (by omega), ?_⟩
  have : A * A' - B * B' = (A - B) * A' + B * (A' - B') := by ring
  rw [this]
  exact (hD.mul_right hA').add (hD'.mul_left hB)

theorem close_one : Close 0 (1 : MvPolynomial τ K) 1 := by
  refine ⟨by simp, by simp, Or.inl (by simp)⟩

theorem Close.pow {k : ℕ} {A B : MvPolynomial τ K} (h : Close k A B) (n : ℕ) :
    Close (n * k) (A ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using close_one
  | succ n ih =>
    have := ih.mul h
    rw [← pow_succ, ← pow_succ] at this
    rwa [show (n + 1) * k = n * k + k by ring]

theorem Close.prod {ι : Type*} (s : Finset ι) (k : ι → ℕ) (f g : ι → MvPolynomial τ K)
    (h : ∀ i ∈ s, Close (k i) (f i) (g i)) :
    Close (∑ i ∈ s, k i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using close_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Substituting affine forms: the degree drops below `e + 1` when the linear parts kill the top
component. -/
theorem totalDegree_bind₁_le_of_top_zero (a : σ → K) (g : σ → MvPolynomial τ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (e : ℕ) (P : MvPolynomial σ K)
    (hP : P.totalDegree ≤ e + 1) (h0 : bind₁ g (homogeneousComponent (e + 1) P) = 0) :
    (bind₁ (fun i => C (a i) + g i) P).totalDegree ≤ e := by
  classical
  set f : σ → MvPolynomial τ K := fun i => C (a i) + g i with hf
  have hclose : ∀ i, Close 1 (f i) (g i) := by
    intro i
    refine ⟨?_, hg i, Or.inr ?_⟩
    · exact le_trans (totalDegree_add _ _) (max_le (by simp) (hg i))
    · simp [hf]
  have hH : bind₁ g (homogeneousComponent (e + 1) P) =
      ∑ m ∈ P.support, if m.degree = e + 1 then C (P.coeff m) * ∏ i ∈ m.support, g i ^ m i
        else 0 := by
    rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [bind₁_monomial]
    · rfl
  have hP' : bind₁ f P = ∑ m ∈ P.support, C (P.coeff m) * ∏ i ∈ m.support, f i ^ m i := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => bind₁_monomial _ _ _
  have key : bind₁ f P = ∑ m ∈ P.support, (C (P.coeff m) * ∏ i ∈ m.support, f i ^ m i -
      if m.degree = e + 1 then C (P.coeff m) * ∏ i ∈ m.support, g i ^ m i else 0) := by
    rw [Finset.sum_sub_distrib, ← hH, h0, sub_zero, hP']
  rw [key]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
  have hmd : m.degree ≤ e + 1 := le_trans (le_totalDegree hm) hP
  have hcl : Close m.degree (∏ i ∈ m.support, f i ^ m i) (∏ i ∈ m.support, g i ^ m i) := by
    have := Close.prod m.support (fun i => m i * 1) (fun i => f i ^ m i) (fun i => g i ^ m i)
      (fun i _ => (hclose i).pow (m i))
    simpa [Finsupp.degree_apply] using this
  split_ifs with hdeg
  · rw [← mul_sub]
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    rcases hcl.2.2 with h | h
    · rw [h]; simp
    · omega
  · rw [sub_zero]
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    have := hcl.1
    omega

end RestrictedAP.Partition
