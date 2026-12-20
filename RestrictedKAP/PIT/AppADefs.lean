module

public import RestrictedKAP.PIT.MatrixStability

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppASteps

open RestrictedKAP.PIT Matrix

section Helpers

variable {k : Type} [Field k]

theorem rk_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) k) :
    ((A + B).rank : ℝ) ≤ A.rank + B.rank := by
  exact_mod_cast B4Aux.rank_add_le' A B

theorem rank_smul_of_ne {m n : ℕ} {c : k} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin n) k) :
    (c • A).rank = A.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)

theorem rk_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) k) : ((-A).rank : ℝ) = A.rank := by
  have : -A = (-1 : k) • A := by simp
  rw [this, rank_smul_of_ne (by simp)]

theorem rk_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) k) :
    ((A - B).rank : ℝ) ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  have := rk_add_le A (-B)
  rwa [rk_neg] at this

theorem rk_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) k) : (Aᵀ.rank : ℝ) = A.rank := by
  rw [Matrix.rank_transpose]

end Helpers

section ExpectHelpers

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem expect_neg' (f : G → ℝ) : (𝔼 h : G, f (-h)) = 𝔼 h : G, f h :=
  Fintype.expect_equiv (Equiv.neg G) _ _ (fun _ => rfl)

theorem expect_add_left' (g : G) (f : G → ℝ) : (𝔼 z : G, f (g + z)) = 𝔼 z : G, f z :=
  Fintype.expect_equiv (Equiv.addLeft g) _ _ (fun _ => rfl)

theorem expect_le' {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : (𝔼 x : G, f x) ≤ 𝔼 x : G, g x :=
  Finset.expect_le_expect (fun x _ => h x)

theorem expect_add' (f g : G → ℝ) : (𝔼 x : G, (f x + g x)) = (𝔼 x : G, f x) + 𝔼 x : G, g x :=
  Finset.expect_add_distrib _ _ _

theorem expect2_neg (f : G → G → ℝ) : (𝔼 a : G, 𝔼 b : G, f (-a) (-b)) = 𝔼 a : G, 𝔼 b : G, f a b := by
  rw [← expect_neg' (fun a => 𝔼 b : G, f a b)]
  exact Finset.expect_congr rfl (fun a _ => expect_neg' (f (-a)))

end ExpectHelpers


section OddPart

variable {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G]

/-- Triangle sum `F a + F b + F (-a-b)`. -/
def tri {m n : ℕ} (F : G → Matrix (Fin m) (Fin n) k) (a b : G) : Matrix (Fin m) (Fin n) k :=
  F a + F b + F (-a - b)

/-- Odd part `(F h - F (-h))/2`. -/
def oddp {m n : ℕ} (F : G → Matrix (Fin m) (Fin n) k) : G → Matrix (Fin m) (Fin n) k :=
  fun h => (2 : k)⁻¹ • (F h - F (-h))

theorem oddp_neg {m n : ℕ} (F : G → Matrix (Fin m) (Fin n) k) (h : G) :
    oddp F (-h) = - oddp F h := by
  simp only [oddp, neg_neg]
  rw [← smul_neg, neg_sub]

theorem oddp_symm {n : ℕ} (F : G → Matrix (Fin n) (Fin n) k) (hF : ∀ h, (F h).transpose = F h)
    (h : G) : (oddp F h).transpose = oddp F h := by
  simp [oddp, hF]

theorem oddp_defect_delta {m n : ℕ} (F : G → Matrix (Fin m) (Fin n) k) (a b : G) :
    addDefect (oddp F) a b = (2 : k)⁻¹ • (addDefect F a b - addDefect F (-a) (-b)) := by
  simp only [addDefect, oddp, neg_add]
  module

theorem oddp_defect_tri {m n : ℕ} (F : G → Matrix (Fin m) (Fin n) k) (a b : G) :
    addDefect (oddp F) a b = (2 : k)⁻¹ • (tri F a b - tri F (-a) (-b)) := by
  simp only [addDefect, oddp, tri, neg_add', neg_neg, sub_neg_eq_add]
  have : -a - b = -a - b := rfl
  module


theorem rk_symmpart {n : ℕ} (h2 : (2 : k) ≠ 0) (X : Matrix (Fin n) (Fin n) k) :
    (((2 : k)⁻¹ • (X + X.transpose)).rank : ℝ) ≤ 2 * X.rank := by
  rw [rank_smul_of_ne (inv_ne_zero h2)]
  have := rk_add_le X X.transpose
  rw [rk_transpose] at this
  linarith

/-- **Step 5** (symmetrize, then take the odd part; pit26.txt lines 1517-1520).  -/
theorem step5_oddsym {n : ℕ} (h2 : (2 : k) ≠ 0) (P F : G → Matrix (Fin n) (Fin n) k)
    (hP : ∀ h, (P h).transpose = P h) (hPo : ∀ h, P (-h) = - P h) :
    ∃ Pst : G → Matrix (Fin n) (Fin n) k,
      (∀ h, (Pst h).transpose = Pst h) ∧ (∀ h, Pst (-h) = - Pst h) ∧
      (𝔼 h : G, ((P h - Pst h).rank : ℝ)) ≤ 4 * 𝔼 h : G, ((P h - F h).rank : ℝ) ∧
      (𝔼 a : G, 𝔼 b : G, ((addDefect Pst a b).rank : ℝ)) ≤
        4 * 𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ) := by
  set Fs : G → Matrix (Fin n) (Fin n) k := fun h => (2 : k)⁻¹ • (F h + (F h).transpose) with hFs
  have hFsT : ∀ h, (Fs h).transpose = Fs h := by
    intro h; simp [hFs, add_comm]
  refine ⟨oddp Fs, oddp_symm Fs hFsT, oddp_neg Fs, ?_, ?_⟩
  · -- distance
    have hpt : ∀ h, ((P h - oddp Fs h).rank : ℝ) ≤
        ((P h - Fs h).rank : ℝ) + ((P (-h) - Fs (-h)).rank : ℝ) := by
      intro h
      have e : P h - oddp Fs h = (2 : k)⁻¹ • ((P h - Fs h) - (P (-h) - Fs (-h))) := by
        simp only [oddp, hPo h]
        match_scalars <;> field_simp <;> ring
      rw [e, rank_smul_of_ne (inv_ne_zero h2)]
      exact rk_sub_le _ _
    have hs : ∀ h, ((P h - Fs h).rank : ℝ) ≤ 2 * ((P h - F h).rank : ℝ) := by
      intro h
      have e : P h - Fs h = (2 : k)⁻¹ • ((P h - F h) + (P h - F h).transpose) := by
        simp only [hFs, transpose_sub, hP h]
        match_scalars <;> field_simp <;> ring
      rw [e]
      exact rk_symmpart h2 _
    calc (𝔼 h : G, ((P h - oddp Fs h).rank : ℝ))
        ≤ 𝔼 h : G, (((P h - Fs h).rank : ℝ) + ((P (-h) - Fs (-h)).rank : ℝ)) := expect_le' hpt
      _ = (𝔼 h : G, ((P h - Fs h).rank : ℝ)) + 𝔼 h : G, ((P (-h) - Fs (-h)).rank : ℝ) :=
          expect_add' _ _
      _ = 2 * 𝔼 h : G, ((P h - Fs h).rank : ℝ) := by
          rw [expect_neg' (fun h => ((P h - Fs h).rank : ℝ))]; ring
      _ ≤ 2 * (2 * 𝔼 h : G, ((P h - F h).rank : ℝ)) := by
          have : (𝔼 h : G, ((P h - Fs h).rank : ℝ)) ≤ 𝔼 h : G, (2 * ((P h - F h).rank : ℝ)) :=
            expect_le' hs
          rw [← Finset.mul_expect] at this
          linarith
      _ = 4 * 𝔼 h : G, ((P h - F h).rank : ℝ) := by ring
  · -- defect
    have hpt : ∀ a b, ((addDefect (oddp Fs) a b).rank : ℝ) ≤
        ((tri Fs a b).rank : ℝ) + ((tri Fs (-a) (-b)).rank : ℝ) := by
      intro a b
      rw [oddp_defect_tri, rank_smul_of_ne (inv_ne_zero h2)]
      exact rk_sub_le _ _
    have hs : ∀ a b, ((tri Fs a b).rank : ℝ) ≤ 2 * ((tri F a b).rank : ℝ) := by
      intro a b
      have e : tri Fs a b = (2 : k)⁻¹ • (tri F a b + (tri F a b).transpose) := by
        simp only [hFs, tri, transpose_add]
        module
      rw [e]
      exact rk_symmpart h2 _
    have hneg : (𝔼 a : G, 𝔼 b : G, ((tri Fs (-a) (-b)).rank : ℝ)) =
        𝔼 a : G, 𝔼 b : G, ((tri Fs a b).rank : ℝ) := by
      exact expect2_neg (fun a b => ((tri Fs a b).rank : ℝ))
    calc (𝔼 a : G, 𝔼 b : G, ((addDefect (oddp Fs) a b).rank : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (((tri Fs a b).rank : ℝ) + ((tri Fs (-a) (-b)).rank : ℝ)) :=
          Finset.expect_le_expect (fun a _ => expect_le' (hpt a))
      _ = (𝔼 a : G, 𝔼 b : G, ((tri Fs a b).rank : ℝ)) +
            𝔼 a : G, 𝔼 b : G, ((tri Fs (-a) (-b)).rank : ℝ) := by
          rw [← expect_add']
          exact Finset.expect_congr rfl (fun a _ => expect_add' _ _)
      _ = 2 * 𝔼 a : G, 𝔼 b : G, ((tri Fs a b).rank : ℝ) := by rw [hneg]; ring
      _ ≤ 2 * (2 * 𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) := by
          have : (𝔼 a : G, 𝔼 b : G, ((tri Fs a b).rank : ℝ)) ≤
              𝔼 a : G, 𝔼 b : G, (2 * ((tri F a b).rank : ℝ)) :=
            Finset.expect_le_expect (fun a _ => expect_le' (hs a))
          simp_rw [← Finset.mul_expect] at this
          linarith
      _ = 4 * 𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ) := by ring

/-! ## Step lemmas for Lemma A.3

Throughout, `G` is a finite abelian group (the proof of A.3 only uses the group structure and
uniform averages), `k` a field, and `P : G → Matrix (Fin n) (Fin n) k`.  A matrix is regarded as a
tensor `∑ M i j • eᵢ ⊗ eⱼ ∈ V ⊗ V`, `V = Fin n → k`; the first (row) factor is `M.mulVec`-image
side, the second the `M.transpose.mulVec` side. -/

section StepDefs

variable {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

/-- The orthogonal complement of `Y ⊆ V` for the dot product: identifies `(V/Y)^*` with a subspace
of `V`. -/
def perp (Y : Submodule k (Fin n → k)) : Submodule k (Fin n → k) where
  carrier := {x | ∀ y ∈ Y, x ⬝ᵥ y = 0}
  add_mem' := by
    intro a b ha hb y hy
    rw [add_dotProduct, ha y hy, hb y hy, add_zero]
  zero_mem' := by intro y _; simp
  smul_mem' := by
    intro c x hx y hy
    rw [smul_dotProduct, hx y hy, smul_zero]

/-- `projRank X Y M` is the rank of the image `(π_X ⊗ π_Y) M ∈ (V/X) ⊗ (V/Y)` of the tensor
`M = ∑ M i j eᵢ ⊗ eⱼ`, i.e. the dimension of the image modulo `X` of `M · (Y^⊥)`.
(`projRank ⊥ ⊥ M = rank M`.)  `X` quotients the row factor, `Y` the column factor. -/
def projRank (X Y : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) : ℕ :=
  Module.finrank k (((perp Y).map M.mulVecLin).map X.mkQ)

/-- `M ∈ A ⊗ A`: all columns and all rows of `M` lie in `A`.  (Then `rank M ≤ dim A`.) -/
def InTensor (A : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ x, M.mulVec x ∈ A) ∧ (∀ x, M.transpose.mulVec x ∈ A)

/-- `r = E_{a,b} rank (P a + P b + P (-a-b))`. -/
def meanTri (P : G → Matrix (Fin n) (Fin n) k) : ℝ :=
  𝔼 a : G, 𝔼 b : G, ((tri P a b).rank : ℝ)

/-- The six cut estimates of [PIT26, lines 1469-1473] for the triangle with edge labels
`a, b, -a-b` and edge spaces `A = U a`, `B = U b`, `C = U (-a-b)`: for each nonempty proper
`S ⊆ {1,2,3}`, `E rank (π_{∑_{i∈S} A_i} ⊗ π_{∑_{i∉S} A_i}) K(a,b) ≤ c`. -/
def CutEst (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k)) (c : ℝ) : Prop :=
  (𝔼 a : G, 𝔼 b : G, (projRank (U a) (U b ⊔ U (-a - b)) (tri P a b) : ℝ)) ≤ c ∧
  (𝔼 a : G, 𝔼 b : G, (projRank (U b ⊔ U (-a - b)) (U a) (tri P a b) : ℝ)) ≤ c ∧
  (𝔼 a : G, 𝔼 b : G, (projRank (U b) (U a ⊔ U (-a - b)) (tri P a b) : ℝ)) ≤ c ∧
  (𝔼 a : G, 𝔼 b : G, (projRank (U a ⊔ U (-a - b)) (U b) (tri P a b) : ℝ)) ≤ c ∧
  (𝔼 a : G, 𝔼 b : G, (projRank (U (-a - b)) (U a ⊔ U b) (tri P a b) : ℝ)) ≤ c ∧
  (𝔼 a : G, 𝔼 b : G, (projRank (U a ⊔ U b) (U (-a - b)) (tri P a b) : ℝ)) ≤ c

/-- The lift estimate `E_{a,b} rank (π_{U b} ⊗ π_{U (-a-b)}) (K(a,b) - J(a,b)) ≤ c`
([PIT26, line 1485]). -/
def LiftEst (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k))
    (J : G → G → Matrix (Fin n) (Fin n) k) (c : ℝ) : Prop :=
  (𝔼 a : G, 𝔼 b : G, (projRank (U b) (U (-a - b)) (tri P a b - J a b) : ℝ)) ≤ c

end StepDefs

end OddPart

end RestrictedKAP.PIT.AppASteps
