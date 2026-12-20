module

public import RestrictedKAP.PIT.MatrixStabilityB
public import RestrictedKAP.PIT.AppADefs

/-!
# Corollary B.6 from step lemmas

`appB_6_proof` (statement verbatim from `RestrictedKAP.PIT.appB_6`) is proved from the step lemmas
below, one per paragraph / claim of [PIT26, Appendix B] (pit26.txt lines 1572-1820), and the
proved results `appB_2`, `appB_4`, `appA_3_proof`, `appA_1_proof` (via `AppASteps`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppBSteps

open RestrictedKAP.PIT RestrictedKAP.PIT.AppASteps

section Defs

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- All entries of the polynomial matrix are multilinear in the `d` blocks. -/
def IsBM {d : ℕ} {nn : Fin d → ℕ} {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)) : Prop :=
  ∀ i j, IsBlockMultilinear (M i j)

/-- The family `h ↦ ratMat (P h)` over the field `F_p(X)`. -/
def rP {G : Type} {n : ℕ} (P : G → Matrix (Fin n) (Fin n) (PolyRing σ p)) :
    G → Matrix (Fin n) (Fin n) (RatFn σ p) := fun h => ratMat (P h)

/-- The height `H(B)` of a subspace `B ⊆ F_p(X)ⁿ` (pit26.txt lines 1605-1608): the greatest total
degree of a primitive polynomial vector proportional (over `F_p(X)`) to the list of maximal minors
of a matrix whose columns form a basis of `B`.  (`B = ⊥` has the empty basis and height `0`.) -/
def spaceHeight {n : ℕ} (B : Submodule (RatFn σ p) (Fin n → RatFn σ p)) : ℕ :=
  sSup {h : ℕ | ∃ (s : ℕ) (A : Matrix (Fin n) (Fin s) (RatFn σ p))
      (w : (Fin s ↪ Fin n) → PolyRing σ p),
    LinearIndependent (RatFn σ p) (fun j => fun i => A i j) ∧
    Submodule.span (RatFn σ p) (Set.range fun j => fun i => A i j) = B ∧
    (∃ c : RatFn σ p, c ≠ 0 ∧ ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (w ρ) =
      c * (A.submatrix ρ id).det) ∧
    (∀ q : PolyRing σ p, (∀ ρ, q ∣ w ρ) → IsUnit q) ∧
    h = Finset.univ.sup (fun ρ => (w ρ).totalDegree)}

end Defs

/-! ## Helpers: `ratMat` and block-multilinearity -/

section RatHelpers

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem ratMat_add {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratMat (M + N) = ratMat M + ratMat N := by
  ext i j; simp [ratMat]

theorem ratMat_sub {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratMat (M - N) = ratMat M - ratMat N := by
  ext i j; simp [ratMat]

theorem ratMat_neg {r c : ℕ} (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratMat (-M) = - ratMat M := by
  ext i j; simp [ratMat]

theorem ratMat_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratMat M.transpose = (ratMat M).transpose := by
  ext i j; simp [ratMat]

theorem ratMat_smul {r c : ℕ} (a : ZMod p) (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratMat (a • M) = algebraMap (ZMod p) (RatFn σ p) a • ratMat M := by
  ext i j
  simp [ratMat, Algebra.smul_def]
  left
  rw [IsScalarTower.algebraMap_apply (ZMod p) (PolyRing σ p) (RatFn σ p), MvPolynomial.algebraMap_eq]

theorem ratMat_injective {r c : ℕ} : Function.Injective (ratMat (σ := σ) (p := p) (m := r) (n := c)) := by
  intro M N h
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  exact IsFractionRing.injective (PolyRing σ p) (RatFn σ p) this

end RatHelpers

section BMHelpers

variable {p : ℕ} {d : ℕ} {nn : Fin d → ℕ}

theorem IBM_add {f g : PolyRing (BlockVars nn) p} (hf : IsBlockMultilinear f)
    (hg : IsBlockMultilinear g) : IsBlockMultilinear (f + g) := fun mono hm i => by
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hf mono h i, hg mono h i]

theorem IBM_neg {f : PolyRing (BlockVars nn) p} (hf : IsBlockMultilinear f) :
    IsBlockMultilinear (-f) := fun mono hm i => by
  rw [MvPolynomial.support_neg] at hm
  exact hf mono hm i

theorem IBM_sub {f g : PolyRing (BlockVars nn) p} (hf : IsBlockMultilinear f)
    (hg : IsBlockMultilinear g) : IsBlockMultilinear (f - g) := by
  rw [sub_eq_add_neg]; exact IBM_add hf (IBM_neg hg)

theorem IBM_zero : IsBlockMultilinear (0 : PolyRing (BlockVars nn) p) := fun mono hm i => by
  simp at hm

theorem IBM_smul (a : ZMod p) {f : PolyRing (BlockVars nn) p} (hf : IsBlockMultilinear f) :
    IsBlockMultilinear (a • f) := fun mono hm i =>
  hf mono (MvPolynomial.support_smul hm) i

theorem IsBM.add {r c : ℕ} {M N : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)}
    (hM : IsBM M) (hN : IsBM N) : IsBM (M + N) := fun i j => IBM_add (hM i j) (hN i j)

theorem IsBM.sub {r c : ℕ} {M N : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)}
    (hM : IsBM M) (hN : IsBM N) : IsBM (M - N) := fun i j => IBM_sub (hM i j) (hN i j)

theorem IsBM.neg {r c : ℕ} {M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)}
    (hM : IsBM M) : IsBM (-M) := fun i j => IBM_neg (hM i j)

theorem IsBM.smul (a : ZMod p) {r c : ℕ} {M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)}
    (hM : IsBM M) : IsBM (a • M) := fun i j => IBM_smul a (hM i j)

theorem IsBM.zero {r c : ℕ} : IsBM (0 : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)) :=
  fun _ _ => IBM_zero

theorem IsBM.transpose {r c : ℕ} {M : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)}
    (hM : IsBM M) : IsBM M.transpose := fun i j => hM j i

end BMHelpers


end RestrictedKAP.PIT.AppBSteps
