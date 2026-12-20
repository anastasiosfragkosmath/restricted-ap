module

public import RestrictedKAP.PIT.MatrixStability

/-!
# Appendix B support file

Conditional reduction: Lemma B.1 (`appB_1`) is the case `d = 1` of Corollary B.6 (`appB_6`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedKAP.PIT

namespace RestrictedKAP.PIT.AppB

/-- Statement of `appB_1`, as a `Prop`. -/
def B1Stmt : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) (PolyRing (Fin n) p)),
          (∀ h, IsPencil (P h)) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (Fin n) p),
            (∀ h, IsPencil (T h)) ∧
            (𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ)

/-- Statement of `appB_6` (rational clause only), as a `Prop`. -/
def B6RatStmt (d : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
          (r c : ℕ) (P : G → Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p)),
          (∀ h i j, IsBlockMultilinear (P h i j)) →
          ∃ T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p),
            (∀ h i j, IsBlockMultilinear (T h i j)) ∧
            (𝔼 h : G, ((ratRank (P h - T h) : ℕ) : ℝ)) ≤
              C * 𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ)

section Transfer

variable {p : ℕ} [Fact p.Prime] {σ τ : Type}

theorem ratRank_map_le (φ : PolyRing σ p ≃+* PolyRing τ p) {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratRank (M.map φ) ≤ ratRank M := by
  obtain ⟨ρ, γ, hdet⟩ := MSAux.exists_minor_ne_zero (ratMat (M.map φ))
  have h2 : ((M.map φ).submatrix ρ γ).det ≠ 0 := by
    intro h
    apply hdet
    have h4 : (((M.map φ).submatrix ρ γ).map (algebraMap (PolyRing τ p) (RatFn τ p))).det =
        algebraMap (PolyRing τ p) (RatFn τ p) (((M.map φ).submatrix ρ γ).det) :=
      (RingHom.map_det (algebraMap (PolyRing τ p) (RatFn τ p)) ((M.map φ).submatrix ρ γ)).symm
    have : (ratMat (M.map φ)).submatrix ρ γ =
        ((M.map φ).submatrix ρ γ).map (algebraMap (PolyRing τ p) (RatFn τ p)) := rfl
    rw [this, h4, h, map_zero]
  have h3 : (M.submatrix ρ γ).det ≠ 0 := by
    intro h
    apply h2
    have : (M.map φ).submatrix ρ γ = (M.submatrix ρ γ).map φ := rfl
    rw [this]
    have h4 : ((M.submatrix ρ γ).map φ).det = φ (M.submatrix ρ γ).det :=
      (RingHom.map_det (φ : PolyRing σ p →+* PolyRing τ p) (M.submatrix ρ γ)).symm
    rw [h4, h, map_zero]
  have h5 : ((ratMat M).submatrix ρ γ).det ≠ 0 := by
    intro h
    apply h3
    apply IsFractionRing.injective (PolyRing σ p) (RatFn σ p)
    have h4 : ((M.submatrix ρ γ).map (algebraMap (PolyRing σ p) (RatFn σ p))).det =
        algebraMap (PolyRing σ p) (RatFn σ p) (M.submatrix ρ γ).det :=
      (RingHom.map_det (algebraMap (PolyRing σ p) (RatFn σ p)) (M.submatrix ρ γ)).symm
    have : (ratMat M).submatrix ρ γ =
        (M.submatrix ρ γ).map (algebraMap (PolyRing σ p) (RatFn σ p)) := rfl
    rw [this, h4] at h
    rw [h, map_zero]
  exact MSAux.le_rank_of_minor_ne_zero _ ρ γ h5

theorem ratRank_map (φ : PolyRing σ p ≃+* PolyRing τ p) {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (PolyRing σ p)) :
    ratRank (M.map φ) = ratRank M := by
  apply le_antisymm (ratRank_map_le φ M)
  have := ratRank_map_le φ.symm (M.map φ)
  have e : (M.map φ).map φ.symm = M := by ext i j; simp
  rwa [e] at this

end Transfer

section D1

/-- Block sizes for `d = 1`. -/
abbrev nn1 (n : ℕ) : Fin 1 → ℕ := fun _ => n

/-- Renaming of `Fin n` to the variables of the unique block. -/
def e1 (n : ℕ) : Fin n ≃ BlockVars (nn1 n) :=
  (Equiv.uniqueSigma (fun i : Fin 1 => Fin (nn1 n i))).symm

theorem degree_blk {n : ℕ} (mono : BlockVars (nn1 n) →₀ ℕ) :
    mono.degree = ∑ j : Fin n, mono ⟨0, j⟩ := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sigma]
  simp

variable {p : ℕ}

theorem isBlockMultilinear_rename {n : ℕ} {f : PolyRing (Fin n) p} (hf : f.IsHomogeneous 1) :
    IsBlockMultilinear (MvPolynomial.rename (e1 n) f) := by
  intro mono hmono i
  have hh := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := e1 n) hf
  have h1 := hh (MvPolynomial.mem_support_iff.mp hmono)
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, degree_blk] at h1
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simpa using h1

theorem isHomogeneous_rename_symm {n : ℕ} {g : PolyRing (BlockVars (nn1 n)) p}
    (hg : IsBlockMultilinear g) : (MvPolynomial.rename (e1 n).symm g).IsHomogeneous 1 := by
  have hg' : g.IsHomogeneous 1 := by
    intro mono hmono
    have h1 := hg mono (MvPolynomial.mem_support_iff.mpr hmono) 0
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, degree_blk]
    simpa using h1
  exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hg'

/-- Lemma B.1 follows from the `d = 1` case of Corollary B.6 (rational clause). -/
theorem appB_1_of_appB_6 (h6 : B6RatStmt 1) : B1Stmt := by
  obtain ⟨C, hC, h⟩ := h6
  refine ⟨C, hC, ?_⟩
  intro p _ hp n G _ _ _ r c P hP
  let φ : PolyRing (Fin n) p ≃+* PolyRing (BlockVars (nn1 n)) p :=
    (MvPolynomial.renameEquiv (ZMod p) (e1 n)).toRingEquiv
  have hφ : ∀ f, φ f = MvPolynomial.rename (e1 n) f := fun f => rfl
  have hφs : ∀ g, φ.symm g = MvPolynomial.rename (e1 n).symm g := by
    intro g
    show (MvPolynomial.renameEquiv (ZMod p) (e1 n)).symm g = _
    rw [MvPolynomial.renameEquiv_symm]; rfl
  obtain ⟨T', hT', hineq⟩ := h p hp (nn1 n) G r c (fun g => (P g).map φ)
    (fun g i j => by
      show IsBlockMultilinear (φ (P g i j))
      rw [hφ]; exact isBlockMultilinear_rename (hP g i j))
  let T : G →ₗ[ZMod p] Matrix (Fin r) (Fin c) (PolyRing (Fin n) p) :=
    { toFun := fun g => (T' g).map φ.symm
      map_add' := by
        intro g g'
        ext i j
        simp
      map_smul' := by
        intro s g
        ext i j
        simp only [map_smul, Matrix.map_apply, Matrix.smul_apply, RingHom.id_apply]
        rw [hφs, hφs]
        simp }
  refine ⟨T, ?_, ?_⟩
  · intro g i j
    show (φ.symm (T' g i j)).IsHomogeneous 1
    rw [hφs]
    exact isHomogeneous_rename_symm (hT' g i j)
  · have e1' : ∀ g, P g - T g = ((P g).map φ - T' g).map φ.symm := by
      intro g; ext i j; simp [T]
    have e2 : ∀ a b, addDefect (fun g => (P g).map φ) a b = (addDefect P a b).map φ := by
      intro a b; ext i j; simp [addDefect]
    have e3 : (𝔼 g : G, ((ratRank (P g - T g) : ℕ) : ℝ)) =
        𝔼 g : G, ((ratRank ((P g).map φ - T' g) : ℕ) : ℝ) := by
      refine Finset.expect_congr rfl fun g _ => ?_
      rw [e1', ratRank_map]
    have e4 : (𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect (fun g => (P g).map φ) a b) : ℕ) : ℝ)) =
        𝔼 a : G, 𝔼 b : G, ((ratRank (addDefect P a b) : ℕ) : ℝ) := by
      refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
      rw [e2, ratRank_map]
    rw [e3, ← e4]
    exact hineq

end D1

end RestrictedKAP.PIT.AppB
