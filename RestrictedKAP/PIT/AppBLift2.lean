module

public import RestrictedKAP.PIT.AppBProduct
public import RestrictedKAP.PIT.AppBSpaceHeight
public import RestrictedKAP.PIT.AppAHard

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppBSteps.Lift2

open RestrictedKAP.PIT RestrictedKAP.PIT.AppBSteps RestrictedKAP.PIT.AppBSteps.Height
  RestrictedKAP.PIT.AppBSteps.Product RestrictedKAP.PIT.AppBSteps.SpaceHeight
  RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Easy

section Const

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem alg_C (x : ZMod p) : algebraMap (PolyRing σ p) (RatFn σ p) (MvPolynomial.C x) =
    algebraMap (ZMod p) (RatFn σ p) x := by
  rw [IsScalarTower.algebraMap_apply (ZMod p) (PolyRing σ p) (RatFn σ p), MvPolynomial.algebraMap_eq]

/-- Matrices with entries in the constant field `F_p` have height `0`. -/
theorem height_const_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p))
    (hM : ∀ i j, ∃ a : ZMod p, M i j = algebraMap (ZMod p) (RatFn σ p) a) : height M ≤ 0 := by
  choose a ha using hM
  have hM' : M = (Matrix.of a).map (algebraMap (ZMod p) (RatFn σ p)) := by
    ext i j; simp [ha]
  refine height_le_of_prop M 0 1 one_ne_zero
    (fun i => MvPolynomial.C (((Matrix.of a).submatrix i.2.1 i.2.2).det)) (fun i => ?_)
    (fun i => ?_)
  · rw [one_mul, minorsList, hM', Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, alg_C]
  · simp

theorem height_neg_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (-M) ≤ height M := by
  have := height_smul_const_proof (σ := σ) (p := p) (-1) (neg_ne_zero.2 one_ne_zero) M
  simpa using this

theorem height_sub_le {r c : ℕ} (M N : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    height (M - N) ≤ height M + height N := by
  rw [sub_eq_add_neg]
  exact (height_add_le_proof _ _).trans (Nat.add_le_add_left (height_neg_le N) _)

theorem height_one_le (n : ℕ) : height (1 : Matrix (Fin n) (Fin n) (RatFn σ p)) ≤ 0 := by
  refine height_const_le _ fun i j => ⟨if i = j then 1 else 0, ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Const


section DetRepl

variable {R : Type*} [CommRing R]

/-- The identity with the rows `γ i` replaced by the rows `ρ' i` of `N`. -/
def replRows {m s k : ℕ} (N : Matrix (Fin m) (Fin s) R) (ρ' : Fin k ↪ Fin m) (γ : Fin k ↪ Fin s) :
    Matrix (Fin s) (Fin s) R :=
  Matrix.of fun j l => if h : ∃ i, γ i = j then N (ρ' h.choose) l else (1 : Matrix (Fin s) (Fin s) R) j l

theorem replRows_apply_γ {m s k : ℕ} (N : Matrix (Fin m) (Fin s) R) (ρ' : Fin k ↪ Fin m)
    (γ : Fin k ↪ Fin s) (i : Fin k) (l : Fin s) : replRows N ρ' γ (γ i) l = N (ρ' i) l := by
  have h : ∃ i', γ i' = γ i := ⟨i, rfl⟩
  simp only [replRows, Matrix.of_apply, dif_pos h]
  have : h.choose = i := γ.injective h.choose_spec
  rw [this]

theorem replRows_apply_not {m s k : ℕ} (N : Matrix (Fin m) (Fin s) R) (ρ' : Fin k ↪ Fin m)
    (γ : Fin k ↪ Fin s) (j : Fin s) (hj : j ∉ Set.range γ) (l : Fin s) :
    replRows N ρ' γ j l = (1 : Matrix (Fin s) (Fin s) R) j l := by
  have h : ¬ ∃ i', γ i' = j := fun ⟨i, hi⟩ => hj ⟨i, hi⟩
  simp only [replRows, Matrix.of_apply, dif_neg h]

theorem det_replRows {m s k : ℕ} (N : Matrix (Fin m) (Fin s) R) (ρ' : Fin k ↪ Fin m)
    (γ : Fin k ↪ Fin s) : (replRows N ρ' γ).det = (N.submatrix ρ' γ).det := by
  classical
  set E := replRows N ρ' γ with hE
  let e : {j // j ∈ Set.range γ} ⊕ {j // j ∉ Set.range γ} ≃ Fin s := Equiv.sumCompl (· ∈ Set.range γ)
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblocks : E.submatrix e e = Matrix.fromBlocks
      (E.submatrix (fun x : {j // j ∈ Set.range γ} => x.1) (fun x : {j // j ∈ Set.range γ} => x.1))
      (E.submatrix (fun x : {j // j ∈ Set.range γ} => x.1) (fun x : {j // j ∉ Set.range γ} => x.1))
      0 1 := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · rfl
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      show E x.1 y.1 = 0
      rw [hE, replRows_apply_not N ρ' γ x.1 x.2]
      have : x.1 ≠ y.1 := fun h => x.2 (h ▸ y.2)
      simp [this]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      show E x.1 y.1 = (1 : Matrix _ _ R) x y
      rw [hE, replRows_apply_not N ρ' γ x.1 x.2]
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  let f : Fin k ≃ {j // j ∈ Set.range γ} := Equiv.ofInjective γ γ.injective
  rw [← Matrix.det_submatrix_equiv_self f]
  congr 1
  ext i i'
  simp only [Matrix.submatrix_apply]
  show E (γ i) (γ i') = N (ρ' i) (γ i')
  rw [hE, replRows_apply_γ]

end DetRepl


section Norm

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- **Height of a normalized basis** (Cramer's rule): if the maximal minors of `Z` are proportional
to a polynomial vector of degrees `≤ D`, and `ρ0` is a pivot, then `Z * (Z_{ρ0})⁻¹` has height
`≤ D`: its minors are ratios of maximal minors of `Z`. -/
theorem height_norm_le {n s : ℕ} (Z : Matrix (Fin n) (Fin s) (RatFn σ p)) (c : RatFn σ p)
    (hc : c ≠ 0) (u : (Fin s ↪ Fin n) → PolyRing σ p)
    (hu : ∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (u ρ) = c * (Z.submatrix ρ id).det)
    (D : ℕ) (hD : ∀ ρ, (u ρ).totalDegree ≤ D)
    (ρ0 : Fin s ↪ Fin n) (h0 : (Z.submatrix ρ0 id).det ≠ 0) :
    height (Z * (Z.submatrix ρ0 id)⁻¹) ≤ D := by
  classical
  set Y := Z.submatrix ρ0 id with hY
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 h0
  set Nm := Z * Y⁻¹ with hNm
  have hu0 : algebraMap (PolyRing σ p) (RatFn σ p) (u ρ0) = c * Y.det := hu ρ0
  have hne : algebraMap (PolyRing σ p) (RatFn σ p) (u ρ0) ≠ 0 := by
    rw [hu0]; exact mul_ne_zero hc h0
  -- the polynomial list
  let fI : ∀ (k : ℕ) (ρ' : Fin k ↪ Fin n) (γ : Fin k ↪ Fin s), Fin s → Fin n :=
    fun k ρ' γ j => if h : ∃ i, γ i = j then ρ' h.choose else ρ0 j
  let w : MinorIdx n s → PolyRing σ p := fun i =>
    if hf : Function.Injective (fI i.1 i.2.1 i.2.2) then u ⟨fI i.1 i.2.1 i.2.2, hf⟩ else 0
  refine height_le_of_prop Nm D _ hne w (fun i => ?_) (fun i => ?_)
  · obtain ⟨k, ρ', γ⟩ := i
    have hkey : replRows Nm ρ' γ * Y = Z.submatrix (fI k ρ' γ) id := by
      ext j l
      by_cases hj : ∃ i, γ i = j
      · obtain ⟨i, rfl⟩ := hj
        have h1 : fI k ρ' γ (γ i) = ρ' i := by
          have h : ∃ i', γ i' = γ i := ⟨i, rfl⟩
          simp only [fI, dif_pos h]
          rw [γ.injective h.choose_spec]
        simp only [Matrix.submatrix_apply, id, h1]
        rw [Matrix.mul_apply]
        simp_rw [replRows_apply_γ]
        rw [← Matrix.mul_apply, hNm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hYu, Matrix.mul_one]
      · have hj' : j ∉ Set.range γ := fun ⟨i, hi⟩ => hj ⟨i, hi⟩
        have h1 : fI k ρ' γ j = ρ0 j := by simp only [fI, dif_neg hj]
        simp only [Matrix.submatrix_apply, id, h1]
        rw [Matrix.mul_apply]
        simp_rw [replRows_apply_not Nm ρ' γ j hj']
        rw [← Matrix.mul_apply, Matrix.one_mul]
        rfl
    have hdet : (Z.submatrix (fI k ρ' γ) id).det = (Nm.submatrix ρ' γ).det * Y.det := by
      rw [← hkey, Matrix.det_mul, det_replRows]
    have hw : algebraMap (PolyRing σ p) (RatFn σ p) (w ⟨k, ρ', γ⟩) =
        c * (Z.submatrix (fI k ρ' γ) id).det := by
      by_cases hf : Function.Injective (fI k ρ' γ)
      · simp only [w, dif_pos hf]
        exact hu ⟨fI k ρ' γ, hf⟩
      · simp only [w, dif_neg hf, map_zero]
        have : ∃ a b, a ≠ b ∧ fI k ρ' γ a = fI k ρ' γ b := by
          simp only [Function.Injective, not_forall] at hf
          obtain ⟨a, b, hab, hne⟩ := hf
          exact ⟨a, b, hne, hab⟩
        obtain ⟨a, b, hne, hab⟩ := this
        rw [Matrix.det_zero_of_row_eq hne (by ext l; simp [hab]), mul_zero]
    rw [hw, hdet, minorsList, hu0]
    ring
  · obtain ⟨k, ρ', γ⟩ := i
    by_cases hf : Function.Injective (fI k ρ' γ)
    · simp only [w, dif_pos hf]; exact hD _
    · simp only [w, dif_neg hf]; simp

end Norm


section SelAlg

variable {K : Type*} [Field K]

/-- Selection matrix over an arbitrary field. -/
def selK {n s : ℕ} (ρ : Fin s → Fin n) : Matrix (Fin s) (Fin n) K :=
  Matrix.of fun i j => if ρ i = j then 1 else 0

theorem selK_mul {n s c : ℕ} (ρ : Fin s → Fin n) (M : Matrix (Fin n) (Fin c) K) :
    selK ρ * M = M.submatrix ρ id := by
  ext i j
  simp [selK, Matrix.mul_apply]

theorem mul_selK_T {n s r : ℕ} (ρ : Fin s → Fin n) (M : Matrix (Fin r) (Fin n) K) :
    M * (selK ρ).transpose = M.submatrix id ρ := by
  ext i j
  simp [selK, Matrix.mul_apply]

theorem selK_mul_selK_T {n s t : ℕ} (ρ : Fin s → Fin n) (τ : Fin t → Fin n) :
    selK ρ * (selK τ : Matrix (Fin t) (Fin n) K).transpose =
      Matrix.of fun i j => if ρ i = τ j then (1 : K) else 0 := by
  rw [selK_mul]
  ext i j
  simp [selK, Matrix.transpose_apply, eq_comm]

theorem selK_mulVec {n s : ℕ} (ρ : Fin s → Fin n) (v : Fin n → K) (i : Fin s) :
    (selK ρ).mulVec v i = v (ρ i) := by
  simp [selK, Matrix.mulVec, dotProduct]

theorem height_selK_le {σ : Type} {p : ℕ} [Fact p.Prime] {n s : ℕ} (ρ : Fin s → Fin n) :
    height (selK ρ : Matrix (Fin s) (Fin n) (RatFn σ p)) ≤ 0 := by
  refine height_const_le _ fun i j => ⟨if ρ i = j then 1 else 0, ?_⟩
  by_cases h : ρ i = j <;> simp [selK, h]

theorem height_selK_T_le {σ : Type} {p : ℕ} [Fact p.Prime] {n s : ℕ} (ρ : Fin s → Fin n) :
    height (selK ρ : Matrix (Fin s) (Fin n) (RatFn σ p)).transpose ≤ 0 := by
  rw [height_transpose_proof]; exact height_selK_le ρ

end SelAlg

section Spans

variable {K : Type*} [Field K]

theorem exists_col_subset {n a : ℕ} (M : Matrix (Fin n) (Fin a) K) :
    ∃ (s : ℕ) (σ : Fin s ↪ Fin a), LinearIndependent K (cols (M.submatrix id σ)) ∧
      ∀ g : Fin a → K, ∃ h : Fin s → K, M.mulVec g = (M.submatrix id σ).mulVec h := by
  obtain ⟨κ, a', hinj, hsp, hli⟩ := exists_linearIndependent' K (cols M)
  haveI : Finite κ := Finite.of_injective a' hinj
  let e : Fin (Nat.card κ) ≃ κ := (Finite.equivFin κ).symm
  let σ : Fin (Nat.card κ) ↪ Fin a := ⟨a' ∘ e, hinj.comp e.injective⟩
  have hcols : cols (M.submatrix id σ) = cols M ∘ σ := by
    funext j i; rfl
  have hrange : Set.range (cols M ∘ σ) = Set.range (cols M ∘ a') := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by simp [σ]⟩
  have hbasis : IsBasis (M.submatrix id σ) (Submodule.span K (Set.range (cols M))) := by
    refine ⟨?_, ?_⟩
    · rw [hcols]
      have : LinearIndependent K (cols M ∘ a' ∘ e) := hli.comp e e.injective
      exact this
    · rw [hcols, hrange, hsp]
  refine ⟨_, σ, hbasis.1, fun g => ?_⟩
  have : M.mulVec g ∈ Submodule.span K (Set.range (cols M)) := mulVec_mem_span M g
  exact (exists_mulVec_of_mem hbasis this).imp fun h hh => hh.symm

end Spans


section NormBasis

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- A normalized basis matrix `N` of `X` (`N_{ρ0} = 1`) of height `≤ H(X)`. -/
theorem exists_norm_basis {n : ℕ} (X : Submodule (RatFn σ p) (Fin n → RatFn σ p)) :
    ∃ (s : ℕ) (N : Matrix (Fin n) (Fin s) (RatFn σ p)) (ρ0 : Fin s ↪ Fin n),
      N.submatrix ρ0 id = 1 ∧ (∀ g, N.mulVec g ∈ X) ∧
      (∀ x ∈ X, ∃ g, N.mulVec g = x) ∧ height N ≤ spaceHeight X := by
  obtain ⟨s, A, c, u, hA, hc, hu, hdeg⟩ := exists_basis_data X
  obtain ⟨ρ0, h0⟩ := exists_pivot_rows A hA.1
  set Y := A.submatrix ρ0 id with hY
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 h0
  refine ⟨s, A * Y⁻¹, ρ0, ?_, fun g => ?_, fun x hx => ?_,
    height_norm_le A c hc u hu _ hdeg ρ0 h0⟩
  · rw [← selK_mul, ← Matrix.mul_assoc, selK_mul, ← hY]
    exact Matrix.mul_nonsing_inv _ hYu
  · rw [← Matrix.mulVec_mulVec]; exact mulVec_mem hA _
  · obtain ⟨g, rfl⟩ := exists_mulVec_of_mem hA hx
    refine ⟨Y.mulVec g, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hYu, Matrix.mul_one]

theorem exists_plucker_of_mul {r m s : ℕ} (X : Matrix (Fin r) (Fin m) (RatFn σ p))
    (Y : Matrix (Fin m) (Fin s) (RatFn σ p)) :
    ∃ (c : RatFn σ p) (u : (Fin s ↪ Fin r) → PolyRing σ p), c ≠ 0 ∧
      (∀ ρ, algebraMap (PolyRing σ p) (RatFn σ p) (u ρ) = c * ((X * Y).submatrix ρ id).det) ∧
      ∀ ρ, (u ρ).totalDegree ≤ height X + height Y := by
  obtain ⟨t, ht, hq⟩ := exists_bound (X * Y)
  choose q hq1 hq2 using hq
  let i : (Fin s ↪ Fin r) → MinorIdx r s := fun ρ =>
    ⟨⟨s, by omega⟩, (ρ, Function.Embedding.refl _)⟩
  refine ⟨t, fun ρ => q (i ρ), ht, fun ρ => ?_, fun ρ => (hq1 _).trans (height_mul_le X Y)⟩
  rw [hq2]
  rfl

end NormBasis


section Retraction

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- A retraction onto `A` killing `B` (modulo `A ∩ B`), with controlled height:
`H(Q) ≤ H(A) + 2 H(B)`. -/
theorem exists_retraction_h {n : ℕ} (A B : Submodule (RatFn σ p) (Fin n → RatFn σ p)) :
    ∃ Q : Matrix (Fin n) (Fin n) (RatFn σ p), (∀ v, Q.mulVec v ∈ A) ∧
      (∀ b ∈ B, Q.mulVec b = 0) ∧ (∀ a ∈ A, a - Q.mulVec a ∈ B) ∧
      height Q ≤ spaceHeight A + 2 * spaceHeight B := by
  classical
  obtain ⟨a, NA, ρA, hNAρ, hNA1, hNA2, hHA⟩ := exists_norm_basis A
  obtain ⟨m, NB, ρB, hNBρ, hNB1, hNB2, hHB⟩ := exists_norm_basis B
  set Pi : Matrix (Fin n) (Fin n) (RatFn σ p) := 1 - NB * selK ρB with hPi
  have hPiv : ∀ v, Pi.mulVec v = v - NB.mulVec (fun i => v (ρB i)) := by
    intro v
    rw [hPi, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    congr 2
    funext i; exact selK_mulVec _ _ _
  have hPiB : ∀ b ∈ B, Pi.mulVec b = 0 := by
    intro b hb
    obtain ⟨g, rfl⟩ := hNB2 b hb
    rw [hPiv]
    have : (fun i => (NB.mulVec g) (ρB i)) = g := by
      have h2 : (NB.submatrix ρB id).mulVec g = g := by rw [hNBρ, Matrix.one_mulVec]
      exact h2
    rw [this, sub_self]
  have hPiker : ∀ v, Pi.mulVec v = 0 → v ∈ B := by
    intro v hv
    rw [hPiv, sub_eq_zero] at hv
    rw [hv]; exact hNB1 _
  -- heights of the pieces
  have hHPi : height Pi ≤ spaceHeight B := by
    refine (height_sub_le _ _).trans ?_
    have h1 := height_mul_le NB (selK ρB : Matrix (Fin m) (Fin n) (RatFn σ p))
    have h2 := height_selK_le (σ := σ) (p := p) ρB
    have h3 := height_one_le (σ := σ) (p := p) n
    omega
  obtain ⟨s', σ', hli, hspan⟩ := exists_col_subset (Pi * NA)
  set M1 := (Pi * NA).submatrix id σ' with hM1
  obtain ⟨ρ', hρ'⟩ := exists_pivot_rows M1 hli
  set G := M1.submatrix ρ' id with hG
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hρ'
  set N1 := NA * (selK σ').transpose with hN1
  set Phi := selK ρ' * Pi with hPhi
  have hPiN1 : Pi * N1 = M1 := by
    rw [hN1, ← Matrix.mul_assoc, hM1, mul_selK_T]
  have hPhiN1 : Phi * N1 = G := by
    rw [hPhi, Matrix.mul_assoc, hPiN1, selK_mul]
  have hHN1 : height N1 ≤ spaceHeight A := by
    have h1 : height N1 ≤ height NA + height (selK σ' : Matrix (Fin s') (Fin a) (RatFn σ p)).transpose :=
      height_mul_le _ _
    have h2 := height_selK_T_le (σ := σ) (p := p) σ'
    omega
  have hHPhi : height Phi ≤ spaceHeight B := by
    have h1 : height Phi ≤ height (selK ρ' : Matrix (Fin s') (Fin n) (RatFn σ p)) + height Pi :=
      height_mul_le _ _
    have h2 := height_selK_le (σ := σ) (p := p) ρ'
    omega
  -- the stacked matrix
  set L1 : Matrix (Fin (n + s')) (Fin n) (RatFn σ p) := (selK (Fin.castAdd s')).transpose with hL1
  set L2 : Matrix (Fin (n + s')) (Fin s') (RatFn σ p) := (selK (Fin.natAdd n)).transpose with hL2
  let X : Matrix (Fin (n + s')) (Fin n) (RatFn σ p) := L1 + L2 * Phi
  have hHX : height X ≤ spaceHeight B := by
    have h1 : height X ≤ height L1 + height (L2 * Phi) := height_add_le_proof _ _
    have h2 : height (L2 * Phi) ≤ height L2 + height Phi := height_mul_le _ _
    have h3 : height L1 ≤ 0 := height_selK_T_le (σ := σ) (p := p) (Fin.castAdd s' : Fin n → Fin (n + s'))
    have h4 : height L2 ≤ 0 := height_selK_T_le (σ := σ) (p := p) (Fin.natAdd n : Fin s' → Fin (n + s'))
    omega
  let ρbot : Fin s' ↪ Fin (n + s') := ⟨Fin.natAdd n, fun a b h => by simpa using h⟩
  obtain ⟨c, u, hc, hu, hd⟩ := exists_plucker_of_mul X N1
  have hkey : ∀ {u w : ℕ} (ρ : Fin u → Fin (n + s')) (τ : Fin w → Fin (n + s')),
      (selK ρ : Matrix (Fin u) (Fin (n + s')) (RatFn σ p)) *
      (selK τ : Matrix (Fin w) (Fin (n + s')) (RatFn σ p)).transpose =
      Matrix.of fun i j => if ρ i = τ j then (1 : RatFn σ p) else 0 := fun ρ τ =>
    selK_mul_selK_T ρ τ
  have hb1 : (selK (Fin.natAdd n : Fin s' → Fin (n + s')) : Matrix (Fin s') (Fin (n + s')) (RatFn σ p)) *
      L1 = 0 := by
    rw [hL1, hkey]; ext i j
    have : Fin.natAdd n i ≠ Fin.castAdd s' j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [this]
  have hb2 : (selK (Fin.natAdd n : Fin s' → Fin (n + s')) : Matrix (Fin s') (Fin (n + s')) (RatFn σ p)) *
      L2 = 1 := by
    rw [hL2, hkey]; ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  have ht1 : (selK (Fin.castAdd s' : Fin n → Fin (n + s')) : Matrix (Fin n) (Fin (n + s')) (RatFn σ p)) *
      L1 = 1 := by
    rw [hL1, hkey]; ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  have ht2 : (selK (Fin.castAdd s' : Fin n → Fin (n + s')) : Matrix (Fin n) (Fin (n + s')) (RatFn σ p)) *
      L2 = 0 := by
    rw [hL2, hkey]; ext i j
    have : Fin.castAdd s' i ≠ Fin.natAdd n j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [this]
  have hsB : (selK (Fin.natAdd n : Fin s' → Fin (n + s')) : Matrix (Fin s') (Fin (n + s')) (RatFn σ p)) *
      X = Phi := by
    show _ * (L1 + L2 * Phi) = _
    rw [Matrix.mul_add, hb1, ← Matrix.mul_assoc, hb2, zero_add, Matrix.one_mul]
  have hsT : (selK (Fin.castAdd s' : Fin n → Fin (n + s')) : Matrix (Fin n) (Fin (n + s')) (RatFn σ p)) *
      X = 1 := by
    show _ * (L1 + L2 * Phi) = _
    rw [Matrix.mul_add, ht1, ← Matrix.mul_assoc, ht2, Matrix.zero_mul, add_zero]
  have hbot : (X * N1).submatrix ρbot id = G := by
    show (X * N1).submatrix (Fin.natAdd n) id = G
    rw [← selK_mul, ← Matrix.mul_assoc, hsB, hPhiN1]
  have htop : (selK (Fin.castAdd s' : Fin n → Fin (n + s')) : Matrix (Fin n) (Fin (n + s')) (RatFn σ p)) *
      (X * N1) = N1 := by
    rw [← Matrix.mul_assoc, hsT, Matrix.one_mul]
  have hnorm := height_norm_le (X * N1) c hc u hu _ hd ρbot (by rw [hbot]; exact hρ')
  rw [hbot] at hnorm
  have hN1G : N1 * G⁻¹ = selK (Fin.castAdd s' : Fin n → Fin (n + s')) * ((X * N1) * G⁻¹) := by
    rw [← Matrix.mul_assoc, htop]
  have hHN1G : height (N1 * G⁻¹) ≤ spaceHeight A + spaceHeight B := by
    rw [hN1G]
    have h1 : height (selK (Fin.castAdd s' : Fin n → Fin (n + s')) * ((X * N1) * G⁻¹)) ≤
        height (selK (Fin.castAdd s' : Fin n → Fin (n + s')) : Matrix (Fin n) (Fin (n + s')) (RatFn σ p)) +
          height ((X * N1) * G⁻¹) := height_mul_le _ _
    have h2 := height_selK_le (σ := σ) (p := p) (Fin.castAdd s' : Fin n → Fin (n + s'))
    omega
  have hmv : ∀ v, (N1 * G⁻¹ * Phi).mulVec v = N1.mulVec (G⁻¹.mulVec (Phi.mulVec v)) := by
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hN1mem : ∀ w, N1.mulVec w ∈ A := by
    intro w
    rw [hN1, ← Matrix.mulVec_mulVec]; exact hNA1 _
  refine ⟨N1 * G⁻¹ * Phi, fun v => ?_, fun b hb => ?_, fun a' ha => ?_, ?_⟩
  · rw [hmv]; exact hN1mem _
  · have : Phi.mulVec b = 0 := by
      rw [hPhi, ← Matrix.mulVec_mulVec, hPiB b hb, Matrix.mulVec_zero]
    rw [hmv, this, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · obtain ⟨g, rfl⟩ := hNA2 a' ha
    obtain ⟨h, hh⟩ := hspan g
    have e1 : Pi.mulVec (NA.mulVec g) = M1.mulVec h := by
      rw [Matrix.mulVec_mulVec]; exact hh
    have e2 : Phi.mulVec (NA.mulVec g) = G.mulVec h := by
      rw [hPhi, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_mulVec, selK_mul]
    have e3 : (N1 * G⁻¹ * Phi).mulVec (NA.mulVec g) = N1.mulVec h := by
      have e4 : G⁻¹.mulVec (G.mulVec h) = h := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec]
      rw [hmv, e2, e4]
    rw [e3]
    apply hPiker
    rw [Matrix.mulVec_sub, e1, Matrix.mulVec_mulVec, hPiN1, sub_self]
  · have h1 : height (N1 * G⁻¹ * Phi) ≤ height (N1 * G⁻¹) + height Phi := height_mul_le _ _
    omega

end Retraction


section LiftPt

variable {k : Type} [Field k] {n : ℕ}

theorem lift_of_ret (A B C : Submodule k (Fin n → k)) (K q1 q2 : Matrix (Fin n) (Fin n) k)
    (h1a : ∀ v, q1.mulVec v ∈ A) (h1b : ∀ b ∈ B, q1.mulVec b = 0)
    (h1c : ∀ a ∈ A, a - q1.mulVec a ∈ B)
    (h2a : ∀ v, q2.mulVec v ∈ A) (h2b : ∀ c ∈ C, q2.mulVec c = 0)
    (h2c : ∀ a ∈ A, a - q2.mulVec a ∈ C) :
    InTensor A (q1 * K * q2.transpose) ∧
      projRank B C (K - q1 * K * q2.transpose) ≤ projRank (A ⊔ B) C K + projRank B (A ⊔ C) K := by
  set Q1 : (Fin n → k) →ₗ[k] (Fin n → k) := q1.mulVecLin with hQ1
  have m1 : ∀ v, q1.mulVec v = Q1 v := fun v => rfl
  have m2 : ∀ v, q2.mulVec v = q2.mulVecLin v := fun v => rfl
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact h1a _
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact h2a _
  · set T1 := (perp C).map (B.mkQ ∘ₗ ((LinearMap.id - Q1) ∘ₗ K.mulVecLin)) with hT1
    set T2 := (perp (A ⊔ C)).map (B.mkQ ∘ₗ (Q1 ∘ₗ K.mulVecLin)) with hT2
    have hle : (perp C).map (B.mkQ ∘ₗ (K - q1 * K * q2.transpose).mulVecLin) ≤ T1 ⊔ T2 := by
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _,
        ⟨x - q2.transpose.mulVec x, ?_, rfl⟩, ?_⟩
      · rw [perp_sup]
        have hx' := mem_perp.1 hx
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_sub]
          exact hx' _ (h2c y hy)
        · rw [sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_sub,
            h2b y hy, sub_zero]
          exact hx' _ hy
      · simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [← map_add]
        congr 1
        simp only [ Function.comp_apply, Matrix.mulVecLin_apply,
          LinearMap.sub_apply, LinearMap.id_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, m1,
          Matrix.mulVec_sub, map_sub]
        abel
    have f1 : Module.finrank k T1 ≤ projRank (A ⊔ B) C K := by
      rw [projRank_eq]
      refine finrank_map_le_of_ker _ _ _ ?_
      intro v hv
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Matrix.mulVecLin_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hv ⊢
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv
      rw [← hab, map_add, show Q1 b = 0 from h1b b hb]
      have := B.add_mem (h1c a ha) hb
      convert this using 1
      abel
    have f2 : Module.finrank k T2 ≤ projRank B (A ⊔ C) K := by
      rw [projRank_eq]
      refine finrank_map_le_of_ker _ _ _ ?_
      intro v hv
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Matrix.mulVecLin_apply] at hv ⊢
      rw [show Q1 (K.mulVec v) = 0 from h1b _ hv]; exact B.zero_mem
    rw [projRank_eq]
    calc _ ≤ Module.finrank k ↥(T1 ⊔ T2) := Submodule.finrank_mono hle
      _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add f1 f2

end LiftPt


section Step3

theorem step3_h_proof (d : ℕ) :
    ∀ C₂ Ch : ℝ, 0 < C₂ → 0 < Ch → ∃ C₃ C₃h : ℝ, 0 < C₃ ∧ 0 < C₃h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            CutEst (rP P) U (C₂ * lam * meanTri (rP P)) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∃ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) ∧
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) ∧
              (𝔼 a : G, 𝔼 b : G, (height (J a b) : ℝ)) ≤ C₃h * lam⁻¹ * meanTri (rP P) := by
  intro C₂ Ch hC₂ hCh
  refine ⟨2 * C₂, 6 * Ch + d, by positivity, by positivity, ?_⟩
  intro p _ hp nn G _ _ n P hB hs ho lam hl0 hl1 U hcut hUh
  have hK : ∀ a b, tri (rP P) a b = ratMat (P a + P b + P (-a - b)) := by
    intro a b; simp [tri, rP, ratMat_add]
  have hKbm : ∀ a b, ∀ i j, IsBlockMultilinear ((P a + P b + P (-a - b)) i j) := fun a b =>
    ((hB a).add (hB b)).add (hB (-a - b))
  have hex : ∀ a b : G, ∃ q1 q2 : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
      (∀ v, q1.mulVec v ∈ U a) ∧ (∀ x ∈ U b, q1.mulVec x = 0) ∧
      (∀ x ∈ U a, x - q1.mulVec x ∈ U b) ∧
      (∀ v, q2.mulVec v ∈ U a) ∧ (∀ x ∈ U (-a - b), q2.mulVec x = 0) ∧
      (∀ x ∈ U a, x - q2.mulVec x ∈ U (-a - b)) ∧
      height q1 ≤ spaceHeight (U a) + 2 * spaceHeight (U b) ∧
      height q2 ≤ spaceHeight (U a) + 2 * spaceHeight (U (-a - b)) := by
    intro a b
    obtain ⟨q1, a1, a2, a3, a4⟩ := exists_retraction_h (U a) (U b)
    obtain ⟨q2, b1, b2, b3, b4⟩ := exists_retraction_h (U a) (U (-a - b))
    exact ⟨q1, q2, a1, a2, a3, b1, b2, b3, a4, b4⟩
  choose q1 q2 h1a h1b h1c h2a h2b h2c hh1 hh2 using hex
  have hl := fun a b => lift_of_ret (U a) (U b) (U (-a - b)) (tri (rP P) a b) (q1 a b) (q2 a b)
    (h1a a b) (h1b a b) (h1c a b) (h2a a b) (h2b a b) (h2c a b)
  refine ⟨fun a b => q1 a b * tri (rP P) a b * (q2 a b).transpose, fun a b => (hl a b).1, ?_, ?_⟩
  · obtain ⟨-, -, h3, -, -, h6⟩ := hcut
    unfold LiftEst
    calc (𝔼 a : G, 𝔼 b : G, (projRank (U b) (U (-a - b)) (tri (rP P) a b -
            q1 a b * tri (rP P) a b * (q2 a b).transpose) : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, ((projRank (U a ⊔ U b) (U (-a - b)) (tri (rP P) a b) : ℝ) +
          (projRank (U b) (U a ⊔ U (-a - b)) (tri (rP P) a b) : ℝ)) :=
          expect2_le (fun a b => by exact_mod_cast (hl a b).2)
      _ = _ := expect2_add _ _
      _ ≤ C₂ * lam * meanTri (rP P) + C₂ * lam * meanTri (rP P) := add_le_add h6 h3
      _ = 2 * C₂ * lam * meanTri (rP P) := by ring
  · have hpt : ∀ a b, (height (q1 a b * tri (rP P) a b * (q2 a b).transpose) : ℝ) ≤
        2 * (spaceHeight (U a) : ℝ) + 2 * (spaceHeight (U b) : ℝ) +
          2 * (spaceHeight (U (-a - b)) : ℝ) + (d : ℝ) * ((tri (rP P) a b).rank : ℝ) := by
      intro a b
      have e1 := height_mul_le (q1 a b * tri (rP P) a b) (q2 a b).transpose
      have e2 := height_mul_le (q1 a b) (tri (rP P) a b)
      have e3 := height_transpose_proof (q2 a b)
      have e4 : height (tri (rP P) a b) ≤ d * (tri (rP P) a b).rank := by
        rw [hK a b]
        exact height_poly_le_proof _ (hKbm a b)
      have e5 := hh1 a b
      have e6 := hh2 a b
      have : height (q1 a b * tri (rP P) a b * (q2 a b).transpose) ≤
          2 * spaceHeight (U a) + 2 * spaceHeight (U b) + 2 * spaceHeight (U (-a - b)) +
            d * (tri (rP P) a b).rank := by omega
      exact_mod_cast this
    have hE1 : (𝔼 a : G, 𝔼 _b : G, (spaceHeight (U a) : ℝ)) = 𝔼 h : G, (spaceHeight (U h) : ℝ) := by
      simp [Finset.expect_const Finset.univ_nonempty]
    have hE2 : (𝔼 a : G, 𝔼 b : G, (spaceHeight (U b) : ℝ)) = 𝔼 h : G, (spaceHeight (U h) : ℝ) :=
      (expect2_equiv (Equiv.prodComm G G) (fun x _ => (spaceHeight (U x) : ℝ))).trans hE1
    have hE3 : (𝔼 a : G, 𝔼 b : G, (spaceHeight (U (-a - b)) : ℝ)) =
        𝔼 h : G, (spaceHeight (U h) : ℝ) := by
      have := expect2_equiv eC (fun x _ => (spaceHeight (U x) : ℝ))
      exact this.trans hE1
    have hr : 0 ≤ meanTri (rP P) := Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ =>
      Nat.cast_nonneg _
    have hli : 1 ≤ lam⁻¹ := by rw [le_inv_comm₀ one_pos hl0]; simpa using hl1.le
    calc (𝔼 a : G, 𝔼 b : G, (height (q1 a b * tri (rP P) a b * (q2 a b).transpose) : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (2 * (spaceHeight (U a) : ℝ) + 2 * (spaceHeight (U b) : ℝ) +
          2 * (spaceHeight (U (-a - b)) : ℝ) + (d : ℝ) * ((tri (rP P) a b).rank : ℝ)) :=
          expect2_le hpt
      _ = 2 * (𝔼 h : G, (spaceHeight (U h) : ℝ)) + 2 * (𝔼 h : G, (spaceHeight (U h) : ℝ)) +
          2 * (𝔼 h : G, (spaceHeight (U h) : ℝ)) + (d : ℝ) * meanTri (rP P) := by
          simp only [Finset.expect_add_distrib, ← Finset.mul_expect]
          rw [hE1, hE2, hE3]
          rfl
      _ ≤ (6 * Ch + d) * lam⁻¹ * meanTri (rP P) := by
          have : (d : ℝ) * meanTri (rP P) ≤ (d : ℝ) * (lam⁻¹ * meanTri (rP P)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
          nlinarith


end Step3


section Proj

theorem rank_sEs_le {k : Type} [Field k] {n : ℕ} (D : Submodule k (Fin n → k))
    (S : Matrix (Fin n) (Fin n) k) (hz : ∀ d ∈ D, S.mulVec d = 0) (E : Matrix (Fin n) (Fin n) k) :
    (S * E * S.transpose).rank ≤ projRank D D E := by
  set σ' : ((Fin n → k) ⧸ D) →ₗ[k] (Fin n → k) :=
    D.liftQ S.mulVecLin (fun d hd => by simpa using hz d hd) with hσ'
  have hσ : ∀ v, σ' (D.mkQ v) = S.mulVec v := fun v => by simp [σ']
  rw [← Matrix.finrank_range_mulVecLin, projRank_eq]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_map_le σ' ((perp D).map (D.mkQ ∘ₗ E.mulVecLin)))
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ⟨S.transpose.mulVec x, ?_, rfl⟩, ?_⟩
  · show _ ∈ perp D
    refine mem_perp.2 (fun d hd => ?_)
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hz d hd, dotProduct_zero]
  · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    rw [hσ]

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem exists_proj_h {n : ℕ} (D : Submodule (RatFn σ p) (Fin n → RatFn σ p)) :
    ∃ S : Matrix (Fin n) (Fin n) (RatFn σ p), (∀ v, v - S.mulVec v ∈ D) ∧
      (∀ d ∈ D, S.mulVec d = 0) ∧ height S ≤ spaceHeight D ∧ height (1 - S) ≤ spaceHeight D ∧
      (∀ E, (S * E * S.transpose).rank ≤ projRank D D E) := by
  obtain ⟨m, N, ρ, hNρ, hN1, hN2, hH⟩ := exists_norm_basis D
  have hkill : ∀ d ∈ D, (1 - N * selK ρ : Matrix (Fin n) (Fin n) (RatFn σ p)).mulVec d = 0 := by
    intro d hd
    obtain ⟨g, rfl⟩ := hN2 d hd
    have h2 : (N.submatrix ρ id).mulVec g = g := by rw [hNρ, Matrix.one_mulVec]
    have : (selK ρ).mulVec (N.mulVec g) = g := by
      funext i; rw [selK_mulVec]; exact congrFun h2 i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, this, sub_self]
  refine ⟨(1 - N * selK ρ : Matrix (Fin n) (Fin n) (RatFn σ p)), ?_, hkill, ?_, ?_,
    fun E => rank_sEs_le D _ hkill E⟩
  · intro v
    have : v - (1 - N * selK ρ : Matrix (Fin n) (Fin n) (RatFn σ p)).mulVec v =
        N.mulVec (fun i => v (ρ i)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      have : (selK ρ).mulVec v = fun i => v (ρ i) := by funext i; exact selK_mulVec _ _ _
      rw [this]; abel
    rw [this]; exact hN1 _
  · have h1 : height (1 - N * selK ρ : Matrix (Fin n) (Fin n) (RatFn σ p)) ≤
        height (1 : Matrix (Fin n) (Fin n) (RatFn σ p)) + height (N * selK ρ) := height_sub_le _ _
    have h2 := height_mul_le N (selK ρ : Matrix (Fin m) (Fin n) (RatFn σ p))
    have h3 := height_selK_le (σ := σ) (p := p) ρ
    have h4 := height_one_le (σ := σ) (p := p) n
    omega
  · rw [sub_sub_cancel]
    have h2 := height_mul_le N (selK ρ : Matrix (Fin m) (Fin n) (RatFn σ p))
    have h3 := height_selK_le (σ := σ) (p := p) ρ
    omega

end Proj


section Choice

theorem exists_le_expect' {G : Type} [Fintype G] [Nonempty G] (φ : G → ℝ) :
    ∃ t, φ t ≤ 𝔼 s : G, φ s := by
  by_contra h
  push_neg at h
  have := Finset.expect_lt_expect (s := (Finset.univ : Finset G))
    (f := fun _ => 𝔼 s : G, φ s) (g := φ) (fun t _ => (h t).le)
    ⟨Classical.arbitrary G, Finset.mem_univ _, h _⟩
  rw [Finset.expect_const Finset.univ_nonempty] at this
  exact lt_irrefl _ this

theorem zero_of_expect_le {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) (hf : ∀ t, 0 ≤ f t)
    (h : 𝔼 t : G, f t ≤ 0) (t : G) : f t = 0 := by
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hf t) (Ne.symm hne)
  have := Finset.expect_pos' (s := (Finset.univ : Finset G)) (f := f) (fun i _ => hf i)
    ⟨t, Finset.mem_univ _, hpos⟩
  linarith

theorem exists_two_small {G : Type} [Fintype G] [Nonempty G] (f g : G → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfX : 𝔼 t : G, f t ≤ X) (hgY : 𝔼 t : G, g t ≤ Y) :
    ∃ t0, f t0 ≤ 2 * X ∧ g t0 ≤ 2 * Y := by
  rcases hX.eq_or_lt with hX0 | hXp
  · subst hX0
    obtain ⟨t, ht⟩ := exists_le_expect' g
    exact ⟨t, by rw [zero_of_expect_le f hf hfX t]; norm_num, by linarith⟩
  rcases hY.eq_or_lt with hY0 | hYp
  · subst hY0
    obtain ⟨t, ht⟩ := exists_le_expect' f
    exact ⟨t, by linarith, by rw [zero_of_expect_le g hg hgY t]; norm_num⟩
  obtain ⟨t, ht⟩ := exists_le_expect' (fun t => f t / X + g t / Y)
  refine ⟨t, ?_, ?_⟩
  · have e : (𝔼 s : G, (f s / X + g s / Y)) ≤ 2 := by
      rw [Finset.expect_add_distrib, ← Finset.expect_div, ← Finset.expect_div]
      have h1 : (𝔼 s : G, f s) / X ≤ 1 := by rw [div_le_one hXp]; exact hfX
      have h2 : (𝔼 s : G, g s) / Y ≤ 1 := by rw [div_le_one hYp]; exact hgY
      linarith
    have h3 : 0 ≤ g t / Y := div_nonneg (hg t) hY
    have : f t / X ≤ 2 := by linarith
    rw [div_le_iff₀ hXp] at this
    linarith
  · have e : (𝔼 s : G, (f s / X + g s / Y)) ≤ 2 := by
      rw [Finset.expect_add_distrib, ← Finset.expect_div, ← Finset.expect_div]
      have h1 : (𝔼 s : G, f s) / X ≤ 1 := by rw [div_le_one hXp]; exact hfX
      have h2 : (𝔼 s : G, g s) / Y ≤ 1 := by rw [div_le_one hYp]; exact hgY
      linarith
    have h3 : 0 ≤ f t / X := div_nonneg (hf t) hX
    have : g t / Y ≤ 2 := by linarith
    rw [div_le_iff₀ hYp] at this
    linarith

end Choice


section Step4b

theorem step4b_h_proof (d : ℕ) :
    ∀ C₁ C₃ C₄ Ch C₃h C₄h : ℝ, 0 < C₁ → 0 < C₃ → 0 < C₄ → 0 < Ch → 0 < C₃h → 0 < C₄h →
      ∃ C₅ C₆ C₅h : ℝ, 0 < C₅ ∧ 0 < C₆ ∧ 0 < C₅h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
              C₁ * lam⁻¹ * meanTri (rP P) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∀ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) →
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) →
              (𝔼 a : G, 𝔼 b : G, (height (J a b) : ℝ)) ≤ C₃h * lam⁻¹ * meanTri (rP P) →
            ∀ D : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤
                C₄ * (lam ^ 3)⁻¹ * meanTri (rP P) →
              (𝔼 a : G, 𝔼 b : G,
                (Module.finrank (RatFn (BlockVars nn) p) (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                  Submodule (RatFn (BlockVars nn) p) ((Fin n → RatFn (BlockVars nn) p) ⧸ D))) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) →
              (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) →
              (spaceHeight D : ℝ) ≤ C₄h * (lam ^ 3)⁻¹ * meanTri (rP P) →
            ∃ F : G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (𝔼 h : G, ((rP P h - F h).rank : ℝ)) ≤ C₅ * (lam ^ 3)⁻¹ * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤ C₆ * lam * meanTri (rP P) ∧
              (𝔼 h : G, (height (rP P h - F h) : ℝ)) ≤ C₅h * (lam ^ 3)⁻¹ * meanTri (rP P) := by
  intro C₁ C₃ C₄ Ch C₃h C₄h h1 h3 h4 hCh h3h h4h
  refine ⟨2 * C₄ + C₁, 2 * (4 * C₃ + 7 * C₄), 5 * C₄h + 2 * d * C₄ + 2 * C₃h,
    by positivity, by positivity, by positivity, ?_⟩
  intro p _ hp nn G _ _ n P hB hs ho lam hl0 hl1 U hdim hUh J hJ hlift hJh D hD hI hΔ hDh
  obtain ⟨S, hS1, hS2, hSH, hS1H, hS3⟩ := exists_proj_h D
  have hr : 0 ≤ meanTri (rP P) :=
    Finset.expect_nonneg (fun a _ => Finset.expect_nonneg (fun b _ => Nat.cast_nonneg _))
  have havg := avg_bound (rP P) U J hJ D _ _ hlift hI hΔ
  set f : G → ℝ := fun t => 𝔼 a : G, 𝔼 b : G, (projRank D D (Et (rP P) J a b t) : ℝ) with hf
  set g : G → ℝ := fun t => 𝔼 a : G, (height (J a t) : ℝ) with hg
  have hfE : (𝔼 t : G, f t) ≤ 4 * (C₃ * lam * meanTri (rP P)) + 7 * (C₄ * lam * meanTri (rP P)) := by
    refine le_trans (le_of_eq ?_) havg
    simp only [hf]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl (fun a _ => ?_)
    rw [Finset.expect_comm]
  have hgE : (𝔼 t : G, g t) ≤ C₃h * lam⁻¹ * meanTri (rP P) := by
    refine le_trans (le_of_eq ?_) hJh
    simp only [hg]
    rw [Finset.expect_comm]
  obtain ⟨t0, ht0f, ht0g⟩ := exists_two_small f g
    (fun t => Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ => Nat.cast_nonneg _)
    (fun t => Finset.expect_nonneg fun a _ => Nat.cast_nonneg _)
    _ _ (by positivity) (by positivity) hfE hgE
  set F : G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p) :=
    fun h => S * (rP P h - J h t0) * S.transpose with hF
  have hone : (1 - S : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)).rank ≤
      Module.finrank (RatFn (BlockVars nn) p) D :=
    rank_le_of_range D _ (fun x => by simpa [Matrix.sub_mulVec] using hS1 x)
  have hl3 : lam ^ 3 ≤ lam := by
    have : lam ^ 3 = lam * (lam * lam) := by ring
    nlinarith [mul_pos hl0 hl0]
  have hinv : lam⁻¹ ≤ (lam ^ 3)⁻¹ := inv_anti₀ (by positivity) hl3
  refine ⟨F, ?_, ?_, ?_⟩
  · -- rank of the distance
    have hpt : ∀ h, ((rP P h - F h).rank : ℝ) ≤
        2 * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) +
          (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ) := by
      intro h
      have e : rP P h - F h = (1 - S) * rP P h + S * rP P h * (1 - S).transpose +
          S * J h t0 * S.transpose := by
        simp only [hF, Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
        abel
      have r1 : ((1 - S) * rP P h).rank ≤ Module.finrank (RatFn (BlockVars nn) p) D :=
        (Matrix.rank_mul_le_left _ _).trans hone
      have r2 : (S * rP P h * (1 - S).transpose).rank ≤
          Module.finrank (RatFn (BlockVars nn) p) D := by
        refine (Matrix.rank_mul_le_right _ _).trans ?_
        rw [Matrix.rank_transpose]; exact hone
      have r3 : (S * J h t0 * S.transpose).rank ≤ Module.finrank (RatFn (BlockVars nn) p) (U h) := by
        refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
        exact rank_le_of_range _ _ (hJ h t0).1
      rw [e]
      have a1 := rk_add_le ((1 - S) * rP P h + S * rP P h * (1 - S).transpose)
        (S * J h t0 * S.transpose)
      have a2 := rk_add_le ((1 - S) * rP P h) (S * rP P h * (1 - S).transpose)
      have c1 : (((1 - S) * rP P h).rank : ℝ) ≤ Module.finrank (RatFn (BlockVars nn) p) D := by
        exact_mod_cast r1
      have c2 : ((S * rP P h * (1 - S).transpose).rank : ℝ) ≤
          Module.finrank (RatFn (BlockVars nn) p) D := by exact_mod_cast r2
      have c3 : ((S * J h t0 * S.transpose).rank : ℝ) ≤
          Module.finrank (RatFn (BlockVars nn) p) (U h) := by exact_mod_cast r3
      linarith
    calc (𝔼 h : G, ((rP P h - F h).rank : ℝ))
        ≤ 𝔼 h : G, (2 * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) +
            (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) := expect_le' hpt
      _ = 2 * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) +
            𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ) := by
          rw [expect_add', Finset.expect_const Finset.univ_nonempty]
      _ ≤ 2 * (C₄ * (lam ^ 3)⁻¹ * meanTri (rP P)) + C₁ * lam⁻¹ * meanTri (rP P) := by linarith
      _ ≤ 2 * (C₄ * (lam ^ 3)⁻¹ * meanTri (rP P)) + C₁ * (lam ^ 3)⁻¹ * meanTri (rP P) := by
          have := mul_le_mul_of_nonneg_left hinv h1.le
          nlinarith
      _ = (2 * C₄ + C₁) * (lam ^ 3)⁻¹ * meanTri (rP P) := by ring
  · -- triangle
    have hpt : ∀ a b, ((tri F a b).rank : ℝ) ≤ (projRank D D (Et (rP P) J a b t0) : ℝ) := by
      intro a b
      have e : tri F a b = S * Et (rP P) J a b t0 * S.transpose := by
        have : tri F a b = S * ((rP P a - J a t0) + (rP P b - J b t0) +
            (rP P (-a - b) - J (-a - b) t0)) * S.transpose := by
          simp only [tri, hF, Matrix.mul_add, Matrix.add_mul]
        rw [this]
        congr 2
        unfold Et; abel
      rw [e]
      exact_mod_cast hS3 _
    calc (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (projRank D D (Et (rP P) J a b t0) : ℝ) := expect2_le hpt
      _ = f t0 := rfl
      _ ≤ _ := ht0f
      _ = 2 * (4 * C₃ + 7 * C₄) * lam * meanTri (rP P) := by ring
  · -- height
    have hP : ∀ h, ∀ i j, (P h i j).totalDegree ≤ d := fun h i j => totalDegree_le_of_bm (hB h i j)
    have hpt : ∀ h, (height (rP P h - F h) : ℝ) ≤
        5 * (spaceHeight D : ℝ) + 2 * d * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) +
          (height (J h t0) : ℝ) := by
      intro h
      have e : rP P h - F h = (1 - S) * ratMat (P h) + S * (ratMat (P h) * (1 - S).transpose) +
          S * J h t0 * S.transpose := by
        simp only [rP, hF, Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
      have k1 := height_mulpoly_le (P h) (hP h) (1 - S)
      have k2 := height_polymul_le (P h) (hP h) (1 - S).transpose
      have k3 := height_mul_le S (ratMat (P h) * (1 - S).transpose)
      have k4 := height_mul_le S (J h t0)
      have k5 := height_mul_le (S * J h t0) S.transpose
      have k6 := height_transpose_proof S
      have k7 := height_transpose_proof (1 - S)
      have k8 := height_add_le_proof ((1 - S) * ratMat (P h) + S * (ratMat (P h) * (1 - S).transpose))
        (S * J h t0 * S.transpose)
      have k9 := height_add_le_proof ((1 - S) * ratMat (P h))
        (S * (ratMat (P h) * (1 - S).transpose))
      have k10 : (1 - S).transpose.rank = (1 - S).rank := Matrix.rank_transpose _
      have k11 := Nat.mul_le_mul_left d hone
      have : height ((1 - S) * ratMat (P h) + S * (ratMat (P h) * (1 - S).transpose) +
          S * J h t0 * S.transpose) ≤
          5 * spaceHeight D + 2 * (d * Module.finrank (RatFn (BlockVars nn) p) D) +
            height (J h t0) := by
        rw [k10] at k2
        omega
      have h' : (height (rP P h - F h) : ℝ) ≤ 5 * (spaceHeight D : ℝ) +
          2 * ((d : ℝ) * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ)) +
            (height (J h t0) : ℝ) := by rw [e]; exact_mod_cast this
      linarith
    have hDd : (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤
        C₄ * (lam ^ 3)⁻¹ * meanTri (rP P) := hD
    have hgt0 : (𝔼 a : G, (height (J a t0) : ℝ)) ≤ 2 * (C₃h * lam⁻¹ * meanTri (rP P)) := ht0g
    calc (𝔼 h : G, (height (rP P h - F h) : ℝ))
        ≤ 𝔼 h : G, (5 * (spaceHeight D : ℝ) +
            2 * d * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) + (height (J h t0) : ℝ)) :=
          expect_le' hpt
      _ = 5 * (spaceHeight D : ℝ) +
            2 * d * (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) +
            𝔼 a : G, (height (J a t0) : ℝ) := by
          rw [expect_add', Finset.expect_const Finset.univ_nonempty]
      _ ≤ 5 * (C₄h * (lam ^ 3)⁻¹ * meanTri (rP P)) + 2 * d * (C₄ * (lam ^ 3)⁻¹ * meanTri (rP P)) +
            2 * (C₃h * lam⁻¹ * meanTri (rP P)) := by
          have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
          have := mul_le_mul_of_nonneg_left hDd hd0
          linarith
      _ ≤ (5 * C₄h + 2 * d * C₄ + 2 * C₃h) * (lam ^ 3)⁻¹ * meanTri (rP P) := by
          have key : 0 ≤ 2 * C₃h * meanTri (rP P) * ((lam ^ 3)⁻¹ - lam⁻¹) :=
            mul_nonneg (by positivity) (sub_nonneg.2 hinv)
          nlinarith [key]


end Step4b

end RestrictedKAP.PIT.AppBSteps.Lift2
