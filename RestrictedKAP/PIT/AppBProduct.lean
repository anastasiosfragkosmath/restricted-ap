module

public import RestrictedKAP.PIT.AppBHeight
public import RestrictedKAP.PIT.AppBLift

/-!
# Cauchy–Binet and the height of a product

* `cauchy_binet_sq`, `cauchy_binet`: the Cauchy–Binet formula over a commutative ring (Mathlib
  has none), summing over `k`-subsets of the inner index, via `Finset.orderEmbOfFin`.
* `height_mul_le`: `height (X * Y) ≤ height X + height Y` (all minors, of all sizes, enter the
  height, so the inequality holds without rank hypotheses).
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.AppBSteps.Product

open RestrictedKAP.PIT Finset

section CB

variable {R : Type*} [CommRing R]

/-- Expansion of `det (A * B)` over all functions `Fin k → Fin m`. -/
theorem det_mul_expand {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det = ∑ f : Fin k → Fin m, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  have h1 : (A * B) = Matrix.of (fun i => ∑ j, A i j • B j) := by
    ext i l
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h2 : (A * B).det = Matrix.detRowAlternating (fun i => ∑ j, A i j • B j) := by
    rw [h1]; rfl
  rw [h2]
  have hms := MultilinearMap.map_sum
    (Matrix.detRowAlternating (R := R) (n := Fin k)).toMultilinearMap (fun i j => A i j • B j)
  refine hms.trans (Finset.sum_congr rfl fun f _ => ?_)
  have := MultilinearMap.map_smul_univ (Matrix.detRowAlternating (R := R) (n := Fin k)).toMultilinearMap
    (fun i => A i (f i)) (fun i => B (f i))
  simp only [smul_eq_mul] at this
  rw [this]; rfl

theorem det_submatrix_eq_sum {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) (S : Fin k → Fin m) :
    (A.submatrix id S).det = ∑ τ : Equiv.Perm (Fin k), (∏ i, A i (S (τ i))) * (Equiv.Perm.sign τ : ℤ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, mul_comm]
  simp [Matrix.transpose_apply]

/-- **Cauchy–Binet**, square target. -/
theorem cauchy_binet_sq {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det = ∑ S : {S : Finset (Fin m) // S.card = k},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det * (B.submatrix (S.1.orderEmbOfFin S.2) id).det := by
  classical
  rw [det_mul_expand]
  set g : (Fin k → Fin m) → R := fun f => (∏ i, A i (f i)) * (B.submatrix f id).det with hg
  have hzero : ∀ f, ¬ Function.Injective f → g f = 0 := by
    intro f hf
    simp only [Function.Injective, not_forall] at hf
    obtain ⟨a, b, hab, hne⟩ := hf
    rw [hg]; simp only
    rw [Matrix.det_zero_of_row_eq hne (by ext l; simp [hab]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f => Function.Injective f) (fun f _ hf => by
    by_contra h; exact hf (hzero f h))]
  have key : ∀ S : {S : Finset (Fin m) // S.card = k},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det * (B.submatrix (S.1.orderEmbOfFin S.2) id).det
        = ∑ τ : Equiv.Perm (Fin k), g (fun i => S.1.orderEmbOfFin S.2 (τ i)) := by
    intro S
    rw [det_submatrix_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hg]; simp only
    have : (B.submatrix (fun i => S.1.orderEmbOfFin S.2 (τ i)) id) =
        (B.submatrix (S.1.orderEmbOfFin S.2) id).submatrix τ id := rfl
    rw [this, Matrix.det_permute]
    ring
  simp_rw [key]
  rw [← Finset.sum_product' (f := fun (S : {S : Finset (Fin m) // S.card = k}) (τ : Equiv.Perm (Fin k)) =>
    g (fun i => S.1.orderEmbOfFin S.2 (τ i))) ]
  refine (Finset.sum_bij (fun x _ => fun i => x.1.1.orderEmbOfFin x.1.2 (x.2 i)) ?_ ?_ ?_ ?_).symm
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective
  · rintro ⟨⟨S, hS⟩, τ⟩ _ ⟨⟨S', hS'⟩, τ'⟩ _ h
    have himg : ∀ (T : Finset (Fin m)) (hT : T.card = k) (σ : Equiv.Perm (Fin k)),
        Finset.univ.image (fun i => T.orderEmbOfFin hT (σ i)) = T := by
      intro T hT σ
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ _
      · intro hx
        have : x ∈ Set.range (T.orderEmbOfFin hT) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨j, rfl⟩ := this
        exact ⟨σ.symm j, by simp⟩
    have hST : S = S' := by
      rw [← himg S hS τ, ← himg S' hS' τ']
      simp only at h
      rw [h]
    subst hST
    have : τ = τ' := by
      ext i
      have := congrFun h i
      simp only at this
      exact congrArg Fin.val ((S.orderEmbOfFin hS).injective this)
    subst this; rfl
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hcard : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hf]; simp
    refine ⟨⟨⟨Finset.univ.image f, hcard⟩, ?_⟩, Finset.mem_univ _, ?_⟩
    · -- the permutation
      let e : Fin k ≃ Fin k := (Equiv.ofInjective f hf).trans
        ((Equiv.subtypeEquivRight (by intro x; simp)).trans
          ((Finset.orderIsoOfFin (Finset.univ.image f) hcard).toEquiv.symm))
      exact e
    · ext i
      simp only
      rw [← Finset.coe_orderIsoOfFin_apply _ hcard]
      simp
  · intros; trivial
  
/-- **Cauchy–Binet** for rectangular matrices: the minor of `A * B` on rows `ρ`, columns `γ` is the
sum over `k`-subsets `S` of the inner index of `det A[ρ,S] * det B[S,γ]`. -/
theorem cauchy_binet {k r m c : ℕ} (A : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin c) R)
    (ρ : Fin k → Fin r) (γ : Fin k → Fin c) :
    ((A * B).submatrix ρ γ).det = ∑ S : {S : Finset (Fin m) // S.card = k},
      (A.submatrix ρ (S.1.orderEmbOfFin S.2)).det * (B.submatrix (S.1.orderEmbOfFin S.2) γ).det := by
  have h : (A * B).submatrix ρ γ = (A.submatrix ρ id) * (B.submatrix id γ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [h, cauchy_binet_sq]
  rfl

end CB

section Height

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- Left factor index of `Σ_S` in Cauchy–Binet. -/
def idxL {r n c : ℕ} (i : MinorIdx r c) (S : {S : Finset (Fin n) // S.card = (i.1 : ℕ)}) :
    MinorIdx r n :=
  ⟨⟨(i.1 : ℕ), by have := Fintype.card_le_of_embedding i.2.1; simp at this; omega⟩,
    (i.2.1, (S.1.orderEmbOfFin S.2).toEmbedding)⟩

/-- Right factor index of `Σ_S` in Cauchy–Binet. -/
def idxR {r n c : ℕ} (i : MinorIdx r c) (S : {S : Finset (Fin n) // S.card = (i.1 : ℕ)}) :
    MinorIdx n c :=
  ⟨⟨(i.1 : ℕ), by have := Fintype.card_le_of_embedding i.2.2; simp at this; omega⟩,
    ((S.1.orderEmbOfFin S.2).toEmbedding, i.2.2)⟩

/-- **Height of a product**: `H(X * Y) ≤ H(X) + H(Y)`.  The height involves the minors of all
sizes (the Plücker coordinates of the graph), so no rank hypotheses are needed. -/
theorem height_mul_le {r n c : ℕ} (X : Matrix (Fin r) (Fin n) (RatFn σ p))
    (Y : Matrix (Fin n) (Fin c) (RatFn σ p)) :
    height (X * Y) ≤ height X + height Y := by
  classical
  obtain ⟨s, hs, hq⟩ := Height.exists_bound X
  obtain ⟨t, ht, hr⟩ := Height.exists_bound Y
  choose q hq1 hq2 using hq
  choose q' hr1 hr2 using hr
  refine Height.height_le_of_prop (X * Y) _ (s * t) (mul_ne_zero hs ht)
    (fun i => ∑ S, q (idxL i S) * q' (idxR i S)) (fun i => ?_) (fun i => ?_)
  · rw [map_sum, minorsList, cauchy_binet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_mul, hq2, hr2]
    simp only [minorsList, idxL, idxR]
    have hr : ∀ a b : RatFn σ p, s * a * (t * b) = s * t * (a * b) := fun a b => by ring
    exact hr _ _
  · refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hq1 _) (hr1 _))

/-- **Height of a polynomial matrix times a rational matrix**: if all entries of `P` have total
degree `≤ d`, then `H(P N) ≤ H(N) + d · rank N`.  (Only minors of size `≤ rank N` of `P N` are
nonzero, and a `k`-minor of `P` has degree `≤ d k`.)  In particular `H(P N) ≤ 2 H(N) + d · rank N`. -/
theorem height_polymul_le {r n c d : ℕ} (P : Matrix (Fin r) (Fin n) (PolyRing σ p))
    (hP : ∀ i j, (P i j).totalDegree ≤ d) (N : Matrix (Fin n) (Fin c) (RatFn σ p)) :
    height (ratMat P * N) ≤ height N + d * N.rank := by
  classical
  obtain ⟨t, ht, hr⟩ := Height.exists_bound N
  choose q' hr1 hr2 using hr
  have hvan : ∀ i : MinorIdx r c, N.rank < (i.1 : ℕ) → minorsList (ratMat P * N) i = 0 := by
    intro i hi
    by_contra hne
    have h2 : ((ratMat P * N).submatrix i.2.1 i.2.2).rank = (i.1 : ℕ) := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))]
      simp
    have h1 := Matrix.rank_submatrix_le (ratMat P * N) i.2.1 i.2.2
    have h3 := Matrix.rank_mul_le_right (ratMat P) N
    omega
  refine Height.height_le_of_prop (ratMat P * N) _ t ht
    (fun i => if (i.1 : ℕ) ≤ N.rank then
      ∑ S : {S : Finset (Fin n) // S.card = (i.1 : ℕ)},
        (P.submatrix i.2.1 (S.1.orderEmbOfFin S.2)).det * q' (idxR i S) else 0)
    (fun i => ?_) (fun i => ?_)
  · split_ifs with hk
    · rw [map_sum, minorsList, cauchy_binet, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_mul, hr2]
      simp only [minorsList, idxR, ratMat]
      rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      have hr : ∀ a b : RatFn σ p, a * (t * b) = t * (a * b) := fun a b => by ring
      exact hr _ _
    · rw [map_zero, hvan i (by omega), mul_zero]
  · split_ifs with hk
    · refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (P.submatrix i.2.1 (S.1.orderEmbOfFin S.2)).det.totalDegree ≤ d * (i.1 : ℕ) :=
        Height.totalDegree_det_le _ (fun a b => hP _ _)
      have h2 : d * (i.1 : ℕ) ≤ d * N.rank := Nat.mul_le_mul_left d hk
      have := hr1 (idxR i S)
      omega
    · simp

/-- Transposed version: `H(N P) ≤ H(N) + d · rank N`. -/
theorem height_mulpoly_le {r n c d : ℕ} (P : Matrix (Fin n) (Fin c) (PolyRing σ p))
    (hP : ∀ i j, (P i j).totalDegree ≤ d) (N : Matrix (Fin r) (Fin n) (RatFn σ p)) :
    height (N * ratMat P) ≤ height N + d * N.rank := by
  have h := height_polymul_le P.transpose (fun i j => hP j i) N.transpose
  have e : ratMat P.transpose = (ratMat P).transpose := by
    simp [ratMat, Matrix.transpose_map]
  rw [e, ← Matrix.transpose_mul, Height.height_transpose_proof, Height.height_transpose_proof,
    Matrix.rank_transpose] at h
  exact h

/-- Block-multilinear version (the shape used in `step4b_h`): `H(P N), H(N P) ≤ H(N) + d · rank N
≤ 2 H(N) + d · rank N`. -/
theorem height_bm_mul_le {d : ℕ} {nn : Fin d → ℕ} {r n c : ℕ}
    (P : Matrix (Fin r) (Fin n) (PolyRing (BlockVars nn) p))
    (hP : ∀ i j, IsBlockMultilinear (P i j)) (N : Matrix (Fin n) (Fin c) (RatFn (BlockVars nn) p)) :
    height (ratMat P * N) ≤ 2 * height N + d * N.rank :=
  (height_polymul_le P (fun i j => Height.totalDegree_le_of_bm (hP i j)) N).trans (by omega)

theorem height_mul_bm_le {d : ℕ} {nn : Fin d → ℕ} {r n c : ℕ}
    (P : Matrix (Fin n) (Fin c) (PolyRing (BlockVars nn) p))
    (hP : ∀ i j, IsBlockMultilinear (P i j)) (N : Matrix (Fin r) (Fin n) (RatFn (BlockVars nn) p)) :
    height (N * ratMat P) ≤ 2 * height N + d * N.rank :=
  (height_mulpoly_le P (fun i j => Height.totalDegree_le_of_bm (hP i j)) N).trans (by omega)

end Height

end RestrictedKAP.PIT.AppBSteps.Product

