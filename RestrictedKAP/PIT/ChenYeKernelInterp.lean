module

public import RestrictedKAP.PIT.ChenYeSchur
public import RestrictedKAP.PIT.ChenYeAllFour

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.KernelInterp

open RestrictedKAP.PIT.ChenYe.Partial RestrictedKAP.PIT.ChenYe.AllFour
open scoped Matrix

section Aux

variable {F : Type*} [Field F] {k : ℕ}

lemma exists_annihilating_family {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (Nim : Submodule F U) :
    ∃ (r : ℕ) (lam : Fin r → U →ₗ[F] F), (∀ s, ∀ w ∈ Nim, lam s w = 0) ∧
      ∀ u, (∀ s, lam s u = 0) → u ∈ Nim := by
  let b := Module.finBasis F (U ⧸ Nim)
  refine ⟨_, fun s => (b.coord s).comp Nim.mkQ, ?_, ?_⟩
  · intro s w hw
    simp [(Submodule.Quotient.mk_eq_zero Nim).2 hw]
  · intro u hu
    rw [← Submodule.Quotient.mk_eq_zero]
    apply b.ext_elem
    intro s
    simpa using hu s

variable {N : Type} [Fintype N] [DecidableEq N]

lemma lam_expand (lam : (Finset (Fin k) → N → F) →ₗ[F] F) (u : Finset (Fin k) → N → F) :
    lam u = ∑ I, ∑ j, u I j * lam (Pi.single I (Pi.single j 1)) := by
  have : u = ∑ I, ∑ j, u I j • (Pi.single I (Pi.single j 1) : Finset (Fin k) → N → F) := by
    ext I' j'
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_lhs => rw [this]
  simp [map_sum, map_smul]

/-- the polynomial `∑_I λ(e_{I,j}) u^I` -/
def lamPoly (lam : (Finset (Fin k) → N → F) →ₗ[F] F) (j : N) : MvPolynomial (Fin k) F :=
  ∑ I : Finset (Fin k), MvPolynomial.monomial (sqE I) (lam (Pi.single I (Pi.single j 1)))

lemma degreeOf_lamPoly (lam : (Finset (Fin k) → N → F) →ₗ[F] F) (j : N) (v : Fin k) :
    (lamPoly lam j).degreeOf v ≤ 1 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  unfold lamPoly at hm
  have := MvPolynomial.support_sum hm
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  have := MvPolynomial.support_monomial_subset hI
  rw [Finset.mem_singleton] at this
  subst this
  rw [sqE_apply]
  split_ifs <;> simp

lemma aeval_lamPoly (lam : (Finset (Fin k) → N → F) →ₗ[F] F) (j : N) (ξ : Fin k → F) :
    MvPolynomial.aeval ξ (lamPoly lam j) =
      ∑ I : Finset (Fin k), lam (Pi.single I (Pi.single j 1)) * ∏ i ∈ I, ξ i := by
  unfold lamPoly
  simp only [map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [sqE_apply, Finset.prod_ite_mem]

lemma coeff_lamPoly (lam : (Finset (Fin k) → N → F) →ₗ[F] F) (j : N) (J : Finset (Fin k)) :
    sqfreeCoeff J (lamPoly lam j : MvPowerSeries (Fin k) F) =
      lam (Pi.single J (Pi.single j 1)) := by
  unfold lamPoly sqfreeCoeff
  change MvPowerSeries.coeff _ (MvPolynomial.coeToMvPowerSeries.ringHom _) = _
  simp only [map_sum]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial,
    MvPowerSeries.coeff_monomial]
  rw [Finset.sum_eq_single J]
  · simp [sqE]
  · intro I _ hI
    have : ¬ (sqE J = sqE I) := fun h => hI (sqE_injective h).symm
    simp only [sqE] at this ⊢
    simp [this]
  · simp

lemma sum_aeval_lamPoly (lam : (Finset (Fin k) → N → F) →ₗ[F] F) (ξ : Fin k → F) (v : N → F) :
    ∑ j, MvPolynomial.aeval ξ (lamPoly lam j) * v j =
      lam (fun I => (∏ i ∈ I, ξ i) • v) := by
  rw [lam_expand lam (fun I => (∏ i ∈ I, ξ i) • v), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_lamPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Aux

section Key

variable {F : Type*} [Field F] {k ℓ n' r : ℕ}

lemma sqfreeCoeff_one (J : Finset (Fin k)) :
    sqfreeCoeff J (1 : MvPowerSeries (Fin k) F) = if J = ∅ then 1 else 0 := by
  unfold sqfreeCoeff
  rw [MvPowerSeries.coeff_one]
  have h0 : sqE (∅ : Finset (Fin k)) = 0 := by simp [sqE]
  change (if sqE J = 0 then (1 : F) else 0) = _
  by_cases h : J = ∅
  · subst h; simp [h0]
  · have : sqE J ≠ 0 := fun h' => h (sqE_injective (h'.trans h0.symm))
    simp [h, this]

abbrev cE (F : Type*) [Field F] (k : ℕ) : MvPolynomial (Fin k) F →+* MvPowerSeries (Fin k) F :=
  MvPolynomial.coeToMvPowerSeries.ringHom

lemma constantCoeff_cE (p : MvPolynomial (Fin k) F) :
    MvPowerSeries.constantCoeff (cE F k p) = MvPolynomial.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact MvPolynomial.coeff_coe (φ := p) 0

lemma series_schur (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (Λ1 : Matrix (Fin r) (Fin ℓ) (MvPolynomial (Fin k) F))
    (Λ2 : Matrix (Fin r) (Fin n') (MvPolynomial (Fin k) F))
    (hA : MvPolynomial.constantCoeff A.det ≠ 0) :
    (schurRat A B Λ1 Λ2 hA).series =
      Λ2.map (cE F k) + (Λ1.map (cE F k)) *
        (-(((A.map (cE F k)).det)⁻¹ • (A.map (cE F k)).adjugate * B.map (cE F k))) := by
  set d : MvPowerSeries (Fin k) F := (A.map (cE F k)).det with hd
  have hdd : cE F k A.det = d := by
    rw [hd]
    exact RingHom.map_det (cE F k) A
  have hdc : MvPowerSeries.constantCoeff d ≠ 0 := by
    rw [← hdd, constantCoeff_cE]
    exact hA
  have hinv : d⁻¹ * d = 1 := MvPowerSeries.inv_mul_cancel d hdc
  refine Matrix.ext fun i j => ?_
  have hg : ((schurRat A B Λ1 Λ2 hA).g.map (cE F k)) =
      d • Λ2.map (cE F k) - (Λ1.map (cE F k)) * (A.map (cE F k)).adjugate * B.map (cE F k) := by
    have hadj : (A.adjugate).map (cE F k) = (A.map (cE F k)).adjugate :=
      RingHom.map_adjugate (cE F k) A
    have h2 : ((A.det • Λ2 : Matrix (Fin r) (Fin n') (MvPolynomial (Fin k) F))).map (cE F k) =
        d • Λ2.map (cE F k) := by
      refine Matrix.ext fun a b => ?_
      simp [← hdd]
    simp only [schurRat]
    rw [Matrix.map_sub _ (map_sub (cE F k)), h2, Matrix.map_mul, Matrix.map_mul, hadj]
  have hR : (Λ1.map (cE F k)) * (-(d⁻¹ • (A.map (cE F k)).adjugate * B.map (cE F k))) =
      -(d⁻¹ • ((Λ1.map (cE F k)) * (A.map (cE F k)).adjugate * B.map (cE F k))) := by
    simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hR]
  have hgij := congrFun (congrFun hg i) j
  change (cE F k) ((schurRat A B Λ1 Λ2 hA).g i j) * ((cE F k) A.det)⁻¹ = _
  rw [hdd]
  simp only [Matrix.map_apply] at hgij
  rw [hgij]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Matrix.map_apply]
  linear_combination (cE F k (Λ2 i j)) * hinv

lemma key_identity
    (lam : Fin r → (Finset (Fin k) → (Fin ℓ ⊕ Fin n') → F) →ₗ[F] F)
    (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (hA : MvPolynomial.constantCoeff A.det ≠ 0) (s : Fin r) (y : Fin ℓ ⊕ Fin n' → F) :
    lam s (fun I => ((kernelProjector A B).map (sqfreeCoeff Iᶜ)) *ᵥ y) =
      ((schurRat A B (Matrix.of fun s i => lamPoly (lam s) (Sum.inl i))
          (Matrix.of fun s j => lamPoly (lam s) (Sum.inr j)) hA).coeffMat Finset.univ *ᵥ
        (fun j => y (Sum.inr j))) s := by
  classical
  set Λ1 : Matrix (Fin r) (Fin ℓ) (MvPolynomial (Fin k) F) :=
    Matrix.of fun s i => lamPoly (lam s) (Sum.inl i) with hΛ1
  set Λ2 : Matrix (Fin r) (Fin n') (MvPolynomial (Fin k) F) :=
    Matrix.of fun s j => lamPoly (lam s) (Sum.inr j) with hΛ2
  set X : Matrix (Fin ℓ) (Fin n') (MvPowerSeries (Fin k) F) :=
    -(((A.map (cE F k)).det)⁻¹ • (A.map (cE F k)).adjugate * B.map (cE F k)) with hX
  have hRc : (schurRat A B Λ1 Λ2 hA).coeffMat Finset.univ =
      Λ2.map (fun x => sqfreeCoeff Finset.univ (cE F k x)) +
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          (Λ1.map (cE F k)).map (sqfreeCoeff J) * X.map (sqfreeCoeff (Finset.univ \ J)) := by
    unfold RatMat.coeffMat
    rw [series_schur]
    have h1 : (Λ2.map (cE F k) + (Λ1.map (cE F k)) * X).map (sqfreeCoeff Finset.univ) =
        (Λ2.map (cE F k)).map (sqfreeCoeff Finset.univ) +
          ((Λ1.map (cE F k)) * X).map (sqfreeCoeff Finset.univ) := by
      refine Matrix.ext fun a b => ?_
      simp [map_add]
    rw [h1, lem_coefficient_rule_proof]
    rfl
  have hPinl : ∀ (J : Finset (Fin k)) i,
      (((kernelProjector A B).map (sqfreeCoeff J)) *ᵥ y) (Sum.inl i) =
        ∑ j, X.map (sqfreeCoeff J) i j * y (Sum.inr j) := by
    intro J i
    simp [kernelProjector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hX]
    rfl
  have hPinr : ∀ (J : Finset (Fin k)) j,
      (((kernelProjector A B).map (sqfreeCoeff J)) *ᵥ y) (Sum.inr j) =
        if J = ∅ then y (Sum.inr j) else 0 := by
    intro J j
    simp [kernelProjector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp [sqfreeCoeff_one]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [lam_expand]
  simp only [Fintype.sum_sum_type, hPinl, hPinr]
  rw [hRc]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_mul, add_mul, Finset.sum_add_distrib, Matrix.map_apply, Finset.powerset_univ,
    Finset.compl_eq_univ_sdiff]
  have e1 : ∀ J i, sqfreeCoeff J (cE F k (Λ1 s i)) =
      lam s (Pi.single J (Pi.single (Sum.inl i) 1)) := fun J i =>
    coeff_lamPoly (lam s) (Sum.inl i) J
  have e2 : ∀ j, sqfreeCoeff Finset.univ (cE F k (Λ2 s j)) =
      lam s (Pi.single Finset.univ (Pi.single (Sum.inr j) 1)) := fun j =>
    coeff_lamPoly (lam s) (Sum.inr j) Finset.univ
  simp only [e1, e2]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single Finset.univ]
    · simp [mul_comm]
    · intro I _ hI
      have : Finset.univ \ I ≠ ∅ := by
        intro h
        apply hI
        rw [Finset.sdiff_eq_empty_iff_subset] at h
        exact Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x)
      simp [this]
    · simp
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring


section Main

variable {F : Type*} [Field F] {k : ℕ}

lemma rank_le_of_ker {a b n : Type} [Fintype a] [Fintype b] [Fintype n] [DecidableEq n]
    (X : Matrix a n F) (Y : Matrix b n F) (h : ∀ v, X *ᵥ v = 0 → Y *ᵥ v = 0) :
    Y.rank ≤ X.rank := by
  have hX := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hY := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  have hle : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin := fun v hv => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    exact h v hv
  have := Submodule.finrank_mono hle
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  omega

lemma mem_omegaSet (Δ : Finset F) {a : F} (ha : a ∈ Δ) (I : Finset (Fin k)) :
    (fun i => if i ∈ I then a else (0 : F)) ∈ omegaSet Δ k := by
  classical
  unfold omegaSet
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨a, I, ha, rfl⟩

theorem lem_kernel_interpolation_proof {ℓ m' n' : ℕ} (Δ : Finset F) (h0 : (0 : F) ∈ Δ)
    (hΔ : k < Δ.card) (hk : 1 ≤ k)
    (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (C : Matrix (Fin m') (Fin ℓ) (MvPolynomial (Fin k) F))
    (D : Matrix (Fin m') (Fin n') (MvPolynomial (Fin k) F))
    (hdeg : ∀ i j v, ((Matrix.fromBlocks A B C D) i j).degreeOf v ≤ 1)
    (hL0 : (Matrix.fromBlocks A B C D).map MvPolynomial.constantCoeff =
      Matrix.fromBlocks 1 0 0 0)
    (hrk : ∀ ξ ∈ omegaSet Δ k,
      ((Matrix.fromBlocks A B C D).map (MvPolynomial.aeval ξ)).rank ≤ ℓ) :
    ∃ W : Submodule F (Fin ℓ ⊕ Fin n' → F),
      (W : Set (Fin ℓ ⊕ Fin n' → F)) = {y | ∃ v : (Fin k → F) → (Fin ℓ ⊕ Fin n' → F),
        (∀ ξ ∈ omegaSet Δ k,
          ((Matrix.fromBlocks A B C D).map (MvPolynomial.aeval ξ)).mulVec (v ξ) = 0) ∧
        ∀ I : Finset (Fin k),
          ((kernelProjector A B).map (sqfreeCoeff Iᶜ)).mulVec y =
            ∑ ξ ∈ omegaSet Δ k, (∏ i ∈ I, ξ i) • v ξ} ∧
      (Module.finrank F ((Fin ℓ ⊕ Fin n' → F) ⧸ W) : ℝ) ≤
        k * 2 ^ (k - 1) * ℓ / ((Δ.card : ℝ) - k) := by
  classical
  set L := Matrix.fromBlocks A B C D with hL
  set Ω := omegaSet Δ k with hΩ
  -- the space of kernel families
  let S : Submodule F ((Fin k → F) → Fin ℓ ⊕ Fin n' → F) :=
    { carrier := {v | ∀ ξ ∈ Ω, (L.map (MvPolynomial.aeval ξ)).mulVec (v ξ) = 0}
      add_mem' := by
        intro a b ha hb ξ hξ
        have ha' : L.map (MvPolynomial.aeval ξ) *ᵥ a ξ = 0 := ha ξ hξ
        have hb' : L.map (MvPolynomial.aeval ξ) *ᵥ b ξ = 0 := hb ξ hξ
        show L.map (MvPolynomial.aeval ξ) *ᵥ (a ξ + b ξ) = 0
        rw [Matrix.mulVec_add, ha', hb', add_zero]
      zero_mem' := by
        intro ξ _
        simp
      smul_mem' := by
        intro c a ha ξ hξ
        have ha' : L.map (MvPolynomial.aeval ξ) *ᵥ a ξ = 0 := ha ξ hξ
        show L.map (MvPolynomial.aeval ξ) *ᵥ (c • a ξ) = 0
        rw [Matrix.mulVec_smul, ha', smul_zero] }
  let Nlin : ((Fin k → F) → Fin ℓ ⊕ Fin n' → F) →ₗ[F]
      (Finset (Fin k) → Fin ℓ ⊕ Fin n' → F) :=
    { toFun := fun v I => ∑ ξ ∈ Ω, (∏ i ∈ I, ξ i) • v ξ
      map_add' := by
        intro a b
        funext I
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        funext I
        simp [Finset.smul_sum, smul_comm c] }
  obtain ⟨r, lam, hlam1, hlam2⟩ := exists_annihilating_family (S.map Nlin)
  let Cmap : (Fin ℓ ⊕ Fin n' → F) →ₗ[F] (Finset (Fin k) → Fin ℓ ⊕ Fin n' → F) :=
    LinearMap.pi fun I => ((kernelProjector A B).map (sqfreeCoeff Iᶜ)).mulVecLin
  let T : (Fin ℓ ⊕ Fin n' → F) →ₗ[F] (Fin r → F) :=
    LinearMap.pi fun s => (lam s).comp Cmap
  -- the polynomial matrix Λ
  set Λ1 : Matrix (Fin r) (Fin ℓ) (MvPolynomial (Fin k) F) :=
    Matrix.of fun s i => lamPoly (lam s) (Sum.inl i) with hΛ1
  set Λ2 : Matrix (Fin r) (Fin n') (MvPolynomial (Fin k) F) :=
    Matrix.of fun s j => lamPoly (lam s) (Sum.inr j) with hΛ2
  set M := Matrix.fromBlocks A B Λ1 Λ2 with hM
  -- facts about A
  have hL0' := hL0
  rw [Matrix.fromBlocks_map] at hL0'
  obtain ⟨hA0, hB0, -, -⟩ := Matrix.fromBlocks_inj.1 hL0'
  have hA : MvPolynomial.constantCoeff A.det ≠ 0 := by
    have : MvPolynomial.constantCoeff A.det = (A.map MvPolynomial.constantCoeff).det :=
      RingHom.map_det MvPolynomial.constantCoeff A
    rw [this, hA0]
    simp
  have hdegM : ∀ i j v, (M i j).degreeOf v ≤ 1 := by
    rintro (i | s) (j | j') v
    · exact hdeg (Sum.inl i) (Sum.inl j) v
    · exact hdeg (Sum.inl i) (Sum.inr j') v
    · exact degreeOf_lamPoly (lam s) (Sum.inl j) v
    · exact degreeOf_lamPoly (lam s) (Sum.inr j') v
  -- rank bound at points of Ω
  have hrkM : ∀ ξ ∈ Ω, (M.map (MvPolynomial.aeval ξ)).rank ≤ ℓ := by
    intro ξ hξ
    refine le_trans (rank_le_of_ker (L.map (MvPolynomial.aeval ξ)) (M.map (MvPolynomial.aeval ξ))
      ?_) (hrk ξ hξ)
    intro v hv
    funext i
    rcases i with i | s
    · have := congrFun hv (Sum.inl i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases j with j | j <;> rfl
    · have h1 : (M.map (MvPolynomial.aeval ξ) *ᵥ v) (Sum.inr s) =
          lam s (fun I => (∏ i ∈ I, ξ i) • v) := by
        rw [← sum_aeval_lamPoly]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases j with j | j <;> rfl
      rw [h1]
      apply hlam1
      refine ⟨Pi.single ξ v, ?_, ?_⟩
      · intro ξ' hξ'
        by_cases h : ξ' = ξ
        · subst h
          simpa using hv
        · simp [Pi.single_eq_of_ne h]
      · funext I
        show ∑ ξ' ∈ Ω, (∏ i ∈ I, ξ' i) • (Pi.single ξ v : (Fin k → F) → Fin ℓ ⊕ Fin n' → F) ξ' = _
        rw [Finset.sum_eq_single ξ]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · intro h
          exact absurd hξ h
  have hrkM' : ∀ a ∈ Δ, ∀ I : Finset (Fin k), I.Nonempty →
      (M.map (MvPolynomial.aeval fun i => if i ∈ I then a else (0 : F))).rank ≤ ℓ :=
    fun a ha I _ => hrkM _ (mem_omegaSet Δ ha I)
  have hℓ : (M.map MvPolynomial.constantCoeff).rank = ℓ := by
    apply le_antisymm
    · have h00 : (0 : Fin k → F) ∈ Ω := by
        have e0 : (0 : Fin k → F) = fun i => if i ∈ (∅ : Finset (Fin k)) then (0 : F) else 0 := by
          funext i; simp
        rw [e0]
        exact mem_omegaSet Δ h0 ∅
      have := hrkM 0 h00
      have e : M.map (MvPolynomial.aeval (0 : Fin k → F)) = M.map MvPolynomial.constantCoeff := by
        refine Matrix.ext fun i j => ?_
        simp
      rwa [e] at this
    · -- lower bound
      let ι : (Fin ℓ → F) →ₗ[F] (Fin ℓ ⊕ Fin n' → F) :=
        { toFun := fun z => Sum.elim z 0
          map_add' := by
            intro a b; funext j; rcases j with j | j <;> simp
          map_smul' := by
            intro c a; funext j; rcases j with j | j <;> simp }
      have hinj : Function.Injective ((M.map MvPolynomial.constantCoeff).mulVecLin.comp ι) := by
        intro a b hab
        have h1 : (fun j => ((M.map MvPolynomial.constantCoeff).mulVecLin.comp ι) a (Sum.inl j)) =
            (fun j => ((M.map MvPolynomial.constantCoeff).mulVecLin.comp ι) b (Sum.inl j)) :=
          congrArg (fun w => fun j => w (Sum.inl j)) hab
        have key : ∀ z : Fin ℓ → F,
            (fun j => ((M.map MvPolynomial.constantCoeff).mulVecLin.comp ι) z (Sum.inl j)) = z := by
          intro z
          funext j
          show ((M.map MvPolynomial.constantCoeff) *ᵥ (Sum.elim z 0)) (Sum.inl j) = z j
          rw [hM, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec]
          simp [hA0]
        rw [← key a, ← key b]
        exact h1
      have h1 := LinearMap.finrank_range_of_inj hinj
      have h2 : LinearMap.range ((M.map MvPolynomial.constantCoeff).mulVecLin.comp ι) ≤
          LinearMap.range (M.map MvPolynomial.constantCoeff).mulVecLin :=
        LinearMap.range_comp_le_range _ _
      have h3 := Submodule.finrank_mono h2
      rw [Matrix.finrank_range_mulVecLin] at h3
      rw [h1] at h3
      simpa using h3
  have hS := RestrictedKAP.PIT.ChenYe.Schur.lem_schur_coefficient_proof hk Δ h0 hΔ A B Λ1 Λ2 hdegM hA hℓ hrkM'
  -- the linear map T
  have hT : ∀ y, T y = (schurRat A B Λ1 Λ2 hA).coeffMat Finset.univ *ᵥ (fun j => y (Sum.inr j)) := by
    intro y
    funext s
    exact key_identity lam A B hA s y
  refine ⟨LinearMap.ker T, ?_, ?_⟩
  · ext y
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq]
    have hker : T y = 0 ↔ Cmap y ∈ S.map Nlin := by
      constructor
      · intro hy
        apply hlam2
        intro s
        exact congrFun hy s
      · intro hy
        funext s
        exact hlam1 s _ hy
    rw [hker, Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, hvy⟩
      refine ⟨v, hv, fun I => ?_⟩
      have := congrFun hvy I
      exact this.symm
    · rintro ⟨v, hv, hvy⟩
      refine ⟨v, hv, ?_⟩
      funext I
      exact (hvy I).symm
  · have h1 : (Module.finrank F ((Fin ℓ ⊕ Fin n' → F) ⧸ LinearMap.ker T)) =
        Module.finrank F (LinearMap.range T) :=
      LinearEquiv.finrank_eq (T.quotKerEquivRange)
    have h2 : LinearMap.range T ≤
        LinearMap.range ((schurRat A B Λ1 Λ2 hA).coeffMat Finset.univ).mulVecLin := by
      rintro _ ⟨y, rfl⟩
      exact ⟨_, (hT y).symm⟩
    have h3 := Submodule.finrank_mono h2
    rw [Matrix.finrank_range_mulVecLin] at h3
    rw [h1]
    refine le_trans ?_ hS
    exact_mod_cast h3

end Main

end Key


end RestrictedKAP.PIT.ChenYe.KernelInterp
