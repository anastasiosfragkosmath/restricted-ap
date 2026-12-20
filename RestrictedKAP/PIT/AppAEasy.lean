module

public import RestrictedKAP.PIT.AppADefs

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppASteps.Easy

open RestrictedKAP.PIT Matrix RestrictedKAP.PIT.AppASteps

section Duality

variable {k : Type} [Field k] {n : ℕ}

theorem mem_perp {Y : Submodule k (Fin n → k)} {x : Fin n → k} :
    x ∈ perp Y ↔ ∀ y ∈ Y, x ⬝ᵥ y = 0 := Iff.rfl

theorem finrank_perp_add (Y : Submodule k (Fin n → k)) :
    Module.finrank k (perp Y) + Module.finrank k Y = n := by
  have hB : (dotProductBilin k k : LinearMap.BilinForm k (Fin n → k)).Nondegenerate := by
    have hl : ∀ x : Fin n → k, (∀ y, dotProductBilin k k x y = 0) → x = 0 := by
      intro x hx
      ext i
      have := hx (Pi.single i 1)
      simpa [dotProductBilin] using this
    refine ⟨fun x hx => hl x hx, fun x hx => hl x (fun y => ?_)⟩
    rw [dotProductBilin]
    have := hx y
    simpa [dotProductBilin, dotProduct_comm] using this
  have h := LinearMap.BilinForm.finrank_orthogonal hB Y
  have e : perp Y = LinearMap.BilinForm.orthogonal (dotProductBilin k k : LinearMap.BilinForm k (Fin n → k)) Y := by
    ext x
    simp [mem_perp, LinearMap.BilinForm.mem_orthogonal_iff, dotProduct_comm]
  rw [e, h]
  have := Submodule.finrank_le Y
  simp at this ⊢
  omega

end Duality

section Dim

variable {k : Type} [Field k] {n : ℕ}

abbrev V (k : Type) [Field k] (n : ℕ) := Fin n → k

/-- Rank-nullity for the image of a submodule. -/
theorem finrank_map_add_inf_ker {W : Type} [AddCommGroup W] [Module k W]
    (S : Submodule k (Fin n → k)) (g : (Fin n → k) →ₗ[k] W) :
    Module.finrank k (S.map g) + Module.finrank k ↥(S ⊓ LinearMap.ker g) =
      Module.finrank k S := by
  have h := (g.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : Module.finrank k ↥(Submodule.comap S.subtype (LinearMap.ker g)) =
      Module.finrank k ↥(S ⊓ LinearMap.ker g) := by
    rw [← Submodule.finrank_map_subtype_eq S (Submodule.comap S.subtype (LinearMap.ker g)),
      Submodule.map_comap_subtype]
  rw [e] at h
  exact h

theorem finrank_map_le_of_ker {W₁ W₂ : Type} [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂]
    (S : Submodule k (Fin n → k)) (g : (Fin n → k) →ₗ[k] W₁) (h : (Fin n → k) →ₗ[k] W₂)
    (hker : ∀ v, h v = 0 → g v = 0) :
    Module.finrank k (S.map g) ≤ Module.finrank k (S.map h) := by
  have h1 := finrank_map_add_inf_ker S g
  have h2 := finrank_map_add_inf_ker S h
  have h3 : Module.finrank k ↥(S ⊓ LinearMap.ker h) ≤ Module.finrank k ↥(S ⊓ LinearMap.ker g) :=
    Submodule.finrank_mono (inf_le_inf_left _ (fun v hv => hker v hv))
  omega

theorem finrank_map_le_of_le {W : Type} [AddCommGroup W] [Module k W]
    {S T : Submodule k (Fin n → k)} (hST : S ≤ T) (g : (Fin n → k) →ₗ[k] W) :
    Module.finrank k (S.map g) ≤ Module.finrank k (T.map g) :=
  Submodule.finrank_mono (Submodule.map_mono hST)

theorem map_mkQ_sup_of_le {D B : Submodule k (Fin n → k)} (N : Submodule k (Fin n → k))
    (hD : D ≤ B) : (N ⊔ D).map B.mkQ = N.map B.mkQ := by
  rw [Submodule.map_sup]
  have : D.map B.mkQ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨d, hd, rfl⟩
    simpa using (Submodule.Quotient.mk_eq_zero B).2 (hD hd)
  rw [this, sup_bot_eq]

theorem finrank_BC {B C D : Submodule k (Fin n → k)} :
    Module.finrank k ↥(B ⊓ C) ≤ Module.finrank k D +
      Module.finrank k ↥(B.map D.mkQ ⊓ C.map D.mkQ) := by
  have h := finrank_map_add_inf_ker (B ⊓ C) D.mkQ
  rw [Submodule.ker_mkQ] at h
  have h1 : Module.finrank k ↥(B ⊓ C ⊓ D) ≤ Module.finrank k D :=
    Submodule.finrank_mono inf_le_right
  have h2 : Module.finrank k ↥((B ⊓ C).map D.mkQ) ≤
      Module.finrank k ↥(B.map D.mkQ ⊓ C.map D.mkQ) :=
    Submodule.finrank_mono (Submodule.map_inf_le _)
  omega

/-- First-factor splitting. -/
theorem finrank_split_first {B C D : Submodule k (Fin n → k)} (hB : D ≤ B) (hC : D ≤ C)
    (N : Submodule k (Fin n → k)) :
    Module.finrank k (N.map D.mkQ) ≤ Module.finrank k (N.map B.mkQ) +
      Module.finrank k (N.map C.mkQ) + Module.finrank k ↥(B.map D.mkQ ⊓ C.map D.mkQ) := by
  set N' := N ⊔ D with hN'
  have e0 := finrank_map_add_inf_ker N' D.mkQ
  rw [Submodule.ker_mkQ, map_mkQ_sup_of_le N le_rfl, inf_eq_right.2 le_sup_right] at e0
  have e1 := finrank_map_add_inf_ker N' B.mkQ
  rw [Submodule.ker_mkQ, map_mkQ_sup_of_le N hB] at e1
  have e2 := finrank_map_add_inf_ker (N' ⊓ B) C.mkQ
  rw [Submodule.ker_mkQ] at e2
  have e3 : Module.finrank k ↥((N' ⊓ B).map C.mkQ) ≤ Module.finrank k (N.map C.mkQ) := by
    rw [← map_mkQ_sup_of_le N hC]
    exact finrank_map_le_of_le inf_le_left _
  have e4 : Module.finrank k ↥(N' ⊓ B ⊓ C) ≤ Module.finrank k ↥(B ⊓ C) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_right)
  have e5 := @finrank_BC k _ n B C D
  omega

theorem perp_sup (B C : Submodule k (Fin n → k)) : perp (B ⊔ C) = perp B ⊓ perp C := by
  ext x
  simp only [Submodule.mem_inf, mem_perp]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy), fun y hy => h y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [dotProduct_add, h1 b hb, h2 c hc, add_zero]

theorem perp_anti {B D : Submodule k (Fin n → k)} (h : D ≤ B) : perp B ≤ perp D :=
  fun _ hx y hy => hx y (h hy)

/-- Second-factor splitting. -/
theorem finrank_split_second {W : Type} [AddCommGroup W] [Module k W]
    {B C D : Submodule k (Fin n → k)} (hB : D ≤ B) (hC : D ≤ C) (g : (Fin n → k) →ₗ[k] W) :
    Module.finrank k ((perp D).map g) ≤ Module.finrank k ((perp B).map g) +
      Module.finrank k ((perp C).map g) +
      Module.finrank k ↥(B.map D.mkQ ⊓ C.map D.mkQ) := by
  have hS : perp B ⊔ perp C ≤ perp D := sup_le (perp_anti hB) (perp_anti hC)
  have e1 := finrank_map_add_inf_ker (perp D) g
  have e2 := finrank_map_add_inf_ker (perp B ⊔ perp C) g
  have e3 : Module.finrank k ↥((perp B ⊔ perp C) ⊓ LinearMap.ker g) ≤
      Module.finrank k ↥(perp D ⊓ LinearMap.ker g) :=
    Submodule.finrank_mono (inf_le_inf_right _ hS)
  have e4 : Module.finrank k ((perp B ⊔ perp C).map g) ≤ Module.finrank k ((perp B).map g) +
      Module.finrank k ((perp C).map g) := by
    rw [Submodule.map_sup]; exact Submodule.finrank_add_le_finrank_add_finrank _ _
  have d1 := finrank_perp_add D
  have d2 := finrank_perp_add B
  have d3 := finrank_perp_add C
  have d4 := finrank_perp_add (B ⊔ C)
  have d5 := Submodule.finrank_sup_add_finrank_inf_eq (perp B) (perp C)
  have d6 := Submodule.finrank_sup_add_finrank_inf_eq B C
  rw [← perp_sup] at d5
  have e5 := @finrank_BC k _ n B C D
  omega

end Dim

section ProjRank

variable {k : Type} [Field k] {n : ℕ}

theorem projRank_eq (X Y : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) :
    projRank X Y M =
      Module.finrank k ((perp Y).map (X.mkQ ∘ₗ M.mulVecLin)) := by
  unfold projRank
  rw [Submodule.map_comp]

theorem projRank_mono {X X' Y Y' : Submodule k (Fin n → k)} (hX : X ≤ X') (hY : Y ≤ Y')
    (M : Matrix (Fin n) (Fin n) k) : projRank X' Y' M ≤ projRank X Y M := by
  rw [projRank_eq, projRank_eq]
  refine le_trans (finrank_map_le_of_le (perp_anti hY) _) ?_
  refine finrank_map_le_of_ker _ _ _ ?_
  intro v hv
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hv ⊢
  exact hX hv

theorem projRank_congr {X Y : Submodule k (Fin n → k)} {M M' : Matrix (Fin n) (Fin n) k}
    (h : ∀ x ∈ perp Y, M.mulVec x - M'.mulVec x ∈ X) : projRank X Y M = projRank X Y M' := by
  rw [projRank_eq, projRank_eq]
  suffices e : (perp Y).map (X.mkQ ∘ₗ M.mulVecLin) = (perp Y).map (X.mkQ ∘ₗ M'.mulVecLin) by
    rw [e]
  ext v
  simp only [Submodule.mem_map, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    exact ((Submodule.Quotient.eq X).2 (by simpa using h x hx)).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    exact ((Submodule.Quotient.eq X).2 (by simpa using h x hx))

theorem projRank_add_le (X Y : Submodule k (Fin n → k)) (M N : Matrix (Fin n) (Fin n) k) :
    projRank X Y (M + N) ≤ projRank X Y M + projRank X Y N := by
  rw [projRank_eq, projRank_eq, projRank_eq]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, ?_⟩
  simp [Matrix.add_mulVec]

theorem projRank_neg (X Y : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) :
    projRank X Y (-M) = projRank X Y M := by
  have key : ∀ M : Matrix (Fin n) (Fin n) k, projRank X Y (-M) ≤ projRank X Y M := by
    intro M
    rw [projRank_eq, projRank_eq]
    refine finrank_map_le_of_ker _ _ _ ?_
    intro v hv
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.neg_mulVec]
    exact X.neg_mem hv
  exact le_antisymm (key M) (by simpa using key (-M))

theorem projRank_sub_le (X Y : Submodule k (Fin n → k)) (M N : Matrix (Fin n) (Fin n) k) :
    projRank X Y (M - N) ≤ projRank X Y M + projRank X Y N := by
  rw [sub_eq_add_neg]
  have := projRank_add_le X Y M (-N)
  rwa [projRank_neg] at this

theorem projRank_zero_of_range (X Y : Submodule k (Fin n → k)) (N : Matrix (Fin n) (Fin n) k)
    (hN : ∀ x, N.mulVec x ∈ X) : projRank X Y N = 0 := by
  rw [projRank_eq]
  have : (perp Y).map (X.mkQ ∘ₗ N.mulVecLin) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, _, rfl⟩
    simpa using (Submodule.Quotient.mk_eq_zero X).2 (hN x)
  rw [this]; simp

/-- first-factor split for `projRank`. -/
theorem projRank_split_first {B C D : Submodule k (Fin n → k)} (hB : D ≤ B) (hC : D ≤ C)
    (Y : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) :
    projRank D Y M ≤ projRank B Y M + projRank C Y M +
      Module.finrank k ↥(B.map D.mkQ ⊓ C.map D.mkQ) := by
  unfold projRank
  exact finrank_split_first hB hC _

theorem projRank_split_second {B C D : Submodule k (Fin n → k)} (hB : D ≤ B) (hC : D ≤ C)
    (X : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) :
    projRank X D M ≤ projRank X B M + projRank X C M +
      Module.finrank k ↥(B.map D.mkQ ⊓ C.map D.mkQ) := by
  rw [projRank_eq, projRank_eq, projRank_eq]
  exact finrank_split_second hB hC _

theorem projRank_bot_bot (M : Matrix (Fin n) (Fin n) k) : projRank ⊥ ⊥ M = M.rank := by
  rw [projRank_eq, ← Matrix.finrank_range_mulVecLin]
  have hp : perp (⊥ : Submodule k (Fin n → k)) = ⊤ := by
    ext x; simp [mem_perp]
  rw [hp, Submodule.map_comp, ← LinearMap.range_eq_map]
  have h := finrank_map_add_inf_ker (LinearMap.range M.mulVecLin)
    (Submodule.mkQ (⊥ : Submodule k (Fin n → k)))
  rw [Submodule.ker_mkQ, inf_bot_eq, finrank_bot] at h
  omega

end ProjRank

section Lift

variable {k : Type} [Field k] {n : ℕ}

theorem exists_retraction (A B : Submodule k (Fin n → k)) :
    ∃ Q : (Fin n → k) →ₗ[k] (Fin n → k), (∀ v, Q v ∈ A) ∧ (∀ b ∈ B, Q b = 0) ∧
      (∀ a ∈ A, a - Q a ∈ B) := by
  let T : A →ₗ[k] ((Fin n → k) ⧸ B) := B.mkQ ∘ₗ A.subtype
  obtain ⟨σ, hσ⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict T)
  obtain ⟨ρ, hρ⟩ := (LinearMap.range T).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨A.subtype ∘ₗ σ ∘ₗ ρ ∘ₗ B.mkQ, fun v => by simp, fun b hb => ?_, fun a ha => ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero B).2 hb]
  · have h1 : ρ (B.mkQ a) = T.rangeRestrict ⟨a, ha⟩ := by
      have : B.mkQ a = (LinearMap.range T).subtype (T.rangeRestrict ⟨a, ha⟩) := by
        simp [T]
      rw [this]
      exact congrArg (fun f => f (T.rangeRestrict ⟨a, ha⟩)) hρ
    have h2 : T (σ (T.rangeRestrict ⟨a, ha⟩)) = B.mkQ a := by
      have := congrArg (fun f => ((f (T.rangeRestrict ⟨a, ha⟩)) : (Fin n → k) ⧸ B)) hσ
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at this
      simpa [T] using this
    have h3 : B.mkQ (A.subtype (σ (ρ (B.mkQ a)))) = B.mkQ a := by
      rw [h1]
      simpa [T] using h2
    have := (Submodule.Quotient.eq B).1 h3.symm
    simpa using this

theorem mulVec_toMatrix' (Q : (Fin n → k) →ₗ[k] (Fin n → k)) (v : Fin n → k) :
    (LinearMap.toMatrix' Q).mulVec v = Q v := by
  rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']

theorem lift_pointwise (A B C : Submodule k (Fin n → k)) (K : Matrix (Fin n) (Fin n) k) :
    ∃ J : Matrix (Fin n) (Fin n) k, InTensor A J ∧
      projRank B C (K - J) ≤ projRank (A ⊔ B) C K + projRank B (A ⊔ C) K := by
  obtain ⟨Q1, h1a, h1b, h1c⟩ := exists_retraction A B
  obtain ⟨Q2, h2a, h2b, h2c⟩ := exists_retraction A C
  set q1 := LinearMap.toMatrix' Q1 with hq1
  set q2 := LinearMap.toMatrix' Q2 with hq2
  have m1 : ∀ v, q1.mulVec v = Q1 v := mulVec_toMatrix' Q1
  have m2 : ∀ v, q2.mulVec v = Q2 v := mulVec_toMatrix' Q2
  refine ⟨q1 * K * q2.transpose, ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, m1]; exact h1a _
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, m2]; exact h2a _
  · -- the estimate
    set T1 := (perp C).map (B.mkQ ∘ₗ ((LinearMap.id - Q1) ∘ₗ K.mulVecLin)) with hT1
    set T2 := (perp (A ⊔ C)).map (B.mkQ ∘ₗ (Q1 ∘ₗ K.mulVecLin)) with hT2
    have hle : (perp C).map (B.mkQ ∘ₗ (K - q1 * K * q2.transpose).mulVecLin) ≤ T1 ⊔ T2 := by
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _,
        ⟨x - q2.transpose.mulVec x, ?_, rfl⟩, ?_⟩
      · rw [perp_sup]
        have hx' := mem_perp.1 hx
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_sub,
            m2]
          exact hx' _ (h2c y hy)
        · rw [sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← dotProduct_sub,
            m2, h2b y hy, sub_zero]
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
      rw [← hab, map_add, h1b b hb]
      have := B.add_mem (h1c a ha) hb
      convert this using 1
      abel
    have f2 : Module.finrank k T2 ≤ projRank B (A ⊔ C) K := by
      rw [projRank_eq]
      refine finrank_map_le_of_ker _ _ _ ?_
      intro v hv
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Matrix.mulVecLin_apply] at hv ⊢
      rw [h1b _ hv]; exact B.zero_mem
    rw [projRank_eq]
    calc _ ≤ Module.finrank k ↥(T1 ⊔ T2) := Submodule.finrank_mono hle
      _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add f1 f2

end Lift

section Exp

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem expect2_le {f g : G → G → ℝ} (h : ∀ a b, f a b ≤ g a b) :
    (𝔼 a : G, 𝔼 b : G, f a b) ≤ 𝔼 a : G, 𝔼 b : G, g a b :=
  Finset.expect_le_expect (fun a _ => Finset.expect_le_expect (fun b _ => h a b))

theorem expect2_add (f g : G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, (f a b + g a b)) = (𝔼 a : G, 𝔼 b : G, f a b) + 𝔼 a : G, 𝔼 b : G, g a b := by
  rw [← expect_add']
  exact Finset.expect_congr rfl (fun a _ => expect_add' _ _)

/-- Reparametrization of the pair `(a, b)` by an equivalence. -/
theorem expect2_equiv (e : G × G ≃ G × G) (f : G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, f (e (a, b)).1 (e (a, b)).2) = 𝔼 a : G, 𝔼 b : G, f a b := by
  have h1 : (𝔼 a : G, 𝔼 b : G, f (e (a, b)).1 (e (a, b)).2) =
      𝔼 x : G × G, f (e x).1 (e x).2 := by
    have := Finset.expect_product' (Finset.univ : Finset G) (Finset.univ : Finset G)
      (fun a b => f (e (a, b)).1 (e (a, b)).2)
    simpa using this.symm
  have h2 : (𝔼 a : G, 𝔼 b : G, f a b) = 𝔼 x : G × G, f x.1 x.2 := by
    have := Finset.expect_product' (Finset.univ : Finset G) (Finset.univ : Finset G) f
    simpa using this.symm
  rw [h1, h2]
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end Exp

section Step3

/-- **Step (3)**, proved: telescoping retractions, `C₃ = 2 C₂`. -/
theorem step3_lift_proof :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k) (lam : ℝ) (U : G → Submodule k (Fin n → k)),
        CutEst P U (C₂ * lam * meanTri P) →
          ∃ J : G → G → Matrix (Fin n) (Fin n) k,
            (∀ a b, InTensor (U a) (J a b)) ∧ LiftEst P U J (C₃ * lam * meanTri P) := by
  intro C₂ hC₂
  refine ⟨2 * C₂, by positivity, ?_⟩
  intro k _ G _ _ n P lam U hcut
  have hex : ∀ a b : G, ∃ J : Matrix (Fin n) (Fin n) k, InTensor (U a) J ∧
      projRank (U b) (U (-a - b)) (tri P a b - J) ≤
        projRank (U a ⊔ U b) (U (-a - b)) (tri P a b) +
          projRank (U b) (U a ⊔ U (-a - b)) (tri P a b) :=
    fun a b => lift_pointwise _ _ _ _
  choose J hJ hJ2 using hex
  refine ⟨J, hJ, ?_⟩
  obtain ⟨-, -, h3, -, -, h6⟩ := hcut
  unfold LiftEst
  calc (𝔼 a : G, 𝔼 b : G, (projRank (U b) (U (-a - b)) (tri P a b - J a b) : ℝ))
      ≤ 𝔼 a : G, 𝔼 b : G, ((projRank (U a ⊔ U b) (U (-a - b)) (tri P a b) : ℝ) +
          (projRank (U b) (U a ⊔ U (-a - b)) (tri P a b) : ℝ)) :=
        expect2_le (fun a b => by exact_mod_cast hJ2 a b)
    _ = _ := expect2_add _ _
    _ ≤ C₂ * lam * meanTri P + C₂ * lam * meanTri P := add_le_add h6 h3
    _ = 2 * C₂ * lam * meanTri P := by ring


end Step3

section Step4bPoint

variable {k : Type} [Field k] {n : ℕ}

theorem InTensor.mulVec_eq_zero {A : Submodule k (Fin n → k)} {J : Matrix (Fin n) (Fin n) k}
    (h : InTensor A J) {x : Fin n → k} (hx : x ∈ perp A) : J.mulVec x = 0 := by
  ext i
  have h1 := mem_perp.1 hx _ (h.2 (Pi.single i 1))
  have h2 : J.transpose.mulVec (Pi.single i 1) = J i := by
    ext j; simp [Matrix.mulVec_single_one]
  rw [h2] at h1
  simpa [Matrix.mulVec, dotProduct_comm] using h1

theorem projRank_sub_sub_of_tensor {X Y Uj Uk : Submodule k (Fin n → k)} (hj : Uj ≤ X) (hk : Uk ≤ Y)
    (M Jj Jk : Matrix (Fin n) (Fin n) k) (hJj : InTensor Uj Jj) (hJk : InTensor Uk Jk) :
    projRank X Y (M - Jj - Jk) = projRank X Y M := by
  refine projRank_congr (fun x hx => ?_)
  have h2 : Jk.mulVec x = 0 := InTensor.mulVec_eq_zero hJk (fun y hy => hx y (hk hy))
  have h1 : Jj.mulVec x ∈ X := hj (hJj.1 x)
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, h2, sub_zero, sub_sub_cancel_left]
  exact X.neg_mem h1

/-- The cut estimate for the corrected triangle. -/
theorem cut_bound (D Uj Uk : Submodule k (Fin n → k)) (K Ji Ji' Jj Jk : Matrix (Fin n) (Fin n) k)
    (hj : InTensor Uj Jj) (hk : InTensor Uk Jk) :
    projRank (Uj ⊔ D) (Uk ⊔ D) (K - Ji' - Jj - Jk) ≤
      projRank Uj Uk (K - Ji) + projRank D D (Ji - Ji') := by
  rw [projRank_sub_sub_of_tensor le_sup_left le_sup_left _ _ _ hj hk]
  have e : K - Ji' = (K - Ji) + (Ji - Ji') := by abel
  rw [e]
  refine (projRank_add_le _ _ _ _).trans (Nat.add_le_add (projRank_mono le_sup_left le_sup_left _)
    (projRank_mono le_sup_right le_sup_right _))

theorem map_sup_self (U D : Submodule k (Fin n → k)) : (U ⊔ D).map D.mkQ = U.map D.mkQ := by
  rw [Submodule.map_sup]
  have : D.map D.mkQ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨d, hd, rfl⟩
    simpa using (Submodule.Quotient.mk_eq_zero D).2 hd
  rw [this, sup_bot_eq]

/-- Recovering the rank from the four mixed cuts and three intersections. -/
theorem split_all (D U1 U2 U3 : Submodule k (Fin n → k)) (E : Matrix (Fin n) (Fin n) k) :
    projRank D D E ≤ projRank (U1 ⊔ D) (U2 ⊔ D) E + projRank (U1 ⊔ D) (U3 ⊔ D) E +
      projRank (U2 ⊔ D) (U1 ⊔ D) E + projRank (U2 ⊔ D) (U3 ⊔ D) E +
      Module.finrank k ↥(U1.map D.mkQ ⊓ U2.map D.mkQ) +
      Module.finrank k ↥(U2.map D.mkQ ⊓ U3.map D.mkQ) +
      Module.finrank k ↥(U1.map D.mkQ ⊓ U3.map D.mkQ) := by
  have h1 := projRank_split_first (B := U1 ⊔ D) (C := U2 ⊔ D) le_sup_right le_sup_right D E
  have h2 := projRank_split_second (B := U2 ⊔ D) (C := U3 ⊔ D) le_sup_right le_sup_right (U1 ⊔ D) E
  have h3 := projRank_split_second (B := U1 ⊔ D) (C := U3 ⊔ D) le_sup_right le_sup_right (U2 ⊔ D) E
  rw [map_sup_self, map_sup_self] at h1 h2 h3
  omega

end Step4bPoint

section Step4bAvg

variable {k : Type} [Field k] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- lift term -/
def Lt (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k))
    (J : G → G → Matrix (Fin n) (Fin n) k) (x y : G) : ℝ :=
  (projRank (U y) (U (-x - y)) (tri P x y - J x y) : ℝ)

/-- comparison term -/
def Dl (D : Submodule k (Fin n → k)) (J : G → G → Matrix (Fin n) (Fin n) k) (x y t : G) : ℝ :=
  (projRank D D (J x y - J x t) : ℝ)

/-- intersection term -/
def Iq (U : G → Submodule k (Fin n → k)) (D : Submodule k (Fin n → k)) (x y : G) : ℝ :=
  (Module.finrank k ↥((U x).map D.mkQ ⊓ (U y).map D.mkQ) : ℝ)

/-- the corrected triangle -/
def Et (P : G → Matrix (Fin n) (Fin n) k) (J : G → G → Matrix (Fin n) (Fin n) k) (a b t : G) :
    Matrix (Fin n) (Fin n) k :=
  P a + P b + P (-a - b) - J a t - J b t - J (-a - b) t

theorem cut_pt (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k))
    (J : G → G → Matrix (Fin n) (Fin n) k) (hJ : ∀ a b, InTensor (U a) (J a b))
    (D : Submodule k (Fin n → k)) (x y z t : G) (hz : -x - y = z) :
    (projRank (U y ⊔ D) (U z ⊔ D) (P x + P y + P z - J x t - J y t - J z t) : ℝ) ≤
      Lt P U J x y + Dl D J x y t := by
  subst hz
  have := cut_bound D (U y) (U (-x - y)) (tri P x y) (J x y) (J x t) (J y t) (J (-x - y) t)
    (hJ y t) (hJ (-x - y) t)
  unfold Lt Dl
  exact_mod_cast this

theorem pt_bound (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k))
    (J : G → G → Matrix (Fin n) (Fin n) k) (hJ : ∀ a b, InTensor (U a) (J a b))
    (D : Submodule k (Fin n → k)) (a b t : G) :
    (projRank D D (Et P J a b t) : ℝ) ≤
      (Lt P U J (-a - b) a + Dl D J (-a - b) a t) + (Lt P U J b a + Dl D J b a t) +
      (Lt P U J (-a - b) b + Dl D J (-a - b) b t) + (Lt P U J a b + Dl D J a b t) +
      Iq U D a b + Iq U D b (-a - b) + Iq U D a (-a - b) := by
  have s := split_all D (U a) (U b) (U (-a - b)) (Et P J a b t)
  have s' : (projRank D D (Et P J a b t) : ℝ) ≤
      (projRank (U a ⊔ D) (U b ⊔ D) (Et P J a b t) : ℝ) +
      (projRank (U a ⊔ D) (U (-a - b) ⊔ D) (Et P J a b t) : ℝ) +
      (projRank (U b ⊔ D) (U a ⊔ D) (Et P J a b t) : ℝ) +
      (projRank (U b ⊔ D) (U (-a - b) ⊔ D) (Et P J a b t) : ℝ) +
      (Module.finrank k ↥((U a).map D.mkQ ⊓ (U b).map D.mkQ) : ℝ) +
      (Module.finrank k ↥((U b).map D.mkQ ⊓ (U (-a - b)).map D.mkQ) : ℝ) +
      (Module.finrank k ↥((U a).map D.mkQ ⊓ (U (-a - b)).map D.mkQ) : ℝ) := by
    exact_mod_cast s
  have c12 := cut_pt P U J hJ D (-a - b) a b t (by abel)
  have c13 := cut_pt P U J hJ D b a (-a - b) t (by abel)
  have c21 := cut_pt P U J hJ D (-a - b) b a t (by abel)
  have c23 := cut_pt P U J hJ D a b (-a - b) t rfl
  have e12 : P (-a - b) + P a + P b - J (-a - b) t - J a t - J b t = Et P J a b t := by
    unfold Et; abel
  have e13 : P b + P a + P (-a - b) - J b t - J a t - J (-a - b) t = Et P J a b t := by
    unfold Et; abel
  have e21 : P (-a - b) + P b + P a - J (-a - b) t - J b t - J a t = Et P J a b t := by
    unfold Et; abel
  have e23 : P a + P b + P (-a - b) - J a t - J b t - J (-a - b) t = Et P J a b t := rfl
  rw [e12] at c12
  rw [e13] at c13
  rw [e21] at c21
  rw [e23] at c23
  unfold Iq
  linarith

section Equivs

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `(a,b) ↦ (-a-b, a)` -/
def eA : G × G ≃ G × G where
  toFun p := (-p.1 - p.2, p.1)
  invFun p := (p.2, -p.1 - p.2)
  left_inv p := by ext <;> simp <;> abel
  right_inv p := by ext <;> simp <;> abel

/-- `(a,b) ↦ (-a-b, b)` -/
def eC : G × G ≃ G × G where
  toFun p := (-p.1 - p.2, p.2)
  invFun p := (-p.1 - p.2, p.2)
  left_inv p := by ext <;> simp <;> abel
  right_inv p := by ext <;> simp <;> abel

/-- `(a,b) ↦ (b, -a-b)` -/
def eD : G × G ≃ G × G where
  toFun p := (p.2, -p.1 - p.2)
  invFun p := (-p.1 - p.2, p.1)
  left_inv p := by ext <;> simp <;> abel
  right_inv p := by ext <;> simp <;> abel

/-- `(a,b) ↦ (a, -a-b)` -/
def eE : G × G ≃ G × G where
  toFun p := (p.1, -p.1 - p.2)
  invFun p := (p.1, -p.1 - p.2)
  left_inv p := by ext <;> simp <;> abel
  right_inv p := by ext <;> simp <;> abel

theorem expect3_equiv (e : G × G ≃ G × G) (H : G → G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, H (e (a, b)).1 (e (a, b)).2 t) = 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, H a b t :=
  expect2_equiv e (fun x y => 𝔼 t : G, H x y t)

theorem expect3_const (F : G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, F a b) = 𝔼 a : G, 𝔼 b : G, F a b := by
  simp [Finset.expect_const Finset.univ_nonempty]

end Equivs

theorem avg_bound (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k))
    (J : G → G → Matrix (Fin n) (Fin n) k) (hJ : ∀ a b, InTensor (U a) (J a b))
    (D : Submodule k (Fin n → k)) (c3 c4 : ℝ) (hlift : LiftEst P U J c3)
    (hI : (𝔼 a : G, 𝔼 b : G, (Module.finrank k ↥((U a).map D.mkQ ⊓ (U b).map D.mkQ) : ℝ)) ≤ c4)
    (hΔ : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤ c4) :
    (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (Et P J a b t) : ℝ)) ≤ 4 * c3 + 7 * c4 := by
  have key := Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun a _ =>
    Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun b _ =>
    Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun t _ => pt_bound P U J hJ D a b t)))
  simp only [Finset.expect_add_distrib] at key
  have hL : (𝔼 a : G, 𝔼 b : G, Lt P U J a b) ≤ c3 := hlift
  have hI' : (𝔼 a : G, 𝔼 b : G, Iq U D a b) ≤ c4 := hI
  have hΔ' : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J a b t) ≤ c4 := hΔ
  have l1 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Lt P U J (-a - b) a) = 𝔼 a : G, 𝔼 b : G, Lt P U J a b :=
    (expect3_equiv eA (fun x y _ => Lt P U J x y)).trans (expect3_const _)
  have l2 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Lt P U J b a) = 𝔼 a : G, 𝔼 b : G, Lt P U J a b :=
    (expect3_equiv (Equiv.prodComm G G) (fun x y _ => Lt P U J x y)).trans (expect3_const _)
  have l3 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Lt P U J (-a - b) b) = 𝔼 a : G, 𝔼 b : G, Lt P U J a b :=
    (expect3_equiv eC (fun x y _ => Lt P U J x y)).trans (expect3_const _)
  have l4 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Lt P U J a b) = 𝔼 a : G, 𝔼 b : G, Lt P U J a b :=
    expect3_const _
  have d1 : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J (-a - b) a t) = 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J a b t :=
    expect3_equiv eA (fun x y t => Dl D J x y t)
  have d2 : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J b a t) = 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J a b t :=
    expect3_equiv (Equiv.prodComm G G) (fun x y t => Dl D J x y t)
  have d3 : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J (-a - b) b t) = 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Dl D J a b t :=
    expect3_equiv eC (fun x y t => Dl D J x y t)
  have i1 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Iq U D a b) = 𝔼 a : G, 𝔼 b : G, Iq U D a b :=
    expect3_const _
  have i2 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Iq U D b (-a - b)) = 𝔼 a : G, 𝔼 b : G, Iq U D a b :=
    (expect3_equiv eD (fun x y _ => Iq U D x y)).trans (expect3_const _)
  have i3 : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Iq U D a (-a - b)) = 𝔼 a : G, 𝔼 b : G, Iq U D a b :=
    (expect3_equiv eE (fun x y _ => Iq U D x y)).trans (expect3_const _)
  have hP : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (Et P J a b t) : ℝ)) ≤ _ := key
  linarith

end Step4bAvg

section Step4b

variable {k : Type} [Field k] {n : ℕ}

theorem rank_le_of_range (W : Submodule k (Fin n → k)) (N : Matrix (Fin n) (Fin n) k)
    (h : ∀ x, N.mulVec x ∈ W) : N.rank ≤ Module.finrank k W := by
  rw [← Matrix.finrank_range_mulVecLin]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  exact h x

/-- A linear projection `S` with kernel `D`, and the rank bound for `S E Sᵀ`. -/
theorem exists_proj (D : Submodule k (Fin n → k)) :
    ∃ S : Matrix (Fin n) (Fin n) k, (∀ v, v - S.mulVec v ∈ D) ∧ (∀ d ∈ D, S.mulVec d = 0) ∧
      ∀ E : Matrix (Fin n) (Fin n) k, (S * E * S.transpose).rank ≤ projRank D D E := by
  obtain ⟨σ, hσ⟩ := D.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ D)
  set Q : (Fin n → k) →ₗ[k] (Fin n → k) := σ ∘ₗ D.mkQ with hQ
  set S := LinearMap.toMatrix' Q with hS
  have m : ∀ v, S.mulVec v = Q v := mulVec_toMatrix' Q
  have hQv : ∀ v, D.mkQ (Q v) = D.mkQ v := by
    intro v
    have := congrArg (fun f => f (D.mkQ v)) hσ
    simpa [hQ] using this
  have hz : ∀ d ∈ D, S.mulVec d = 0 := by
    intro d hd
    rw [m]
    simp [hQ, (Submodule.Quotient.mk_eq_zero D).2 hd]
  refine ⟨S, fun v => ?_, hz, fun E => ?_⟩
  · rw [m]
    exact (Submodule.Quotient.eq D).1 (hQv v).symm
  · rw [← Matrix.finrank_range_mulVecLin, projRank_eq]
    refine le_trans (Submodule.finrank_mono ?_)
      (Submodule.finrank_map_le σ ((perp D).map (D.mkQ ∘ₗ E.mulVecLin)))
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨S.transpose.mulVec x, ?_, rfl⟩, ?_⟩
    · show _ ∈ perp D
      refine mem_perp.2 (fun d hd => ?_)
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hz d hd, dotProduct_zero]
    · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, m]
      simp [hQ]

end Step4b

section Step4bMain

/-- **Step (4b)**, proved: recover `F` by fixing one `t` and projecting. -/
theorem step4b_recover_proof :
    ∀ C₁ C₃ C₄ : ℝ, 0 < C₁ → 0 < C₃ → 0 < C₄ → ∃ C₅ C₆ : ℝ, 0 < C₅ ∧ 0 < C₆ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k) (lam : ℝ), 0 < lam → lam < 1 →
        ∀ U : G → Submodule k (Fin n → k),
          (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ C₁ * lam⁻¹ * meanTri P →
          ∀ J : G → G → Matrix (Fin n) (Fin n) k,
            (∀ a b, InTensor (U a) (J a b)) → LiftEst P U J (C₃ * lam * meanTri P) →
          ∀ D : Submodule k (Fin n → k),
            (Module.finrank k D : ℝ) ≤ C₄ * (lam ^ 3)⁻¹ * meanTri P →
            (𝔼 a : G, 𝔼 b : G,
              (Module.finrank k (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                Submodule k ((Fin n → k) ⧸ D))) : ℝ)) ≤ C₄ * lam * meanTri P →
            (𝔼 a : G, 𝔼 b : G, 𝔼 t : G,
              (projRank D D (J a b - J a t) : ℝ)) ≤ C₄ * lam * meanTri P →
          ∃ F : G → Matrix (Fin n) (Fin n) k,
            (𝔼 h : G, ((P h - F h).rank : ℝ)) ≤ C₅ * (lam ^ 3)⁻¹ * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ)) ≤ C₆ * lam * meanTri P := by
  intro C₁ C₃ C₄ h1 h3 h4
  refine ⟨2 * C₄ + C₁, 4 * C₃ + 7 * C₄, by positivity, by positivity, ?_⟩
  intro k _ G _ _ n P lam hl0 hl1 U hdim J hJ hlift D hD hI hΔ
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_proj D
  have hr : 0 ≤ meanTri P :=
    Finset.expect_nonneg (fun a _ => Finset.expect_nonneg (fun b _ => Nat.cast_nonneg _))
  have havg := avg_bound P U J hJ D _ _ hlift hI hΔ
  -- fix one `t`
  obtain ⟨t0, ht0⟩ : ∃ t0 : G, (𝔼 a : G, 𝔼 b : G, (projRank D D (Et P J a b t0) : ℝ)) ≤
      4 * (C₃ * lam * meanTri P) + 7 * (C₄ * lam * meanTri P) := by
    by_contra hcon
    push_neg at hcon
    have hc : (𝔼 t : G, (4 * (C₃ * lam * meanTri P) + 7 * (C₄ * lam * meanTri P))) <
        𝔼 t : G, 𝔼 a : G, 𝔼 b : G, (projRank D D (Et P J a b t) : ℝ) :=
      Finset.expect_lt_expect (fun t _ => (hcon t).le) ⟨0, Finset.mem_univ _, hcon 0⟩
    have hcomm : (𝔼 t : G, 𝔼 a : G, 𝔼 b : G, (projRank D D (Et P J a b t) : ℝ)) =
        𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (Et P J a b t) : ℝ) := by
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl (fun a _ => ?_)
      rw [Finset.expect_comm]
    rw [hcomm, Finset.expect_const Finset.univ_nonempty] at hc
    linarith
  set F : G → Matrix (Fin n) (Fin n) k := fun h => S * (P h - J h t0) * S.transpose with hF
  refine ⟨F, ?_, ?_⟩
  · -- distance
    have hone : (1 - S : Matrix (Fin n) (Fin n) k).rank ≤ Module.finrank k D :=
      rank_le_of_range D _ (fun x => by simpa [Matrix.sub_mulVec] using hS1 x)
    have hpt : ∀ h, ((P h - F h).rank : ℝ) ≤
        2 * (Module.finrank k D : ℝ) + (Module.finrank k (U h) : ℝ) := by
      intro h
      have e : P h - F h = (1 - S) * P h + S * P h * (1 - S).transpose +
          S * J h t0 * S.transpose := by
        simp only [hF, Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
        abel
      have r1 : ((1 - S) * P h).rank ≤ Module.finrank k D :=
        (Matrix.rank_mul_le_left _ _).trans hone
      have r2 : (S * P h * (1 - S).transpose).rank ≤ Module.finrank k D := by
        refine (Matrix.rank_mul_le_right _ _).trans ?_
        rw [Matrix.rank_transpose]; exact hone
      have r3 : (S * J h t0 * S.transpose).rank ≤ Module.finrank k (U h) := by
        refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
        exact rank_le_of_range _ _ (hJ h t0).1
      rw [e]
      have a1 := rk_add_le ((1 - S) * P h + S * P h * (1 - S).transpose) (S * J h t0 * S.transpose)
      have a2 := rk_add_le ((1 - S) * P h) (S * P h * (1 - S).transpose)
      have c1 : (((1 - S) * P h).rank : ℝ) ≤ Module.finrank k D := by exact_mod_cast r1
      have c2 : ((S * P h * (1 - S).transpose).rank : ℝ) ≤ Module.finrank k D := by
        exact_mod_cast r2
      have c3 : ((S * J h t0 * S.transpose).rank : ℝ) ≤ Module.finrank k (U h) := by
        exact_mod_cast r3
      linarith
    have hl3 : lam ^ 3 ≤ lam := by
      have : lam ^ 3 = lam * (lam * lam) := by ring
      nlinarith [mul_pos hl0 hl0]
    have hinv : lam⁻¹ ≤ (lam ^ 3)⁻¹ := inv_anti₀ (by positivity) hl3
    calc (𝔼 h : G, ((P h - F h).rank : ℝ))
        ≤ 𝔼 h : G, (2 * (Module.finrank k D : ℝ) + (Module.finrank k (U h) : ℝ)) :=
          expect_le' hpt
      _ = 2 * (Module.finrank k D : ℝ) + 𝔼 h : G, (Module.finrank k (U h) : ℝ) := by
          rw [expect_add', Finset.expect_const Finset.univ_nonempty]
      _ ≤ 2 * (C₄ * (lam ^ 3)⁻¹ * meanTri P) + C₁ * lam⁻¹ * meanTri P := by linarith
      _ ≤ 2 * (C₄ * (lam ^ 3)⁻¹ * meanTri P) + C₁ * (lam ^ 3)⁻¹ * meanTri P := by
          have := mul_le_mul_of_nonneg_left hinv h1.le
          nlinarith
      _ = (2 * C₄ + C₁) * (lam ^ 3)⁻¹ * meanTri P := by ring
  · -- triangle
    have hpt : ∀ a b, ((tri F a b).rank : ℝ) ≤ (projRank D D (Et P J a b t0) : ℝ) := by
      intro a b
      have e : tri F a b = S * Et P J a b t0 * S.transpose := by
        have : tri F a b = S * ((P a - J a t0) + (P b - J b t0) + (P (-a - b) - J (-a - b) t0)) *
            S.transpose := by
          simp only [tri, hF, Matrix.mul_add, Matrix.add_mul]
        rw [this]
        congr 2
        unfold Et; abel
      rw [e]
      exact_mod_cast hS3 _
    calc (𝔼 a : G, 𝔼 b : G, ((tri F a b).rank : ℝ))
        ≤ 𝔼 a : G, 𝔼 b : G, (projRank D D (Et P J a b t0) : ℝ) := expect2_le hpt
      _ ≤ _ := ht0
      _ = (4 * C₃ + 7 * C₄) * lam * meanTri P := by ring


end Step4bMain

end RestrictedKAP.PIT.AppASteps.Easy
