module

public import RestrictedKAP.PIT.AppAEasy

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppASteps.Hard

open RestrictedKAP.PIT Matrix RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Easy

section Pointwise

variable {k : Type} [Field k] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

theorem InTensor.sub' {A : Submodule k (Fin n → k)} {M N : Matrix (Fin n) (Fin n) k}
    (hM : InTensor A M) (hN : InTensor A N) : InTensor A (M - N) :=
  ⟨fun x => by rw [Matrix.sub_mulVec]; exact A.sub_mem (hM.1 x) (hN.1 x),
   fun x => by rw [Matrix.transpose_sub, Matrix.sub_mulVec]; exact A.sub_mem (hM.2 x) (hN.2 x)⟩

theorem projRank_zero_of_perp (X Y : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k)
    (h : ∀ x ∈ perp Y, M.mulVec x ∈ X) : projRank X Y M = 0 := by
  rw [projRank_congr (M' := 0) (fun x hx => by simpa using h x hx)]
  exact projRank_zero_of_range X Y 0 (fun x => by simp)

theorem projRank_DD_le (A L R D : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k)
    (hM : InTensor A M) :
    projRank D D M ≤ projRank (L ⊔ D) (R ⊔ D) M +
      Module.finrank k ↥(A.map D.mkQ ⊓ L.map D.mkQ) +
      Module.finrank k ↥(A.map D.mkQ ⊓ R.map D.mkQ) := by
  have h1 := projRank_split_first (B := L ⊔ D) (C := A ⊔ D) le_sup_right le_sup_right D M
  have h2 := projRank_split_second (B := R ⊔ D) (C := A ⊔ D) le_sup_right le_sup_right (L ⊔ D) M
  have z1 : projRank (A ⊔ D) D M = 0 :=
    projRank_zero_of_range _ _ _ (fun x => Submodule.mem_sup_left (hM.1 x))
  have z2 : projRank (L ⊔ D) (A ⊔ D) M = 0 := by
    refine projRank_zero_of_perp _ _ _ (fun x hx => ?_)
    rw [InTensor.mulVec_eq_zero hM (perp_anti le_sup_left hx)]
    exact Submodule.zero_mem _
  have e1 : (L ⊔ D).map D.mkQ ⊓ (A ⊔ D).map D.mkQ = A.map D.mkQ ⊓ L.map D.mkQ := by
    rw [map_sup_self, map_sup_self, inf_comm]
  have e2 : (R ⊔ D).map D.mkQ ⊓ (A ⊔ D).map D.mkQ = A.map D.mkQ ⊓ R.map D.mkQ := by
    rw [map_sup_self, map_sup_self, inf_comm]
  rw [e1, z1] at h1
  rw [e2, z2] at h2
  omega

/-- `L = U b + U t + U (t - b)`. -/
def Bf (U : G → Submodule k (Fin n → k)) (x y : G) : Submodule k (Fin n → k) :=
  U x ⊔ U y ⊔ U (y - x)

def C4 (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k)) (x y : G) : ℝ :=
  (projRank (U x ⊔ U (-x - y)) (U y) (tri P x y) : ℝ)

def C3 (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k)) (x y : G) : ℝ :=
  (projRank (U y) (U x ⊔ U (-x - y)) (tri P x y) : ℝ)

def Iz (U : G → Submodule k (Fin n → k)) (D : Submodule k (Fin n → k)) (a b t : G) : ℝ :=
  (Module.finrank k ↥((U a).map D.mkQ ⊓ (Bf U b t).map D.mkQ) : ℝ)

theorem cocycle (P : G → Matrix (Fin n) (Fin n) k) (hPo : ∀ h, P (-h) = - P h) (a b t : G) :
    tri P a b - tri P a t = tri P b (t - b) - tri P (a + b) (t - b) := by
  have h1 : -b - (t - b) = -t := by abel
  have h2 : -(a + b) - (t - b) = -a - t := by abel
  have h3 : P (-a - b) = - P (a + b) := by rw [← hPo]; congr 1; abel
  simp only [tri, h1, h2, hPo t, h3]
  abel

theorem pt4a (P : G → Matrix (Fin n) (Fin n) k) (hPo : ∀ h, P (-h) = - P h)
    (U : G → Submodule k (Fin n → k)) (hU : ∀ h, U (-h) = U h)
    (J : G → G → Matrix (Fin n) (Fin n) k) (hJ : ∀ a b, InTensor (U a) (J a b))
    (D : Submodule k (Fin n → k)) (a b t : G) :
    (projRank D D (J a b - J a t) : ℝ) ≤
      (Lt P U J a b + Lt P U J a t) + C4 P U b (t - b) + C3 P U (a + b) (t - b) +
        Iz U D a b t + Iz U D a (a + b) (a + t) := by
  have hM : InTensor (U a) (J a b - J a t) := InTensor.sub' (hJ a b) (hJ a t)
  have key := projRank_DD_le (U a) (Bf U b t) (Bf U (a + b) (a + t)) D _ hM
  have mono := projRank_mono (M := J a b - J a t) (le_sup_left : Bf U b t ≤ Bf U b t ⊔ D)
    (le_sup_left : Bf U (a + b) (a + t) ≤ Bf U (a + b) (a + t) ⊔ D)
  have hh : (a + t) - (a + b) = t - b := by abel
  have hUb : U b ≤ Bf U b t := le_sup_of_le_left le_sup_left
  have hUt : U t ≤ Bf U b t := le_sup_of_le_left le_sup_right
  have hUtb : U (t - b) ≤ Bf U b t := le_sup_right
  have hRab : U (a + b) ≤ Bf U (a + b) (a + t) := le_sup_of_le_left le_sup_left
  have hRat : U (a + t) ≤ Bf U (a + b) (a + t) := le_sup_of_le_left le_sup_right
  have hRtb : U (t - b) ≤ Bf U (a + b) (a + t) := by
    unfold Bf; rw [hh]; exact le_sup_right
  have e1 : U (-a - b) = U (a + b) := by rw [← hU]; congr 1; abel
  have e2 : U (-a - t) = U (a + t) := by rw [← hU]; congr 1; abel
  have e3 : U (-b - (t - b)) = U t := by rw [← hU t]; congr 1; abel
  have e4 : U (-(a + b) - (t - b)) = U (a + t) := by rw [← hU]; congr 1; abel
  have decomp : J a b - J a t = -(tri P a b - J a b) + (tri P b (t - b) - tri P (a + b) (t - b)) +
      (tri P a t - J a t) := by
    rw [← cocycle P hPo]; abel
  have s1 : projRank (Bf U b t) (Bf U (a + b) (a + t)) (tri P a b - J a b) ≤
      projRank (U b) (U (-a - b)) (tri P a b - J a b) :=
    projRank_mono hUb (by rw [e1]; exact hRab) _
  have s3 : projRank (Bf U b t) (Bf U (a + b) (a + t)) (tri P a t - J a t) ≤
      projRank (U t) (U (-a - t)) (tri P a t - J a t) :=
    projRank_mono hUt (by rw [e2]; exact hRat) _
  have s2a : projRank (Bf U b t) (Bf U (a + b) (a + t)) (tri P b (t - b)) ≤
      projRank (U b ⊔ U (-b - (t - b))) (U (t - b)) (tri P b (t - b)) :=
    projRank_mono (sup_le hUb (by rw [e3]; exact hUt)) hRtb _
  have s2b : projRank (Bf U b t) (Bf U (a + b) (a + t)) (tri P (a + b) (t - b)) ≤
      projRank (U (t - b)) (U (a + b) ⊔ U (-(a + b) - (t - b))) (tri P (a + b) (t - b)) :=
    projRank_mono hUtb (sup_le hRab (by rw [e4]; exact hRat)) _
  have a1 := projRank_add_le (Bf U b t) (Bf U (a + b) (a + t))
    (-(tri P a b - J a b) + (tri P b (t - b) - tri P (a + b) (t - b))) (tri P a t - J a t)
  have a2 := projRank_add_le (Bf U b t) (Bf U (a + b) (a + t))
    (-(tri P a b - J a b)) (tri P b (t - b) - tri P (a + b) (t - b))
  have a3 := projRank_sub_le (Bf U b t) (Bf U (a + b) (a + t)) (tri P b (t - b))
    (tri P (a + b) (t - b))
  rw [projRank_neg] at a2
  rw [← decomp] at a1
  have nat : projRank D D (J a b - J a t) ≤
      (projRank (U b) (U (-a - b)) (tri P a b - J a b) +
        projRank (U t) (U (-a - t)) (tri P a t - J a t)) +
      projRank (U b ⊔ U (-b - (t - b))) (U (t - b)) (tri P b (t - b)) +
      projRank (U (t - b)) (U (a + b) ⊔ U (-(a + b) - (t - b))) (tri P (a + b) (t - b)) +
      Module.finrank k ↥((U a).map D.mkQ ⊓ (Bf U b t).map D.mkQ) +
      Module.finrank k ↥((U a).map D.mkQ ⊓ (Bf U (a + b) (a + t)).map D.mkQ) := by
    omega
  unfold Lt C4 C3 Iz
  exact_mod_cast nat

end Pointwise

section Averages

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem expect_sub_right (b : G) (F : G → ℝ) : (𝔼 t : G, F (t - b)) = 𝔼 t : G, F t :=
  Fintype.expect_equiv (Equiv.subRight b) _ _ (fun _ => rfl)

theorem E3_shift1 (F : G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, F b (t - b)) = 𝔼 b : G, 𝔼 s : G, F b s := by
  have : ∀ b : G, (𝔼 t : G, F b (t - b)) = 𝔼 s : G, F b s := fun b => expect_sub_right b (F b)
  simp only [this]
  simp [Finset.expect_const Finset.univ_nonempty]

theorem E3_shift2 (F : G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, F (a + b) (t - b)) = 𝔼 b : G, 𝔼 s : G, F b s := by
  have : ∀ a b : G, (𝔼 t : G, F (a + b) (t - b)) = 𝔼 s : G, F (a + b) s :=
    fun a b => expect_sub_right b (F (a + b))
  simp only [this]
  have h2 : ∀ a : G, (𝔼 b : G, 𝔼 s : G, F (a + b) s) = 𝔼 b : G, 𝔼 s : G, F b s :=
    fun a => expect_add_left' a (fun x => 𝔼 s : G, F x s)
  simp only [h2]
  simp [Finset.expect_const Finset.univ_nonempty]

theorem E3_shift3 (F : G → G → G → ℝ) :
    (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, F a (a + b) (a + t)) = 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, F a b t := by
  refine Finset.expect_congr rfl (fun a _ => ?_)
  have h1 : ∀ b : G, (𝔼 t : G, F a (a + b) (a + t)) = 𝔼 t : G, F a (a + b) t :=
    fun b => expect_add_left' a (fun t => F a (a + b) t)
  simp only [h1]
  exact expect_add_left' a (fun b => 𝔼 t : G, F a b t)

theorem E3_at (F : G → G → ℝ) :
    (𝔼 a : G, 𝔼 _b : G, 𝔼 t : G, F a t) = 𝔼 a : G, 𝔼 t : G, F a t := by
  simp [Finset.expect_const Finset.univ_nonempty]

theorem sum1_eq_expect (f : G → ℝ) :
    ∑ i : G, (Fintype.card G : ℝ)⁻¹ * f i = 𝔼 i : G, f i := by
  rw [← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem sum2_eq_expect (f : G → G → ℝ) :
    ∑ j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) * f j.1 j.2 =
      𝔼 b : G, 𝔼 t : G, f b t := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.card_univ]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun t _ => ?_))
  ring

theorem sum3_eq_expect (f : G → G → G → ℝ) :
    ∑ a : G, ∑ j : G × G, (Fintype.card G : ℝ)⁻¹ *
      ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) * f a j.1 j.2 =
      𝔼 a : G, 𝔼 b : G, 𝔼 t : G, f a b t := by
  simp only [Fintype.sum_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.card_univ]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun t _ => ?_)))
  ring

end Averages

section A2Step

theorem a2_step : ∃ C : ℝ, 0 < C ∧
    ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
      (U : G → Submodule k (Fin n → k)) (B1 lam : ℝ), 0 < lam → lam < 1 →
      (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ B1 →
      ∃ D : Submodule k (Fin n → k),
        (Module.finrank k D : ℝ) ≤ C * (lam ^ 2)⁻¹ * (4 * B1) ∧
        (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Iz U D a b t) ≤ C * lam ^ 2 * (4 * B1) := by
  obtain ⟨C, hC, h⟩ := appA_2
  refine ⟨C, hC, ?_⟩
  intro k _ G _ _ n U B1 lam hl0 hl1 hdim
  have hl2 : 0 < lam ^ 2 := by positivity
  have hl2' : lam ^ 2 < 1 := by nlinarith
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs1 : ∑ _i : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  have hs2 : ∑ _j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
    field_simp
  obtain ⟨D, h1, h2⟩ := h k (Fin n → k) G (G × G) (fun _ => (Fintype.card G : ℝ)⁻¹)
    (fun _ => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹)
    (fun _ => by positivity) hs1 (fun _ => by positivity) hs2
    U (fun j => Bf U j.1 j.2) (lam ^ 2) hl2 hl2'
  beta_reduce at h1 h2
  have eA : ∑ i : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (U i) : ℝ) ≤ B1 := by
    rw [sum1_eq_expect]; exact hdim
  have eB : ∑ j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) *
      (Module.finrank k (Bf U j.1 j.2) : ℝ) ≤ 3 * B1 := by
    rw [sum2_eq_expect (fun b t => (Module.finrank k (Bf U b t) : ℝ))]
    have hpt : ∀ b t : G, (Module.finrank k (Bf U b t) : ℝ) ≤
        (Module.finrank k (U b) : ℝ) + (Module.finrank k (U t) : ℝ) +
          (Module.finrank k (U (t - b)) : ℝ) := by
      intro b t
      unfold Bf
      have a1 := Submodule.finrank_add_le_finrank_add_finrank (U b ⊔ U t) (U (t - b))
      have a2 := Submodule.finrank_add_le_finrank_add_finrank (U b) (U t)
      exact_mod_cast (a1.trans (Nat.add_le_add_right a2 _))
    have e1 : (𝔼 b : G, 𝔼 t : G, ((Module.finrank k (U b) : ℝ) + (Module.finrank k (U t) : ℝ) +
          (Module.finrank k (U (t - b)) : ℝ))) = 3 * 𝔼 h : G, (Module.finrank k (U h) : ℝ) := by
      simp only [Finset.expect_add_distrib]
      have x1 : (𝔼 b : G, 𝔼 _t : G, (Module.finrank k (U b) : ℝ)) =
          𝔼 h : G, (Module.finrank k (U h) : ℝ) := by
        simp [Finset.expect_const Finset.univ_nonempty]
      have x2 : (𝔼 _b : G, 𝔼 t : G, (Module.finrank k (U t) : ℝ)) =
          𝔼 h : G, (Module.finrank k (U h) : ℝ) := by
        simp [Finset.expect_const Finset.univ_nonempty]
      have x3 : (𝔼 b : G, 𝔼 t : G, (Module.finrank k (U (t - b)) : ℝ)) =
          𝔼 h : G, (Module.finrank k (U h) : ℝ) := by
        have := fun b : G => expect_sub_right b (fun h => (Module.finrank k (U h) : ℝ))
        simp only [this]
        simp [Finset.expect_const Finset.univ_nonempty]
      rw [x1, x2, x3]; ring
    calc _ ≤ 𝔼 b : G, 𝔼 t : G, ((Module.finrank k (U b) : ℝ) + (Module.finrank k (U t) : ℝ) +
          (Module.finrank k (U (t - b)) : ℝ)) := expect2_le hpt
      _ = _ := e1
      _ ≤ _ := by linarith
  have e3 := sum3_eq_expect (fun a b t => Iz U D a b t)
  refine ⟨D, ?_, ?_⟩
  · calc (Module.finrank k D : ℝ) ≤ _ := h1
      _ ≤ C * (lam ^ 2)⁻¹ * (B1 + 3 * B1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · rw [← e3]
    calc _ ≤ _ := h2
      _ ≤ C * lam ^ 2 * (B1 + 3 * B1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

end A2Step

section Step4a

theorem meanTri_nonneg {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (P : G → Matrix (Fin n) (Fin n) k) : 0 ≤ meanTri P :=
  Finset.expect_nonneg (fun a _ => Finset.expect_nonneg (fun b _ => Nat.cast_nonneg _))

/-- **Step (4a)**, proved. -/
theorem step4a_space_proof :
    ∀ C₁ C₂ C₃ : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ → ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k),
        (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
        ∀ U : G → Submodule k (Fin n → k), (∀ h, U (-h) = U h) →
          (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ C₁ * lam⁻¹ * meanTri P →
          CutEst P U (C₂ * lam * meanTri P) →
          ∀ J : G → G → Matrix (Fin n) (Fin n) k,
            (∀ a b, InTensor (U a) (J a b)) → LiftEst P U J (C₃ * lam * meanTri P) →
          ∃ D : Submodule k (Fin n → k),
            (Module.finrank k D : ℝ) ≤ C₄ * (lam ^ 3)⁻¹ * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G,
              (Module.finrank k (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                Submodule k ((Fin n → k) ⧸ D))) : ℝ)) ≤ C₄ * lam * meanTri P ∧
            (𝔼 a : G, 𝔼 b : G, 𝔼 t : G,
              (projRank D D (J a b - J a t) : ℝ)) ≤ C₄ * lam * meanTri P := by
  intro C₁ C₂ C₃ h1 h2 h3
  obtain ⟨C, hC, hA⟩ := a2_step
  refine ⟨2 * C₃ + 2 * C₂ + 8 * C * C₁, by positivity, ?_⟩
  intro k _ G _ _ n P hs ho lam hl0 hl1 U hU hdim hcut J hJ hlift
  have hr : 0 ≤ meanTri P := meanTri_nonneg P
  obtain ⟨D, hD1, hD2⟩ := hA k G n U (C₁ * lam⁻¹ * meanTri P) lam hl0 hl1 hdim
  have hcI : C * lam ^ 2 * (4 * (C₁ * lam⁻¹ * meanTri P)) = 4 * C * C₁ * lam * meanTri P := by
    field_simp
  have hcD : C * (lam ^ 2)⁻¹ * (4 * (C₁ * lam⁻¹ * meanTri P)) =
      4 * C * C₁ * ((lam ^ 3)⁻¹ * meanTri P) := by
    field_simp
  refine ⟨D, ?_, ?_, ?_⟩
  · have hX : 0 ≤ (lam ^ 3)⁻¹ * meanTri P := by positivity
    calc (Module.finrank k D : ℝ) ≤ _ := hD1
      _ = 4 * C * C₁ * ((lam ^ 3)⁻¹ * meanTri P) := hcD
      _ ≤ (2 * C₃ + 2 * C₂ + 8 * C * C₁) * ((lam ^ 3)⁻¹ * meanTri P) := by
          apply mul_le_mul_of_nonneg_right _ hX
          nlinarith [mul_pos hC h1]
      _ = _ := by ring
  · have hX : 0 ≤ lam * meanTri P := by positivity
    have hpt : ∀ a b t : G, Iq U D a b ≤ Iz U D a b t := by
      intro a b t
      unfold Iq Iz Bf
      exact_mod_cast Submodule.finrank_mono (inf_le_inf_left _ (Submodule.map_mono
        (le_sup_of_le_left le_sup_left)))
    have key : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Iq U D a b) ≤ 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Iz U D a b t :=
      Finset.expect_le_expect (fun a _ => Finset.expect_le_expect (fun b _ =>
        Finset.expect_le_expect (fun t _ => hpt a b t)))
    rw [expect3_const] at key
    have : (𝔼 a : G, 𝔼 b : G, Iq U D a b) ≤ 4 * C * C₁ * lam * meanTri P := by
      rw [← hcI]; exact key.trans hD2
    calc (𝔼 a : G, 𝔼 b : G, Iq U D a b) ≤ _ := this
      _ ≤ (2 * C₃ + 2 * C₂ + 8 * C * C₁) * lam * meanTri P := by
          rw [mul_assoc _ lam, mul_assoc _ lam]
          apply mul_le_mul_of_nonneg_right _ hX
          nlinarith [mul_pos hC h1]
  · have key := Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun a _ =>
      Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun b _ =>
      Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun t _ =>
        pt4a P ho U hU J hJ D a b t)))
    simp only [Finset.expect_add_distrib] at key
    have hL : (𝔼 a : G, 𝔼 b : G, Lt P U J a b) ≤ C₃ * lam * meanTri P := hlift
    obtain ⟨-, -, hc3, hc4, -, -⟩ := hcut
    have hc3' : (𝔼 a : G, 𝔼 b : G, C3 P U a b) ≤ C₂ * lam * meanTri P := hc3
    have hc4' : (𝔼 a : G, 𝔼 b : G, C4 P U a b) ≤ C₂ * lam * meanTri P := hc4
    rw [expect3_const (Lt P U J), E3_at (Lt P U J), E3_shift1 (C4 P U), E3_shift2 (C3 P U),
      E3_shift3 (Iz U D)] at key
    have : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤ _ := key
    refine this.trans ?_
    have hLt : (𝔼 a : G, 𝔼 t : G, Lt P U J a t) ≤ C₃ * lam * meanTri P := hL
    linarith


end Step4a

section Transpose

variable {k : Type} [Field k] {n : ℕ}

theorem perp_perp (X : Submodule k (Fin n → k)) : perp (perp X) = X := by
  have h1 : X ≤ perp (perp X) := fun x hx z hz => by
    rw [dotProduct_comm]; exact hz x hx
  have d1 := finrank_perp_add X
  have d2 := finrank_perp_add (perp X)
  exact (Submodule.eq_of_le_of_finrank_eq h1 (by omega)).symm

theorem finrank_map_mkQ_add (S Y : Submodule k (Fin n → k)) :
    Module.finrank k (S.map Y.mkQ) + Module.finrank k Y = Module.finrank k ↥(S ⊔ Y) := by
  have h := finrank_map_add_inf_ker S Y.mkQ
  rw [Submodule.ker_mkQ] at h
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S Y
  omega

theorem projRank_transpose (X Y : Submodule k (Fin n → k)) (M : Matrix (Fin n) (Fin n) k) :
    projRank X Y M = projRank Y X Mᵀ := by
  set S := (perp X).map Mᵀ.mulVecLin with hS
  have hR : projRank Y X Mᵀ = Module.finrank k (S.map Y.mkQ) := rfl
  have e1 := finrank_map_add_inf_ker (perp Y) (X.mkQ ∘ₗ M.mulVecLin)
  have hN : perp Y ⊓ LinearMap.ker (X.mkQ ∘ₗ M.mulVecLin) = perp (S ⊔ Y) := by
    ext x
    rw [perp_sup, Submodule.mem_inf, Submodule.mem_inf]
    have key : x ∈ perp S ↔ x ∈ LinearMap.ker (X.mkQ ∘ₗ M.mulVecLin) := by
      have e : ∀ z : Fin n → k, x ⬝ᵥ (Mᵀ *ᵥ z) = (M *ᵥ x) ⬝ᵥ z := by
        intro z
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Matrix.mulVecLin_apply]
      constructor
      · intro hx
        rw [← perp_perp X]
        intro z hz
        rw [← e]
        exact hx _ ⟨z, hz, rfl⟩
      · intro hx
        rintro _ ⟨z, hz, rfl⟩
        rw [Matrix.mulVecLin_apply, e]
        rw [dotProduct_comm]
        exact hz _ hx
    rw [key]; tauto
  rw [hN] at e1
  have d1 := finrank_perp_add Y
  have d2 := finrank_perp_add (S ⊔ Y)
  have d3 := finrank_map_mkQ_add S Y
  rw [hR, projRank_eq X Y M]
  omega

end Transpose

section Fields

variable {k : Type} [Field k] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Row space of a matrix. -/
def rowsp (M : Matrix (Fin n) (Fin n) k) : Submodule k (Fin n → k) :=
  LinearMap.range Mᵀ.mulVecLin

theorem rowsp_finrank (M : Matrix (Fin n) (Fin n) k) :
    Module.finrank k (rowsp M) = M.rank := by
  unfold rowsp
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]

theorem mulVec_eq_zero_of_perp_rowsp {M : Matrix (Fin n) (Fin n) k} {x : Fin n → k}
    (hx : x ∈ perp (rowsp M)) : M.mulVec x = 0 := by
  ext i
  have h := mem_perp.1 hx (Mᵀ *ᵥ Pi.single i 1) ⟨_, rfl⟩
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
  simpa using h

/-- Column space of the triangle sum. -/
def Acol (P : G → Matrix (Fin n) (Fin n) k) (a b : G) : Submodule k (Fin n → k) :=
  LinearMap.range (tri P a b).mulVecLin

def Fu (P : G → Matrix (Fin n) (Fin n) k) (u a : G) : Matrix (Fin n) (Fin n) k := P (a + u) - P a

def Gu (P : G → Matrix (Fin n) (Fin n) k) (u b : G) : Matrix (Fin n) (Fin n) k := P b - P (b - u)

theorem tri_shift (P : G → Matrix (Fin n) (Fin n) k) (u a b : G) :
    tri P (a + u) (b - u) - tri P a b = Fu P u a - Gu P u b := by
  have h : -(a + u) - (b - u) = -a - b := by abel
  simp only [tri, Fu, Gu, h]
  abel

theorem cut_pt_basic (P : G → Matrix (Fin n) (Fin n) k) (u a0 a b : G)
    (Y : Submodule k (Fin n → k)) :
    projRank Y (rowsp (Fu P u a - Fu P u a0) ⊔ rowsp (Gu P u b - Fu P u a0)) (tri P a b) ≤
      Module.finrank k ↥((Acol P a b ⊓ Acol P (a + u) (b - u)).map Y.mkQ) := by
  unfold projRank
  refine Submodule.finrank_mono (Submodule.map_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [perp_sup] at hx
  have h1 := mulVec_eq_zero_of_perp_rowsp hx.1
  have h2 := mulVec_eq_zero_of_perp_rowsp hx.2
  have h3 : (tri P (a + u) (b - u)).mulVec x = (tri P a b).mulVec x := by
    have e : tri P (a + u) (b - u) = tri P a b + ((Fu P u a - Fu P u a0) - (Gu P u b - Fu P u a0)) := by
      rw [sub_sub_sub_cancel_right, ← tri_shift P u a b]; abel
    rw [e, Matrix.add_mulVec, Matrix.sub_mulVec, h1, h2]; simp
  refine ⟨⟨x, rfl⟩, ⟨x, ?_⟩⟩
  simp only [Matrix.mulVecLin_apply]
  exact h3

end Fields

section A2Cond

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem sum_ccc (f : G → G → G → ℝ) :
    ∑ c : G, (Fintype.card G : ℝ)⁻¹ * ∑ i : G, ∑ j : G,
      (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * f c i j =
      𝔼 c : G, 𝔼 i : G, 𝔼 j : G, f c i j := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => ?_)))
  ring

theorem expect_negsub (i : G) (F : G → ℝ) : (𝔼 c : G, F (-c - i)) = 𝔼 b : G, F b := by
  refine Fintype.expect_equiv ⟨fun c => -c - i, fun b => -b - i, fun c => by simp, fun b => by simp⟩
    _ _ (fun _ => rfl)

theorem a2_cond_step : ∃ C : ℝ, 0 < C ∧
    ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
      (P : G → Matrix (Fin n) (Fin n) k) (lam : ℝ), 0 < lam → lam < 1 →
      ∃ Y : G → Submodule k (Fin n → k),
        (𝔼 c : G, (Module.finrank k (Y c) : ℝ)) ≤ C * lam⁻¹ * (2 * meanTri P) ∧
        (𝔼 c : G, 𝔼 i : G, 𝔼 j : G,
          (Module.finrank k ↥((Acol P i (-c - i) ⊓ Acol P j (-c - j)).map (Y c).mkQ) : ℝ)) ≤
          C * lam * (2 * meanTri P) := by
  obtain ⟨C, hC, h⟩ := appA_2_conditional
  refine ⟨C, hC, ?_⟩
  intro k _ G _ _ n P lam hl0 hl1
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs1 : ∑ _i : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  obtain ⟨D, h1, -, h3⟩ := h k (Fin n → k) G G G (fun _ => (Fintype.card G : ℝ)⁻¹)
    (fun _ _ => (Fintype.card G : ℝ)⁻¹) (fun _ _ => (Fintype.card G : ℝ)⁻¹)
    (fun _ => by positivity) hs1 (fun _ _ => by positivity) (fun _ => hs1)
    (fun _ _ => by positivity) (fun _ => hs1)
    (fun c i => Acol P i (-c - i)) (fun c j => Acol P j (-c - j)) lam hl0 hl1
  have hrank : ∀ a b : G, (Module.finrank k (Acol P a b) : ℝ) = ((tri P a b).rank : ℝ) := by
    intro a b
    unfold Acol
    rw [Matrix.finrank_range_mulVecLin]
  have hE : (𝔼 c : G, 𝔼 i : G, (Module.finrank k (Acol P i (-c - i)) : ℝ)) = meanTri P := by
    simp only [hrank]
    rw [Finset.expect_comm]
    unfold meanTri
    refine Finset.expect_congr rfl (fun i _ => ?_)
    exact expect_negsub i (fun b => ((tri P i b).rank : ℝ))
  have hR : ∑ c : G, (Fintype.card G : ℝ)⁻¹ *
      ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (Acol P i (-c - i)) : ℝ)) +
        ∑ j : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (Acol P j (-c - j)) : ℝ)) =
      2 * meanTri P := by
    simp only [sum1_eq_expect]
    rw [Finset.expect_add_distrib, hE]; ring
  refine ⟨D, ?_, ?_⟩
  · rw [← sum1_eq_expect (fun c => (Module.finrank k (D c) : ℝ))]
    rw [hR] at h1
    exact h1
  · rw [← sum_ccc]
    rw [hR] at h3
    exact h3

end A2Cond

section S1

variable {k : Type} [Field k] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

theorem expect_add_right' (g : G) (f : G → ℝ) : (𝔼 z : G, f (z + g)) = 𝔼 z : G, f z :=
  Fintype.expect_equiv (Equiv.addRight g) _ _ (fun _ => rfl)

theorem expect_negsub' (i : G) (F : G → ℝ) : (𝔼 b : G, F (-i - b)) = 𝔼 c : G, F c := by
  refine Fintype.expect_equiv ⟨fun c => -i - c, fun b => -i - b, fun c => by simp, fun b => by simp⟩
    _ _ (fun _ => rfl)

theorem V1 (h : G → G → ℝ) :
    (𝔼 u : G, 𝔼 a : G, 𝔼 b : G, h (a + u) (b - u)) = 𝔼 x : G, 𝔼 y : G, h x y := by
  have e1 : ∀ u a : G, (𝔼 b : G, h (a + u) (b - u)) = 𝔼 y : G, h (a + u) y :=
    fun u a => expect_sub_right u (h (a + u))
  simp only [e1]
  have e2 : ∀ u : G, (𝔼 a : G, 𝔼 y : G, h (a + u) y) = 𝔼 x : G, 𝔼 y : G, h x y :=
    fun u => expect_add_right' u (fun x => 𝔼 y : G, h x y)
  simp only [e2]
  simp only [Finset.expect_const Finset.univ_nonempty]

theorem rankB_pt (P : G → Matrix (Fin n) (Fin n) k) (u a0 b : G) :
    ((Gu P u b - Fu P u a0).rank : ℝ) ≤
      ((tri P (a0 + u) (b - u)).rank : ℝ) + ((tri P a0 b).rank : ℝ) := by
  have e : Gu P u b - Fu P u a0 = -(tri P (a0 + u) (b - u) - tri P a0 b) := by
    rw [tri_shift]; abel
  rw [e, rk_neg]; exact rk_sub_le _ _

theorem rankA_pt (P : G → Matrix (Fin n) (Fin n) k) (u a0 a b : G) :
    ((Fu P u a - Fu P u a0).rank : ℝ) ≤
      (((tri P (a + u) (b - u)).rank : ℝ) + ((tri P a b).rank : ℝ)) +
      (((tri P (a0 + u) (b - u)).rank : ℝ) + ((tri P a0 b).rank : ℝ)) := by
  have e : Fu P u a - Fu P u a0 = (tri P (a + u) (b - u) - tri P a b) +
      -(tri P (a0 + u) (b - u) - tri P a0 b) := by
    rw [tri_shift, tri_shift]; abel
  rw [e]
  refine (rk_add_le _ _).trans ?_
  rw [rk_neg]
  have h1 := rk_sub_le (tri P (a + u) (b - u)) (tri P a b)
  have h2 := rk_sub_le (tri P (a0 + u) (b - u)) (tri P a0 b)
  linarith

theorem S1b_bound (P : G → Matrix (Fin n) (Fin n) k) :
    (𝔼 u : G, 𝔼 a0 : G, 𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ)) ≤ 2 * meanTri P := by
  have key : (𝔼 u : G, 𝔼 a0 : G, 𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ)) ≤
      𝔼 u : G, 𝔼 a0 : G, 𝔼 b : G, (((tri P (a0 + u) (b - u)).rank : ℝ) + ((tri P a0 b).rank : ℝ)) :=
    Finset.expect_le_expect (fun u _ => Finset.expect_le_expect (fun a0 _ =>
      Finset.expect_le_expect (fun b _ => rankB_pt P u a0 b)))
  simp only [Finset.expect_add_distrib] at key
  have t1 := V1 (fun x y => ((tri P x y).rank : ℝ))
  have t2 : (𝔼 _u : G, 𝔼 a0 : G, 𝔼 b : G, ((tri P a0 b).rank : ℝ)) = meanTri P := by
    simp only [Finset.expect_const Finset.univ_nonempty]; rfl
  rw [t1, t2] at key
  have : (𝔼 x : G, 𝔼 y : G, ((tri P x y).rank : ℝ)) = meanTri P := rfl
  linarith

theorem S1a_bound (P : G → Matrix (Fin n) (Fin n) k) :
    (𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ)) ≤ 4 * meanTri P := by
  have hc : (𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ)) =
      𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, 𝔼 _b : G, ((Fu P u a - Fu P u a0).rank : ℝ) := by
    simp only [Finset.expect_const Finset.univ_nonempty]
  rw [hc]
  have key : (𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, 𝔼 _b : G, ((Fu P u a - Fu P u a0).rank : ℝ)) ≤
      𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, 𝔼 b : G,
        ((((tri P (a + u) (b - u)).rank : ℝ) + ((tri P a b).rank : ℝ)) +
        (((tri P (a0 + u) (b - u)).rank : ℝ) + ((tri P a0 b).rank : ℝ))) := by
    refine Finset.expect_le_expect (fun u _ => Finset.expect_le_expect (fun a0 _ =>
      Finset.expect_le_expect (fun a _ => Finset.expect_le_expect (fun b _ => ?_))))
    exact rankA_pt P u a0 a b
  simp only [Finset.expect_add_distrib] at key
  have hm : (𝔼 x : G, 𝔼 y : G, ((tri P x y).rank : ℝ)) = meanTri P := rfl
  have t1 : (𝔼 u : G, 𝔼 _a0 : G, 𝔼 a : G, 𝔼 b : G, ((tri P (a + u) (b - u)).rank : ℝ)) =
      meanTri P := by
    simp only [Finset.expect_const Finset.univ_nonempty]
    exact V1 (fun x y => ((tri P x y).rank : ℝ))
  have t2 : (𝔼 _u : G, 𝔼 _a0 : G, 𝔼 a : G, 𝔼 b : G, ((tri P a b).rank : ℝ)) = meanTri P := by
    simp only [Finset.expect_const Finset.univ_nonempty]; rfl
  have t3 : (𝔼 u : G, 𝔼 a0 : G, 𝔼 _a : G, 𝔼 b : G, ((tri P (a0 + u) (b - u)).rank : ℝ)) =
      meanTri P := by
    simp only [Finset.expect_const Finset.univ_nonempty]
    exact V1 (fun x y => ((tri P x y).rank : ℝ))
  have t4 : (𝔼 _u : G, 𝔼 a0 : G, 𝔼 _a : G, 𝔼 b : G, ((tri P a0 b).rank : ℝ)) = meanTri P := by
    simp only [Finset.expect_const Finset.univ_nonempty]; rfl
  rw [t1, t2, t3, t4] at key
  linarith

theorem S2_reparam (F : G → G → G → ℝ) :
    (𝔼 u : G, 𝔼 a : G, 𝔼 b : G, F (-a - b) a (a + u)) = 𝔼 c : G, 𝔼 i : G, 𝔼 j : G, F c i j := by
  have e0 : (𝔼 u : G, 𝔼 a : G, 𝔼 b : G, F (-a - b) a (a + u)) =
      𝔼 a : G, 𝔼 b : G, 𝔼 u : G, F (-a - b) a (a + u) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl (fun a _ => ?_)
    rw [Finset.expect_comm]
  rw [e0]
  have e1 : ∀ a b : G, (𝔼 u : G, F (-a - b) a (a + u)) = 𝔼 j : G, F (-a - b) a j :=
    fun a b => expect_add_left' a (fun j => F (-a - b) a j)
  simp only [e1]
  have e2 : ∀ a : G, (𝔼 b : G, 𝔼 j : G, F (-a - b) a j) = 𝔼 c : G, 𝔼 j : G, F c a j :=
    fun a => expect_negsub' a (fun c => 𝔼 j : G, F c a j)
  simp only [e2]
  rw [Finset.expect_comm]

end S1

section Step12

variable {k : Type} [Field k] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

def Fz (P : G → Matrix (Fin n) (Fin n) k) (Y : G → Submodule k (Fin n → k)) (c i j : G) : ℝ :=
  (Module.finrank k ↥((Acol P i (-c - i) ⊓ Acol P j (-c - j)).map (Y c).mkQ) : ℝ)

theorem tri_symm' (P : G → Matrix (Fin n) (Fin n) k) (hsym : ∀ h, (P h).transpose = P h) (a b : G) :
    (tri P a b).transpose = tri P a b := by
  simp [tri, hsym]

theorem tri_perm1 (P : G → Matrix (Fin n) (Fin n) k) (a b : G) :
    tri P b (-a - b) = tri P a b := by
  have h : -b - (-a - b) = a := by abel
  simp only [tri, h]; abel

theorem tri_perm2 (P : G → Matrix (Fin n) (Fin n) k) (a b : G) :
    tri P (-a - b) a = tri P a b := by
  have h : -(-a - b) - a = b := by abel
  simp only [tri, h]; abel

theorem exists_pair_le (f : G → G → ℝ) (B : ℝ) (h : (𝔼 u : G, 𝔼 a0 : G, f u a0) ≤ B) :
    ∃ u a0, f u a0 ≤ B := by
  obtain ⟨u, -, hu⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  obtain ⟨a0, -, ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hu
  exact ⟨u, a0, ha⟩

end Step12

section Step12Main

def Phi {k : Type} [Field k] {n : ℕ} {G : Type} [AddCommGroup G]
    (P : G → Matrix (Fin n) (Fin n) k) (U : G → Submodule k (Fin n → k)) (x y : G) : ℝ :=
  (projRank (U (-x - y)) (U x ⊔ U y) (tri P x y) : ℝ)

/-- **Steps (1)-(2)**, proved (constants `C₁ = 12 + 8C`, `C₂ = 6 + 2C`, `C` from Lemma A.2). -/
theorem step12_fields_proof :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (k : Type) [Field k] (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
        (P : G → Matrix (Fin n) (Fin n) k),
        (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
        ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∃ U : G → Submodule k (Fin n → k),
            (∀ h, U (-h) = U h) ∧
            (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ C₁ * lam⁻¹ * meanTri P ∧
            CutEst P U (C₂ * lam * meanTri P) := by
  obtain ⟨C, hC, hA⟩ := a2_cond_step
  refine ⟨12 + 8 * C, 6 + 2 * C, by positivity, by positivity, ?_⟩
  intro k _ G _ _ n P hsym hodd lam hl0 hl1
  obtain ⟨Y, hY1, hY2⟩ := hA k G n P lam hl0 hl1
  have hr : 0 ≤ meanTri P := meanTri_nonneg P
  -- the selection of `u, a0`
  set S2 : G → ℝ := fun u => 𝔼 a : G, 𝔼 b : G, Fz P Y (-a - b) a (a + u) with hS2
  have hS2avg : (𝔼 u : G, S2 u) ≤ C * lam * (2 * meanTri P) := by
    have := S2_reparam (Fz P Y)
    exact this.le.trans hY2
  set f : G → G → ℝ := fun u a0 =>
    (𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ)) + (𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ)) +
      lam⁻¹ * S2 u with hf
  have hfavg : (𝔼 u : G, 𝔼 a0 : G, f u a0) ≤ (6 + 2 * C) * meanTri P := by
    have e : (𝔼 u : G, 𝔼 a0 : G, f u a0) =
        (𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ)) +
        (𝔼 u : G, 𝔼 a0 : G, 𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ)) +
        lam⁻¹ * 𝔼 u : G, S2 u := by
      simp only [hf, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect]
    rw [e]
    have h1 := S1a_bound P
    have h2 := S1b_bound P
    have h3 : lam⁻¹ * (𝔼 u : G, S2 u) ≤ lam⁻¹ * (C * lam * (2 * meanTri P)) :=
      mul_le_mul_of_nonneg_left hS2avg (inv_nonneg.2 hl0.le)
    have h4 : lam⁻¹ * (C * lam * (2 * meanTri P)) = 2 * C * meanTri P := by
      field_simp
    linarith
  obtain ⟨u, a0, hua⟩ := exists_pair_le f _ hfavg
  set s1a : ℝ := 𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ) with hs1a
  set s1b : ℝ := 𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ) with hs1b
  have hs1a0 : 0 ≤ s1a := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs1b0 : 0 ≤ s1b := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hS2u0 : 0 ≤ S2 u := by
    simp only [hS2]
    exact Finset.expect_nonneg (fun a _ => Finset.expect_nonneg (fun b _ => by
      unfold Fz; positivity))
  have hfu : s1a + s1b + lam⁻¹ * S2 u ≤ (6 + 2 * C) * meanTri P := hua
  have hS2le : S2 u ≤ lam * ((6 + 2 * C) * meanTri P) := by
    have h1 : lam⁻¹ * S2 u ≤ (6 + 2 * C) * meanTri P := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
    rw [← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul] at h2
    exact h2
  -- the fields
  set W : G → Submodule k (Fin n → k) := fun h =>
    rowsp (Fu P u h - Fu P u a0) ⊔ rowsp (Gu P u h - Fu P u a0) ⊔ Y h with hW
  set U : G → Submodule k (Fin n → k) := fun h => W h ⊔ W (-h) with hU
  have hUneg : ∀ h, U (-h) = U h := by
    intro h; simp only [hU, neg_neg]; exact sup_comm _ _
  have hYU : ∀ h, Y h ≤ U h := fun h => le_sup_right.trans le_sup_left
  have hR1U : ∀ h, rowsp (Fu P u h - Fu P u a0) ≤ U h :=
    fun h => le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hR2U : ∀ h, rowsp (Gu P u h - Fu P u a0) ≤ U h :=
    fun h => le_sup_right.trans (le_sup_left.trans le_sup_left)
  refine ⟨U, hUneg, ?_, ?_⟩
  · -- dimension bound
    have hWdim : ∀ h, (Module.finrank k (W h) : ℝ) ≤ ((Fu P u h - Fu P u a0).rank : ℝ) +
        ((Gu P u h - Fu P u a0).rank : ℝ) + (Module.finrank k (Y h) : ℝ) := by
      intro h
      have a1 := Submodule.finrank_add_le_finrank_add_finrank
        (rowsp (Fu P u h - Fu P u a0) ⊔ rowsp (Gu P u h - Fu P u a0)) (Y h)
      have a2 := Submodule.finrank_add_le_finrank_add_finrank (rowsp (Fu P u h - Fu P u a0))
        (rowsp (Gu P u h - Fu P u a0))
      rw [rowsp_finrank, rowsp_finrank] at a2
      have : Module.finrank k (W h) ≤ (Fu P u h - Fu P u a0).rank + (Gu P u h - Fu P u a0).rank +
          Module.finrank k (Y h) := by
        have hWh : W h = rowsp (Fu P u h - Fu P u a0) ⊔ rowsp (Gu P u h - Fu P u a0) ⊔ Y h := rfl
        rw [hWh]; omega
      exact_mod_cast this
    have hUdim : ∀ h, (Module.finrank k (U h) : ℝ) ≤ (Module.finrank k (W h) : ℝ) +
        (Module.finrank k (W (-h)) : ℝ) := by
      intro h
      exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank (W h) (W (-h))
    set Wd : G → ℝ := fun h => ((Fu P u h - Fu P u a0).rank : ℝ) +
        ((Gu P u h - Fu P u a0).rank : ℝ) + (Module.finrank k (Y h) : ℝ) with hWd
    have step1 : (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ 𝔼 h : G, (Wd h + Wd (-h)) :=
      expect_le' (fun h => (hUdim h).trans (add_le_add (hWdim h) (hWdim (-h))))
    have step2 : (𝔼 h : G, (Wd h + Wd (-h))) = 2 * 𝔼 h : G, Wd h := by
      rw [expect_add', expect_neg' Wd]; ring
    have step3 : (𝔼 h : G, Wd h) = s1a + s1b + 𝔼 h : G, (Module.finrank k (Y h) : ℝ) := by
      simp only [hWd, Finset.expect_add_distrib]; rfl
    have hinv : meanTri P ≤ lam⁻¹ * meanTri P := by
      have : 1 ≤ lam⁻¹ := by rw [one_le_inv₀ hl0]; exact hl1.le
      nlinarith
    have hYb : (𝔼 h : G, (Module.finrank k (Y h) : ℝ)) ≤ C * lam⁻¹ * (2 * meanTri P) := hY1
    calc (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ _ := step1
      _ = 2 * (s1a + s1b + 𝔼 h : G, (Module.finrank k (Y h) : ℝ)) := by rw [step2, step3]
      _ ≤ (12 + 8 * C) * lam⁻¹ * meanTri P := by
          have hs : s1a + s1b ≤ (6 + 2 * C) * meanTri P := by
            have := mul_nonneg (inv_nonneg.2 hl0.le) hS2u0
            linarith
          have hCr : C * meanTri P ≤ C * (lam⁻¹ * meanTri P) :=
            mul_le_mul_of_nonneg_left hinv hC.le
          nlinarith
  · -- cut estimates
    have hΦpt : ∀ a b : G, Phi P U a b ≤ Fz P Y (-a - b) a (a + u) := by
      intro a b
      have m := projRank_mono (M := tri P a b) (hYU (-a - b)) (sup_le_sup (hR1U a) (hR2U b))
      have c := cut_pt_basic P u a0 a b (Y (-a - b))
      have e : Fz P Y (-a - b) a (a + u) =
          (Module.finrank k ↥((Acol P a b ⊓ Acol P (a + u) (b - u)).map (Y (-a - b)).mkQ) : ℝ) := by
        have h1 : -(-a - b) - a = b := by abel
        have h2 : -(-a - b) - (a + u) = b - u := by abel
        unfold Fz
        rw [h1, h2]
      rw [e]
      unfold Phi
      exact_mod_cast m.trans c
    have hΦ : (𝔼 a : G, 𝔼 b : G, Phi P U a b) ≤ (6 + 2 * C) * lam * meanTri P := by
      calc (𝔼 a : G, 𝔼 b : G, Phi P U a b) ≤ 𝔼 a : G, 𝔼 b : G, Fz P Y (-a - b) a (a + u) :=
            expect2_le hΦpt
        _ = S2 u := rfl
        _ ≤ _ := hS2le.trans (le_of_eq (by ring))
    have p1 : ∀ a b : G, (projRank (U a) (U b ⊔ U (-a - b)) (tri P a b) : ℝ) =
        Phi P U b (-a - b) := by
      intro a b; unfold Phi
      rw [show -b - (-a - b) = a by abel, tri_perm1]
    have p3 : ∀ a b : G, (projRank (U b) (U a ⊔ U (-a - b)) (tri P a b) : ℝ) =
        Phi P U (-a - b) a := by
      intro a b; unfold Phi
      rw [show -(-a - b) - a = b by abel, tri_perm2, sup_comm]
    have tr : ∀ (X Y' : Submodule k (Fin n → k)) (a b : G),
        projRank X Y' (tri P a b) = projRank Y' X (tri P a b) := by
      intro X Y' a b
      rw [projRank_transpose X Y' (tri P a b), tri_symm' P hsym]
    have q1 := expect2_equiv eD (Phi P U)
    have q3 := expect2_equiv eA (Phi P U)
    refine ⟨?_, ?_, ?_, ?_, hΦ, ?_⟩
    · calc _ = 𝔼 a : G, 𝔼 b : G, Phi P U b (-a - b) :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => p1 a b))
        _ = 𝔼 a : G, 𝔼 b : G, Phi P U a b := q1
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, Phi P U b (-a - b) :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => by
              rw [← p1 a b, tr]))
        _ = 𝔼 a : G, 𝔼 b : G, Phi P U a b := q1
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, Phi P U (-a - b) a :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => p3 a b))
        _ = 𝔼 a : G, 𝔼 b : G, Phi P U a b := q3
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, Phi P U (-a - b) a :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => by
              rw [← p3 a b, tr]))
        _ = 𝔼 a : G, 𝔼 b : G, Phi P U a b := q3
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, Phi P U a b :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => by
              unfold Phi; rw [tr]))
        _ ≤ _ := hΦ



end Step12Main

end RestrictedKAP.PIT.AppASteps.Hard
