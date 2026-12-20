module

public import RestrictedKAP.PIT.AppBDefs
public import RestrictedKAP.PIT.AppAHard
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RestrictedKAP.PIT.AppBSteps.Fields

open RestrictedKAP.PIT RestrictedKAP.PIT.A2Aux Module

section Generic

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- generic expectation bound for a subadditive function of the sum of `t` sampled spaces -/
theorem fbound_EE {ι : Type*} [Fintype ι] (w : ι → ℝ) (S : ι → Submodule k V)
    (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) (f : Submodule k V → ℝ)
    (hbot : f ⊥ ≤ 0) (hsub : ∀ X Y, f (X ⊔ Y) ≤ f X + f Y) (t : ℕ) :
    EE w S t f ≤ t * ∑ y, w y * f (S y) := by
  induction t with
  | zero => rw [EE_zero]; simpa using hbot
  | succ t ih =>
    rw [EE_succ]
    have h1 : ∀ y, EE w S t (fun D => f (S y ⊔ D)) ≤ f (S y) + EE w S t f := by
      intro y
      rw [← EE_const w S hw hw1 t (f (S y)), ← EE_add]
      exact EE_mono w S hw t fun D => hsub _ _
    calc ∑ y, w y * EE w S t (fun D => f (S y ⊔ D))
        ≤ ∑ y, w y * (f (S y) + EE w S t f) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hw y)
      _ = (∑ y, w y * f (S y)) + EE w S t f := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := by push_cast; nlinarith

end Generic

section Pairs2

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (wA : ιA → ℝ) (wB : ιB → ℝ)
  (A : ιA → Submodule k V) (B : ιB → Submodule k V)
  (hA : ∀ i, 0 ≤ wA i) (hA1 : ∑ i, wA i = 1) (hB : ∀ j, 0 ≤ wB j) (hB1 : ∑ j, wB j = 1)

include hA hA1 hB hB1

/-- Height-tracking version of `per_c` (pit26.txt 1651-1658: minimize the sum of rank, dimension
and height divided by their bounds). -/
theorem per_c_h (f : Submodule k V → ℝ) (hnn : ∀ X, 0 ≤ f X) (hbot : f ⊥ ≤ 0)
    (hsub : ∀ X Y, f (X ⊔ Y) ≤ f X + f Y)
    (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ D : Submodule k V, lam * (finrank k D : ℝ) + lam⁻¹ * Psi wA wB A B D + lam * f D ≤
      2 * ((∑ i, wA i * (finrank k (A i) : ℝ)) + ∑ j, wB j * (finrank k (B j) : ℝ)) +
        ((∑ i, wA i * f (A i)) + ∑ j, wB j * f (B j)) := by
  set a := ∑ i, wA i * (finrank k (A i) : ℝ) with ha
  set b := ∑ j, wB j * (finrank k (B j) : ℝ) with hb
  set fa := ∑ i, wA i * f (A i) with hfa
  set fb := ∑ j, wB j * f (B j) with hfb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (by positivity)
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (by positivity)
  have hw := pair_w_nonneg wA wB hA hA1 hB hB1
  have hw1 := pair_w_sum wA wB hA hA1 hB hB1
  set T := ⌈1 / lam⌉₊ with hT
  have hT1 : 1 / lam ≤ (T : ℝ) := Nat.le_ceil _
  have hT2 : (T : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 < 1 / lam := by rw [lt_div_iff₀ hl0]; linarith
  have hTpos : (0 : ℝ) < T := by linarith
  have hTn : 0 < T := by exact_mod_cast hTpos
  have hsum := sum_Psi wA wB A B hA hA1 hB hB1 T
  have hEE0 : EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) 0 (Phi wA A) = a := by
    rw [EE_zero]; unfold Phi; simp [qd_bot, ha]
  have hEET : 0 ≤ EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) T (Phi wA A) :=
    EE_nonneg' _ _ hw T (Phi_nonneg wA A hA)
  have hsum' : ∑ t ∈ Finset.range T, EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t (Psi wA wB A B) ≤ ∑ t ∈ Finset.range T, a / T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (T : ℝ) * (a / T) = a := by field_simp
    rw [this]; linarith
  obtain ⟨t, ht, htle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hTn.ne') hsum'
  have htT : (t : ℝ) + 1 ≤ T := by exact_mod_cast Finset.mem_range.1 ht
  set Z : Submodule k V → ℝ := fun D => (lam * (finrank k D : ℝ) + lam⁻¹ * Psi wA wB A B D) + lam * f D with hZ
  have hlt : lam * (t : ℝ) ≤ 1 := by
    have : (t : ℝ) < 1 / lam := by linarith
    rw [lt_div_iff₀ hl0] at this; nlinarith
  have hEZ : EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t Z ≤ 2 * (a + b) + (fa + fb) := by
    rw [hZ, EE_add, EE_add, EE_smul, EE_smul, EE_smul]
    have hd := dim_bound wA wB A B hA hA1 hB hB1 t
    have h1 : lam * EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t (fun D => (finrank k D : ℝ)) ≤ a + b := by
      calc _ ≤ lam * ((t : ℝ) * (a + b)) := mul_le_mul_of_nonneg_left hd hl0.le
        _ = (lam * t) * (a + b) := by ring
        _ ≤ 1 * (a + b) := mul_le_mul_of_nonneg_right hlt (by linarith)
        _ = a + b := one_mul _
    have h2 : lam⁻¹ * EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t (Psi wA wB A B) ≤ a := by
      calc _ ≤ lam⁻¹ * (a / T) := mul_le_mul_of_nonneg_left htle (by positivity)
        _ = a * (1 / (lam * T)) := by field_simp
        _ ≤ a * 1 := by
            apply mul_le_mul_of_nonneg_left _ ha0
            rw [div_le_one (by positivity)]
            have : 1 ≤ lam * T := by
              have := mul_le_mul_of_nonneg_left hT1 hl0.le
              rwa [mul_one_div_cancel hl0.ne'] at this
            exact this
        _ = a := mul_one a
    have h3 : lam * EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t f ≤ fa + fb := by
      have hS : ∀ y : ιA × ιB, f (A y.1 ⊔ B y.2) ≤ f (A y.1) + f (B y.2) := fun y => hsub _ _
      have hfE := fbound_EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) hw hw1 f hbot hsub t
      have hsm : ∑ y : ιA × ιB, (wA y.1 * wB y.2) * f (A y.1 ⊔ B y.2) ≤ fa + fb := by
        calc _ ≤ ∑ y : ιA × ιB, (wA y.1 * wB y.2) * (f (A y.1) + f (B y.2)) :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hS y) (hw y)
          _ = fa + fb := by
              rw [Fintype.sum_prod_type]
              have e1 : ∑ i, ∑ j, wA i * wB j * f (A i) = fa := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum, hB1, mul_one]
              have e2 : ∑ i, ∑ j, wA i * wB j * f (B j) = fb := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                have : ∀ i, wA i * wB j * f (B j) = wA i * (wB j * f (B j)) :=
                  fun i => by ring
                simp_rw [this, ← Finset.sum_mul, hA1, one_mul]
              simp only [mul_add, Finset.sum_add_distrib]
              rw [e1, e2]
      have hX : 0 ≤ ∑ y : ιA × ιB, (wA y.1 * wB y.2) * f (A y.1 ⊔ B y.2) :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hnn _)
      calc _ ≤ lam * ((t : ℝ) * ∑ y : ιA × ιB, (wA y.1 * wB y.2) * f (A y.1 ⊔ B y.2)) :=
            mul_le_mul_of_nonneg_left hfE hl0.le
        _ = (lam * t) * ∑ y : ιA × ιB, (wA y.1 * wB y.2) * f (A y.1 ⊔ B y.2) := by ring
        _ ≤ 1 * ∑ y : ιA × ιB, (wA y.1 * wB y.2) * f (A y.1 ⊔ B y.2) :=
            mul_le_mul_of_nonneg_right hlt hX
        _ ≤ _ := by linarith
    linarith
  obtain ⟨s, hs⟩ := exists_le_EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) hw hw1 t Z
  exact ⟨Dt _ s, hs.trans hEZ⟩

end Pairs2

section A2h

open RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Hard RestrictedKAP.PIT.AppASteps.Easy

variable {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

theorem Bf_mean (U : G → Submodule k (Fin n → k)) (g : Submodule k (Fin n → k) → ℝ)
    (hsub : ∀ X Y, g (X ⊔ Y) ≤ g X + g Y) :
    (𝔼 b : G, 𝔼 t : G, g (Bf U b t)) ≤ 3 * 𝔼 h : G, g (U h) := by
  have hpt : ∀ b t : G, g (Bf U b t) ≤ g (U b) + g (U t) + g (U (t - b)) := by
    intro b t
    unfold Bf
    exact (hsub _ _).trans (by have := hsub (U b) (U t); linarith)
  have e1 : (𝔼 b : G, 𝔼 t : G, (g (U b) + g (U t) + g (U (t - b)))) = 3 * 𝔼 h : G, g (U h) := by
    simp only [Finset.expect_add_distrib]
    have x1 : (𝔼 b : G, 𝔼 _t : G, g (U b)) = 𝔼 h : G, g (U h) := by
      simp [Finset.expect_const Finset.univ_nonempty]
    have x2 : (𝔼 _b : G, 𝔼 t : G, g (U t)) = 𝔼 h : G, g (U h) := by
      simp [Finset.expect_const Finset.univ_nonempty]
    have x3 : (𝔼 b : G, 𝔼 t : G, g (U (t - b))) = 𝔼 h : G, g (U h) := by
      have := fun b : G => expect_sub_right b (fun h => g (U h))
      simp only [this]
      simp [Finset.expect_const Finset.univ_nonempty]
    rw [x1, x2, x3]; ring
  calc _ ≤ 𝔼 b : G, 𝔼 t : G, (g (U b) + g (U t) + g (U (t - b))) := expect2_le hpt
    _ = _ := e1

/-- Height-tracking `a2_step`: the sampled-sum construction gives `D` with the dimension, the
intersection and the height controlled simultaneously. -/
theorem a2_step_h (f : Submodule k (Fin n → k) → ℝ) (hnn : ∀ X, 0 ≤ f X) (hbot : f ⊥ ≤ 0)
    (hsub : ∀ X Y, f (X ⊔ Y) ≤ f X + f Y)
    (U : G → Submodule k (Fin n → k)) (B1 Bh lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hdim : (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ B1)
    (hh : (𝔼 h : G, f (U h)) ≤ Bh) :
    ∃ D : Submodule k (Fin n → k),
      (Module.finrank k D : ℝ) ≤ (lam ^ 2)⁻¹ * (8 * B1 + 4 * Bh) ∧
      (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Iz U D a b t) ≤ lam ^ 2 * (8 * B1 + 4 * Bh) ∧
      f D ≤ (lam ^ 2)⁻¹ * (8 * B1 + 4 * Bh) := by
  have hl2 : 0 < lam ^ 2 := by positivity
  have hl2' : lam ^ 2 < 1 := by nlinarith
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs1 : ∑ _i : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  have hs2 : ∑ _j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod]
    field_simp
  obtain ⟨D, h1⟩ := per_c_h (fun _ : G => (Fintype.card G : ℝ)⁻¹)
    (fun _ : G × G => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) U (fun j => Bf U j.1 j.2)
    (fun _ => by positivity) hs1 (fun _ => by positivity) hs2 f hnn hbot hsub (lam ^ 2) hl2 hl2'
  have eA : ∑ i : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (U i) : ℝ) ≤ B1 := by
    rw [sum1_eq_expect]; exact hdim
  have eAf : ∑ i : G, (Fintype.card G : ℝ)⁻¹ * f (U i) ≤ Bh := by
    rw [sum1_eq_expect]; exact hh
  have hfin : ∀ X Y : Submodule k (Fin n → k),
      (Module.finrank k (X ⊔ Y : Submodule k (Fin n → k)) : ℝ) ≤
        (Module.finrank k X : ℝ) + (Module.finrank k Y : ℝ) := fun X Y => by
    exact_mod_cast finrank_sup_le' X Y
  have eB : ∑ j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) *
      (Module.finrank k (Bf U j.1 j.2) : ℝ) ≤ 3 * B1 := by
    rw [sum2_eq_expect (fun b t => (Module.finrank k (Bf U b t) : ℝ))]
    have := Bf_mean U (fun X => (Module.finrank k X : ℝ)) hfin
    linarith
  have eBf : ∑ j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) *
      f (Bf U j.1 j.2) ≤ 3 * Bh := by
    rw [sum2_eq_expect (fun b t => f (Bf U b t))]
    have := Bf_mean U f hsub
    linarith
  have e3 := sum3_eq_expect (fun a b t => Iz U D a b t)
  have hPsi0 : 0 ≤ Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun _ : G × G => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) U (fun j => Bf U j.1 j.2) D :=
    Psi_nonneg _ _ _ _ (fun _ => by positivity) (fun _ => by positivity) _
  have hd0 : 0 ≤ (Module.finrank k D : ℝ) := by positivity
  have hf0 := hnn D
  have hR : 2 * ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (U i) : ℝ)) +
      ∑ j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) *
        (Module.finrank k (Bf U j.1 j.2) : ℝ)) +
      ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * f (U i)) +
        ∑ j : G × G, ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) * f (Bf U j.1 j.2)) ≤
      8 * B1 + 4 * Bh := by linarith
  refine ⟨D, ?_, ?_, ?_⟩
  · have : lam ^ 2 * (Module.finrank k D : ℝ) ≤ 8 * B1 + 4 * Bh := by
      have h' : (lam ^ 2)⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G × G => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) U (fun j => Bf U j.1 j.2) D
          ≥ 0 := by positivity
      have : 0 ≤ lam ^ 2 * f D := by positivity
      linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hl2]; linarith
  · rw [← e3]
    have h' : (lam ^ 2)⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G × G => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) U (fun j => Bf U j.1 j.2) D
          ≤ 8 * B1 + 4 * Bh := by
      have : 0 ≤ lam ^ 2 * (Module.finrank k D : ℝ) := by positivity
      have : 0 ≤ lam ^ 2 * f D := by positivity
      linarith
    have h'' : Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G × G => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) U (fun j => Bf U j.1 j.2) D
          ≤ lam ^ 2 * (8 * B1 + 4 * Bh) := by
      rw [inv_mul_le_iff₀ hl2] at h'; linarith
    unfold Psi at h''
    exact h''
  · have : lam ^ 2 * f D ≤ 8 * B1 + 4 * Bh := by
      have h' : 0 ≤ (lam ^ 2)⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G × G => (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) U (fun j => Bf U j.1 j.2) D := by positivity
      have : 0 ≤ lam ^ 2 * (Module.finrank k D : ℝ) := by positivity
      linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hl2]; linarith

end A2h

section Step4a

open RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Hard RestrictedKAP.PIT.AppASteps.Easy

/-- The height calculus fact needed (`H(X + Y) ≤ H(X) + H(Y)` for spaces, pit26.txt 1627-1631). -/
def HeightSubadd (σ : Type) (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∀ X Y : Submodule (RatFn σ p) (Fin n → RatFn σ p),
    spaceHeight (X ⊔ Y) ≤ spaceHeight X + spaceHeight Y

theorem step4a_h_of (d : ℕ) :
    ∀ C₁ C₂ C₃ Ch : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < Ch → ∃ C₄ C₄h : ℝ, 0 < C₄ ∧ 0 < C₄h ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          HeightSubadd (BlockVars nn) p n → spaceHeight (⊥ : Submodule (RatFn (BlockVars nn) p)
            (Fin n → RatFn (BlockVars nn) p)) = 0 →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
          ∀ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
            (∀ h, U (-h) = U h) →
            (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
              C₁ * lam⁻¹ * meanTri (rP P) →
            CutEst (rP P) U (C₂ * lam * meanTri (rP P)) →
            (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) →
            ∀ J : G → G → Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p),
              (∀ a b, InTensor (U a) (J a b)) →
              LiftEst (rP P) U J (C₃ * lam * meanTri (rP P)) →
            ∃ D : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤
                C₄ * (lam ^ 3)⁻¹ * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G,
                (Module.finrank (RatFn (BlockVars nn) p) (((U a).map D.mkQ ⊓ (U b).map D.mkQ :
                  Submodule (RatFn (BlockVars nn) p) ((Fin n → RatFn (BlockVars nn) p) ⧸ D))) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) ∧
              (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤
                C₄ * lam * meanTri (rP P) ∧
              (spaceHeight D : ℝ) ≤ C₄h * (lam ^ 3)⁻¹ * meanTri (rP P) := by
  intro C₁ C₂ C₃ Ch h1 h2 h3 h4
  refine ⟨2 * C₃ + 2 * C₂ + 2 * (8 * C₁ + 4 * Ch), 8 * C₁ + 4 * Ch, by positivity, by positivity, ?_⟩
  intro p _ hp nn G _ _ n P hbm hs ho hsub hbot lam hl0 hl1 U hU hdim hcut hhU J hJ hlift
  set Q := rP P with hQ
  have hoQ : ∀ h, Q (-h) = - Q h := by
    intro h; ext i j; simp [hQ, rP, ho h, ratMat]
  have hr : 0 ≤ meanTri Q := meanTri_nonneg Q
  have hnn : ∀ X : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p), 0 ≤ (spaceHeight X : ℝ) := fun X => Nat.cast_nonneg _
  have hsubR : ∀ X Y : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
      (spaceHeight (X ⊔ Y) : ℝ) ≤ (spaceHeight X : ℝ) + (spaceHeight Y : ℝ) := fun X Y => by
    rw [← Nat.cast_add]; exact Nat.cast_le.2 (hsub X Y)
  obtain ⟨D, hD1, hD2, hD3⟩ := a2_step_h (k := RatFn (BlockVars nn) p) (G := G) (n := n) (fun X => (spaceHeight X : ℝ)) hnn (by rw [hbot]; simp)
    hsubR U (C₁ * lam⁻¹ * meanTri Q) (Ch * lam⁻¹ * meanTri Q)
    lam hl0 hl1 hdim hhU
  have hK : (lam ^ 2)⁻¹ * (8 * (C₁ * lam⁻¹ * meanTri Q) + 4 * (Ch * lam⁻¹ * meanTri Q)) =
      (8 * C₁ + 4 * Ch) * ((lam ^ 3)⁻¹ * meanTri Q) := by field_simp
  have hK' : lam ^ 2 * (8 * (C₁ * lam⁻¹ * meanTri Q) + 4 * (Ch * lam⁻¹ * meanTri Q)) =
      (8 * C₁ + 4 * Ch) * lam * meanTri Q := by field_simp
  rw [hK] at hD1 hD3
  rw [hK'] at hD2
  have hK0 : 0 < 8 * C₁ + 4 * Ch := by positivity
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · have hX : 0 ≤ (lam ^ 3)⁻¹ * meanTri Q := by positivity
    calc (Module.finrank (RatFn (BlockVars nn) p) D : ℝ) ≤ _ := hD1
      _ ≤ (2 * C₃ + 2 * C₂ + 2 * (8 * C₁ + 4 * Ch)) * ((lam ^ 3)⁻¹ * meanTri Q) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring
  · have hX : 0 ≤ lam * meanTri Q := by positivity
    have hpt : ∀ a b t : G, Iq U D a b ≤ Iz U D a b t := by
      intro a b t
      unfold Iq Iz Bf
      exact_mod_cast Submodule.finrank_mono (inf_le_inf_left _ (Submodule.map_mono
        (le_sup_of_le_left le_sup_left)))
    have key : (𝔼 a : G, 𝔼 b : G, 𝔼 _t : G, Iq U D a b) ≤ 𝔼 a : G, 𝔼 b : G, 𝔼 t : G, Iz U D a b t :=
      Finset.expect_le_expect (fun a _ => Finset.expect_le_expect (fun b _ =>
        Finset.expect_le_expect (fun t _ => hpt a b t)))
    rw [expect3_const] at key
    have : (𝔼 a : G, 𝔼 b : G, Iq U D a b) ≤ (8 * C₁ + 4 * Ch) * lam * meanTri Q :=
      key.trans hD2
    calc (𝔼 a : G, 𝔼 b : G, Iq U D a b) ≤ _ := this
      _ ≤ (2 * C₃ + 2 * C₂ + 2 * (8 * C₁ + 4 * Ch)) * lam * meanTri Q := by
          rw [mul_assoc _ lam, mul_assoc _ lam]
          exact mul_le_mul_of_nonneg_right (by linarith) hX
  · have key := Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun a _ =>
      Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun b _ =>
      Finset.expect_le_expect (s := (Finset.univ : Finset G)) (fun t _ =>
        pt4a Q hoQ U hU J hJ D a b t)))
    simp only [Finset.expect_add_distrib] at key
    have hL : (𝔼 a : G, 𝔼 b : G, Lt Q U J a b) ≤ C₃ * lam * meanTri Q := hlift
    obtain ⟨-, -, hc3, hc4, -, -⟩ := hcut
    have hc3' : (𝔼 a : G, 𝔼 b : G, C3 Q U a b) ≤ C₂ * lam * meanTri Q := hc3
    have hc4' : (𝔼 a : G, 𝔼 b : G, C4 Q U a b) ≤ C₂ * lam * meanTri Q := hc4
    rw [expect3_const (Lt Q U J), E3_at (Lt Q U J), E3_shift1 (C4 Q U), E3_shift2 (C3 Q U),
      E3_shift3 (Iz U D)] at key
    have : (𝔼 a : G, 𝔼 b : G, 𝔼 t : G, (projRank D D (J a b - J a t) : ℝ)) ≤ _ := key
    refine this.trans ?_
    have hLt : (𝔼 a : G, 𝔼 t : G, Lt Q U J a t) ≤ C₃ * lam * meanTri Q := hL
    linarith
  · calc (spaceHeight D : ℝ) ≤ _ := hD3
      _ = _ := by ring

end Step4a

section A2CondH

open RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Hard RestrictedKAP.PIT.AppASteps.Easy

variable {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

theorem E_negsub2 (g : G → G → ℝ) :
    (𝔼 c : G, 𝔼 i : G, g i (-c - i)) = 𝔼 i : G, 𝔼 b : G, g i b := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun i _ => expect_negsub i (fun b => g i b))

/-- Height-tracking version of `a2_cond_step`. -/
theorem a2_cond_step_h (f : Submodule k (Fin n → k) → ℝ) (hnn : ∀ X, 0 ≤ f X) (hbot : f ⊥ ≤ 0)
    (hsub : ∀ X Y, f (X ⊔ Y) ≤ f X + f Y) (P : G → Matrix (Fin n) (Fin n) k) (dd : ℝ)
    (hbd : ∀ a b, f (Acol P a b) ≤ dd * ((tri P a b).rank : ℝ)) (lam : ℝ) (hl0 : 0 < lam)
    (hl1 : lam < 1) :
    ∃ Y : G → Submodule k (Fin n → k),
      (𝔼 c : G, (Module.finrank k (Y c) : ℝ)) ≤ lam⁻¹ * ((4 + 2 * dd) * meanTri P) ∧
      (𝔼 c : G, 𝔼 i : G, 𝔼 j : G,
        (Module.finrank k ↥((Acol P i (-c - i) ⊓ Acol P j (-c - j)).map (Y c).mkQ) : ℝ)) ≤
        lam * ((4 + 2 * dd) * meanTri P) ∧
      (𝔼 c : G, f (Y c)) ≤ lam⁻¹ * ((4 + 2 * dd) * meanTri P) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs1 : ∑ _i : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  have hD : ∀ c : G, ∃ D : Submodule k (Fin n → k), lam * (Module.finrank k D : ℝ) +
      lam⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun _ : G => (Fintype.card G : ℝ)⁻¹)
        (fun i => Acol P i (-c - i)) (fun j => Acol P j (-c - j)) D + lam * f D ≤
      2 * ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (Acol P i (-c - i)) : ℝ)) +
        ∑ j : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (Acol P j (-c - j)) : ℝ)) +
      ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * f (Acol P i (-c - i))) +
        ∑ j : G, (Fintype.card G : ℝ)⁻¹ * f (Acol P j (-c - j))) := fun c =>
    per_c_h (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun i => Acol P i (-c - i)) (fun j => Acol P j (-c - j))
      (fun _ => by positivity) hs1 (fun _ => by positivity) hs1 f hnn hbot hsub lam hl0 hl1
  choose D hD using hD
  have hrank : ∀ a b : G, (Module.finrank k (Acol P a b) : ℝ) = ((tri P a b).rank : ℝ) := by
    intro a b
    unfold Acol
    rw [Matrix.finrank_range_mulVecLin]
  set Rc : G → ℝ := fun c =>
    2 * ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (Acol P i (-c - i)) : ℝ)) +
        ∑ j : G, (Fintype.card G : ℝ)⁻¹ * (Module.finrank k (Acol P j (-c - j)) : ℝ)) +
      ((∑ i : G, (Fintype.card G : ℝ)⁻¹ * f (Acol P i (-c - i))) +
        ∑ j : G, (Fintype.card G : ℝ)⁻¹ * f (Acol P j (-c - j))) with hRc
  have hR : (𝔼 c : G, Rc c) ≤ (4 + 2 * dd) * meanTri P := by
    have e1 : (𝔼 c : G, 𝔼 i : G, (Module.finrank k (Acol P i (-c - i)) : ℝ)) = meanTri P := by
      simp only [hrank]
      rw [E_negsub2 (fun i b => ((tri P i b).rank : ℝ))]; rfl
    have e2 : (𝔼 c : G, 𝔼 i : G, f (Acol P i (-c - i))) ≤ dd * meanTri P := by
      have := E_negsub2 (fun i b => f (Acol P i b))
      rw [this]
      calc _ ≤ 𝔼 i : G, 𝔼 b : G, dd * ((tri P i b).rank : ℝ) :=
            Finset.expect_le_expect (fun i _ => Finset.expect_le_expect (fun b _ => hbd i b))
        _ = _ := by
            unfold meanTri
            simp only [← Finset.mul_expect]
    simp only [hRc, sum1_eq_expect]
    have : (𝔼 c : G, (2 * ((𝔼 i : G, (Module.finrank k (Acol P i (-c - i)) : ℝ)) +
          𝔼 j : G, (Module.finrank k (Acol P j (-c - j)) : ℝ)) +
        ((𝔼 i : G, f (Acol P i (-c - i))) + 𝔼 j : G, f (Acol P j (-c - j))))) =
        4 * (𝔼 c : G, 𝔼 i : G, (Module.finrank k (Acol P i (-c - i)) : ℝ)) +
          2 * (𝔼 c : G, 𝔼 i : G, f (Acol P i (-c - i))) := by
      simp only [Finset.expect_add_distrib, ← Finset.mul_expect]; ring
    rw [this, e1]; linarith
  have hnnR : ∀ c, 0 ≤ Rc c := fun c =>
    le_trans (by
      have := hnn (D c)
      have : 0 ≤ lam * (Module.finrank k (D c) : ℝ) := by positivity
      have h3 : 0 ≤ lam⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun i => Acol P i (-c - i))
          (fun j => Acol P j (-c - j)) (D c) :=
        mul_nonneg (inv_nonneg.2 hl0.le) (Psi_nonneg _ _ _ _ (fun _ => by positivity)
          (fun _ => by positivity) _)
      have : 0 ≤ lam * f (D c) := mul_nonneg hl0.le (hnn _)
      positivity) (hD c)
  have hPsi0 : ∀ c, 0 ≤ Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun i => Acol P i (-c - i))
      (fun j => Acol P j (-c - j)) (D c) := fun c =>
    Psi_nonneg _ _ _ _ (fun _ => by positivity) (fun _ => by positivity) _
  have hd1 : ∀ c, (Module.finrank k (D c) : ℝ) ≤ lam⁻¹ * Rc c := by
    intro c
    have h1 := hD c
    have h2 := hPsi0 c
    have h3 := hnn (D c)
    have : lam * (Module.finrank k (D c) : ℝ) ≤ Rc c := by
      have : 0 ≤ lam⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun i => Acol P i (-c - i))
          (fun j => Acol P j (-c - j)) (D c) := mul_nonneg (inv_nonneg.2 hl0.le) h2
      have : 0 ≤ lam * f (D c) := mul_nonneg hl0.le h3
      linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hl0]; linarith
  have hf1 : ∀ c, f (D c) ≤ lam⁻¹ * Rc c := by
    intro c
    have h1 := hD c
    have h2 := hPsi0 c
    have : lam * f (D c) ≤ Rc c := by
      have : 0 ≤ lam⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹)
          (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun i => Acol P i (-c - i))
          (fun j => Acol P j (-c - j)) (D c) := mul_nonneg (inv_nonneg.2 hl0.le) h2
      have : 0 ≤ lam * (Module.finrank k (D c) : ℝ) := by positivity
      linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hl0]; linarith
  have hPs1 : ∀ c, Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun i => Acol P i (-c - i)) (fun j => Acol P j (-c - j)) (D c) ≤ lam * Rc c := by
    intro c
    have h1 := hD c
    have h2 := hPsi0 c
    have h3 := hnn (D c)
    have : lam⁻¹ * Psi (fun _ : G => (Fintype.card G : ℝ)⁻¹) (fun _ : G => (Fintype.card G : ℝ)⁻¹)
        (fun i => Acol P i (-c - i)) (fun j => Acol P j (-c - j)) (D c) ≤ Rc c := by
      have : 0 ≤ lam * (Module.finrank k (D c) : ℝ) := by positivity
      have : 0 ≤ lam * f (D c) := mul_nonneg hl0.le h3
      linarith
    rw [inv_mul_le_iff₀ hl0] at this; linarith
  refine ⟨D, ?_, ?_, ?_⟩
  · calc (𝔼 c : G, (Module.finrank k (D c) : ℝ)) ≤ 𝔼 c : G, lam⁻¹ * Rc c :=
          Finset.expect_le_expect (fun c _ => hd1 c)
      _ = lam⁻¹ * 𝔼 c : G, Rc c := by rw [← Finset.mul_expect]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (inv_nonneg.2 hl0.le)
  · have hI : ∀ c i j, (Module.finrank k ↥((Acol P i (-c - i) ⊓ Acol P j (-c - j)).map (D c).mkQ) : ℝ) ≤
        (Module.finrank k (((Acol P i (-c - i)).map (D c).mkQ ⊓ (Acol P j (-c - j)).map (D c).mkQ :
          Submodule k ((Fin n → k) ⧸ D c))) : ℝ) := fun c i j => by
      exact_mod_cast Submodule.finrank_mono (Submodule.map_inf_le _)
    have h1 : ∀ c : G, (∑ i : G, ∑ j : G, (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
        (Module.finrank k ↥((Acol P i (-c - i) ⊓ Acol P j (-c - j)).map (D c).mkQ) : ℝ)) ≤
        lam * Rc c := by
      intro c
      refine le_trans ?_ (hPs1 c)
      unfold Psi
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hI c i j) (by positivity)
    rw [← sum_ccc]
    calc _ ≤ ∑ c : G, (Fintype.card G : ℝ)⁻¹ * (lam * Rc c) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h1 c) (by positivity)
      _ = lam * 𝔼 c : G, Rc c := by
          rw [sum1_eq_expect (fun c => lam * Rc c), ← Finset.mul_expect]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hl0.le
  · calc (𝔼 c : G, f (D c)) ≤ 𝔼 c : G, lam⁻¹ * Rc c :=
          Finset.expect_le_expect (fun c _ => hf1 c)
      _ = lam⁻¹ * 𝔼 c : G, Rc c := by rw [← Finset.mul_expect]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (inv_nonneg.2 hl0.le)

end A2CondH

section Step12Core

open RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Hard RestrictedKAP.PIT.AppASteps.Easy

theorem step12_core {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (f : Submodule k (Fin n → k) → ℝ) (hnn : ∀ X, 0 ≤ f X) (hbot : f ⊥ ≤ 0)
    (hsub : ∀ X Y, f (X ⊔ Y) ≤ f X + f Y) (dd : ℝ) (hdd : 0 ≤ dd)
    (P : G → Matrix (Fin n) (Fin n) k)
    (hbdA : ∀ a b, f (Acol P a b) ≤ dd * ((tri P a b).rank : ℝ))
    (hbdR : ∀ u h a0, f (rowsp (Fu P u h - Fu P u a0)) ≤ dd * ((Fu P u h - Fu P u a0).rank : ℝ))
    (hbdR' : ∀ u h a0, f (rowsp (Gu P u h - Fu P u a0)) ≤ dd * ((Gu P u h - Fu P u a0).rank : ℝ))
    (hsym : ∀ h, (P h).transpose = P h) (hodd : ∀ h, P (-h) = - P h)
    (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ U : G → Submodule k (Fin n → k),
      (∀ h, U (-h) = U h) ∧
      (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ (28 + 8 * dd) * lam⁻¹ * meanTri P ∧
      CutEst P U ((10 + 2 * dd) * lam * meanTri P) ∧
      (𝔼 h : G, f (U h)) ≤ (2 * (dd * (10 + 2 * dd) + 4 + 2 * dd)) * lam⁻¹ * meanTri P := by
  obtain ⟨Y, hY1, hY2, hY3⟩ := a2_cond_step_h f hnn hbot hsub P dd hbdA lam hl0 hl1
  have hr : 0 ≤ meanTri P := meanTri_nonneg P
  -- the selection of `u, a0`
  set S2 : G → ℝ := fun u => 𝔼 a : G, 𝔼 b : G, Fz P Y (-a - b) a (a + u) with hS2
  have hS2avg : (𝔼 u : G, S2 u) ≤ lam * ((4 + 2 * dd) * meanTri P) := by
    have := S2_reparam (Fz P Y)
    exact this.le.trans hY2
  set fp : G → G → ℝ := fun u a0 =>
    (𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ)) + (𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ)) +
      lam⁻¹ * S2 u with hfp
  have hfavg : (𝔼 u : G, 𝔼 a0 : G, fp u a0) ≤ (10 + 2 * dd) * meanTri P := by
    have e : (𝔼 u : G, 𝔼 a0 : G, fp u a0) =
        (𝔼 u : G, 𝔼 a0 : G, 𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ)) +
        (𝔼 u : G, 𝔼 a0 : G, 𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ)) +
        lam⁻¹ * 𝔼 u : G, S2 u := by
      simp only [hfp, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect]
    rw [e]
    have h1 := S1a_bound P
    have h2 := S1b_bound P
    have h3 : lam⁻¹ * (𝔼 u : G, S2 u) ≤ lam⁻¹ * (lam * ((4 + 2 * dd) * meanTri P)) :=
      mul_le_mul_of_nonneg_left hS2avg (inv_nonneg.2 hl0.le)
    have h4 : lam⁻¹ * (lam * ((4 + 2 * dd) * meanTri P)) = (4 + 2 * dd) * meanTri P := by
      field_simp
    linarith
  obtain ⟨u, a0, hua⟩ := exists_pair_le fp _ hfavg
  set s1a : ℝ := 𝔼 a : G, ((Fu P u a - Fu P u a0).rank : ℝ) with hs1a
  set s1b : ℝ := 𝔼 b : G, ((Gu P u b - Fu P u a0).rank : ℝ) with hs1b
  have hs1a0 : 0 ≤ s1a := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs1b0 : 0 ≤ s1b := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hS2u0 : 0 ≤ S2 u := by
    simp only [hS2]
    exact Finset.expect_nonneg (fun a _ => Finset.expect_nonneg (fun b _ => by
      unfold Fz; positivity))
  have hfu : s1a + s1b + lam⁻¹ * S2 u ≤ (10 + 2 * dd) * meanTri P := hua
  have hS2le : S2 u ≤ lam * ((10 + 2 * dd) * meanTri P) := by
    have h1 : lam⁻¹ * S2 u ≤ (10 + 2 * dd) * meanTri P := by linarith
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
  refine ⟨U, hUneg, ?_, ?_, ?_⟩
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
    have hYb : (𝔼 h : G, (Module.finrank k (Y h) : ℝ)) ≤ lam⁻¹ * ((4 + 2 * dd) * meanTri P) := hY1
    calc (𝔼 h : G, (Module.finrank k (U h) : ℝ)) ≤ _ := step1
      _ = 2 * (s1a + s1b + 𝔼 h : G, (Module.finrank k (Y h) : ℝ)) := by rw [step2, step3]
      _ ≤ (28 + 8 * dd) * lam⁻¹ * meanTri P := by
          have hs : s1a + s1b ≤ (10 + 2 * dd) * meanTri P := by
            have := mul_nonneg (inv_nonneg.2 hl0.le) hS2u0
            linarith
          have hq : (10 + 2 * dd) * meanTri P ≤ (10 + 2 * dd) * (lam⁻¹ * meanTri P) :=
            mul_le_mul_of_nonneg_left hinv (by linarith)
          have e1 : lam⁻¹ * ((4 + 2 * dd) * meanTri P) = (4 + 2 * dd) * (lam⁻¹ * meanTri P) := by ring
          have e2 : (28 + 8 * dd) * lam⁻¹ * meanTri P = (28 + 8 * dd) * (lam⁻¹ * meanTri P) := by ring
          rw [e2]
          rw [e1] at hYb
          nlinarith
  · -- cut estimates
    have hΦpt : ∀ a b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b ≤ Fz P Y (-a - b) a (a + u) := by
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
      unfold RestrictedKAP.PIT.AppASteps.Hard.Phi
      exact_mod_cast m.trans c
    have hΦ : (𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b) ≤ (10 + 2 * dd) * lam * meanTri P := by
      calc (𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b) ≤ 𝔼 a : G, 𝔼 b : G, Fz P Y (-a - b) a (a + u) :=
            expect2_le hΦpt
        _ = S2 u := rfl
        _ ≤ _ := hS2le.trans (le_of_eq (by ring))
    have p1 : ∀ a b : G, (projRank (U a) (U b ⊔ U (-a - b)) (tri P a b) : ℝ) =
        RestrictedKAP.PIT.AppASteps.Hard.Phi P U b (-a - b) := by
      intro a b; unfold RestrictedKAP.PIT.AppASteps.Hard.Phi
      rw [show -b - (-a - b) = a by abel, tri_perm1]
    have p3 : ∀ a b : G, (projRank (U b) (U a ⊔ U (-a - b)) (tri P a b) : ℝ) =
        RestrictedKAP.PIT.AppASteps.Hard.Phi P U (-a - b) a := by
      intro a b; unfold RestrictedKAP.PIT.AppASteps.Hard.Phi
      rw [show -(-a - b) - a = b by abel, tri_perm2, sup_comm]
    have tr : ∀ (X Y' : Submodule k (Fin n → k)) (a b : G),
        projRank X Y' (tri P a b) = projRank Y' X (tri P a b) := by
      intro X Y' a b
      rw [projRank_transpose X Y' (tri P a b), tri_symm' P hsym]
    have q1 := expect2_equiv eD (RestrictedKAP.PIT.AppASteps.Hard.Phi P U)
    have q3 := expect2_equiv eA (RestrictedKAP.PIT.AppASteps.Hard.Phi P U)
    refine ⟨?_, ?_, ?_, ?_, hΦ, ?_⟩
    · calc _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U b (-a - b) :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => p1 a b))
        _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b := q1
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U b (-a - b) :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => by
              rw [← p1 a b, tr]))
        _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b := q1
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U (-a - b) a :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => p3 a b))
        _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b := q3
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U (-a - b) a :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => by
              rw [← p3 a b, tr]))
        _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b := q3
        _ ≤ _ := hΦ
    · calc _ = 𝔼 a : G, 𝔼 b : G, RestrictedKAP.PIT.AppASteps.Hard.Phi P U a b :=
            Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun b _ => by
              unfold RestrictedKAP.PIT.AppASteps.Hard.Phi; rw [tr]))
        _ ≤ _ := hΦ
  · -- height bound
    have hWh : ∀ h, f (W h) ≤ dd * ((Fu P u h - Fu P u a0).rank : ℝ) +
        dd * ((Gu P u h - Fu P u a0).rank : ℝ) + f (Y h) := by
      intro h
      have hWh' : W h = rowsp (Fu P u h - Fu P u a0) ⊔ rowsp (Gu P u h - Fu P u a0) ⊔ Y h := rfl
      rw [hWh']
      have a1 := hsub (rowsp (Fu P u h - Fu P u a0) ⊔ rowsp (Gu P u h - Fu P u a0)) (Y h)
      have a2 := hsub (rowsp (Fu P u h - Fu P u a0)) (rowsp (Gu P u h - Fu P u a0))
      have a3 := hbdR u h a0
      have a4 := hbdR' u h a0
      linarith
    set Wf : G → ℝ := fun h => dd * ((Fu P u h - Fu P u a0).rank : ℝ) +
        dd * ((Gu P u h - Fu P u a0).rank : ℝ) + f (Y h) with hWf
    have step1 : (𝔼 h : G, f (U h)) ≤ 𝔼 h : G, (Wf h + Wf (-h)) :=
      expect_le' (fun h => (hsub (W h) (W (-h))).trans (add_le_add (hWh h) (hWh (-h))))
    have step2 : (𝔼 h : G, (Wf h + Wf (-h))) = 2 * 𝔼 h : G, Wf h := by
      rw [expect_add', expect_neg' Wf]; ring
    have step3 : (𝔼 h : G, Wf h) = dd * s1a + dd * s1b + 𝔼 h : G, f (Y h) := by
      simp only [hWf, Finset.expect_add_distrib, ← Finset.mul_expect]; rfl
    have hinv : meanTri P ≤ lam⁻¹ * meanTri P := by
      have : 1 ≤ lam⁻¹ := by rw [one_le_inv₀ hl0]; exact hl1.le
      nlinarith
    have hs : s1a + s1b ≤ (10 + 2 * dd) * meanTri P := by
      have := mul_nonneg (inv_nonneg.2 hl0.le) hS2u0
      linarith
    have hq : (10 + 2 * dd) * meanTri P ≤ (10 + 2 * dd) * (lam⁻¹ * meanTri P) :=
      mul_le_mul_of_nonneg_left hinv (by linarith)
    have hq2 : dd * (s1a + s1b) ≤ dd * ((10 + 2 * dd) * (lam⁻¹ * meanTri P)) :=
      mul_le_mul_of_nonneg_left (hs.trans hq) hdd
    have e1 : lam⁻¹ * ((4 + 2 * dd) * meanTri P) = (4 + 2 * dd) * (lam⁻¹ * meanTri P) := by ring
    have e2 : (2 * (dd * (10 + 2 * dd) + 4 + 2 * dd)) * lam⁻¹ * meanTri P =
        (2 * (dd * (10 + 2 * dd) + 4 + 2 * dd)) * (lam⁻¹ * meanTri P) := by ring
    rw [e2]
    rw [e1] at hY3
    calc (𝔼 h : G, f (U h)) ≤ _ := step1
      _ = 2 * (dd * s1a + dd * s1b + 𝔼 h : G, f (Y h)) := by rw [step2, step3]
      _ ≤ _ := by nlinarith


end Step12Core

section Step12H

open RestrictedKAP.PIT.AppASteps RestrictedKAP.PIT.AppASteps.Hard RestrictedKAP.PIT.AppASteps.Easy

/-- The height calculus fact: the column space of a block-multilinear polynomial matrix of
(rational) rank `r` has height at most `d r` (pit26.txt 1797 and 1627-1634). -/
def PolyColHeight (d : ℕ) (nn : Fin d → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p), IsBM M →
    spaceHeight (LinearMap.range (ratMat M).mulVecLin) ≤ d * (ratMat M).rank

theorem rowsp_height_le {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hcol : PolyColHeight d nn p n) (M : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p))
    (hM : IsBM M) : spaceHeight (rowsp (ratMat M)) ≤ d * (ratMat M).rank := by
  have h := hcol M.transpose hM.transpose
  have e : ratMat M.transpose = (ratMat M).transpose := by
    unfold ratMat; rw [Matrix.transpose_map]
  rw [e, Matrix.rank_transpose] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem step12_h_of (d : ℕ) :
    ∃ C₁ C₂ Ch : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < Ch ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ (nn : Fin d → ℕ) (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ)
          (P : G → Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
          (∀ h, IsBM (P h)) → (∀ h, (P h).transpose = P h) → (∀ h, P (-h) = - P h) →
          HeightSubadd (BlockVars nn) p n → PolyColHeight d nn p n →
          spaceHeight (⊥ : Submodule (RatFn (BlockVars nn) p)
            (Fin n → RatFn (BlockVars nn) p)) = 0 →
          ∀ lam : ℝ, 0 < lam → lam < 1 →
            ∃ U : G → Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
              (∀ h, U (-h) = U h) ∧
              (𝔼 h : G, (Module.finrank (RatFn (BlockVars nn) p) (U h) : ℝ)) ≤
                C₁ * lam⁻¹ * meanTri (rP P) ∧
              CutEst (rP P) U (C₂ * lam * meanTri (rP P)) ∧
              (𝔼 h : G, (spaceHeight (U h) : ℝ)) ≤ Ch * lam⁻¹ * meanTri (rP P) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨28 + 8 * d, 10 + 2 * d, 2 * (d * (10 + 2 * d) + 4 + 2 * d), by positivity, by positivity,
    by positivity, ?_⟩
  intro p _ hp nn G _ _ n P hbm hs ho hsub hcol hbot lam hl0 hl1
  have hsubR : ∀ X Y : Submodule (RatFn (BlockVars nn) p) (Fin n → RatFn (BlockVars nn) p),
      (spaceHeight (X ⊔ Y) : ℝ) ≤ (spaceHeight X : ℝ) + (spaceHeight Y : ℝ) := fun X Y => by
    rw [← Nat.cast_add]; exact Nat.cast_le.2 (hsub X Y)
  have hsymQ : ∀ h, (rP P h).transpose = rP P h := by
    intro h; simp only [rP, ratMat]; rw [← Matrix.transpose_map, hs h]
  have hoQ : ∀ h, rP P (-h) = - rP P h := by
    intro h; ext i j; simp [rP, ho h, ratMat]
  have hcolR : ∀ M : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p), IsBM M →
      (spaceHeight (LinearMap.range (ratMat M).mulVecLin) : ℝ) ≤ (d : ℝ) * ((ratMat M).rank : ℝ) :=
    fun M hM => by exact_mod_cast hcol M hM
  have hrowR : ∀ M : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p), IsBM M →
      (spaceHeight (rowsp (ratMat M)) : ℝ) ≤ (d : ℝ) * ((ratMat M).rank : ℝ) :=
    fun M hM => by exact_mod_cast rowsp_height_le hcol M hM
  have hbdA : ∀ a b, (spaceHeight (Acol (rP P) a b) : ℝ) ≤ (d : ℝ) * ((tri (rP P) a b).rank : ℝ) := by
    intro a b
    have e : tri (rP P) a b = ratMat (P a + P b + P (-a - b)) := by
      simp [tri, rP, ratMat, Matrix.map_add]
    have := hcolR (P a + P b + P (-a - b)) (((hbm a).add (hbm b)).add (hbm _))
    unfold Acol; rw [e]; exact this
  have hbdR : ∀ u h a0, (spaceHeight (rowsp (Fu (rP P) u h - Fu (rP P) u a0)) : ℝ) ≤
      (d : ℝ) * ((Fu (rP P) u h - Fu (rP P) u a0).rank : ℝ) := by
    intro u h a0
    have e : Fu (rP P) u h - Fu (rP P) u a0 =
        ratMat ((P (h + u) - P h) - (P (a0 + u) - P a0)) := by
      simp [Fu, rP, ratMat, Matrix.map_sub]
    have := hrowR ((P (h + u) - P h) - (P (a0 + u) - P a0))
      (((hbm _).sub (hbm _)).sub ((hbm _).sub (hbm _)))
    rw [e]; exact this
  have hbdR' : ∀ u h a0, (spaceHeight (rowsp (Gu (rP P) u h - Fu (rP P) u a0)) : ℝ) ≤
      (d : ℝ) * ((Gu (rP P) u h - Fu (rP P) u a0).rank : ℝ) := by
    intro u h a0
    have e : Gu (rP P) u h - Fu (rP P) u a0 =
        ratMat ((P h - P (h - u)) - (P (a0 + u) - P a0)) := by
      simp [Gu, Fu, rP, ratMat, Matrix.map_sub]
    have := hrowR ((P h - P (h - u)) - (P (a0 + u) - P a0))
      (((hbm _).sub (hbm _)).sub ((hbm _).sub (hbm _)))
    rw [e]; exact this
  exact step12_core (k := RatFn (BlockVars nn) p) (G := G) (n := n)
    (fun X => (spaceHeight X : ℝ)) (fun X => Nat.cast_nonneg _) (by rw [hbot]; simp) hsubR (d : ℝ)
    hd0 (rP P) hbdA hbdR hbdR' hsymQ hoQ lam hl0 hl1

end Step12H

section Bot

variable {σ : Type} {p : ℕ} [Fact p.Prime]

theorem spaceHeight_bot (n : ℕ) :
    spaceHeight (⊥ : Submodule (RatFn σ p) (Fin n → RatFn σ p)) = 0 := by
  unfold spaceHeight
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro h ⟨s, A, w, hli, hspan, ⟨c, hc, hw⟩, hprim, rfl⟩
  have hs : s = 0 := by
    by_contra hs
    have hs' : 0 < s := Nat.pos_of_ne_zero hs
    have hz : (fun i => A i ⟨0, hs'⟩) = 0 := by
      have hmem : (fun i => A i ⟨0, hs'⟩) ∈ Submodule.span (RatFn σ p)
          (Set.range fun j => fun i => A i j) := Submodule.subset_span ⟨⟨0, hs'⟩, rfl⟩
      rw [hspan] at hmem
      simpa using hmem
    exact hli.ne_zero ⟨0, hs'⟩ hz
  subst hs
  have hunit : ∀ ρ, IsUnit (w ρ) := by
    intro ρ
    refine hprim (w ρ) (fun ρ' => ?_) 
    have : ρ' = ρ := Subsingleton.elim _ _
    rw [this]
  have : ∀ ρ, (w ρ).totalDegree = 0 := by
    intro ρ
    exact ((MvPolynomial.isUnit_iff_totalDegree_of_isReduced).1 (hunit ρ)).2
  simp [this]

end Bot

end RestrictedKAP.PIT.AppBSteps.Fields
