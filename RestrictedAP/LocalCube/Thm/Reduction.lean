module

public import RestrictedAP.LocalCube.Thm.BitCube

/-!
# Steps 1-4 of Theorem 3.1 chained: the bit-cube inequality `eq:kap-bit-cube`

`|Λ|^M ≤ 𝔼_{χ ∼ Bern(τ)} Re 𝒬(f_i; η_{ℓ,χ})`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP
namespace LocalCubeThm

lemma bern_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (b : Bool) : 0 ≤ bern τ b := by
  cases b <;> simp [bern] <;> linarith

lemma sum_prod_bern (n : ℕ) (τ : ℝ) :
    ∑ χ : Fin n → Bool, ∏ r, bern τ (χ r) = 1 := by
  rw [sum_pi_prod_eq (fun _ b => bern τ b)]
  simp [bern]

lemma sum_prod_rho (n s : ℕ) (ρ : ℕ → ℝ) (hρ1 : ∑ a ∈ Finset.range (s + 1), ρ a = 1) :
    ∑ ρ' : Fin n → Fin (s + 1), ∏ r, ρ ((ρ' r : Fin (s + 1)) : ℕ) = 1 := by
  rw [sum_pi_prod_eq (fun _ (a : Fin (s + 1)) => ρ (a : ℕ))]
  simp [Fin.sum_univ_eq_sum_range (fun a => ρ a) (s + 1), hρ1]

/-- The box Cauchy-Schwarz step at fixed external data. -/
theorem box_step_bound (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : 1 ≤ s) (i : Fin (s + 1))
    (f : Fin (s + 1) → (Fin n → ZMod p) → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1)
    (χ : Fin n → Bool) (ρ' : Fin n → Fin (s + 1)) (y : Fin n → ZMod p) :
    ‖∑ β : Fin s → Fin n → Bool,
        ((prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β : ℝ) : ℂ) *
          ∏ j : Fin (s + 1), f j (y + ((j : ℕ) : ZMod p) • resDigits p χ ρ' +
            ∑ ℓ, ((((j : ℕ) : ZMod p) - compScalar p i ℓ) • maskBits p χ (β ℓ)))‖ ^ 2 ^ s ≤
      (cubeAvg (Ω := fun _ : Fin s => Fin n → Bool) (fun _ _ => (1 / 2 : ℝ) ^ n)
        (fun β => f i (y + ((i : ℕ) : ZMod p) • resDigits p χ ρ' +
          ∑ ℓ, aSc p i ℓ • maskBits p χ (β ℓ)))).re := by
  classical
  have hμ1 : ∀ _ℓ : Fin s, ∑ _x : Fin n → Bool, (1 / 2 : ℝ) ^ n = 1 := by
    intro _
    simp [Finset.sum_const, Finset.card_univ]
  have key := (box_cs_fin s hs (Ω := fun _ : Fin s => Fin n → Bool) (fun _ _ => (1 / 2 : ℝ) ^ n)
    (fun _ _ => by positivity) hμ1
    (fun β => f i (y + ((i : ℕ) : ZMod p) • resDigits p χ ρ' +
          ∑ ℓ, aSc p i ℓ • maskBits p χ (β ℓ)))
    (fun ℓ β => f (i.succAbove ℓ) (y + (((i.succAbove ℓ : Fin (s + 1)) : ℕ) : ZMod p) •
        resDigits p χ ρ' + ∑ ℓ', ((((i.succAbove ℓ : Fin (s + 1)) : ℕ) : ZMod p) -
          compScalar p i ℓ') • maskBits p χ (β ℓ')))
    ?_ (fun _ _ => hf _ _)).2
  · convert key using 3
    unfold wExp
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    rw [Fin.prod_univ_succAbove _ i]
    rfl
  · intro ℓ β β' h
    congr 1
    refine congrArg _ (Finset.sum_congr rfl fun ℓ' _ => ?_)
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      simp [compScalar]
    · rw [h ℓ' hℓ]

/-- **Steps 1-4 (eq:kap-bit-cube).** `|Λ|^M ≤ 𝔼_χ Re 𝒬(f_i; (η_{ℓ,χ})_ℓ)`. -/
theorem norm_progressionAvg_pow_le (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : 1 ≤ s)
    (hkp : s + 1 ≤ p) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ρ : ℕ → ℝ)
    (hρ0 : ∀ a ≤ s, 0 ≤ ρ a) (hρ1 : ∑ a ∈ Finset.range (s + 1), ρ a = 1)
    (hmix : ∀ a ≤ s, 1 / ((s + 1 : ℕ) : ℝ) = τ * ((s.choose a : ℝ) * (1 / 2 : ℝ) ^ s) +
      (1 - τ) * ρ a) (i : Fin (s + 1)) (f : Fin (s + 1) → (Fin n → ZMod p) → ℂ)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) :
    ‖progressionAvg p (s + 1) n (stepAlphabet p (s + 1)) f‖ ^ 2 ^ s ≤
      ∑ χ : Fin n → Bool, (∏ r, bern τ (χ r)) *
        (localCubeForm p s (f i) (fun ℓ => bitDiffLaw p χ (aSc p i ℓ))).re := by
  classical
  rw [progressionAvg_eq_sampling p s n hkp τ ρ hρ1 hmix i f]
  set W : (Fin n → Bool) → (Fin n → Fin (s + 1)) → ℝ :=
    fun χ ρ' => (∏ r, bern τ (χ r)) * ∏ r, ρ ((ρ' r : Fin (s + 1)) : ℕ) with hW
  have hW0 : ∀ χ ρ', 0 ≤ W χ ρ' := fun χ ρ' =>
    mul_nonneg (Finset.prod_nonneg fun r _ => bern_nonneg hτ0 hτ1 _)
      (Finset.prod_nonneg fun r _ => hρ0 _ (Nat.lt_succ_iff.mp (ρ' r).2))
  have hW1 : ∑ χ, ∑ ρ', W χ ρ' = 1 := by
    simp only [hW]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_prod_bern, sum_prod_rho n s ρ hρ1]
    norm_num
  have hJ := norm_sum_sum_pow_le W hW0 hW1 (fun χ ρ' => 𝔼 y : Fin n → ZMod p, ∑ β : Fin s → Fin n → Bool,
            ((prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β : ℝ) : ℂ) *
              ∏ j : Fin (s + 1), f j (y + ((j : ℕ) : ZMod p) • resDigits p χ ρ' +
                ∑ ℓ, ((((j : ℕ) : ZMod p) - compScalar p i ℓ) • maskBits p χ (β ℓ)))) (2 ^ s)
  refine hJ.trans ?_
  have hpt : ∀ (χ : Fin n → Bool) (ρ' : Fin n → Fin (s + 1)),
      ‖𝔼 y : Fin n → ZMod p, ∑ β : Fin s → Fin n → Bool,
        ((prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β : ℝ) : ℂ) *
          ∏ j : Fin (s + 1), f j (y + ((j : ℕ) : ZMod p) • resDigits p χ ρ' +
            ∑ ℓ, ((((j : ℕ) : ZMod p) - compScalar p i ℓ) • maskBits p χ (β ℓ)))‖ ^ 2 ^ s ≤
      (localCubeForm p s (f i) (fun ℓ => bitDiffLaw p χ (aSc p i ℓ))).re := by
    intro χ ρ'
    refine (norm_expect_pow_le _ _).trans ?_
    rw [← expect_cubeAvg_eq p i (f i) χ (((i : ℕ) : ZMod p) • resDigits p χ ρ'), Complex.re_expect]
    exact Finset.expect_le_expect fun y _ => box_step_bound p hs i f hf χ ρ' y
  calc ∑ χ, ∑ ρ', W χ ρ' * _ ≤ ∑ χ : Fin n → Bool, ∑ ρ' : Fin n → Fin (s + 1),
        W χ ρ' * (localCubeForm p s (f i) (fun ℓ => bitDiffLaw p χ (aSc p i ℓ))).re :=
        Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ρ' _ =>
          mul_le_mul_of_nonneg_left (hpt χ ρ') (hW0 χ ρ')
    _ = _ := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [hW]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.sum_mul, sum_prod_rho n s ρ hρ1, one_mul]

end LocalCubeThm
end RestrictedAP
