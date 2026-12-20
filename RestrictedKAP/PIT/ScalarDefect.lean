module

public import RestrictedKAP.PIT.ScalarInduction
public import RestrictedKAP.PIT.ChenYeFinal

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedKAP.PIT.Defect

open RestrictedAP RestrictedKAP.PIT

lemma bias_re_le_one (p : ℕ) [Fact p.Prime] {j : ℕ} {V : Fin j → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Fintype (V i)] (α : (∀ i, V i) → ZMod p) : (RestrictedAPInverse.bias p α).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ?_
  unfold RestrictedAPInverse.bias
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  have : ∀ x, ‖RestrictedAPInverse.ep p (α x)‖ ≤ 1 := by
    intro x; exact (RestrictedAPInverse.norm_ep p _).le
  calc _ ≤ 𝔼 x : (∀ i, V i), (1:ℝ) := Finset.expect_le_expect (fun x _ => this x)
    _ = 1 := by simp

theorem defectDensity_of_quadBias (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
        (V : Fin j → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
        [∀ i, Fintype (V i)] (H : Finset G) (T : G → (∀ i, V i) → ZMod p),
        (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (T h)) →
        ∀ η : ℝ, 0 < η → η ≤ 1 → η ≤ quadBias p H T →
          ∃ r : ℕ, (r : ℝ) ≤ C * (1 + Real.logb p (1 / η)) ∧ η / 2 ≤ defectDensity p H T r := by
  classical
  obtain ⟨C0, hC0, hCY⟩ := chen_ye j hj
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro G _ _ _ V _ _ _ H T hT η hη hη1 hq
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set L := Real.logb p (1 / η) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg hp1 (by rw [le_div_iff₀ hη]; linarith)
  have hlog2 : Real.logb p 2 ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow hp1 (by norm_num)]
    have : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    simpa using this
  have hL2 : Real.logb p (2 / η) = Real.logb p 2 + L := by
    rw [hL, div_eq_mul_one_div, Real.logb_mul (by norm_num) (by positivity)]
  refine ⟨⌈C0 * Real.logb p (2 / η)⌉₊, ?_, ?_⟩
  · refine (Nat.ceil_lt_add_one ?_).le.trans ?_
    · rw [hL2]; have := Real.logb_nonneg hp1 (show (1:ℝ) ≤ 2 by norm_num); positivity
    · rw [hL2]; nlinarith
  · -- defect forms
    have hform : ∀ a b c, RestrictedAPInverse.IsFormOn p Finset.univ (defectForm T a b c) := by
      intro a b c
      refine ⟨fun x y hxy => ?_, fun i hi x u v => ?_⟩
      · have : x = y := funext fun i => hxy i (Finset.mem_univ i)
        rw [this]
      · simp only [defectForm]
        rw [(hT a).2 i hi, (hT b).2 i hi, (hT c).2 i hi, (hT (a+b-c)).2 i hi]; ring
    set r := ⌈C0 * Real.logb p (2 / η)⌉₊
    have key : ∀ a b c : G, (if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
        (RestrictedAPInverse.bias p (defectForm T a b c)).re else 0) ≤
        (if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H ∧ prank p (defectForm T a b c) ≤ r then 1 else 0)
          + η / 2 := by
      intro a b c
      by_cases hs : a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H
      · by_cases hb : η / 2 ≤ (RestrictedAPInverse.bias p (defectForm T a b c)).re
        · have hpr : prank p (defectForm T a b c) ≤ r := by
            obtain ⟨-, h2⟩ := hCY p V _ (hform a b c)
            have hpos : 0 < (RestrictedAPInverse.bias p (defectForm T a b c)).re := by linarith
            have har : RestrictedAPInverse.arank p (defectForm T a b c) ≤ Real.logb p (2 / η) := by
              unfold RestrictedAPInverse.arank
              have : Real.logb p (η / 2) ≤ Real.logb p (RestrictedAPInverse.bias p (defectForm T a b c)).re :=
                Real.logb_le_logb_of_le hp1 (by positivity) hb
              have e : Real.logb p (2 / η) = - Real.logb p (η / 2) := by
                rw [← Real.logb_inv, inv_div]
              linarith
            have : (prank p (defectForm T a b c) : ℝ) ≤ r :=
              h2.trans ((mul_le_mul_of_nonneg_left har hC0.le).trans (Nat.le_ceil _))
            exact_mod_cast this
          rw [if_pos hs, if_pos ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hpr⟩]
          have := bias_re_le_one p (defectForm T a b c)
          linarith
        · rw [if_pos hs]
          have : (0:ℝ) ≤ (if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H ∧
              prank p (defectForm T a b c) ≤ r then 1 else 0) := by split_ifs <;> norm_num
          linarith [not_le.mp hb]
      · rw [if_neg hs, if_neg (fun h => hs ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]; linarith
    have hle : quadBias p H T ≤ defectDensity p H T r + η / 2 := by
      unfold quadBias defectDensity
      calc _ ≤ 𝔼 a : G, 𝔼 b : G, 𝔼 c : G, ((if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H ∧
              prank p (defectForm T a b c) ≤ r then (1:ℝ) else 0) + η / 2) := by
            refine Finset.expect_le_expect fun a _ => Finset.expect_le_expect fun b _ =>
              Finset.expect_le_expect fun c _ => key a b c
        _ = _ := by
            simp only [Finset.expect_add_distrib]
            simp
    linarith
end RestrictedKAP.PIT.Defect
