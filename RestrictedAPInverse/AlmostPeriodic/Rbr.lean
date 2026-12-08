module

public import RestrictedAPInverse.AlmostPeriodic.LinftyFF
public import RestrictedAPInverse.Quasipoly.Basic

/-!
# The robust Bogolyubov-Ruzsa lemma, [Mil26] form
[Mil26] robust Bogolyubov-Ruzsa lemma (`arXiv:2609.33733v2/multihom2.tex` L492-L494).
`rbr_derivation` derives the [Mil26] form from `linfty_ap_ff` (= `SchSis.thm:Linfty-ap_FF`, `q = p`) as follows:

* `g = 1_A*1_A`, `P = {y : g(y) ≥ α²|G|/2}` (so `∑_{y∈P} g(y) ≥ |A|²/2`), `M = A`, `L = -P`, `ε = 1/8`;
* for `t ∈ V` (the subspace of `linfty_ap_ff`): `f(t) ≥ f(0) - |A|²/8 ≥ 3|A|²/8` for `f = 1_A*1_A*1_{-P}`;
* the number of quadruples with `a₁ + a₂ - a₃ - a₄ = t` is `∑_y g(y) g(y - t) ≥ f(t) α²|G|/2 ≥ (3/16) α⁴ |G|³`;
* case split: for `α ≤ 7/8`, `(3/16) α⁴ ≥ α¹⁷`; for `α > 7/8` take `U = G` and use the union bound
  `(4α - 3)|G|³ ≥ α⁶|G|³ ≥ α¹⁷ |G|³`.

The constants are `C₁ = 1024 C` (`C` the constant of `linfty_ap_ff`), `C₂ = 4`, `C₃ = 17`; the codimension bound
`C ε⁻² log(2/(εα))² log(2/α)²` at `ε = 1/8` is at most `1024 C log(2/α)⁴`.
`robust_bogolyubov_ruzsa` is `Mil26.rbrlemma` with exactly the frozen type.
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise

namespace RestrictedAPInverse.AlmostPeriodic

universe u

section quad

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The number of `(a₁,a₂,a₃,a₄) ∈ A⁴` with `a₁ + a₂ - a₃ - a₄ = u` (the count in [Mil26] `rbrlemma`, L492-L494). -/
def quadCount (A : Finset G) (u : G) : ℕ :=
  (Finset.univ.filter fun a : G × G × G × G =>
    a.1 ∈ A ∧ a.2.1 ∈ A ∧ a.2.2.1 ∈ A ∧ a.2.2.2 ∈ A ∧ a.1 + a.2.1 - a.2.2.1 - a.2.2.2 = u).card

lemma sum_indicatorFn (A : Finset G) : ∑ x, indicatorFn A x = A.card := by
  have := indicatorFn_mul_sum A (fun _ => (1 : ℝ))
  simpa using this

/-- `quadCount A u = ∑_{a₁,a₂,a₃} 1_A(a₁) 1_A(a₂) 1_A(a₃) 1_A(a₁ + a₂ - a₃ - u)`. -/
lemma quadCount_eq_sum (A : Finset G) (u : G) :
    (quadCount A u : ℝ) = ∑ a1, ∑ a2, ∑ a3,
      indicatorFn A a1 * indicatorFn A a2 * indicatorFn A a3 * indicatorFn A (a1 + a2 - a3 - u) := by
  unfold quadCount
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a3 _ => ?_
  rw [Finset.sum_eq_single (a1 + a2 - a3 - u)]
  · simp only [indicatorFn]
    by_cases h1 : a1 ∈ A <;> by_cases h2 : a2 ∈ A <;> by_cases h3 : a3 ∈ A <;>
      by_cases h4 : a1 + a2 - a3 - u ∈ A <;> simp [h1, h2, h3, h4]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨_, _, _, _, h⟩
    apply hb
    have : b = a1 + a2 - a3 - u := by rw [← h]; abel
    exact this
  · simp

/-- `quadCount A u = ∑_y (1_A*1_A)(y) (1_A*1_A)(y - u)`. -/
lemma quadCount_eq_conv (A : Finset G) (u : G) :
    (quadCount A u : ℝ) = ∑ y, convInd A A y * convInd A A (y - u) := by
  rw [quadCount_eq_sum]
  unfold convInd convFn
  have h1 : ∀ y, (∑ a1, indicatorFn A a1 * indicatorFn A (y - a1)) *
      (∑ a3, indicatorFn A a3 * indicatorFn A (y - u - a3)) =
      ∑ a1, ∑ a3, indicatorFn A a1 * indicatorFn A (y - a1) * (indicatorFn A a3 * indicatorFn A (y - u - a3)) := by
    intro y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
  symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a3 _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight a1)]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  simp only [Equiv.coe_addRight]
  rw [add_sub_cancel_right, show a2 + a1 - u - a3 = a1 + a2 - a3 - u by abel]
  ring

lemma indicatorFn_cases (A : Finset G) (x : G) : indicatorFn A x = 0 ∨ indicatorFn A x = 1 := by
  unfold indicatorFn; split_ifs <;> simp

lemma sum_indicatorFn_shift (A : Finset G) (c : G) : ∑ x, indicatorFn A (x + c) = A.card := by
  exact (Equiv.sum_comp (Equiv.addRight c) (indicatorFn A)).trans (sum_indicatorFn A)

/-- Union bound: the number of solutions is at least `(4|A| - 3|G|)|G|²`
(for `|A| ≥ α|G|` this is `(4α - 3)|G|³`). -/
lemma quadCount_ge (A : Finset G) (u : G) :
    (4 * (A.card : ℝ) - 3 * Fintype.card G) * (Fintype.card G : ℝ) ^ 2 ≤ quadCount A u := by
  rw [quadCount_eq_sum]
  have hb : ∀ a1 a2 a3 : G,
      indicatorFn A a1 + indicatorFn A a2 + indicatorFn A a3 + indicatorFn A (a1 + a2 - a3 - u) - 3 ≤
      indicatorFn A a1 * indicatorFn A a2 * indicatorFn A a3 * indicatorFn A (a1 + a2 - a3 - u) := by
    intro a1 a2 a3
    rcases indicatorFn_cases A a1 with h1 | h1 <;> rcases indicatorFn_cases A a2 with h2 | h2 <;>
      rcases indicatorFn_cases A a3 with h3 | h3 <;>
      rcases indicatorFn_cases A (a1 + a2 - a3 - u) with h4 | h4 <;> rw [h1, h2, h3, h4] <;> norm_num
  have hs : ∑ a1 : G, ∑ a2 : G, ∑ a3 : G,
      (indicatorFn A a1 + indicatorFn A a2 + indicatorFn A a3 + indicatorFn A (a1 + a2 - a3 - u) - 3) ≤
      ∑ a1 : G, ∑ a2 : G, ∑ a3 : G,
        indicatorFn A a1 * indicatorFn A a2 * indicatorFn A a3 * indicatorFn A (a1 + a2 - a3 - u) :=
    Finset.sum_le_sum fun a1 _ => Finset.sum_le_sum fun a2 _ => Finset.sum_le_sum fun a3 _ => hb a1 a2 a3
  refine le_trans (le_of_eq ?_) hs
  have e1 : ∑ a1 : G, ∑ a2 : G, ∑ a3 : G, indicatorFn A a1 = Fintype.card G ^ 2 * A.card := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_indicatorFn]; ring
  have e2 : ∑ a1 : G, ∑ a2 : G, ∑ a3 : G, indicatorFn A a2 = Fintype.card G ^ 2 * A.card := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_indicatorFn]; ring
  have e3 : ∑ a1 : G, ∑ a2 : G, ∑ a3 : G, indicatorFn A a3 = Fintype.card G ^ 2 * A.card := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_indicatorFn]; ring
  have e4 : ∑ a1 : G, ∑ a2 : G, ∑ a3 : G, indicatorFn A (a1 + a2 - a3 - u) =
      Fintype.card G ^ 2 * A.card := by
    calc ∑ a1 : G, ∑ a2 : G, ∑ a3 : G, indicatorFn A (a1 + a2 - a3 - u)
        = ∑ a2 : G, ∑ a1 : G, ∑ a3 : G, indicatorFn A (a1 + a2 - a3 - u) := Finset.sum_comm
      _ = ∑ a2 : G, ∑ a3 : G, ∑ a1 : G, indicatorFn A (a1 + a2 - a3 - u) :=
          Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
      _ = ∑ _a2 : G, ∑ _a3 : G, (A.card : ℝ) :=
          Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => by
            have e : ∀ a1 : G, a1 + a2 - a3 - u = a1 + (a2 - a3 - u) := fun a1 => by abel
            simp_rw [e]
            exact sum_indicatorFn_shift A _
      _ = Fintype.card G ^ 2 * A.card := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have e5 : ∑ a1 : G, ∑ a2 : G, ∑ a3 : G, (3 : ℝ) = 3 * Fintype.card G ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2, e3, e4, e5]
  ring

end quad

section rich

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `1_{-P}(x - y) = 1_P(y - x)`. -/
lemma indicatorFn_neg_sub (P : Finset G) (x y : G) : indicatorFn (-P) (x - y) = indicatorFn P (y - x) := by
  unfold indicatorFn
  simp only [Finset.mem_neg', neg_sub]

/-- `1_A*1_A*1_{-P}(x) = ∑_y (1_A*1_A)(y) 1_P(y - x)`. -/
lemma convThree_neg_eq (A P : Finset G) (x : G) :
    convThree A A (-P) x = ∑ y, convInd A A y * indicatorFn P (y - x) := by
  unfold convThree convFn
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [indicatorFn_neg_sub]

/-- The key estimate of the derivation: for `P = {y : g(y) ≥ c}`, `g = 1_A*1_A`, the number of solutions at `u` is at least
`c · 1_A*1_A*1_{-P}(u)`. -/
lemma quadCount_ge_mul (A : Finset G) (c : ℝ) (u : G) :
    c * convThree A A (-(Finset.univ.filter fun y => c ≤ convInd A A y)) u ≤ quadCount A u := by
  set P : Finset G := Finset.univ.filter fun y => c ≤ convInd A A y with hP
  rw [quadCount_eq_conv]
  rw [convThree_neg_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 := convInd_nonneg A A y
  have h1 : c * indicatorFn P (y - u) ≤ convInd A A (y - u) := by
    unfold indicatorFn
    by_cases hy : y - u ∈ P
    · rw [if_pos hy]; simpa [hP] using (Finset.mem_filter.1 hy).2
    · rw [if_neg hy]; simpa using convInd_nonneg A A (y - u)
  calc c * (convInd A A y * indicatorFn P (y - u)) = convInd A A y * (c * indicatorFn P (y - u)) := by ring
    _ ≤ convInd A A y * convInd A A (y - u) := mul_le_mul_of_nonneg_left h1 h0

end rich

/-- Arithmetic of the large-density case: `4α - 3 ≥ α¹⁷` for `α ∈ [7/8, 1]`. -/
lemma four_mul_sub_three_ge {α : ℝ} (h1 : 7 / 8 ≤ α) (h2 : α ≤ 1) : α ^ 17 ≤ 4 * α - 3 := by
  have h0 : 0 ≤ α := by linarith
  have p2 : (7 / 8 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have p3 : (7 / 8 : ℝ) ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have p4 : (7 / 8 : ℝ) ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have p5 : (7 / 8 : ℝ) ^ 5 ≤ α ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
  have h6 : α ^ 17 ≤ α ^ 6 := pow_le_pow_of_le_one h0 h2 (by norm_num)
  have h7 : α ^ 6 = 4 * α - 3 - (1 - α) * (α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α - 3) := by ring
  have h8 : 0 ≤ (1 - α) * (α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α - 3) := by
    apply mul_nonneg (by linarith)
    norm_num at p2 p3 p4 p5
    linarith
  linarith

/-- Arithmetic of the small-density case: `α¹⁷ ≤ (3/16) α⁴` for `0 ≤ α ≤ 7/8`. -/
lemma pow17_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 7 / 8) : α ^ 17 ≤ 3 / 16 * α ^ 4 := by
  have : α ^ 13 ≤ (7 / 8 : ℝ) ^ 13 := pow_le_pow_left₀ h0 h1 13
  have h2 : (7 / 8 : ℝ) ^ 13 ≤ 3 / 16 := by norm_num
  have h4 : 0 ≤ α ^ 4 := by positivity
  calc α ^ 17 = α ^ 4 * α ^ 13 := by ring
    _ ≤ α ^ 4 * (3 / 16) := by gcongr; linarith
    _ = _ := by ring

/-- **Derivation of the robust Bogolyubov-Ruzsa lemma** (`arXiv:2609.33733v2/multihom2.tex` L492-L494), instance `G` an abstract finite `F_p`-vector space (`p` prime): derivation of the [Mil26] form of the
robust Bogolyubov-Ruzsa lemma from `SchSis.thm:Linfty-ap_FF` (`linfty_ap_ff`) with `ε = 1/8`, `M = A`, `L = -P`,
`P = {y : (1_A*1_A)(y) ≥ α²|G|/2}`.  There are absolute constants `C₁, C₂, C₃ > 0` such that for `A ⊆ G` with
`α |G| ≤ |A|` (`α > 0`) there is a subspace `U ≤ G` of codimension at most `C₁ (log(2/α))^{C₂}` such that for every
`u ∈ U` the number of `(a₁,a₂,a₃,a₄) ∈ A⁴` with `a₁ + a₂ - a₃ - a₄ = u` (`quadCount`) is at least `α^{C₃} |G|³`
(here `C₁ = 1024 C`, `C₂ = 4`, `C₃ = 17`). -/
theorem rbr_derivation : ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]
      (A : Finset G) (α : ℝ), 0 < α → α * Fintype.card G ≤ A.card →
      ∃ U : Submodule (ZMod p) G,
        (Module.finrank (ZMod p) (G ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ α ∧
        ∀ u ∈ U, α ^ C₃ * (Fintype.card G : ℝ) ^ 3 ≤ (quadCount A u : ℝ) := by
  classical
  obtain ⟨C, hC, hff⟩ := linfty_ap_ff.{u}
  refine ⟨1024 * C, 4, 17, by positivity, by norm_num, by norm_num, ?_⟩
  intro p _ G _ _ _ _ A α hα hAα
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos hα hGpos) hAα
  have hAG : (A.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ A
  have hα1 : α ≤ 1 := by nlinarith
  have hlα : 0 ≤ Real.log (2 / α) := log_two_div_nonneg hα hα1
  have hr17 : α ^ (17 : ℝ) = α ^ 17 := by norm_cast
  have hr4 : Real.log (2 / α) ^ (4 : ℝ) = Real.log (2 / α) ^ 4 := by norm_cast
  rw [hr17]
  by_cases hα78 : α ≤ 7 / 8
  · -- the rich case: `ε = 1/8`, `M = A`, `L = -P`
    set c : ℝ := α ^ 2 * Fintype.card G / 2 with hc
    set P : Finset G := Finset.univ.filter fun y => c ≤ convInd A A y with hP
    obtain ⟨V, hVc, hVp, -⟩ := hff p G A A (-P) (ε := 1 / 8) (α := α) (by norm_num) (by norm_num) hα hAα hAα
    refine ⟨V, ?_, ?_⟩
    · unfold qpUpper
      rw [hr4]
      refine hVc.trans ?_
      have hlog2 : Real.log 2 ≤ Real.log (2 / α) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα]; linarith)
      have hlog : Real.log (2 / (1 / 8 * α)) ≤ 4 * Real.log (2 / α) := by
        have e : 2 / (1 / 8 * α) = 8 * (2 / α) := by field_simp
        rw [e, Real.log_mul (by norm_num) (by positivity)]
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        linarith
      have hlog0 : 0 ≤ Real.log (2 / (1 / 8 * α)) := by
        apply log_two_div_nonneg (by positivity); nlinarith
      have h2 : Real.log (2 / (1 / 8 * α)) ^ 2 ≤ (4 * Real.log (2 / α)) ^ 2 :=
        pow_le_pow_left₀ hlog0 hlog 2
      calc C * (1 / (1 / 8 : ℝ) ^ 2 * Real.log (2 / (1 / 8 * α)) ^ 2 * Real.log (2 / α) ^ 2)
          ≤ C * (1 / (1 / 8 : ℝ) ^ 2 * (4 * Real.log (2 / α)) ^ 2 * Real.log (2 / α) ^ 2) := by gcongr
        _ = 1024 * C * Real.log (2 / α) ^ 4 := by ring
    · intro u hu
      have hper := hVp u hu 0
      rw [add_zero] at hper
      have hf0 : convThree A A (-P) 0 = ∑ y, convInd A A y * indicatorFn P y := by
        rw [convThree_neg_eq]; simp
      have hc0 : 0 ≤ c := by positivity
      -- `∑_{y ∈ P} g(y) ≥ |A|²/2`
      have hsplit : ∑ y, convInd A A y =
          ∑ y, convInd A A y * indicatorFn P y + ∑ y, convInd A A y * (1 - indicatorFn P y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hrest : ∑ y, convInd A A y * (1 - indicatorFn P y) ≤ Fintype.card G * c := by
        calc ∑ y, convInd A A y * (1 - indicatorFn P y) ≤ ∑ _y : G, c := Finset.sum_le_sum fun y _ => by
              unfold indicatorFn
              by_cases hy : y ∈ P
              · rw [if_pos hy]; simpa using hc0
              · rw [if_neg hy]
                have : ¬ c ≤ convInd A A y := fun h => hy (by simpa [hP] using h)
                simpa using (not_le.1 this).le
          _ = Fintype.card G * c := by simp
      have hA2 : α ^ 2 * (Fintype.card G : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ α * Fintype.card G) hAα 2
        nlinarith
      have hP2 : (A.card : ℝ) ^ 2 / 2 ≤ ∑ y, convInd A A y * indicatorFn P y := by
        have hs := sum_convInd A A
        have : (Fintype.card G : ℝ) * c = α ^ 2 * (Fintype.card G : ℝ) ^ 2 / 2 := by rw [hc]; ring
        nlinarith
      have hfu : 3 / 8 * (A.card : ℝ) ^ 2 ≤ convThree A A (-P) u := by
        have := (abs_le.1 hper).1
        nlinarith
      have hN := quadCount_ge_mul A c u
      have hcfu : c * (3 / 8 * (A.card : ℝ) ^ 2) ≤ c * convThree A A (-P) u :=
        mul_le_mul_of_nonneg_left hfu hc0
      have hα4 : α ^ 17 ≤ 3 / 16 * α ^ 4 := pow17_le hα.le hα78
      have hG3 : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by positivity
      calc α ^ 17 * (Fintype.card G : ℝ) ^ 3 ≤ 3 / 16 * α ^ 4 * (Fintype.card G : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hα4 hG3
        _ = c * (3 / 8 * (α ^ 2 * (Fintype.card G : ℝ) ^ 2)) := by rw [hc]; ring
        _ ≤ c * (3 / 8 * (A.card : ℝ) ^ 2) := by gcongr
        _ ≤ _ := hcfu.trans hN
  · -- the dense case: `U = G`, union bound
    push Not at hα78
    refine ⟨⊤, ?_, fun u _ => ?_⟩
    · have : Module.finrank (ZMod p) (G ⧸ (⊤ : Submodule (ZMod p) G)) = 0 := by
        haveI : Subsingleton (G ⧸ (⊤ : Submodule (ZMod p) G)) := by
          exact Submodule.Quotient.subsingleton_iff.2 rfl
        exact Module.finrank_zero_of_subsingleton
      rw [this]
      simp only [Nat.cast_zero]
      unfold qpUpper
      rw [hr4]
      positivity
    · have h1 := quadCount_ge A u
      have h2 := four_mul_sub_three_ge hα78.le hα1
      have h3 : (4 * α - 3) * (Fintype.card G : ℝ) ^ 3 ≤
          (4 * (A.card : ℝ) - 3 * Fintype.card G) * (Fintype.card G : ℝ) ^ 2 := by
        have : (4 * α - 3) * Fintype.card G ≤ 4 * (A.card : ℝ) - 3 * Fintype.card G := by nlinarith
        nlinarith [sq_nonneg (Fintype.card G : ℝ)]
      have hG3 : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by positivity
      calc α ^ 17 * (Fintype.card G : ℝ) ^ 3 ≤ (4 * α - 3) * (Fintype.card G : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right h2 hG3
        _ ≤ _ := h3.trans h1

open Classical in
/-- **Mil26.rbrlemma** (`arXiv:2609.33733v2/multihom2.tex` L492-L494), robust Bogolyubov-Ruzsa lemma, [Mil26] form: the type is
exactly the frozen type of `RestrictedAPInverse.Mil26.rbrlemma`; constants depend only on `p`.  Proved from
`rbr_derivation`. -/
theorem robust_bogolyubov_ruzsa (p : ℕ) [Fact p.Prime] :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] (A : Finset G) (α : ℝ),
        0 < α → α * Fintype.card G ≤ A.card →
          ∃ U : Submodule (ZMod p) G, (Module.finrank (ZMod p) (G ⧸ U) : ℝ) ≤ qpUpper C₁ C₂ α ∧
            ∀ u ∈ U, α ^ C₃ * (Fintype.card G : ℝ) ^ 3 ≤
              ((Finset.univ.filter fun a : G × G × G × G =>
                  a.1 ∈ A ∧ a.2.1 ∈ A ∧ a.2.2.1 ∈ A ∧ a.2.2.2 ∈ A ∧ a.1 + a.2.1 - a.2.2.1 - a.2.2.2 = u).card : ℝ) := by
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, H⟩ := rbr_derivation.{0}
  refine ⟨C₁, C₂, C₃, h1, h2, h3, ?_⟩
  intro G _ _ _ A α hα hAα
  obtain ⟨U, hU, hU'⟩ := H p G A α hα hAα
  refine ⟨U, hU, fun u hu => ?_⟩
  have := hU' u hu
  unfold quadCount at this
  convert this

end RestrictedAPInverse.AlmostPeriodic
