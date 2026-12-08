module

public import RestrictedAPInverse.AlmostPeriodic.LinftyBohr

/-!
# [SchSis] `thm:Linfty-ap_FF` for `q = p`

`SchSis.thm:Linfty-ap_FF` (`arXiv:1408.2568v1/main.tex` L293-L307, route-bohr), `G = F_p^n` an abstract finite `F_p`-vector
space (`q = p` prime).  The in-paper Bohr route: specialise `thm:Linfty-ap_Bohr` at
`B = G` (rank 0, `linfty_ap_bohr_rank0`) with `S = G`, `σ = 1`, `K = |G|/|A| ≤ α⁻¹`, and
`η₊ = |M|/|A+L| ≥ |M|/|G| ≥ α`.  The case `|M| > |L|` (not treated in the source, covered by an exchange
argument) is handled as follows, using `0 ≤ 1_A*1_M*1_L ≤ |A||L|` pointwise:

* if `|L| ≤ ε|M|` the subspace `V = G` works (`|f(t+x) - f(x)| ≤ |A||L| ≤ ε|A||M|`);
* otherwise (and `|M| > |L|`) swap `M` and `L` (convolution is commutative, `convThree_comm`) and apply the Bohr theorem
  with the parameter `ε' = ε|M|/|L| ∈ (ε, 1)` and `η' = |L|/|M|` (so `ε'η' = ε` and the error is `ε'|A||L| = ε|A||M|`).
  The codimension bound is `C₀ ε'^{-2} log²(2/ε) log(2/η₊') log(2K)` with `ε'^{-2} = η'²/ε²` and
  `η₊' ≥ η' α`, and `η'² log(2/(η'α)) ≤ log(2/α) + 1 ≤ 3 log(2/α)`, which gives the stated shape
  `C ε⁻² log²(2/(εα)) log²(2/α)` (`bound_case2`).  (Using the parameter `ε` itself in the swap, as one might try, would
  give `ε⁻² log³`; the larger parameter `ε'` is what keeps the stated shape.)
-/

@[expose] public noncomputable section

open Finset
open scoped Pointwise

namespace RestrictedAPInverse.AlmostPeriodic

universe u

section ff

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `1_A*1_M*1_L(x) = ∑_a ∑_y 1_A(a) 1_M(y) 1_L(x - y - a)`. -/
lemma convThree_eq_sum (A M L : Finset G) (x : G) :
    convThree A M L x = ∑ a, ∑ y, indicatorFn A a * indicatorFn M y * indicatorFn L (x - y - a) := by
  unfold convThree convInd convFn
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun y => by
    simp only [Equiv.subRight_apply]
    rw [show x - (y - a) - a = x - y by abel])

omit [AddCommGroup G] [Fintype G] in
lemma indicatorFn_nonneg (A : Finset G) (x : G) : 0 ≤ indicatorFn A x := by
  unfold indicatorFn; split_ifs <;> norm_num

/-- Commutativity of the three-fold convolution in the last two factors: `1_A*1_M*1_L = 1_A*1_L*1_M`. -/
lemma convThree_comm (A M L : Finset G) : convThree A M L = convThree A L M := by
  funext x
  rw [convThree_eq_sum, convThree_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft (x - a)) _ _ (fun y => ?_)
  simp only [Equiv.subLeft_apply]
  rw [show x - ((x - a) - y) - a = y by abel, show x - y - a = (x - a) - y by abel]
  ring

lemma convThree_nonneg (A M L : Finset G) (x : G) : 0 ≤ convThree A M L x := by
  rw [convThree_eq_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (indicatorFn_nonneg _ _) (indicatorFn_nonneg _ _)) (indicatorFn_nonneg _ _)

/-- `1_A*1_M*1_L ≤ |A||L|` pointwise (for each `(a, l)` at most one `m`). -/
lemma convThree_le (A M L : Finset G) (x : G) : convThree A M L x ≤ A.card * L.card := by
  rw [convThree_comm, convThree_eq]
  calc ∑ y, indicatorFn L y * convInd A M (x - y) ≤ ∑ y, indicatorFn L y * (A.card : ℝ) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (convInd_le_card A M _) (indicatorFn_nonneg _ _)
    _ = A.card * L.card := by
        have := indicatorFn_mul_sum L (fun _ => (1:ℝ))
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
        rw [← Finset.sum_mul, this]; ring

end ff

lemma log_two_div_nonneg {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 ≤ Real.log (2 / y) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hy0]; linarith

/-- Case `|M| ≤ |L|` of the codimension bookkeeping (`η ≥ α`, `η₊ ≥ α`, `1 ≤ K ≤ α⁻¹`). -/
lemma bound_case1 {ε α η ηp K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) (hαη : α ≤ η)
    (hη1 : η ≤ 1) (hαηp : α ≤ ηp) (hηp1 : ηp ≤ 1) (hK1 : 1 ≤ K) (hKα : K ≤ 1 / α) :
    1 / ε ^ 2 * Real.log (2 / (ε * η)) ^ 2 * Real.log (2 / ηp) * Real.log (2 * K) + Real.log (1 / 1) ≤
      1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2 := by
  have hη0 : 0 < η := lt_of_lt_of_le hα hαη
  have hηp0 : 0 < ηp := lt_of_lt_of_le hα hαηp
  have h1 : Real.log (2 / (ε * η)) ≤ Real.log (2 / (ε * α)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hαη hε0.le))
  have h1' : 0 ≤ Real.log (2 / (ε * η)) :=
    log_two_div_nonneg (by positivity) (by nlinarith)
  have h2 : Real.log (2 / ηp) ≤ Real.log (2 / α) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hα hαηp)
  have h2' : 0 ≤ Real.log (2 / ηp) := log_two_div_nonneg hηp0 hηp1
  have h3 : Real.log (2 * K) ≤ Real.log (2 / α) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hKα (by norm_num)
  have h3' : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  simp only [div_one, Real.log_one, add_zero]
  have hε2 : 0 ≤ 1 / ε ^ 2 := by positivity
  have hlα : 0 ≤ Real.log (2 / α) := h2'.trans h2
  calc 1 / ε ^ 2 * Real.log (2 / (ε * η)) ^ 2 * Real.log (2 / ηp) * Real.log (2 * K)
      ≤ 1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) * Real.log (2 / α) := by
        gcongr
    _ = _ := by ring

/-- Case `|M| > |L|` (swapped) of the codimension bookkeeping, with `ε' = ε/η`, `η = |L|/|M|`, `η₊ ≥ α η`. -/
lemma bound_case2 {ε α η ηp K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hαηp : α * η ≤ ηp) (hηp1 : ηp ≤ 1) (hK1 : 1 ≤ K) (hKα : K ≤ 1 / α) :
    1 / (ε / η) ^ 2 * Real.log (2 / (ε / η * η)) ^ 2 * Real.log (2 / ηp) * Real.log (2 * K) +
        Real.log (1 / 1) ≤
      3 * (1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2) := by
  have hηp0 : 0 < ηp := lt_of_lt_of_le (by positivity) hαηp
  have hlog2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have e1 : ε / η * η = ε := by field_simp
  have e2 : 1 / (ε / η) ^ 2 = η ^ 2 * (1 / ε ^ 2) := by field_simp
  rw [e1, e2]
  simp only [div_one, Real.log_one, add_zero]
  have hA0 : 0 ≤ Real.log (2 / ε) := log_two_div_nonneg hε0 hε1.le
  have hA : Real.log (2 / ε) ≤ Real.log (2 / (ε * α)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith))
  have hα2 : Real.log 2 ≤ Real.log (2 / α) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα]; linarith)
  have hKl : Real.log (2 * K) ≤ Real.log (2 / α) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hKα (by norm_num)
  have hKl0 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hT0 : 0 ≤ Real.log (2 / ηp) := log_two_div_nonneg hηp0 hηp1
  -- η² log(2/ηp) ≤ 3 log(2/α)
  have hT : η ^ 2 * Real.log (2 / ηp) ≤ 3 * Real.log (2 / α) := by
    have h1 : Real.log (2 / ηp) ≤ Real.log (2 / α) + Real.log (1 / η) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hηp0 (by positivity)]
      nlinarith
    have h2 : Real.log (1 / η) ≤ 1 / η := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / η by positivity)
      linarith
    have h3 : η ^ 2 * Real.log (1 / η) ≤ η := by
      calc η ^ 2 * Real.log (1 / η) ≤ η ^ 2 * (1 / η) := by gcongr
        _ = η := by field_simp
    calc η ^ 2 * Real.log (2 / ηp) ≤ η ^ 2 * (Real.log (2 / α) + Real.log (1 / η)) := by gcongr
      _ = η ^ 2 * Real.log (2 / α) + η ^ 2 * Real.log (1 / η) := by ring
      _ ≤ 1 * Real.log (2 / α) + 1 := by
          have : η ^ 2 ≤ 1 := by nlinarith
          have h0 : 0 ≤ Real.log (2 / α) := by linarith
          nlinarith
      _ ≤ 3 * Real.log (2 / α) := by linarith
  have hε2 : 0 ≤ 1 / ε ^ 2 := by positivity
  have hlα : 0 ≤ Real.log (2 / α) := by linarith
  calc η ^ 2 * (1 / ε ^ 2) * Real.log (2 / ε) ^ 2 * Real.log (2 / ηp) * Real.log (2 * K)
      = (1 / ε ^ 2 * Real.log (2 / ε) ^ 2) * (η ^ 2 * Real.log (2 / ηp)) * Real.log (2 * K) := by ring
    _ ≤ (1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2) * (3 * Real.log (2 / α)) * Real.log (2 / α) := by
        gcongr
    _ = _ := by ring

section ffmain

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- If `|L| ≤ ε|M|` every `t` is an `ε|A||M|`-almost period of `1_A*1_M*1_L` (trivial case of the exchange
argument, using `0 ≤ 1_A*1_M*1_L ≤ |A||L|`). -/
lemma trivial_period (A M L : Finset G) {ε : ℝ} (h : (L.card : ℝ) ≤ ε * M.card) (t x : G) :
    |convThree A M L (t + x) - convThree A M L x| ≤ ε * A.card * M.card := by
  have h1 := convThree_nonneg A M L (t + x)
  have h2 := convThree_le A M L (t + x)
  have h3 := convThree_nonneg A M L x
  have h4 := convThree_le A M L x
  have h5 : (A.card : ℝ) * L.card ≤ ε * A.card * M.card := by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  rw [abs_le]; constructor <;> linarith

end ffmain

open Classical in
/-- **SchSis.thm:Linfty-ap_FF** (`arXiv:1408.2568v1/main.tex` L293-L307), via the in-paper Bohr route, **instance**: `G = F_q^n` with
`q = p` prime, `G` an abstract finite `F_p`-vector space.  There is an absolute constant `C > 0` (independent of `p` and of
all data) such that for `ε ∈ (0,1)`, `α > 0` and `A, M, L ⊆ G` with `μ(A), μ(M) ≥ α` (`α |G| ≤ |A|`, `α |G| ≤ |M|`; `L`
arbitrary, possibly empty), there is a subspace `V ≤ G` with
`codim V ≤ C ε⁻² log(2/(εα))² log(2/α)²` such that `|1_A*1_M*1_L(x + t) - 1_A*1_M*1_L(x)| ≤ ε|A||M|` for all
`x ∈ G`, `t ∈ V`, and, in particular, `‖1_A*1_M*1_L*μ_V - 1_A*1_M*1_L‖_∞ ≤ ε|A||M|`
(`f*μ_V(x) = |V|⁻¹ ∑_{v ∈ V} f(x - v)`; this contains the value at `0` printed in the source). -/
theorem linfty_ap_ff : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [DecidableEq G]
      (A M L : Finset G) {ε α : ℝ}, 0 < ε → ε < 1 → 0 < α →
      α * Fintype.card G ≤ A.card → α * Fintype.card G ≤ M.card →
      ∃ V : Submodule (ZMod p) G,
        (Module.finrank (ZMod p) (G ⧸ V) : ℝ) ≤
          C * (1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2) ∧
        (∀ t ∈ V, ∀ x : G, |convThree A M L (t + x) - convThree A M L x| ≤ ε * A.card * M.card) ∧
        (∀ x : G, |convThree A M L x - (∑ v : V, convThree A M L (x - v)) / Fintype.card V| ≤
          ε * A.card * M.card) := by
  obtain ⟨C₀, hC₀, hB⟩ := linfty_ap_bohr_rank0.{u}
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro p _ G _ _ _ _ A M L ε α hε0 hε1 hα hAα hMα
  suffices H : ∃ V : Submodule (ZMod p) G,
      (Module.finrank (ZMod p) (G ⧸ V) : ℝ) ≤
        3 * C₀ * (1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2) ∧
      ∀ t ∈ V, ∀ x : G, |convThree A M L (t + x) - convThree A M L x| ≤ ε * A.card * M.card by
    obtain ⟨V, h1, h2⟩ := H
    exact ⟨V, h1, h2, avg_close_of_periods _ V h2⟩
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos hα hGpos) hAα
  have hMpos : (0 : ℝ) < M.card := lt_of_lt_of_le (mul_pos hα hGpos) hMα
  have hA : A.Nonempty := Finset.card_pos.1 (by exact_mod_cast hApos)
  have hM : M.Nonempty := Finset.card_pos.1 (by exact_mod_cast hMpos)
  have hAG : (A.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ A
  have hα1 : α ≤ 1 := by nlinarith
  have hlα : 0 ≤ Real.log (2 / α) := log_two_div_nonneg hα hα1
  have hRnn : 0 ≤ 1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2 := by positivity
  by_cases hsmall : (L.card : ℝ) ≤ ε * M.card
  · refine ⟨⊤, ?_, fun t _ x => trivial_period A M L hsmall t x⟩
    have : Module.finrank (ZMod p) (G ⧸ (⊤ : Submodule (ZMod p) G)) = 0 := by
      haveI : Subsingleton (G ⧸ (⊤ : Submodule (ZMod p) G)) := by
        exact Submodule.Quotient.subsingleton_iff.2 rfl
      exact Module.finrank_zero_of_subsingleton
    rw [this]
    simp only [Nat.cast_zero]
    positivity
  · push Not at hsmall
    have hLpos : (0 : ℝ) < L.card := lt_of_lt_of_le (mul_pos hε0 hMpos) hsmall.le
    have hL : L.Nonempty := Finset.card_pos.1 (by exact_mod_cast hLpos)
    have hLG : (L.card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ L
    -- the ambient data of the Bohr theorem: `S = G`, `σ = 1`, `K = |G|/|A|`
    have hK1 : 1 ≤ (Fintype.card G : ℝ) / A.card := by rw [le_div_iff₀ hApos]; linarith
    have hKα : (Fintype.card G : ℝ) / A.card ≤ 1 / α := by
      rw [div_le_div_iff₀ hApos hα]; linarith
    have hSA : (((Finset.univ : Finset G) + A).card : ℝ) ≤ (Fintype.card G : ℝ) / A.card * A.card := by
      rw [div_mul_cancel₀ _ hApos.ne']
      exact_mod_cast Finset.card_le_univ _
    have hσ : (1 : ℝ) * Fintype.card G ≤ (Finset.univ : Finset G).card := by simp
    by_cases hML : (M.card : ℝ) ≤ L.card
    · -- `|M| ≤ |L|`: the Bohr theorem directly
      have hη : (M.card : ℝ) / L.card ≤ 1 := by rwa [div_le_one hLpos]
      obtain ⟨V, hVc, hVp, -⟩ := hB p G A M L Finset.univ hA hM hL hε0 hε1 one_pos hσ hSA hη
      refine ⟨V, hVc.trans ?_, hVp⟩
      have hALpos : (0 : ℝ) < (A + L).card := by exact_mod_cast (hA.add hL).card_pos
      have hALG : ((A + L).card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ _
      have hb := bound_case1 (η := (M.card : ℝ) / L.card) (ηp := (M.card : ℝ) / (A + L).card) hε0 hε1 hα
        (by rw [le_div_iff₀ hLpos]; nlinarith) hη
        (by rw [le_div_iff₀ hALpos]; nlinarith)
        (by rw [div_le_one hALpos]; linarith [hML, (by exact_mod_cast Finset.card_le_card_add_left hA : (L.card : ℝ) ≤ (A + L).card)])
        hK1 hKα
      calc C₀ * (1 / ε ^ 2 * Real.log (2 / (ε * ((M.card : ℝ) / L.card))) ^ 2 *
              Real.log (2 / ((M.card : ℝ) / (A + L).card)) * Real.log (2 * ((Fintype.card G : ℝ) / A.card)) +
              Real.log (1 / 1)) ≤ C₀ * (1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2) := by
            gcongr
        _ ≤ 3 * C₀ * (1 / ε ^ 2 * Real.log (2 / (ε * α)) ^ 2 * Real.log (2 / α) ^ 2) := by
            nlinarith [mul_nonneg hC₀.le hRnn]
    · -- `|L| < |M|`: swap `M` and `L`, with `ε' = ε|M|/|L| < 1`
      push Not at hML
      set η : ℝ := (L.card : ℝ) / M.card with hηdef
      have hη0 : 0 < η := div_pos hLpos hMpos
      have hη1 : η ≤ 1 := by rw [hηdef, div_le_one hMpos]; exact hML.le
      have hεη : ε < η := by rw [hηdef, lt_div_iff₀ hMpos]; linarith
      set ε' : ℝ := ε / η with hε'def
      have hε'0 : 0 < ε' := div_pos hε0 hη0
      have hε'1 : ε' < 1 := by rw [hε'def, div_lt_one hη0]; exact hεη
      have hηL : (L.card : ℝ) / M.card ≤ 1 := hη1
      obtain ⟨V, hVc, hVp, -⟩ := hB p G A L M Finset.univ hA hL hM hε'0 hε'1 one_pos hσ hSA hηL
      have hALpos : (0 : ℝ) < (A + M).card := by exact_mod_cast (hA.add hM).card_pos
      have hALG : ((A + M).card : ℝ) ≤ Fintype.card G := by exact_mod_cast Finset.card_le_univ _
      refine ⟨V, ?_, ?_⟩
      · refine hVc.trans ?_
        have hb := bound_case2 (η := η) (ηp := (L.card : ℝ) / (A + M).card) hε0 hε1 hα hα1 hη0 hη1
          (by rw [le_div_iff₀ hALpos, hηdef]
              have h1 : α * ((A + M).card : ℝ) ≤ M.card := by
                nlinarith [mul_le_mul_of_nonneg_left hALG hα.le]
              calc α * ((L.card : ℝ) / M.card) * (A + M).card
                  = ((L.card : ℝ) / M.card) * (α * (A + M).card) := by ring
                _ ≤ ((L.card : ℝ) / M.card) * M.card :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = L.card := by field_simp)
          (by rw [div_le_one hALpos]
              have : (M.card : ℝ) ≤ (A + M).card := by exact_mod_cast Finset.card_le_card_add_left hA
              linarith)
          hK1 hKα
        refine (mul_le_mul_of_nonneg_left hb hC₀.le).trans (le_of_eq ?_)
        ring
      · intro t ht x
        have := hVp t ht x
        rw [← convThree_comm] at this
        refine this.trans (le_of_eq ?_)
        rw [hε'def, hηdef]
        field_simp

end RestrictedAPInverse.AlmostPeriodic
