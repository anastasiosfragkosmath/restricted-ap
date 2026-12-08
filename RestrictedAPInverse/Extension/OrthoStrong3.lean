module

public import RestrictedAPInverse.Extension.OrthoStrong2

/-!
# [MultilinearExtensions] Proposition `orthoStrong`, part 3: the bad sets `X_{c1,c2}`
For `c1 ≠ c2`, `μ ∈ F^{ℐ_{c1,c2}}` and `w ∈ G_{[k]}`, `innerAvg ρ β μ c1 c2 w = 𝔼_{y_{c1}, y_{c2}} ep(ρ(y; w) - ∑ μ_i β_i(y; w))`
(`y_{c1}, y_{c2}` replace the coordinates `c1, c2` of `w`). It is a non-negative real (`innerAvg_real`: for fixed `y_{c1}`
the exponent is additive in `y_{c2}`, so the inner average is an indicator), its mean over `w` is the bias of
`ρ - ∑ μ_i β_i` (`expect_inner_eq`), which is at most that of the full-support part (`mlBias`, here
`norm_bias_le_of_forms`), hence below `(1/2k²) p^{-T}` (`bias_g_lt`). Markov's inequality and a union over `μ`
(`≤ p^m` of them) give `bad_card_le`: the density of the points `w` with `innerAvg > p^{-a}` for some `μ` is at most
`p^m p^a (1/2k²) p^{-T}` (the density is in `G_{[k]}`, after the substitution `w = z - λ e` which is a
bijection in `e`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

/-- The form `ρ - ∑ μ_i β_i`. -/
def gForm (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) (μ : Fin m → ZMod p) : (∀ i, G i) → ZMod p :=
  fun x => ρ x - ∑ i, μ i * β.comp i x

/-- `𝔼_{y_{c1}, y_{c2}} ep(g_μ(w with coordinates c1, c2 replaced by y_{c1}, y_{c2}))`. -/
def innerAvg (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) (μ : Fin m → ZMod p) (c1 c2 : ι)
    (w : ∀ i, G i) : ℂ :=
  𝔼 y1 : G c1, 𝔼 y2 : G c2, ep p (gForm ρ β μ (Function.update (Function.update w c1 y1) c2 y2))

open Classical in
/-- The coefficient vectors `μ` supported on `ℐ_{c1,c2} = {i : c1, c2 ∈ I_i}`. -/
def Mset (β : MixedLinearMap p G m) (c1 c2 : ι) : Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun μ => ∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0

open Classical in
lemma innerAvg_real (hρ : IsFormOn p Finset.univ ρ) {μ : Fin m → ZMod p} {c1 c2 : ι}
    (hμ : ∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0) (w : ∀ i, G i) :
    ∃ r : ℝ, 0 ≤ r ∧ innerAvg ρ β μ c1 c2 w = (r : ℂ) := by
  have key : ∀ y1 : G c1, ∃ t : ℝ, 0 ≤ t ∧
      (𝔼 y2 : G c2, ep p (gForm ρ β μ (Function.update (Function.update w c1 y1) c2 y2))) = (t : ℂ) := by
    intro y1
    set w' := Function.update w c1 y1 with hw'
    have hadd : ∀ a b : G c2, gForm ρ β μ (Function.update w' c2 (a + b)) =
        gForm ρ β μ (Function.update w' c2 a) + gForm ρ β μ (Function.update w' c2 b) := by
      intro a b
      unfold gForm
      rw [hρ.2 c2 (Finset.mem_univ _) w' a b]
      have h : ∀ i, μ i * β.comp i (Function.update w' c2 (a + b)) =
          μ i * β.comp i (Function.update w' c2 a) + μ i * β.comp i (Function.update w' c2 b) := by
        intro i
        by_cases hi : μ i = 0
        · simp [hi]
        · have hc2 : c2 ∈ β.supp i := by
            by_contra h
            exact hi (hμ i (fun h' => h h'.2))
          rw [(β.isFormOn i).2 c2 hc2 w' a b]; ring
      simp only [h, Finset.sum_add_distrib]; ring
    let ℓ : G c2 →+ ZMod p := AddMonoidHom.mk' (fun y2 => gForm ρ β μ (Function.update w' c2 y2)) hadd
    refine ⟨if ℓ = 0 then 1 else 0, by split_ifs <;> norm_num, ?_⟩
    have h := expect_ep_addMonoidHom ℓ
    refine h.trans ?_
    split_ifs <;> simp
  choose t ht0 ht using key
  refine ⟨𝔼 y1 : G c1, t y1, Finset.expect_nonneg fun y _ => ht0 y, ?_⟩
  unfold innerAvg
  rw [Complex.ofReal_expect]
  exact Finset.expect_congr rfl fun y1 _ => ht y1

/-- The substitution `e ↦ z - λ e` is a bijection when no `λ_j` vanishes. -/
def subEquiv (z : ∀ i, G i) (lam : ι → ZMod p) (hlam : ∀ j, lam j ≠ 0) : (∀ i, G i) ≃ (∀ i, G i) where
  toFun e := fun j => z j - lam j • e j
  invFun w := fun j => (lam j)⁻¹ • (z j - w j)
  left_inv e := by
    funext j; simp [smul_smul, inv_mul_cancel₀ (hlam j)]
  right_inv w := by
    funext j; simp [smul_smul, mul_inv_cancel₀ (hlam j)]

/-- The mean of the inner averages over `e` (with `w = z - λ e`) is the bias of `ρ - ∑ μ_i β_i`. -/
lemma expect_inner_eq (z : ∀ i, G i) (lam : ι → ZMod p) (hlam : ∀ j, lam j ≠ 0) (μ : Fin m → ZMod p) (c1 c2 : ι) :
    𝔼 e : ∀ i, G i, innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j) = bias p (gForm ρ β μ) := by
  have h1 : 𝔼 e : ∀ i, G i, innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j) =
      𝔼 w : ∀ i, G i, innerAvg ρ β μ c1 c2 w :=
    Fintype.expect_equiv (subEquiv z lam hlam) _ _ (fun e => rfl)
  rw [h1]
  let F : (∀ i, G i) → ℂ := fun x => ep p (gForm ρ β μ x)
  let K2 : (∀ i, G i) → ℂ := fun w' => 𝔼 y2 : G c2, F (Function.update w' c2 y2)
  have h2 : ∀ w, innerAvg ρ β μ c1 c2 w = 𝔼 y1 : G c1, K2 (Function.update w c1 y1) := fun w => rfl
  simp_rw [h2]
  rw [expect_expect_update K2 c1]
  show 𝔼 w : ∀ i, G i, 𝔼 y2 : G c2, F (Function.update w c2 y2) = bias p (gForm ρ β μ)
  rw [expect_expect_update F c2]
  rfl

/-- The bias of `ρ - ∑ μ_i β_i`, for `μ` supported on `ℐ_{c1,c2}`, is below the quasirandomness bound. -/
lemma bias_g_lt [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (μ : Fin m → ZMod p) :
    ‖bias p (gForm ρ β μ)‖ < 1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
      ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹ := by
  classical
  let ν : Fin m → ZMod p := fun i => if β.supp i = Finset.univ then -μ i else 0
  have hν : ∀ i, β.supp i ≠ Finset.univ → ν i = 0 := fun i hi => by simp [ν, hi]
  have h := hqr ν hν
  let a : (∀ i, G i) → ZMod p := fun x => ρ x + ∑ i, ν i * β.comp i x
  have ha : IsFormOn p Finset.univ a := by
    refine isFormOn_add hρ (isFormOn_sum _ _ fun i _ => ?_)
    by_cases hi : β.supp i = Finset.univ
    · have := β.isFormOn i
      rw [hi] at this
      exact isFormOn_const_mul this _
    · simp only [hν i hi, zero_mul]
      exact isFormOn_zero _
  let T : Fin m → Finset ι := fun i => if β.supp i = Finset.univ then ∅ else β.supp i
  let F : Fin m → (∀ i, G i) → ZMod p := fun i x => (if β.supp i = Finset.univ then 0 else -μ i) * β.comp i x
  have hT : ∀ i, T i ≠ Finset.univ := fun i => by
    by_cases hi : β.supp i = Finset.univ
    · simp only [T, hi, if_true]; exact (univ_ne_empty (ι := ι)).symm
    · simpa [T, hi] using hi
  have hF : ∀ i, IsFormOn p (T i) (F i) := fun i => by
    by_cases hi : β.supp i = Finset.univ
    · simp only [F, T, hi, if_true, zero_mul]; exact isFormOn_zero _
    · simp only [F, T, hi, if_false]; exact isFormOn_const_mul (β.isFormOn i) _
  have hle := norm_bias_le_of_forms (p := p) (G := G) a ha T hT F hF
  have e : gForm ρ β μ = fun x => a x + ∑ i, F i x := by
    funext x
    simp only [gForm, a, F, ν, add_assoc, ← Finset.sum_add_distrib]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : β.supp i = Finset.univ <;> simp [hi]
  rw [e]
  exact lt_of_le_of_lt hle h

open Classical in
/-- **The bad sets are small** ([MultilinearExtensions] L452-L466): for `c1, c2`
and `λ` with no zero entry, the points `e` such that `(z_j - λ_j e_j)_j` has `innerAvg > p^{-a}` for some `μ ∈ F^{ℐ_{c1,c2}}`
number at most `p^m p^a (1/2k²) p^{-T} |G_{[k]}|` (Markov and a union over `μ`; `a = (m+1)2^{k+2}`, `T` the frozen
threshold). -/
theorem bad_card_le [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (z : ∀ i, G i)
    (lam : ι → ZMod p) (hlam : ∀ j, lam j ≠ 0) (c1 c2 : ι) :
    ((Finset.univ.filter fun e : ∀ i, G i => ∃ μ ∈ Mset β c1 c2,
        ((p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)))⁻¹ <
          ‖innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j)‖).card : ℝ) ≤
      (p : ℝ) ^ m * (p : ℝ) ^ ((m + 1) * 2 ^ (Fintype.card ι + 2)) *
        (1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
          ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹) *
        Fintype.card (∀ i, G i) := by
  set a : ℕ := (m + 1) * 2 ^ (Fintype.card ι + 2) with ha
  set bound : ℝ := 1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
    ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹ with hbound
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := by positivity
  set r : (Fin m → ZMod p) → (∀ i, G i) → ℝ := fun μ e =>
    ‖innerAvg ρ β μ c1 c2 (fun j => z j - lam j • e j)‖ with hr
  -- Markov
  have hmark : ∀ e : ∀ i, G i, (if (∃ μ ∈ Mset β c1 c2, ((p : ℝ) ^ a)⁻¹ < r μ e) then (1 : ℝ) else 0) ≤
      ∑ μ ∈ Mset β c1 c2, (p : ℝ) ^ a * r μ e := by
    intro e
    split_ifs with h
    · obtain ⟨μ, hμ, hlt⟩ := h
      have h1 : 1 ≤ (p : ℝ) ^ a * r μ e := by
        have := (inv_lt_iff_one_lt_mul₀ hpa).1 hlt
        linarith
      refine h1.trans (Finset.single_le_sum (f := fun μ => (p : ℝ) ^ a * r μ e) (fun μ _ => ?_) hμ)
      exact mul_nonneg hpa.le (norm_nonneg _)
    · exact Finset.sum_nonneg fun μ _ => mul_nonneg hpa.le (norm_nonneg _)
  -- the mean of `r μ` over `e`
  have hsum : ∀ μ ∈ Mset β c1 c2, ∑ e : ∀ i, G i, r μ e ≤ Fintype.card (∀ i, G i) * bound := by
    intro μ hμ
    have hμ' : ∀ i, ¬ (c1 ∈ β.supp i ∧ c2 ∈ β.supp i) → μ i = 0 := by
      simpa [Mset] using hμ
    have hre := fun e : ∀ i, G i => innerAvg_real hρ hμ' (fun j => z j - lam j • e j)
    choose rr hrr0 hrr using hre
    have hrr' : ∀ e, r μ e = rr e := fun e => by
      simp only [hr, hrr e, Complex.norm_real, Real.norm_of_nonneg (hrr0 e)]
    have hcard : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
    have h1 := expect_inner_eq (ρ := ρ) (β := β) z lam hlam μ c1 c2
    simp_rw [hrr] at h1
    rw [← Complex.ofReal_expect, Finset.expect_eq_sum_div_card] at h1
    have h2 : (∑ e : ∀ i, G i, rr e : ℝ) = Fintype.card (∀ i, G i) * ‖bias p (gForm ρ β μ)‖ := by
      have h3 : ((∑ e : ∀ i, G i, rr e : ℝ) : ℂ) = Fintype.card (∀ i, G i) * bias p (gForm ρ β μ) := by
        rw [← h1]
        simp only [Finset.card_univ]
        push_cast
        field_simp
      have h4 := congrArg (fun c : ℂ => ‖c‖) h3
      simp only [Complex.norm_real, norm_mul, Complex.norm_natCast] at h4
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun e _ => hrr0 e)] at h4
      exact h4
    simp_rw [hrr']
    rw [h2]
    gcongr
    exact (bias_g_lt hρ hqr μ).le
  calc ((Finset.univ.filter fun e : ∀ i, G i => ∃ μ ∈ Mset β c1 c2, ((p : ℝ) ^ a)⁻¹ < r μ e).card : ℝ)
      = ∑ e : ∀ i, G i, (if (∃ μ ∈ Mset β c1 c2, ((p : ℝ) ^ a)⁻¹ < r μ e) then (1 : ℝ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ e : ∀ i, G i, ∑ μ ∈ Mset β c1 c2, (p : ℝ) ^ a * r μ e := Finset.sum_le_sum fun e _ => hmark e
    _ = ∑ μ ∈ Mset β c1 c2, (p : ℝ) ^ a * ∑ e : ∀ i, G i, r μ e := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    _ ≤ ∑ μ ∈ Mset β c1 c2, (p : ℝ) ^ a * (Fintype.card (∀ i, G i) * bound) :=
        Finset.sum_le_sum fun μ hμ => mul_le_mul_of_nonneg_left (hsum μ hμ) hpa.le
    _ = (Mset β c1 c2).card * ((p : ℝ) ^ a * (Fintype.card (∀ i, G i) * bound)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) ^ m * ((p : ℝ) ^ a * (Fintype.card (∀ i, G i) * bound)) := by
        gcongr
        have hc : (Mset β c1 c2).card ≤ p ^ m := by
          calc (Mset β c1 c2).card ≤ (Finset.univ : Finset (Fin m → ZMod p)).card := Finset.card_filter_le _ _
            _ = p ^ m := by simp [Finset.card_univ, Fintype.card_fun, ZMod.card]
        exact_mod_cast hc
    _ = _ := by ring

end RestrictedAPInverse.Extension
