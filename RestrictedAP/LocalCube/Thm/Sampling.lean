module

public import RestrictedAP.LocalCube.Thm.Pushforward
public import RestrictedAP.Prob.Parameters
public import RestrictedAP.Frozen.StepAlphabet
public import RestrictedAP.Frozen.ProgressionAvg

/-!
# Step 1 of Theorem 3.1: the sampling representation of `(x, d)`

The uniform law of `d ∈ D_k^n` is rewritten, via the binomial mixture (Lemma 2.7), as the law of
`d = d^res + ∑_ℓ B_ℓ`, where `χ ∈ {0,1}^n` is a Bernoulli(`τ_k`) mask, `B_ℓ = χ · β_ℓ` are the
masked bit vectors, and `d^res` carries the residual digits on the complement of the mask.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAP
namespace LocalCubeThm

/-- The weight of a Boolean value under a Bernoulli law of parameter `θ`. -/
def bern (θ : ℝ) (b : Bool) : ℝ := if b then θ else 1 - θ

/-- The masked bit vector `χ · u ∈ 𝔽_p^n`. -/
def maskBits (p : ℕ) {n : ℕ} (χ u : Fin n → Bool) : Fin n → ZMod p :=
  fun r => if χ r then ((u r).toNat : ZMod p) else 0

/-- The residual digit vector, supported on the complement of the mask. -/
def resDigits (p : ℕ) {n s : ℕ} (χ : Fin n → Bool) (ρ : Fin n → Fin (s + 1)) : Fin n → ZMod p :=
  fun r => if χ r then 0 else (((ρ r : Fin (s + 1)) : ℕ) : ZMod p)

/-- Per-coordinate sampling space: mask bit, `s` digit bits, residual digit. -/
abbrev Coord (s : ℕ) : Type := Bool × (Fin s → Bool) × Fin (s + 1)

/-- Per-coordinate weight. -/
def coordWeight (s : ℕ) (τ : ℝ) (ρ : ℕ → ℝ) (t : Coord s) : ℝ :=
  bern τ t.1 * ((1 / 2 : ℝ) ^ s * ρ (t.2.2 : ℕ))

lemma card_filter_lt {s : ℕ} (b : Fin s → Bool) :
    (Finset.univ.filter fun ℓ => b ℓ = true).card < s + 1 :=
  Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter fun ℓ => b ℓ = true))

/-- The digit of a coordinate. -/
def digit {s : ℕ} (t : Coord s) : Fin (s + 1) :=
  if t.1 then ⟨(Finset.univ.filter fun ℓ => t.2.1 ℓ = true).card, card_filter_lt _⟩ else t.2.2

lemma digit_cast (p : ℕ) {s : ℕ} (t : Coord s) :
    (((digit t : Fin (s + 1)) : ℕ) : ZMod p) =
      if t.1 then ∑ ℓ, ((t.2.1 ℓ).toNat : ZMod p) else (((t.2.2 : Fin (s + 1)) : ℕ) : ZMod p) := by
  unfold digit
  cases h : t.1
  · simp
  · simp only [ite_true]
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    cases t.2.1 ℓ <;> simp

lemma sum_bits_card_eq (s m : ℕ) :
    (∑ b : Fin s → Bool, if (Finset.univ.filter fun ℓ => b ℓ = true).card = m then (1 : ℝ) else 0) =
      (s.choose m : ℝ) := by
  classical
  have h := sum_bool_pi_eq_bernoulliMaskExpect s (fun _ => (1 : ℝ))
    (fun S => if S.card = m then (1 : ℝ) else 0)
  simp only [Finset.prod_const_one, one_mul, one_pow, mul_one] at h
  rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter fun S : Finset (Fin s) => S.card = m) =
      Finset.powersetCard m Finset.univ := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard]
  simp

/-- The pushforward of the coordinate law under `digit` is uniform on `Fin (s+1)`. -/
lemma sum_fiber_digit (s : ℕ) (τ : ℝ) (ρ : ℕ → ℝ)
    (hρ1 : ∑ a ∈ Finset.range (s + 1), ρ a = 1)
    (hmix : ∀ a ≤ s, 1 / ((s + 1 : ℕ) : ℝ) = τ * ((s.choose a : ℝ) * (1 / 2 : ℝ) ^ s) +
      (1 - τ) * ρ a) (m : Fin (s + 1)) :
    ∑ t ∈ Finset.univ.filter (fun t : Coord s => digit t = m), coordWeight s τ ρ t =
      1 / ((s + 1 : ℕ) : ℝ) := by
  classical
  rw [Finset.sum_filter]
  have hρ : ∑ a : Fin (s + 1), ρ (a : ℕ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ρ a) (s + 1)]; exact hρ1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coordWeight, digit, bern]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have e1 : ∀ b : Fin s → Bool, ∀ a : Fin (s + 1),
      (if (⟨(Finset.univ.filter fun ℓ => b ℓ = true).card, card_filter_lt b⟩ : Fin (s + 1)) = m
        then τ * ((1 / 2 : ℝ) ^ s * ρ (a : ℕ)) else 0) =
      (if (Finset.univ.filter fun ℓ => b ℓ = true).card = (m : ℕ) then (1 : ℝ) else 0) *
        (τ * ((1 / 2 : ℝ) ^ s * ρ (a : ℕ))) := by
    intro b a
    by_cases h : (Finset.univ.filter fun ℓ => b ℓ = true).card = (m : ℕ)
    · simp [h]
    · have h' : ¬ ((⟨(Finset.univ.filter fun ℓ => b ℓ = true).card, card_filter_lt b⟩ :
          Fin (s + 1)) = m) := fun hh => h (by simpa using congrArg Fin.val hh)
      simp [h, h']
  simp only [e1]
  have t1 : (∑ b : Fin s → Bool, ∑ a : Fin (s + 1),
      (if (Finset.univ.filter fun ℓ => b ℓ = true).card = (m : ℕ) then (1 : ℝ) else 0) *
        (τ * ((1 / 2 : ℝ) ^ s * ρ (a : ℕ)))) = (s.choose m : ℝ) * (τ * (1 / 2 : ℝ) ^ s) := by
    have := Finset.sum_mul_sum (Finset.univ : Finset (Fin s → Bool))
      (Finset.univ : Finset (Fin (s + 1)))
      (fun b => if (Finset.univ.filter fun ℓ => b ℓ = true).card = (m : ℕ) then (1 : ℝ) else 0)
      (fun a => τ * ((1 / 2 : ℝ) ^ s * ρ (a : ℕ)))
    rw [← this, sum_bits_card_eq, ← Finset.mul_sum]
    have : ∑ a : Fin (s + 1), (1 / 2 : ℝ) ^ s * ρ (a : ℕ) = (1 / 2 : ℝ) ^ s := by
      rw [← Finset.mul_sum, hρ, mul_one]
    rw [this]
  have t2 : (∑ x : Fin s → Bool, ∑ a : Fin (s + 1),
      if a = m then (1 - τ) * ((1 / 2 : ℝ) ^ s * ρ (a : ℕ)) else 0) =
      (1 - τ) * ρ (m : ℕ) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [show ((2 : ℝ) ^ s) * ((1 - τ) * ((1 / 2 : ℝ) ^ s * ρ (m : ℕ))) =
      (1 - τ) * ρ (m : ℕ) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) by ring, ← mul_pow]
    norm_num
  rw [t1, t2, hmix m (Nat.lt_succ_iff.mp m.2)]
  ring

lemma natCast_fin_injective (p s : ℕ) (hkp : s + 1 ≤ p) :
    Function.Injective fun a : Fin (s + 1) => ((a : ℕ) : ZMod p) := by
  intro a b h
  simp only at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_le a.2 hkp),
    Nat.mod_eq_of_lt (lt_of_lt_of_le b.2 hkp)] at h
  exact Fin.ext h

lemma piFinset_stepAlphabet_eq_image (p s n : ℕ) :
    Fintype.piFinset (fun _ : Fin n => stepAlphabet p (s + 1)) =
      Finset.univ.image (fun m : Fin n → Fin (s + 1) => fun r => (((m r : Fin (s + 1)) : ℕ) : ZMod p)) := by
  classical
  ext d
  simp only [Fintype.mem_piFinset, stepAlphabet, Finset.mem_image, Finset.mem_range,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    choose a ha hd using h
    exact ⟨fun r => ⟨a r, ha r⟩, funext fun r => hd r⟩
  · rintro ⟨m, rfl⟩ r
    exact ⟨m r, (m r).2, rfl⟩

lemma sum_piFinset_stepAlphabet (p s n : ℕ) (hkp : s + 1 ≤ p) (Ψ : (Fin n → ZMod p) → ℂ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin n => stepAlphabet p (s + 1)), Ψ d =
      ∑ m : Fin n → Fin (s + 1), Ψ (fun r => (((m r : Fin (s + 1)) : ℕ) : ZMod p)) := by
  classical
  rw [piFinset_stepAlphabet_eq_image, Finset.sum_image]
  intro m _ m' _ h
  funext r
  exact natCast_fin_injective p s hkp (congrFun h r)

lemma card_piFinset_stepAlphabet (p s n : ℕ) (hkp : s + 1 ≤ p) :
    (Fintype.piFinset (fun _ : Fin n => stepAlphabet p (s + 1))).card = (s + 1) ^ n := by
  classical
  rw [piFinset_stepAlphabet_eq_image, Finset.card_image_of_injective]
  · simp
  · intro m m' h
    funext r
    exact natCast_fin_injective p s hkp (congrFun h r)

/-- Step 1a: the uniform average over `D_k^n` as a sum over the coordinatewise sampling space. -/
theorem expect_piFinset_eq (p s n : ℕ) (hkp : s + 1 ≤ p) (τ : ℝ) (ρ : ℕ → ℝ)
    (hρ1 : ∑ a ∈ Finset.range (s + 1), ρ a = 1)
    (hmix : ∀ a ≤ s, 1 / ((s + 1 : ℕ) : ℝ) = τ * ((s.choose a : ℝ) * (1 / 2 : ℝ) ^ s) +
      (1 - τ) * ρ a) (Ψ : (Fin n → ZMod p) → ℂ) :
    𝔼 d ∈ Fintype.piFinset (fun _ : Fin n => stepAlphabet p (s + 1)), Ψ d =
      ∑ t : Fin n → Coord s, ((∏ r, coordWeight s τ ρ (t r) : ℝ) : ℂ) *
        Ψ (fun r => (((digit (t r) : Fin (s + 1)) : ℕ) : ZMod p)) := by
  classical
  have h := sum_pi_pushforward (R := ℂ) (ι := Fin n) (T := Coord s) (A := Fin (s + 1))
    (fun _ u => (coordWeight s τ ρ u : ℂ)) (fun _ u => digit u)
    (fun m => Ψ (fun r => (((m r : Fin (s + 1)) : ℕ) : ZMod p)))
  have hv : ∀ a : Fin (s + 1),
      ∑ u ∈ Finset.univ.filter (fun u : Coord s => digit u = a), (coordWeight s τ ρ u : ℂ) =
        ((1 / ((s + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    intro a
    rw [← Complex.ofReal_sum, sum_fiber_digit s τ ρ hρ1 hmix a]
  have h2 : ∀ a : Fin n → Fin (s + 1), (∏ r, ∑ u ∈ Finset.univ.filter (fun u : Coord s => digit u = a r),
      (coordWeight s τ ρ u : ℂ)) = (((1 / ((s + 1 : ℕ) : ℝ)) ^ n : ℝ) : ℂ) := by
    intro a
    simp_rw [hv]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  simp only [h2, ← Complex.ofReal_prod] at h
  rw [Finset.expect_eq_sum_div_card, sum_piFinset_stepAlphabet p s n hkp,
    card_piFinset_stepAlphabet p s n hkp]
  rw [h, ← Finset.mul_sum]
  push_cast
  rw [div_eq_inv_mul, one_div, inv_pow]

/-- The scalar `c_ℓ ∈ 𝔽_p` attached to the `ℓ`-th companion index `i.succAbove ℓ`. -/
def compScalar (p : ℕ) {s : ℕ} (i : Fin (s + 1)) (ℓ : Fin s) : ZMod p :=
  (((i.succAbove ℓ : Fin (s + 1)) : ℕ) : ZMod p)

/-- Regrouping the coordinatewise sampling space by variable. -/
def coordEquiv (n s : ℕ) : (Fin n → Coord s) ≃
    (Fin n → Bool) × (Fin n → Fin (s + 1)) × (Fin s → Fin n → Bool) where
  toFun t := (fun r => (t r).1, fun r => (t r).2.2, fun ℓ r => (t r).2.1 ℓ)
  invFun q := fun r => (q.1 r, fun ℓ => q.2.2 ℓ r, q.2.1 r)
  left_inv _ := rfl
  right_inv _ := rfl

lemma expect_shift_eq (p s n : ℕ) [NeZero p] (i : Fin (s + 1))
    (f : Fin (s + 1) → (Fin n → ZMod p) → ℂ) (χ : Fin n → Bool) (ρ' : Fin n → Fin (s + 1))
    (β : Fin s → Fin n → Bool) :
    𝔼 x : Fin n → ZMod p, ∏ j : Fin (s + 1),
        f j (x + ((j : ℕ) : ZMod p) • (resDigits p χ ρ' + ∑ ℓ, maskBits p χ (β ℓ))) =
      𝔼 y : Fin n → ZMod p, ∏ j : Fin (s + 1),
        f j (y + ((j : ℕ) : ZMod p) • resDigits p χ ρ' +
          ∑ ℓ, ((((j : ℕ) : ZMod p) - compScalar p i ℓ) • maskBits p χ (β ℓ))) := by
  refine Fintype.expect_equiv (Equiv.addRight (∑ ℓ, compScalar p i ℓ • maskBits p χ (β ℓ))) _ _
    fun x => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  simp only [Equiv.coe_addRight, smul_add, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  abel

/-- **Step 1 of Theorem 3.1.** The progression average as an average over the sampling
variables `(χ, ρ', y, β)`. -/
theorem progressionAvg_eq_sampling (p s n : ℕ) [NeZero p] (hkp : s + 1 ≤ p) (τ : ℝ) (ρ : ℕ → ℝ)
    (hρ1 : ∑ a ∈ Finset.range (s + 1), ρ a = 1)
    (hmix : ∀ a ≤ s, 1 / ((s + 1 : ℕ) : ℝ) = τ * ((s.choose a : ℝ) * (1 / 2 : ℝ) ^ s) +
      (1 - τ) * ρ a) (i : Fin (s + 1)) (f : Fin (s + 1) → (Fin n → ZMod p) → ℂ) :
    progressionAvg p (s + 1) n (stepAlphabet p (s + 1)) f =
      ∑ χ : Fin n → Bool, ∑ ρ' : Fin n → Fin (s + 1),
        (((∏ r, bern τ (χ r)) * ∏ r, ρ ((ρ' r : Fin (s + 1)) : ℕ) : ℝ) : ℂ) *
          𝔼 y : Fin n → ZMod p, ∑ β : Fin s → Fin n → Bool,
            ((prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β : ℝ) : ℂ) *
              ∏ j : Fin (s + 1), f j (y + ((j : ℕ) : ZMod p) • resDigits p χ ρ' +
                ∑ ℓ, ((((j : ℕ) : ZMod p) - compScalar p i ℓ) • maskBits p χ (β ℓ))) := by
  classical
  unfold progressionAvg
  rw [Finset.expect_comm]
  rw [expect_piFinset_eq p s n hkp τ ρ hρ1 hmix]
  rw [← (coordEquiv n s).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hw : (∏ r, coordWeight s τ ρ ((coordEquiv n s).symm (χ, ρ', β) r)) =
      ((∏ r, bern τ (χ r)) * ∏ r, ρ ((ρ' r : Fin (s + 1)) : ℕ)) *
        prodWeight (fun (_ : Fin s) (_ : Fin n → Bool) => (1 / 2 : ℝ) ^ n) β := by
    simp only [coordWeight, coordEquiv, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, prodWeight]
    rw [← pow_mul, ← pow_mul, mul_comm n s]
    ring
  have hd : (fun r => (((digit ((coordEquiv n s).symm (χ, ρ', β) r) : Fin (s + 1)) : ℕ) :
      ZMod p)) = resDigits p χ ρ' + ∑ ℓ, maskBits p χ (β ℓ) := by
    funext r
    rw [digit_cast]
    simp only [coordEquiv, Equiv.coe_fn_symm_mk, resDigits, maskBits, Pi.add_apply,
      Finset.sum_apply]
    by_cases h : χ r = true <;> simp [h]
  rw [hw, hd, expect_shift_eq p s n i f χ ρ' β, Finset.mul_expect, Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  push_cast
  ring

end LocalCubeThm
end RestrictedAP
