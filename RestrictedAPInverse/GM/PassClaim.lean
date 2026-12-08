module

public import RestrictedAPInverse.GM.FourierReduction
public import RestrictedAPInverse.GM.L4Bound

/-!
# [GM] Lemma `multiaffineUkPassClaim`: many `d`-additive quadruples

`multiaffineUkPassClaim` ([GM] L4150-L4170), its quadruple count identity
(L4170) and the claim on quadruples in each direction (L4255).

This file holds the one-variable estimate (`local_bound`: the chain of Cauchy–Schwarz steps and `l4bound` of L4155-L4169
for fixed `a_{[2,k-2]}`) and the Fourier identity for `𝔼_u ∑_r |(s · e_p(-ψ · u))^(r)|⁴` (`expect_sum_pow_four_eq`),
as well as the splitting of `G^{m+1}` along a coordinate `d` (`mderIter_insertNth`, `expect_insertNth`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

lemma pow_expect_le_expect_pow {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (n : ℕ) : (𝔼 i, z i) ^ n ≤ 𝔼 i, z i ^ n := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (1 : ℝ) / Fintype.card ι) z
    (fun _ _ => by positivity) (by simp [Finset.sum_const, Finset.card_univ])
    (fun i _ => hz i) n
  simpa [Finset.expect_eq_sum_div_card, ← Finset.mul_sum, one_div, div_eq_inv_mul] using this

lemma sq_expect_le_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (𝔼 i, z i) ^ 2 ≤ 𝔼 i, z i ^ 2 := pow_expect_le_expect_pow z hz 2

section fourier

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- `‖ĥ(r)‖² = 𝔼_{x,u} h(x) conj h(x - u) e_p(-r·u)`. -/
lemma norm_fourierCoeff_sq_eq (h : 𝔾 → ℂ) (r : 𝔾) :
    ((‖fourierCoeff p h r‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x, 𝔼 u, h x * conj (h (x - u)) * ep p (-(r ⬝ᵥ u)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_fourierCoeff, fourierCoeff]
  rw [Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Fintype.expect_equiv (Equiv.subLeft x) (fun u => h x * conj (h (x - u)) * ep p (-(r ⬝ᵥ u)))
    (fun y => h x * ep p (-(r ⬝ᵥ x)) * (conj (h y) * ep p (r ⬝ᵥ y))) ?_]
  intro u
  simp only [Equiv.subLeft_apply, dotProduct_sub]
  have : ep p (-(r ⬝ᵥ u)) = ep p (-(r ⬝ᵥ x)) * ep p (r ⬝ᵥ x - r ⬝ᵥ u) := by
    rw [← ep_add]; congr 1; ring
  rw [this]; ring

/-- The one-variable estimate in the proof of `multiaffineUkPassClaim` ([GM] L4155-L4169, fixed `a_{[2,k-2]}`):
for `F : 𝔾 → 𝔻`, `s : 𝔾 → ℝ` nonnegative (the indicator of `S`) and `ψ : 𝔾 → 𝔾` (the map `φ`),
`(𝔼_v s(v) |(d_v F)^(ψ v)|²)⁴ ≤ 𝔼_u ∑_r |(s · e_p(-ψ · u))^(r)|⁴`. -/
theorem local_bound (F : 𝔾 → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (s : 𝔾 → ℝ) (hs0 : ∀ v, 0 ≤ s v) (ψ : 𝔾 → 𝔾) :
    (𝔼 v, s v * ‖fourierCoeff p (mder v F) (ψ v)‖ ^ 2) ^ 4 ≤
      𝔼 u : 𝔾, ∑ r : 𝔾, ‖fourierCoeff p (fun v => (s v : ℂ) * ep p (-(ψ v ⬝ᵥ u))) r‖ ^ 4 := by
  set H : 𝔾 → 𝔾 → ℂ := fun u v => (s v : ℂ) * ep p (-(ψ v ⬝ᵥ u)) with hH
  set W : 𝔾 → 𝔾 → ℂ := fun u y => conj (F y) * F (y - u) with hW
  set Φ : 𝔾 → 𝔾 → ℂ := fun u x => 𝔼 v, H u v * W u (x - v) with hΦ
  set K : ℝ := 𝔼 v, s v * ‖fourierCoeff p (mder v F) (ψ v)‖ ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.expect_nonneg fun v _ => mul_nonneg (hs0 v) (sq_nonneg _)
  have hWb : ∀ u y, ‖W u y‖ ≤ 1 := fun u y => by
    simp only [hW, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hF _) (hF _) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  -- Claim A: `K = 𝔼_u 𝔼_x F(x) conj F(x - u) Φ_u(x)`
  have hA : (K : ℂ) = 𝔼 u : 𝔾, 𝔼 x : 𝔾, (F x * conj (F (x - u))) * Φ u x := by
    rw [hK, Complex.ofReal_expect]
    simp only [Complex.ofReal_mul, norm_fourierCoeff_sq_eq, Finset.mul_expect]
    simp only [hΦ, Finset.mul_expect]
    calc (𝔼 v : 𝔾, 𝔼 x : 𝔾, 𝔼 u : 𝔾, (s v : ℂ) * (mder v F x * conj (mder v F (x - u)) *
            ep p (-(ψ v ⬝ᵥ u))))
        = 𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 u : 𝔾, (s v : ℂ) * (mder v F x * conj (mder v F (x - u)) *
            ep p (-(ψ v ⬝ᵥ u))) := Finset.expect_comm _ _ _
      _ = 𝔼 x : 𝔾, 𝔼 u : 𝔾, 𝔼 v : 𝔾, (s v : ℂ) * (mder v F x * conj (mder v F (x - u)) *
            ep p (-(ψ v ⬝ᵥ u))) := Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _
      _ = 𝔼 u : 𝔾, 𝔼 x : 𝔾, 𝔼 v : 𝔾, (s v : ℂ) * (mder v F x * conj (mder v F (x - u)) *
            ep p (-(ψ v ⬝ᵥ u))) := Finset.expect_comm _ _ _
      _ = _ := by
        refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun x _ =>
          Finset.expect_congr rfl fun v _ => ?_
        simp only [mder, hH, hW, map_mul, Complex.conj_conj]
        rw [show x - v - u = x - u - v by abel]
        ring
  -- Claim B: `K ≤ 𝔼_u 𝔼_x |Φ_u(x)|`
  have hFb : ∀ u x, ‖F x * conj (F (x - u))‖ ≤ 1 := fun u x => by
    simp only [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hF _) (hF _) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hB : K ≤ 𝔼 u : 𝔾, 𝔼 x : 𝔾, ‖Φ u x‖ := by
    have h1 : ‖(K : ℂ)‖ = K := Complex.norm_of_nonneg hK0
    rw [← h1, hA]
    calc ‖𝔼 u : 𝔾, 𝔼 x : 𝔾, (F x * conj (F (x - u))) * Φ u x‖
        ≤ 𝔼 u : 𝔾, ‖𝔼 x : 𝔾, (F x * conj (F (x - u))) * Φ u x‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 u : 𝔾, 𝔼 x : 𝔾, ‖(F x * conj (F (x - u))) * Φ u x‖ :=
          Finset.expect_le_expect fun u _ => RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 u : 𝔾, 𝔼 x : 𝔾, ‖Φ u x‖ := Finset.expect_le_expect fun u _ =>
          Finset.expect_le_expect fun x _ => by
            rw [norm_mul]
            calc _ ≤ 1 * ‖Φ u x‖ := mul_le_mul_of_nonneg_right (hFb u x) (norm_nonneg _)
              _ = _ := one_mul _
  -- Claim C: `(𝔼_x |Φ_u(x)|)⁴ ≤ ∑_r |Ĥ_u(r)|⁴` by `l4bound`
  have hC : ∀ u, (𝔼 x : 𝔾, ‖Φ u x‖) ^ 4 ≤ ∑ r, ‖fourierCoeff p (H u) r‖ ^ 4 := by
    intro u
    set f : 𝔾 → ℂ := fun t => conj (H u (-t)) with hf
    have hΦe : ∀ x, Φ u x = 𝔼 t, conj (f t) * W u (t + x) := by
      intro x
      refine Fintype.expect_equiv (Equiv.neg 𝔾) _ _ fun v => ?_
      simp [hf, neg_add_eq_sub]
    have hfh : ∀ r, ‖fourierCoeff p f r‖ = ‖fourierCoeff p (H u) r‖ := by
      intro r
      have : fourierCoeff p f r = conj (fourierCoeff p (H u) r) := by
        rw [conj_fourierCoeff]
        refine Fintype.expect_equiv (Equiv.neg 𝔾) (fun t => f t * ep p (-(r ⬝ᵥ t)))
          (fun y => conj (H u y) * ep p (r ⬝ᵥ y)) fun t => ?_
        simp [hf, dotProduct_neg]
      rw [this, Complex.norm_conj]
    have h1 := l4bound_aux p f (W u) (hWb u)
    have h2 : (𝔼 d : 𝔾, ‖𝔼 x : 𝔾, conj (f x) * W u (x + d)‖ ^ 2) = 𝔼 x : 𝔾, ‖Φ u x‖ ^ 2 := by
      refine Finset.expect_congr rfl fun d _ => ?_
      rw [hΦe d]
    rw [h2] at h1
    simp only [hfh] at h1
    have h3 : (𝔼 x : 𝔾, ‖Φ u x‖) ^ 2 ≤ 𝔼 x : 𝔾, ‖Φ u x‖ ^ 2 :=
      sq_expect_le_expect_sq _ fun _ => norm_nonneg _
    have h4 : 0 ≤ (𝔼 x : 𝔾, ‖Φ u x‖) ^ 2 := sq_nonneg _
    calc (𝔼 x : 𝔾, ‖Φ u x‖) ^ 4 = ((𝔼 x : 𝔾, ‖Φ u x‖) ^ 2) ^ 2 := by ring
      _ ≤ (𝔼 x : 𝔾, ‖Φ u x‖ ^ 2) ^ 2 := pow_le_pow_left₀ h4 h3 2
      _ ≤ _ := h1
  -- Claim D: Jensen
  have hz0 : ∀ u, 0 ≤ 𝔼 x : 𝔾, ‖Φ u x‖ := fun u => Finset.expect_nonneg fun _ _ => norm_nonneg _
  calc K ^ 4 ≤ (𝔼 u : 𝔾, 𝔼 x : 𝔾, ‖Φ u x‖) ^ 4 := pow_le_pow_left₀ hK0 hB 4
    _ ≤ 𝔼 u : 𝔾, (𝔼 x : 𝔾, ‖Φ u x‖) ^ 4 := pow_expect_le_expect_pow _ hz0 4
    _ ≤ _ := Finset.expect_le_expect fun u _ => hC u

/-- The Fourier transform of the self-convolution is the square. -/
lemma fourierCoeff_conv (h : 𝔾 → ℂ) (r : 𝔾) :
    fourierCoeff p (fun x => 𝔼 v, h v * h (x - v)) r = fourierCoeff p h r ^ 2 := by
  have inner : ∀ v : 𝔾, 𝔼 x, h v * h (x - v) * ep p (-(r ⬝ᵥ x)) =
      h v * ep p (-(r ⬝ᵥ v)) * fourierCoeff p h r := by
    intro v
    have e : fourierCoeff p h r = 𝔼 x, h (x - v) * ep p (-(r ⬝ᵥ (x - v))) :=
      (Fintype.expect_equiv (Equiv.subRight v) _ _ (fun y => by simp)).symm
    rw [e, Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    have : ep p (-(r ⬝ᵥ x)) = ep p (-(r ⬝ᵥ v)) * ep p (-(r ⬝ᵥ (x - v))) := by
      rw [← ep_add, dotProduct_sub]; congr 1; ring
    rw [this]; ring
  show 𝔼 x, (𝔼 v, h v * h (x - v)) * ep p (-(r ⬝ᵥ x)) = _
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm]
  simp only [inner]
  rw [← Finset.expect_mul, sq]
  rfl

lemma sum_norm_fourierCoeff_pow_four (h : 𝔾 → ℂ) :
    ∑ r, ‖fourierCoeff p h r‖ ^ 4 = 𝔼 x, ‖𝔼 v, h v * h (x - v)‖ ^ 2 := by
  rw [← sum_norm_fourierCoeff_sq p (fun x => 𝔼 v, h v * h (x - v))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [fourierCoeff_conv, norm_pow]
  ring

/-- The phase term `H_u(v) = s(v) e_p(-ψ(v)·u)`, product form. -/
lemma phase_term (s : 𝔾 → ℝ) (ψ : 𝔾 → 𝔾) (u x v v' : 𝔾) :
    ((s v : ℂ) * ep p (-(ψ v ⬝ᵥ u)) * ((s (x - v) : ℂ) * ep p (-(ψ (x - v) ⬝ᵥ u)))) *
      conj ((s v' : ℂ) * ep p (-(ψ v' ⬝ᵥ u)) * ((s (x - v') : ℂ) * ep p (-(ψ (x - v') ⬝ᵥ u)))) =
    ((s v * s (x - v) * s v' * s (x - v') : ℝ) : ℂ) *
      ep p ((ψ v' + ψ (x - v') - (ψ v + ψ (x - v))) ⬝ᵥ u) := by
  have : ep p ((ψ v' + ψ (x - v') - (ψ v + ψ (x - v))) ⬝ᵥ u) =
      ep p (-(ψ v ⬝ᵥ u)) * ep p (-(ψ (x - v) ⬝ᵥ u)) * ep p (ψ v' ⬝ᵥ u) * ep p (ψ (x - v') ⬝ᵥ u) := by
    simp only [← ep_add]
    congr 1
    simp only [sub_dotProduct, add_dotProduct]
    ring
  rw [this]
  simp only [map_mul, conj_ep, neg_neg, Complex.conj_ofReal]
  push_cast
  ring

/-- **The Fourier identity** of [GM] L4169-L4170: `𝔼_u ∑_r |(s · e_p(-ψ · u))^(r)|⁴` is the weighted density of the
triples `(x, v, v')` with `ψ(v) + ψ(x - v) = ψ(v') + ψ(x - v')`. -/
lemma expect_sum_pow_four_eq (s : 𝔾 → ℝ) (ψ : 𝔾 → 𝔾) :
    𝔼 u : 𝔾, ∑ r : 𝔾, ‖fourierCoeff p (fun v => (s v : ℂ) * ep p (-(ψ v ⬝ᵥ u))) r‖ ^ 4 =
      𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 v' : 𝔾, s v * s (x - v) * s v' * s (x - v') *
        (if ψ v + ψ (x - v) = ψ v' + ψ (x - v') then 1 else 0) := by
  classical
  simp only [sum_norm_fourierCoeff_pow_four]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect]
  have key : ∀ u x : 𝔾, (((‖𝔼 v, ((s v : ℂ) * ep p (-(ψ v ⬝ᵥ u))) *
      ((s (x - v) : ℂ) * ep p (-(ψ (x - v) ⬝ᵥ u)))‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 v : 𝔾, 𝔼 v' : 𝔾, ((s v : ℂ) * ep p (-(ψ v ⬝ᵥ u)) * ((s (x - v) : ℂ) * ep p (-(ψ (x - v) ⬝ᵥ u)))) *
      conj ((s v' : ℂ) * ep p (-(ψ v' ⬝ᵥ u)) * ((s (x - v') : ℂ) * ep p (-(ψ (x - v') ⬝ᵥ u)))) := by
    intro u x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Finset.expect_mul_expect]
  simp only [key, phase_term]
  calc (𝔼 u : 𝔾, 𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 v' : 𝔾, ((s v * s (x - v) * s v' * s (x - v') : ℝ) : ℂ) *
        ep p ((ψ v' + ψ (x - v') - (ψ v + ψ (x - v))) ⬝ᵥ u))
      = 𝔼 x : 𝔾, 𝔼 u : 𝔾, 𝔼 v : 𝔾, 𝔼 v' : 𝔾, ((s v * s (x - v) * s v' * s (x - v') : ℝ) : ℂ) *
        ep p ((ψ v' + ψ (x - v') - (ψ v + ψ (x - v))) ⬝ᵥ u) := Finset.expect_comm _ _ _
    _ = 𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 u : 𝔾, 𝔼 v' : 𝔾, ((s v * s (x - v) * s v' * s (x - v') : ℝ) : ℂ) *
        ep p ((ψ v' + ψ (x - v') - (ψ v + ψ (x - v))) ⬝ᵥ u) :=
        Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _
    _ = 𝔼 x : 𝔾, 𝔼 v : 𝔾, 𝔼 v' : 𝔾, 𝔼 u : 𝔾, ((s v * s (x - v) * s v' * s (x - v') : ℝ) : ℂ) *
        ep p ((ψ v' + ψ (x - v') - (ψ v + ψ (x - v))) ⬝ᵥ u) :=
        Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun v _ => Finset.expect_comm _ _ _
    _ = _ := by
      refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun v _ =>
        Finset.expect_congr rfl fun v' _ => ?_
      rw [← Finset.mul_expect, expect_ep_dotProduct]
      by_cases hc : ψ v + ψ (x - v) = ψ v' + ψ (x - v')
      · simp [hc]
      · have : ψ v' + ψ (x - v') - (ψ v + ψ (x - v)) ≠ 0 := fun h => hc (by
          have := sub_eq_zero.1 h; exact this.symm)
        simp [hc, this]

end fourier

section splitting

variable {G : Type*} [AddCommGroup G]

lemma mderIter_succAbove (m : ℕ) (d : Fin (m + 1)) (a : Fin (m + 1) → G) (f : G → ℂ) :
    mderIter (m + 1) a f = mder (a d) (mderIter m (fun j => a (d.succAbove j)) f) := by
  induction m generalizing f with
  | zero =>
    have : d = 0 := Subsingleton.elim (α := Fin 1) d 0
    subst this
    rfl
  | succ m ih =>
    refine Fin.cases ?_ (fun d' => ?_) d
    · rfl
    · have h1 : mderIter (m + 2) a f = mder (a 0) (mderIter (m + 1) (Fin.tail a) f) := rfl
      rw [h1, ih d' (Fin.tail a)]
      rw [mderIter_succ' m (fun j => a (d'.succ.succAbove j)) f]
      simp only [Fin.succ_succAbove_zero]
      rw [← mder_mderIter_comm, mder_comm]
      have h3 : (Fin.tail fun j => a (d'.succ.succAbove j)) = fun j => a (d'.succAbove j).succ := by
        funext j
        simp only [Fin.tail]
        rw [Fin.succ_succAbove_succ]
      rw [h3]
      rfl

/-- Splitting off the derivative in direction `d`: `d_{a_1} ⋯ d_{a_{m+1}} f = d_{a_d} (d_{a'} f)`. -/
lemma mderIter_insertNth (m : ℕ) (d : Fin (m + 1)) (v : G) (a' : Fin m → G) (f : G → ℂ) :
    mderIter (m + 1) (Fin.insertNth d v a') f = mder v (mderIter m a' f) := by
  rw [mderIter_succAbove m d]
  simp

omit [AddCommGroup G] in
/-- Averaging over `G^{m+1}` is averaging over the coordinate `d` and the other coordinates. -/
lemma expect_insertNth [Fintype G] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (m : ℕ) (d : Fin (m + 1))
    (F : (Fin (m + 1) → G) → M) :
    𝔼 a : Fin (m + 1) → G, F a = 𝔼 a' : Fin m → G, 𝔼 v : G, F (Fin.insertNth d v a') := by
  have e : (𝔼 q : G × (Fin m → G), F (Fin.insertNth d q.1 q.2)) = 𝔼 a : Fin (m + 1) → G, F a :=
    Fintype.expect_equiv (Fin.insertNthEquiv (fun _ : Fin (m + 1) => G) d) _ _ (fun _ => rfl)
  rw [← e, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]

end splitting

end GM
end RestrictedAPInverse
