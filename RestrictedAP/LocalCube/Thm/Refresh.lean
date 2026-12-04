module

public import RestrictedAP.LocalCube.Thm.Multiplier

/-!
# Steps 6-7 of Theorem 3.1: direction masks, common face, retention

The refresh law is a mixture of coordinate-subgroup laws; replacing each by the uniform law on the
intersection of the masks (subgroup clause of Lemma 3.2) and applying the face identity
(Lemma 3.3) gives the face mass, with retention `τ_k q_p^s` per coordinate.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP
namespace LocalCubeThm

/-- Multilinearity of `𝒬` in the direction laws. -/
theorem localCubeForm_mixture (p : ℕ) [Fact p.Prime] {n : ℕ} (s : ℕ)
    (f : (Fin n → ZMod p) → ℂ) {M : Type*} [Fintype M] (c : M → ℝ)
    (ζ : Fin s → M → (Fin n → ZMod p) → ℝ) :
    localCubeForm p s f (fun ℓ h => ∑ m, c m * ζ ℓ m h) =
      ∑ m : Fin s → M, ((∏ ℓ, c (m ℓ) : ℝ) : ℂ) *
        localCubeForm p s f (fun ℓ => ζ ℓ (m ℓ)) := by
  classical
  unfold localCubeForm
  have h1 : ∀ h : Fin s → (Fin n → ZMod p),
      (∏ ℓ, (((∑ m, c m * ζ ℓ m (h ℓ) : ℝ)) : ℂ)) =
        ∑ m : Fin s → M, ∏ ℓ, ((c (m ℓ) : ℂ) * (ζ ℓ (m ℓ) (h ℓ) : ℂ)) := by
    intro h
    push_cast
    exact (sum_pi_prod_eq (fun ℓ (m : M) => (c m : ℂ) * (ζ ℓ m (h ℓ) : ℂ))).symm
  simp_rw [h1, Finset.sum_mul]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib]
  push_cast
  ring

/-- The common face `{r : χ r ∧ ∀ ℓ, m ℓ r}`. -/
def interSet {n s : ℕ} (χ : Fin n → Bool) (m : Fin s → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun r => χ r = true ∧ ∀ ℓ, m ℓ r = true

/-- The face integrand `𝔼_z ‖f_{S,z}‖_{U^s}^{2^s}`. -/
def faceVal (p : ℕ) [Fact p.Prime] {n : ℕ} (s : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (S : Finset (Fin n)) : ℝ :=
  𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gowersNorm s (faceRestrict S z f) ^ 2 ^ s

/-- **Step 6.** The refresh comparison on the common face. -/
theorem refresh_le_face (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : 0 < s)
    (f : (Fin n → ZMod p) → ℂ) (χ : Fin n → Bool) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (localCubeForm p s f (fun _ => refreshLaw p q χ)).re ≤
      ∑ m : Fin s → Fin n → Bool, (∏ ℓ, ∏ r, bern q (m ℓ r)) * faceVal p s f (interSet χ m) := by
  classical
  have hmix := localCubeForm_mixture p s f (fun m : Fin n → Bool => ∏ r, bern q (m r))
    (fun _ m => unifSub p (maskSet χ m))
  change (localCubeForm p s f (fun ℓ h => ∑ m : Fin n → Bool, (∏ r, bern q (m r)) *
    unifSub p (maskSet χ m) h)).re ≤ _
  rw [hmix, Complex.re_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun ℓ _ => Finset.prod_nonneg fun r _ => bern_nonneg hq0 hq1 _)
  have hsub : ∀ ℓ, interSet χ m ⊆ maskSet χ (m ℓ) := by
    intro ℓ r hr
    simp only [interSet, maskSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hr.2 ℓ⟩
  have h1 := (localCubeForm_unifSub_le p s hs f (interSet χ m) (fun ℓ => maskSet χ (m ℓ)) hsub).2.2
  rw [localCubeForm_unifSub_gowersNorm p _ s hs f, Complex.ofReal_re] at h1
  exact h1

/-- Per-coordinate retention space: mask bit and the `s` direction-mask bits. -/
abbrev Coord2 (s : ℕ) : Type := Bool × (Fin s → Bool)

/-- Regrouping the retention space by variable. -/
def coord2Equiv (n s : ℕ) : (Fin n → Coord2 s) ≃ (Fin n → Bool) × (Fin s → Fin n → Bool) where
  toFun t := (fun r => (t r).1, fun ℓ r => (t r).2 ℓ)
  invFun q := fun r => (q.1 r, fun ℓ => q.2 ℓ r)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Step 7.** The retention law: the common face is a `Bern(τ q^s)` mask. -/
theorem retention (n s : ℕ) (τ q : ℝ) (G : Finset (Fin n) → ℝ) :
    ∑ χ : Fin n → Bool, ∑ m : Fin s → Fin n → Bool,
        ((∏ r, bern τ (χ r)) * ∏ ℓ, ∏ r, bern q (m ℓ r)) * G (interSet χ m) =
      bernoulliMaskExpect n (τ * q ^ s) G := by
  classical
  have hP := sum_pi_pushforward (R := ℝ) (ι := Fin n) (T := Coord2 s) (A := Bool)
    (fun _ t => bern τ t.1 * ∏ ℓ, bern q (t.2 ℓ))
    (fun _ t => decide (t.1 = true ∧ ∀ ℓ, t.2 ℓ = true))
    (fun a => G (Finset.univ.filter fun r => a r = true))
  have hfilt : (Finset.univ.filter fun t : Coord2 s =>
      decide (t.1 = true ∧ ∀ ℓ, t.2 ℓ = true) = true) = {(true, fun _ => true)} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, funext h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ℓ => congrFun h2 ℓ⟩
  have hvt : ∑ u ∈ Finset.univ.filter (fun t : Coord2 s =>
      decide (t.1 = true ∧ ∀ ℓ, t.2 ℓ = true) = true), (bern τ u.1 * ∏ ℓ, bern q (u.2 ℓ)) =
      τ * q ^ s := by
    rw [hfilt, Finset.sum_singleton]
    simp [bern]
  have htot : ∑ u : Coord2 s, (bern τ u.1 * ∏ ℓ, bern q (u.2 ℓ)) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [sum_pi_prod_eq (fun _ (b : Bool) => bern q b)]
    simp [bern]
  have hvf : ∑ u ∈ Finset.univ.filter (fun t : Coord2 s =>
      decide (t.1 = true ∧ ∀ ℓ, t.2 ℓ = true) = false), (bern τ u.1 * ∏ ℓ, bern q (u.2 ℓ)) =
      1 - τ * q ^ s := by
    rw [← hvt, ← htot]
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Coord2 s))
      (fun t : Coord2 s => decide (t.1 = true ∧ ∀ ℓ, t.2 ℓ = true) = true)
      (fun u => bern τ u.1 * ∏ ℓ, bern q (u.2 ℓ))
    simp only [Bool.not_eq_true] at this
    linarith
  have hv : ∀ b : Bool, ∑ u ∈ Finset.univ.filter (fun t : Coord2 s =>
      decide (t.1 = true ∧ ∀ ℓ, t.2 ℓ = true) = b), (bern τ u.1 * ∏ ℓ, bern q (u.2 ℓ)) =
      bern (τ * q ^ s) b := by
    intro b
    cases b
    · rw [hvf]; simp [bern]
    · rw [hvt]; simp [bern]
  simp only [hv] at hP
  rw [sum_bool_pi_eq_bernoulliMaskExpect n (bern (τ * q ^ s))
    (fun S => G S)] at hP
  have e1 : bern (τ * q ^ s) true = τ * q ^ s := by simp [bern]
  have e2 : bern (τ * q ^ s) false = 1 - τ * q ^ s := by simp [bern]
  simp only [e1, e2] at hP
  unfold bernoulliMaskExpect
  rw [← hP, ← (coord2Equiv n s).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun m _ => ?_
  have hw : (∏ r, (bern τ ((coord2Equiv n s).symm (χ, m) r).1 *
      ∏ ℓ, bern q (((coord2Equiv n s).symm (χ, m) r).2 ℓ))) =
      (∏ r, bern τ (χ r)) * ∏ ℓ, ∏ r, bern q (m ℓ r) := by
    simp only [coord2Equiv, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
    rw [Finset.prod_comm]
  have hg : (Finset.univ.filter fun r => decide (((coord2Equiv n s).symm (χ, m) r).1 = true ∧
      ∀ ℓ, ((coord2Equiv n s).symm (χ, m) r).2 ℓ = true) = true) = interSet χ m := by
    ext r
    simp only [interSet, coord2Equiv, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact decide_eq_true_iff
  rw [hw]
  simp only [hg]

end LocalCubeThm
end RestrictedAP
