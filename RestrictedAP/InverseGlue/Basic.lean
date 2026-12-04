module

public import RestrictedAP.Frozen.HasInverseBound
public import RestrictedAP.Basic.GowersNorm
import RestrictedAP.Fourier.Basic

/-!
# Basic glue for inverse bounds

Monotonicity of `HasInverseBound` in the bound, the upper bound `I t ≤ t` forced by constant
test functions (the source's observation that every inverse bound may be assumed `≤ t`, lines
1950-2000), and the normalization `t ↦ min (I t) t` giving exactly the premises on `I` of
Proposition 5.1.
-/

public section

open scoped BigOperators ComplexConjugate

namespace RestrictedAP

/-- A smaller function on `(0, 1]` is again an inverse bound. -/
theorem HasInverseBound.mono {p s : ℕ} [NeZero p] {I I' : ℝ → ℝ}
    (hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I' t ≤ I t) (h : HasInverseBound p s I) :
    HasInverseBound p s I' := by
  intro m hm f hf t ht ht1 htf
  obtain ⟨P, hP, hP'⟩ := h m hm f hf t ht ht1 htf
  exact ⟨P, hP, (hle t ⟨ht, ht1⟩).trans hP'⟩

/-- The Gowers norm of a nonnegative constant function is that constant. -/
theorem gowersNorm_const {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] (s : ℕ)
    (c : ℝ) (hc : 0 ≤ c) : gowersNorm s (fun _ : G => (c : ℂ)) = c := by
  have h1 : gowersCubeAvg s (fun _ : G => (c : ℂ)) = ((c ^ (2 ^ s) : ℝ) : ℂ) := by
    unfold gowersCubeAvg
    have hit : ∀ n : ℕ, (starRingEnd ℂ)^[n] (c : ℂ) = c := fun n =>
      Function.iterate_fixed (Complex.conj_ofReal c) n
    simp only [hit, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Finset.expect_const Finset.univ_nonempty]
    push_cast
    rfl
  unfold gowersNorm
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hc _)]
  have : ((1 : ℝ) / 2 ^ s) = (((2 ^ s : ℕ) : ℝ))⁻¹ := by push_cast; simp
  rw [this]
  exact Real.pow_rpow_inv_natCast hc (by positivity)

/-- **Upper bound forced by constants.** For `p` prime and `s ≥ 1`, any inverse bound satisfies
`I t ≤ t` for `0 < t < 1`. -/
theorem HasInverseBound.le_self {p s : ℕ} [Fact p.Prime] (_hs : 1 ≤ s) {I : ℝ → ℝ}
    (h : HasInverseBound p s I) : ∀ t ∈ Set.Ioo (0 : ℝ) 1, I t ≤ t := by
  intro t ht
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  set c' : ℝ := min c 1 with hc'
  have hc't : t < c' := lt_min hc ht.2
  have hc'0 : 0 ≤ c' := ht.1.le.trans hc't.le
  have hc'1 : c' ≤ 1 := min_le_right _ _
  obtain ⟨P, -, hP⟩ := h 1 le_rfl (fun _ => (c' : ℂ))
    (fun u => by simpa [Complex.norm_real, abs_of_nonneg hc'0] using hc'1) t ht.1 ht.2.le
    (by rw [gowersNorm_const s c' hc'0]; exact hc't)
  refine hP.trans ((le_trans (RCLike.norm_expect_le (K := ℂ)) ?_).trans (min_le_left c 1))
  refine le_trans (Finset.expect_le_expect (g := fun _ => c') fun u _ => ?_) ?_
  · rw [norm_mul, Complex.norm_real, norm_ep, mul_one, Real.norm_of_nonneg hc'0]
  · rw [Finset.expect_const Finset.univ_nonempty]

/-- **Normalization** (Proposition 5.1's premises on `I`): for an inverse bound that is
monotone and positive on `(0, 1]`, the function `t ↦ min (I t) t` is again an inverse bound,
monotone and positive on `(0, 1]`, and bounded by `t` there. -/
theorem HasInverseBound.normalize {p s : ℕ} [NeZero p] {I : ℝ → ℝ} (h : HasInverseBound p s I)
    (hmono : MonotoneOn I (Set.Ioc (0 : ℝ) 1)) (hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) :
    HasInverseBound p s (fun t => min (I t) t) ∧
      MonotoneOn (fun t => min (I t) t) (Set.Ioc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < min (I t) t) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, min (I t) t ≤ t) := by
  refine ⟨h.mono fun t _ => min_le_left _ _, ?_, ?_, fun t _ => min_le_right _ _⟩
  · intro a ha b hb hab
    exact min_le_min (hmono ha hb hab) hab
  · intro t ht
    exact lt_min (hpos t ht) ht.1

end RestrictedAP
