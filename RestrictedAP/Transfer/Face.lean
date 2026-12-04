module

public import RestrictedAP.Transfer.Defs
public import RestrictedAP.Frozen.HasInverseBound
public import RestrictedAP.Comb.Embedding
public import RestrictedAP.Fourier.Basic
import Mathlib.Algebra.BigOperators.Expect

/-!
# Proposition 5.1, Steps 3-4 on a single face

Lines 1496-1551, restricted to one retained face `𝔽_p^m`. For a real function `r` on `𝔽_p^m`
(`m ≥ m₀`, `m ≥ 1`) and a partition of `𝔽_p^m` into constant cells (partition hypothesis, applied to
the witness polynomial supplied by the inverse bound when the face is good), we produce the
size-weighted positive and negative parts `e₁, e₂ ≥ 0` of the cell means:

* `e₁ - e₂ = 𝔼 r` (the cells partition the face exactly),
* `e₁ + e₂ ≥ I(t)` on a good face (the polynomial is constant on cells),
* if `e₁ ≥ Δ > 0` then some cell of dimension `≥ c₀ m^κ` has mean of `r` at least `Δ`.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

variable {p : ℕ} [Fact p.Prime]

/-- A partition of `𝔽_p^m` into the images of affine combinatorial embeddings decomposes sums. -/
theorem sum_eq_sum_partition {m : ℕ} {ι : Type} [Fintype ι] {dim : ι → ℕ}
    {a : ι → Fin m → ZMod p} {v : ∀ c, Fin (dim c) → Fin m → ZMod p}
    (hcomb : ∀ c, IsCombDirections (v c))
    (hpart : ∀ x : Fin m → ZMod p, ∃! c, x ∈ Set.range (affineCombMap (a c) (v c)))
    {M : Type*} [AddCommMonoid M] (F : (Fin m → ZMod p) → M) :
    ∑ y, F y = ∑ c, ∑ u : Fin (dim c) → ZMod p, F (affineCombMap (a c) (v c) u) := by
  classical
  choose cls hcls using fun x => (hpart x).exists
  have hmem : ∀ y c, cls y = c ↔ y ∈ Set.range (affineCombMap (a c) (v c)) := by
    intro y c
    constructor
    · rintro rfl; exact hcls y
    · intro hy; exact (hpart y).unique (hcls y) hy
  rw [← Finset.sum_fiberwise Finset.univ cls F]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hset : (Finset.univ.filter fun y => cls y = c) =
      Finset.univ.image (affineCombMap (a c) (v c)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hmem]
    simp [Set.mem_range]
  rw [hset, Finset.sum_image]
  intro u _ u' _ h
  exact (hcomb c).affineCombMap_injective (a c) h

theorem exists_poly_of_inverseBound {k : ℕ} {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I)
    {m : ℕ} (hm1 : 1 ≤ m) (r : (Fin m → ZMod p) → ℝ) (hr : ∀ y, |r y| ≤ 1) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ P : MvPolynomial (Fin m) (ZMod p), P.totalDegree ≤ k - 2 ∧
      (t < gowersNorm (k - 1) (fun y => ((r y : ℝ) : ℂ)) →
        I t ≤ ‖𝔼 y, ((r y : ℝ) : ℂ) * ep p (-MvPolynomial.eval y P)‖) := by
  by_cases h : t < gowersNorm (k - 1) (fun y => ((r y : ℝ) : ℂ))
  · obtain ⟨P, hP, hc⟩ := hI m hm1 (fun y => ((r y : ℝ) : ℂ))
      (fun y => by simpa using hr y) t ht0 ht1 h
    exact ⟨P, by omega, fun _ => hc⟩
  · exact ⟨0, by simp, fun h' => (h h').elim⟩

/-- **Proposition 5.1, Steps 3-4 on one face.** See the module docstring. -/
theorem face_decomposition {k : ℕ} {κ c₀ : ℝ} {m₀ : ℕ} (hpart : PartitionHyp p k κ c₀ m₀)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) {m : ℕ} (hm0 : m₀ ≤ m) (hm1 : 1 ≤ m)
    (r : (Fin m → ZMod p) → ℝ) (hr : ∀ y, |r y| ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ e₁ e₂ : ℝ, 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ e₁ - e₂ = 𝔼 y, r y ∧
      (t < gowersNorm (k - 1) (fun y => ((r y : ℝ) : ℂ)) → I t ≤ e₁ + e₂) ∧
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ e₁ → ∃ (d : ℕ) (a : Fin m → ZMod p) (v : Fin d → Fin m → ZMod p),
        IsCombDirections v ∧ c₀ * (m : ℝ) ^ κ ≤ d ∧
          Δ ≤ 𝔼 u : Fin d → ZMod p, r (affineCombMap a v u) := by
  obtain ⟨P, hPdeg, hPcorr⟩ := exists_poly_of_inverseBound hI hm1 r hr ht0 ht1
  obtain ⟨ι, dim, a, v, hcomb, hpt, hdim, hconst⟩ := hpart m hm0 P hPdeg
  have hfin : Finite ι := by
    refine Finite.of_injective a ?_
    intro c c' h
    have h1 : a c ∈ Set.range (affineCombMap (a c) (v c)) := ⟨0, by simp [affineCombMap]⟩
    have h2 : a c ∈ Set.range (affineCombMap (a c') (v c')) :=
      ⟨0, by simp [affineCombMap, ← h]⟩
    exact (hpt (a c)).unique h1 h2
  have := Fintype.ofFinite ι
  have hPm : (0 : ℝ) < (p : ℝ) ^ m := by
    have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    positivity
  have hcardm : ((Finset.univ : Finset (Fin m → ZMod p)).card : ℝ) = (p : ℝ) ^ m := by
    simp [Finset.card_univ, ZMod.card]
  set T : ι → ℝ := fun c => ∑ u : Fin (dim c) → ZMod p, r (affineCombMap (a c) (v c) u) with hT
  have hsum : ∑ y, r y = ∑ c, T c := sum_eq_sum_partition hcomb hpt (fun y => r y)
  have hone : ∑ c, (p : ℝ) ^ dim c = (p : ℝ) ^ m := by
    have := sum_eq_sum_partition hcomb hpt (fun _ => (1 : ℝ))
    simpa [Finset.card_univ, ZMod.card] using this.symm
  have hmean : 𝔼 y, r y = (∑ c, T c) / (p : ℝ) ^ m := by
    rw [Finset.expect_eq_sum_div_card, hsum, hcardm]
  refine ⟨(∑ c, max (T c) 0) / (p : ℝ) ^ m, (∑ c, max (-T c) 0) / (p : ℝ) ^ m, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun c _ => le_max_right _ _) hPm.le
  · exact div_nonneg (Finset.sum_nonneg fun c _ => le_max_right _ _) hPm.le
  · rw [hmean, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun c _ => max_zero_sub_max_neg_zero_eq_self _
  · intro hgood
    refine (hPcorr hgood).trans ?_
    have hc : ∀ c, ∑ u : Fin (dim c) → ZMod p, ((r (affineCombMap (a c) (v c) u) : ℝ) : ℂ) *
        ep p (-MvPolynomial.eval (affineCombMap (a c) (v c) u) P) =
        ep p (-MvPolynomial.eval (affineCombMap (a c) (v c) 0) P) * (T c : ℂ) := by
      intro c
      simp only [hT, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hconst c u 0]; ring
    have hcsum := sum_eq_sum_partition hcomb hpt
      (fun y => ((r y : ℝ) : ℂ) * ep p (-MvPolynomial.eval y P))
    simp only [hc] at hcsum
    have hexp : 𝔼 y, ((r y : ℝ) : ℂ) * ep p (-MvPolynomial.eval y P) =
        (∑ c, ep p (-MvPolynomial.eval (affineCombMap (a c) (v c) 0) P) * (T c : ℂ)) /
          ((p : ℝ) ^ m : ℝ) := by
      rw [Finset.expect_eq_sum_div_card, hcsum]
      simp only [Complex.ofReal_pow, Complex.ofReal_natCast, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      push_cast; rfl
    rw [hexp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPm, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hPm.le
    calc ‖∑ c, ep p (-MvPolynomial.eval (affineCombMap (a c) (v c) 0) P) * (T c : ℂ)‖
        ≤ ∑ c, ‖ep p (-MvPolynomial.eval (affineCombMap (a c) (v c) 0) P) * (T c : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ c, |T c| := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [norm_mul, norm_ep, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ c, max (T c) 0 + ∑ c, max (-T c) 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => (max_zero_add_max_neg_zero_eq_abs_self _).symm
  · intro Δ hΔ hle
    obtain ⟨c₁, -⟩ := (hpt 0).exists
    by_contra hcon
    push Not at hcon
    have hY : ∀ c, T c < Δ * (p : ℝ) ^ dim c := by
      intro c
      have hp : (0 : ℝ) < (p : ℝ) ^ dim c := by
        have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        positivity
      have h := hcon (dim c) (a c) (v c) (hcomb c) (hdim c)
      rw [Finset.expect_eq_sum_div_card] at h
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        Nat.cast_pow] at h
      exact (div_lt_iff₀ hp).1 h
    have h1 : ∀ c, max (T c) 0 < (p : ℝ) ^ dim c * Δ := by
      intro c
      have hp : (0 : ℝ) < (p : ℝ) ^ dim c := by
        have : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
        positivity
      exact max_lt (by rw [mul_comm]; exact hY c) (by positivity)
    have h2 : ∑ c, max (T c) 0 < ∑ c, (p : ℝ) ^ dim c * Δ :=
      Finset.sum_lt_sum_of_nonempty ⟨c₁, Finset.mem_univ _⟩ fun c _ => h1 c
    rw [← Finset.sum_mul, hone] at h2
    have h3 : (∑ c, max (T c) 0) / (p : ℝ) ^ m < Δ := by
      rw [div_lt_iff₀ hPm]; linarith
    linarith

end RestrictedAP
