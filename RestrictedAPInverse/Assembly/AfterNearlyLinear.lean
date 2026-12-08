module

public import RestrictedAPInverse.Bridge.TffFromPopularity
public import RestrictedAPInverse.Symmetry.Step2
public import RestrictedAPInverse.Phase.Localize
public import RestrictedAPInverse.Phase.NearMax

/-!
# Assembly: from a doubling graph to a quadratic phase

Package F.  From per-point correlation along a doubling graph, (tff) holds with `δ` (bridge), Step 2
gives a self-adjointness subspace `W` with `δ⁴ ≤ |W| / pⁿ`, Step 3 gives `δ ≤ 𝔼_y u³(y+W)`,
localization gives `(|W|/pⁿ) 𝔼_y u³(y+W) ≤ u³`, hence `δ⁵ ≤ u³(𝔽_pⁿ)`, and a quadratic phase follows.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix Pointwise

namespace RestrictedAPInverse.Assembly

open RestrictedAPInverse

variable {p n : ℕ} [Fact p.Prime]

theorem polyBias_three_ge_of_graph (hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (H' : Finset (Fin n → ZMod p)) (hne : H'.Nonempty)
    (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) (c : ℝ) (hc : 0 < c)
    (hcorr : ∀ h ∈ H', c ≤ ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖) {K : ℝ}
    (hK0 : 0 < K)
    (hK : Nat.card (Marton.graphSet H' ξ + Marton.graphSet H' ξ : Set _) ≤
      K * (Marton.graphSet H' ξ).ncard) :
    (c * (((H'.card : ℝ) / (p : ℝ) ^ n) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2)) ^ 5 ≤
      polyBias 3 Finset.univ f := by
  classical
  obtain ⟨M, ξ₀, hT⟩ := Bridge.tff_of_graph_doubling hp f H' hne ξ c hc.le hcorr hK
  set δ := c * (((H'.card : ℝ) / (p : ℝ) ^ n) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2) with hδdef
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : 0 < δ := by
    have : (0 : ℝ) < H'.card := by exact_mod_cast hne.card_pos
    positivity
  obtain ⟨W, hW4, hsa⟩ := Symmetry.exists_selfAdjoint_subspace hp f hf M ξ₀ δ hδ hT
  have h3 := Symmetry.expect_polyBias_coset_ge f hf M ξ₀ δ W hsa hT
  let : Fintype W := Fintype.ofFinite W
  have hloc : ∀ y, (Fintype.card W : ℝ) / (p : ℝ) ^ n *
      polyBias 3 (cosetFinset W y) f ≤ polyBias 3 Finset.univ f :=
    fun y => Phase.polyBias_three_localize W y f
  have hcard : (Nat.card W : ℝ) = Fintype.card W := by rw [Nat.card_eq_fintype_card]
  have hex : (Fintype.card W : ℝ) / (p : ℝ) ^ n * 𝔼 y, polyBias 3 (cosetFinset W y) f
      ≤ polyBias 3 Finset.univ f := by
    rw [Finset.mul_expect]
    calc _ ≤ 𝔼 _y : Fin n → ZMod p, polyBias 3 Finset.univ f :=
          Finset.expect_le_expect fun y _ => hloc y
      _ = _ := by simp
  rw [hcard] at hW4
  calc δ ^ 5 = δ ^ 4 * δ := by ring
    _ ≤ (Fintype.card W : ℝ) / (p : ℝ) ^ n * 𝔼 y, polyBias 3 (cosetFinset W y) f :=
        mul_le_mul hW4 h3 hδ.le (by positivity)
    _ ≤ _ := hex

theorem exists_quadratic_of_graph (hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (H' : Finset (Fin n → ZMod p)) (hne : H'.Nonempty)
    (ξ : (Fin n → ZMod p) → (Fin n → ZMod p)) (c : ℝ) (hc : 0 < c)
    (hcorr : ∀ h ∈ H', c ≤ ‖𝔼 x, f (x + h) * conj (f x) * ep p (-(ξ h ⬝ᵥ x))‖) {K : ℝ}
    (hK0 : 0 < K)
    (hK : Nat.card (Marton.graphSet H' ξ + Marton.graphSet H' ξ : Set _) ≤
      K * (Marton.graphSet H' ξ).ncard) :
    ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 2 ∧
      (c * (((H'.card : ℝ) / (p : ℝ) ^ n) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2)) ^ 5 / 2 ≤
        ‖𝔼 x, f x * ep p (-MvPolynomial.eval x φ)‖ := by
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpos : 0 < c * (((H'.card : ℝ) / (p : ℝ) ^ n) / ((p : ℝ) * K ^ (256 * p ^ 3 + 1)) ^ 2) := by
    have : (0 : ℝ) < H'.card := by exact_mod_cast hne.card_pos
    positivity
  exact Phase.exists_quadratic_of_polyBias_three (pow_pos hpos 5)
    (polyBias_three_ge_of_graph hp f hf H' hne ξ c hc hcorr hK0 hK)

end RestrictedAPInverse.Assembly
