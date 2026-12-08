module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import RestrictedAPInverse.Frozen.Definitions
import RestrictedAPInverse.Additive.AddQuad2
import RestrictedAPInverse.Assembly.AfterNearlyLinear
import RestrictedAPInverse.Assembly.Constants

/-!
# Proof of `RestrictedAPInverse.u3_inverse_odd`

The proof of the frozen statement `RestrictedAPInverse.Frozen.U3InverseOdd` is the theorem
`RestrictedAPInverse.Proof.u3_inverse_odd` of this module. Chain: `nearly_linear_of_U3` gives a
doubling graph with correlation `η⁴/2`; `exists_quadratic_of_graph` gives the quadratic phase;
`const_bound` turns the resulting loss into `c η^{C p³}`.
-/

@[expose] public noncomputable section

open scoped BigOperators Pointwise

namespace RestrictedAPInverse.Proof

open RestrictedAPInverse

theorem u3_inverse_odd :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → η ≤ gowersNorm 3 f →
            ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 2 ∧
              c * η ^ (C * (p : ℝ) ^ 3) ≤ ‖𝔼 x, f x * ep p (-MvPolynomial.eval x φ)‖ := by
  refine ⟨1 / 2, 3000000, by norm_num, by norm_num, ?_⟩
  intro p _ hp n f hf η hη0 hη hU
  obtain ⟨H', ξ, hcard, -, hdbl, -, hcorr⟩ :=
    Additive.nearly_linear_of_U3 p f hf hη0 hU
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hgcard : (Additive.graph H' ξ).card = H'.card := by
    unfold Additive.graph
    exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  have hFc : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    simp [ZMod.card]
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hd : η ^ 64 / 2 ^ 14 ≤ (H'.card : ℝ) / (p : ℝ) ^ n := by
    rw [le_div_iff₀ hpn]
    rw [hgcard, hFc] at hcard
    linarith
  have hne : H'.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < η ^ 64 / 2 ^ 14 := by positivity
    have : (0 : ℝ) < H'.card := by
      have := lt_of_lt_of_le h1 hd
      rw [lt_div_iff₀ hpn] at this
      nlinarith
    exact_mod_cast this
  have hK0 : (0 : ℝ) < (2 ^ 90 * (η ^ 384)⁻¹) ^ 2 := by positivity
  have hK : Nat.card (Marton.graphSet H' ξ + Marton.graphSet H' ξ : Set _) ≤
      (2 ^ 90 * (η ^ 384)⁻¹) ^ 2 * (Marton.graphSet H' ξ).ncard := by
    have hset : Marton.graphSet H' ξ = ↑(Additive.graph H' ξ) := by
      unfold Marton.graphSet Additive.graph
      rw [Finset.coe_image]
    rw [hset, ← Finset.coe_add, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Set.ncard_coe_finset]
    rw [two_nsmul] at hdbl
    exact_mod_cast hdbl
  have hc : 0 < η ^ 4 / 2 := by positivity
  obtain ⟨φ, hφ, hbd⟩ := Assembly.exists_quadratic_of_graph hp f hf H' hne ξ (η ^ 4 / 2) hc
    hcorr hK0 hK
  refine ⟨φ, hφ, le_trans ?_ hbd⟩
  exact Assembly.const_bound p hp3 η _ hη0 hη hd

end RestrictedAPInverse.Proof
