module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation

/-!
# A nontrivial integer embedding of the one-coordinate support

Step 1 of Proposition 8.2: for a prime `p ≥ k ≥ 3` and a nonempty `D ⊆ 𝔽_p` with `|D| < k`
there is `a : Fin k → 𝔽_p → ℤ` with `∑_i a_i (x + i d) = 0` for all `x` and `d ∈ D`, and some
`a_i` nonconstant.  A dimension count over `ℚ` produces a rational solution; then denominators
are cleared.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP.Obstruction

variable (p : ℕ) [Fact p.Prime]

/-- The linear map sending labels `a` to the left sides of the `p |D|` equations. -/
noncomputable def embeddingMap (k : ℕ) (D : Finset (ZMod p)) :
    (Fin k → ZMod p → ℚ) →ₗ[ℚ] (ZMod p × D → ℚ) where
  toFun a := fun xd => ∑ i : Fin k, a i (xd.1 + ((i : ℕ) : ZMod p) * (xd.2 : ZMod p))
  map_add' a b := by
    funext xd
    simp [Finset.sum_add_distrib]
  map_smul' c a := by
    funext xd
    simp [Finset.mul_sum]

variable {p}

/-- The rational version: a solution with some nonconstant `a_i`. -/
lemma exists_rat_embedding (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p) (D : Finset (ZMod p))
    (hD : D.Nonempty) (hDk : D.card < k) :
    ∃ a : Fin k → ZMod p → ℚ,
      (∀ x : ZMod p, ∀ d ∈ D, ∑ i : Fin k, a i (x + ((i : ℕ) : ZMod p) * d) = 0) ∧
        ∃ i : Fin k, ∃ u v : ZMod p, a i u ≠ a i v := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ a ∈ LinearMap.ker (embeddingMap p k D),
      ∀ x : ZMod p, ∀ d ∈ D, ∑ i : Fin k, a i (x + ((i : ℕ) : ZMod p) * d) = 0 := by
    intro a ha x d hd
    have := congrFun (LinearMap.mem_ker.mp ha) (x, ⟨d, hd⟩)
    simpa [embeddingMap] using this
  have hconst : ∀ a ∈ LinearMap.ker (embeddingMap p k D), ∀ i u v, a i u = a i v :=
    fun a ha => hcon a (hmem a ha)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d₀, hd₀⟩ := hD
  -- an injective linear map from the kernel into `Fin m → ℚ`
  let φ : LinearMap.ker (embeddingMap p (m + 1) D) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun a j => (a : Fin (m + 1) → ZMod p → ℚ) j.castSucc 0
      map_add' := fun a b => by funext j; rfl
      map_smul' := fun c a => by funext j; rfl }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h0 : ∀ j : Fin m, (a : Fin (m + 1) → ZMod p → ℚ) j.castSucc 0 = 0 := fun j =>
      congrFun ha j
    have hs := hmem a a.2 0 d₀ hd₀
    rw [Fin.sum_univ_castSucc] at hs
    have hlast : (a : Fin (m + 1) → ZMod p → ℚ) (Fin.last m) 0 = 0 := by
      simp only [zero_add] at hs
      have hsum0 : ∑ j : Fin m, (a : Fin (m + 1) → ZMod p → ℚ) j.castSucc
          ((((j.castSucc : Fin (m + 1)) : ℕ) : ZMod p) * d₀) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hconst a a.2 _ _ 0]; exact h0 j
      rw [hsum0, zero_add, hconst a a.2 (Fin.last m) _ 0] at hs
      exact hs
    apply Subtype.ext
    funext i u
    rw [hconst a a.2 i u 0]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · exact h0 j
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  have h2 := LinearMap.finrank_range_add_finrank_ker (embeddingMap p (m + 1) D)
  have h3 : Module.finrank ℚ (LinearMap.range (embeddingMap p (m + 1) D))
      ≤ p * D.card := by
    have := Submodule.finrank_le (LinearMap.range (embeddingMap p (m + 1) D))
    simpa [Module.finrank_pi_fintype, Module.finrank_pi, ZMod.card] using this
  have h4 : Module.finrank ℚ (Fin (m + 1) → ZMod p → ℚ) = (m + 1) * p := by
    simp [Module.finrank_pi_fintype, Module.finrank_pi, ZMod.card]
  have h5 : Module.finrank ℚ (Fin m → ℚ) = m := by simp
  have h6 : p * D.card + p ≤ (m + 1) * p := by nlinarith
  omega

/-- **Step 1.** A nontrivial integer embedding of the one-coordinate support. -/
theorem exists_int_embedding (k : ℕ) (hk : 3 ≤ k) (hkp : k ≤ p) (D : Finset (ZMod p))
    (hD : D.Nonempty) (hDk : D.card < k) :
    ∃ a : Fin k → ZMod p → ℤ,
      (∀ x : ZMod p, ∀ d ∈ D, ∑ i : Fin k, a i (x + ((i : ℕ) : ZMod p) * d) = 0) ∧
        ∃ i : Fin k, ∃ u v : ZMod p, a i u ≠ a i v := by
  obtain ⟨a, ha, i₀, u₀, v₀, huv⟩ := exists_rat_embedding k hk hkp D hD hDk
  set N : ℕ := ∏ i : Fin k, ∏ u : ZMod p, (a i u).den with hN
  have hN0 : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun u _ => Rat.den_ne_zero _
    exact_mod_cast this
  have hint : ∀ i u, ∃ z : ℤ, (z : ℚ) = N * a i u := by
    intro i u
    have hdvd : (a i u).den ∣ N :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ u)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ u : ZMod p, (a i u).den) (Finset.mem_univ i))
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(a i u).num * c, ?_⟩
    have := Rat.mul_den_eq_num (a i u)
    rw [hc]
    push_cast
    rw [← this]
    ring
  choose A hA using hint
  refine ⟨A, fun x d hd => ?_, i₀, u₀, v₀, fun h => huv ?_⟩
  · have : ((∑ i : Fin k, A i (x + ((i : ℕ) : ZMod p) * d) : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hA]
      rw [← Finset.mul_sum, ha x d hd, mul_zero]
    exact_mod_cast this
  · have h' : ((A i₀ u₀ : ℤ) : ℚ) = ((A i₀ v₀ : ℤ) : ℚ) := by rw [h]
    rw [hA, hA] at h'
    exact mul_left_cancel₀ hN0 h'

end RestrictedAP.Obstruction
