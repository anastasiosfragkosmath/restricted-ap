module

public import RestrictedAPInverse.Rank.DownsetInd
public import RestrictedAPInverse.Rank.Induction
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# `Strong ⇒ Inner`

`Strong ⇒ Inner` ([LukaRank] L566-L568, "The theorem follows by applying the proposition for
`𝓕 = {∅}`").

**Index relation.** `StrongInv j` is `Strong(j+1)`; `InnerInv k` is `Inner(k+1)`, a statement about multiaffine maps on
`G_{[k+1]}` (`k + 1` variables). The proof applies Strong to `G_{I_0} × H` with `I_0 ⊆ [k+1]`, i.e. to at most
`k + 2` variables, so it needs `Strong(m+1)` for `m = |I_0| ≤ k + 1`, i.e. `StrongInv m` for all `m ≤ k + 1`
(in the source's indexing: Strong(j) for `1 ≤ j ≤ k + 2` gives Inner(k + 1), matching "Strong(K) implies Inner(K-1)"
at `K = k + 2`).
Hence `innerInv_of_strong (k) (h : ∀ j ≤ k + 1, StrongInv j) : InnerInv k`.

The exponent: the statement of `InnerInv` has a real exponent, and `0 ≤ s` must hold also for `ε ≥ 1` (when `log_p(p/ε)`
may be non-positive); the proof uses the even exponent `2D` and treats `ε > 1` with `s = 0`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

/-- **`Strong ⇒ Inner`** ([LukaRank] L566-L568): `Strong(j)` for all `j ≤ k + 1` (Lean indices) implies
`Inner(k)`. The constants are the explicit ones of `prop_downset_columns` for `𝓕 = {∅}`, with `D` replaced by `2D`. -/
theorem innerInv_of_strong (k : ℕ) (h : ∀ j ≤ k + 1, StrongInv j) : InnerInv k := by
  obtain ⟨Cs, Ds0, hCs, hDs0, hS0⟩ := strongInv_common (k + 1) h
  have hS : ∀ j ≤ Fintype.card (Fin (k + 1)), StrongWith j Cs ((⌈Ds0⌉₊ : ℕ) : ℝ) := fun j hj =>
    (hS0 j (by simpa using hj)).mono hCs.le le_rfl (Nat.le_ceil Ds0)
  have hdown : IsDownSet ({∅} : Finset (Finset (Fin (k + 1)))) := by
    intro I hI J hJ
    rw [Finset.mem_singleton] at hI ⊢
    subst hI
    exact Finset.subset_empty.1 hJ
  obtain ⟨C, D, hC, hD, hclaim⟩ := prop_downset_columns hCs hS hdown (Finset.singleton_nonempty _)
  refine ⟨C, ((2 * D : ℕ) : ℝ), hC, by exact_mod_cast (by omega : 0 < 2 * D), ?_⟩
  intro p _ G _ _ _ H _ _ _ ε hε r B hB
  rw [Real.rpow_natCast]
  by_cases hε1 : ε ≤ 1
  swap
  · -- `ε > 1`: take `s = 0`
    refine ⟨0, ?_, fun _ i => i.elim0, fun e x a b c => Subsingleton.elim _ _, fun lam => ?_⟩
    · simp only [Nat.cast_zero]
      exact mul_nonneg hC.le (Even.pow_nonneg (even_two_mul D) _)
    · refine ⟨∅, fun x hx => by simp at hx, ?_⟩
      have h1 : ((Finset.univ.filter fun x : (∀ i, G i) => x ∈ {x | ∑ j, lam j • B j x = 0} ∧
          (fun i : Fin 0 => i.elim0 : Fin 0 → ZMod p) ∉ (∅ : Finset (Fin 0 → ZMod p))).card : ℝ) ≤
          Fintype.card (∀ i, G i) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ.le)
      refine h1.trans ?_
      have : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
      nlinarith
  · have hL := one_le_logb_div (p := p) hε hε1
    have : Module.Finite (ZMod p) H := Module.Finite.of_finite
    let d := Module.finrank (ZMod p) H
    let e : H ≃ₗ[ZMod p] (Fin d → ZMod p) := (Module.finBasis (ZMod p) H).equivFun
    let B' : Fin r → (∀ i, G i) → Fin d → ZMod p := fun j x => e (B j x)
    have hB' : ∀ j, IsMultiaffine (B' j) := by
      intro j c x a b c'
      show e (B j (Function.update x c (a + b - c'))) = e (B j (Function.update x c a)) +
        e (B j (Function.update x c b)) - e (B j (Function.update x c c'))
      rw [hB j c x a b c', map_sub, map_add]
    obtain ⟨σ, τ, _, _, hσ, hτ, β, Γ, hβ, hΓ, hlam⟩ := hclaim p G d ε hε hε1 r B' hB'
    let eqv : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    let φ : (σ → ZMod p) → (Fin (Fintype.card σ) → ZMod p) := fun v i => v (eqv.symm i)
    have hφ : Function.Injective φ := by
      intro v w hvw
      funext a
      have := congrFun hvw (eqv a)
      simpa [φ] using this
    refine ⟨Fintype.card σ, ?_, fun x i => β x (eqv.symm i), ?_, fun lam => ?_⟩
    · rcases Nat.eq_zero_or_pos r with hr | hr
      · have hX0 : (r : ℝ) * Real.logb p (p / ε) = 0 := by simp [hr]
        rw [hX0] at hσ ⊢
        rw [zero_pow (by omega)] at hσ
        rw [zero_pow (by omega)]
        simpa using hσ
      · have hX1 : 1 ≤ (r : ℝ) * Real.logb p (p / ε) := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr
          nlinarith
        refine hσ.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
        exact pow_le_pow_right₀ hX1 (by omega)
    · exact isMultiaffine_of_components fun i => isMultiaffine_component hβ _
    · obtain ⟨T, μ, hTμ, hcard⟩ := hlam lam
      have hconst : ∀ t x, Γ t x = Γ t 0 := by
        intro t x
        obtain ⟨b, hbF, hbs⟩ := hΓ t
        rw [hbs x, hbs 0]
        simp only [Finset.sum_singleton]
        funext c
        exact (hbF ∅ (Finset.mem_singleton_self _) c).1 x 0 (by simp)
      let Lset : Finset (σ → ZMod p) := T.filter fun v => ∑ t, μ v t • Γ t 0 = 0
      have hZ : ∀ x : (∀ i, G i), (∑ j, lam j • B j x = 0) ↔ (∑ j, lam j • B' j x = 0) := by
        intro x
        have : ∑ j, lam j • B' j x = e (∑ j, lam j • B j x) := by
          simp [B', map_sum, map_smul]
        rw [this, LinearEquiv.map_eq_zero_iff]
      refine ⟨Lset.image φ, fun x hx => ?_, ?_⟩
      · obtain ⟨v, hv, hvx⟩ := Finset.mem_image.1 hx
        have hvx' : v = β x := hφ (by funext i; exact (congrFun hvx i).symm ▸ rfl)
        subst hvx'
        obtain ⟨hvT, hv0⟩ := Finset.mem_filter.1 hv
        show ∑ j, lam j • B j x = 0
        rw [hZ x, hTμ _ hvT x rfl]
        simp only [hconst _ x]
        exact hv0
      · have hsub : (Finset.univ.filter fun x : (∀ i, G i) => x ∈ {x | ∑ j, lam j • B j x = 0} ∧
            (fun i => β x (eqv.symm i)) ∉ Lset.image φ) ⊆
            Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B' j x = 0) ∧ β x ∉ T := by
          intro x hx
          obtain ⟨hxZ, hxL⟩ := (Finset.mem_filter.1 hx).2
          have hxZ' : ∑ j, lam j • B' j x = 0 := (hZ x).1 hxZ
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hxZ', fun hvT => hxL ?_⟩
          refine Finset.mem_image.2 ⟨β x, Finset.mem_filter.2 ⟨hvT, ?_⟩, rfl⟩
          have := (hTμ _ hvT x rfl).1 hxZ'
          simpa only [hconst _ x] using this
        have hF1 : ((({∅} : Finset (Finset (Fin (k + 1)))).card : ℕ) : ℝ) = 1 := by simp
        have hN : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
        calc _ ≤ ((Finset.univ.filter fun x : (∀ i, G i) => (∑ j, lam j • B' j x = 0) ∧ β x ∉ T).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ (((2 : ℝ) ^ Fintype.card (Fin (k + 1)) - 1) / 2 ^ Fintype.card (Fin (k + 1))) * ε *
                Fintype.card (∀ i, G i) := by
              rw [← hF1]; exact hcard
          _ ≤ ε * Fintype.card (∀ i, G i) := by
              have h2 : (0 : ℝ) < 2 ^ Fintype.card (Fin (k + 1)) := by positivity
              have h3 : ((2 : ℝ) ^ Fintype.card (Fin (k + 1)) - 1) / 2 ^ Fintype.card (Fin (k + 1)) ≤ 1 := by
                rw [div_le_one h2]; linarith
              have h4 : 0 ≤ ε * (Fintype.card (∀ i, G i) : ℝ) := mul_nonneg hε.le hN
              calc _ = (((2 : ℝ) ^ Fintype.card (Fin (k + 1)) - 1) / 2 ^ Fintype.card (Fin (k + 1))) *
                    (ε * Fintype.card (∀ i, G i)) := by ring
                _ ≤ 1 * (ε * Fintype.card (∀ i, G i)) := mul_le_mul_of_nonneg_right h3 h4
                _ = _ := one_mul _

end RestrictedAPInverse.Rank
