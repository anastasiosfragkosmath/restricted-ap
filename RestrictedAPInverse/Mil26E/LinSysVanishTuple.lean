module

public import RestrictedAPInverse.Mil26E.LinSysVanishMain

/-!
# [Mil26] §3: the `ℓ`-tuple form of `lin-sys-vanishing`

Step `tuple-form` of `lin-sys-vanishing` (arXiv:2609.33733v2/multihom2.tex L996-L997): the theorem applied to the system
`(Ṽ_{a_{[ℓ]}})` indexed by `G_0^ℓ`, `α̃_{i,j}(a_{[ℓ]}, x) = α_i(a_j, x)`, of codimension `ℓ r`.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Mil26E

open Finset RestrictedAPInverse.Extension RestrictedAPInverse.Rank

section Tuple

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] {A : Type} [AddCommGroup A] {r : ℕ}

/-- The system on `G_0^ℓ` with `α̃_{(j, i)}(a_{[ℓ]}, x) = α_i(a_j, x)`. -/
def LinSys.tuple (α : LinSys p A G r) (ℓ : ℕ) : LinSys p (Fin ℓ → A) G (ℓ * r) where
  supp k := α.supp (finProdFinEquiv.symm k).2
  comp k a x := α.comp (finProdFinEquiv.symm k).2 (a (finProdFinEquiv.symm k).1) x
  supp_nonempty k := α.supp_nonempty _
  isFormOn k a := α.isFormOn _ _
  additive k x a b := α.additive _ x _ _

lemma LinSys.mem_tuple_zeroSet (α : LinSys p A G r) (ℓ : ℕ) (τ : Fin ℓ → A) (x : ∀ i, G i) :
    x ∈ (α.tuple ℓ).zeroSet τ ↔ ∀ j, x ∈ α.zeroSet (τ j) := by
  constructor
  · intro h j i
    have := h (finProdFinEquiv (j, i))
    simp only [LinSys.tuple, Equiv.symm_apply_apply] at this
    exact this
  · intro h k
    exact h _ _

end Tuple

open Classical in
/-- **`lin-sys-vanishing` (`tuple-form`)** ([Mil26] L996-L997): if `φ = 0` on `W ∩ V_{τ_1} ∩ ⋯ ∩ V_{τ_ℓ}` for at least
`c|G_0|^ℓ` tuples `τ`, then `φ = 0` on `W ∩ Z`, where `Z` has codimension `≤ C (r + s + log c⁻¹)^D`
(`C, D` depending on `p`, `k = |ι|` and `ℓ ≥ 1`) and depends only on the system, `ℓ`, `s`, `c`. -/
theorem lin_sys_vanishing_tuple (ι : Type) [DecidableEq ι] [Fintype ι] (p : ℕ) [Fact p.Prime] (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
      (A : Type) [AddCommGroup A] [Module (ZMod p) A] [Fintype A] (r : ℕ) (α : LinSys p A G r) (s : ℕ)
      (c : ℝ), 0 < c → c ≤ 1 →
      ∃ (t : ℕ) (Z : MixedLinearMap p G t), Z.IsHomogeneous ∧
        (t : ℝ) ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D ∧
        ∀ (W : MixedLinearMap p G s), W.IsHomogeneous → ∀ (H : Type) [AddCommGroup H] [Module (ZMod p) H]
          (φ : (∀ i, G i) → H), IsMultilinearOn W.zeroSet φ →
          c * (Fintype.card A : ℝ) ^ ℓ ≤
            ((Finset.univ.filter fun τ : Fin ℓ → A =>
              ∀ x ∈ W.zeroSet, (∀ j, x ∈ α.zeroSet (τ j)) → φ x = 0).card : ℝ) →
          ∀ x ∈ W.zeroSet, x ∈ Z.zeroSet → φ x = 0 := by
  obtain ⟨C₀, D₀, hC₀, hD₀, h⟩ := lin_sys_vanishing ι p
  refine ⟨C₀ * (ℓ : ℝ) ^ D₀, D₀, by positivity, hD₀, ?_⟩
  intro G _ _ _ A _ _ _ r α s c hc hc1
  obtain ⟨t, Z, hZ, ht, hZv⟩ := h G (Fin ℓ → A) (ℓ * r) (α.tuple ℓ) s c hc hc1
  refine ⟨t, Z, hZ, ?_, ?_⟩
  · refine ht.trans ?_
    have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hle : (((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹) ≤ ℓ * ((r : ℝ) + s + Real.log c⁻¹) := by
      push_cast
      nlinarith
    have hnn : (0 : ℝ) ≤ ((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹ := by positivity
    calc C₀ * (((ℓ * r : ℕ) : ℝ) + s + Real.log c⁻¹) ^ D₀ ≤ C₀ * ((ℓ : ℝ) * ((r : ℝ) + s + Real.log c⁻¹)) ^ D₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle hD₀.le) hC₀.le
      _ = C₀ * (ℓ : ℝ) ^ D₀ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₀ := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  · intro W hW H _ _ φ hφ hhyp
    refine hZv W hW H φ hφ ?_
    have hcard : (Fintype.card (Fin ℓ → A) : ℝ) = (Fintype.card A : ℝ) ^ ℓ := by simp
    rw [hcard]
    refine hhyp.trans (le_of_eq ?_)
    congr 2
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    rw [LinSys.mem_tuple_zeroSet]

end RestrictedAPInverse.Mil26E
