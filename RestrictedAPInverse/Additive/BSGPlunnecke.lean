module

public import RestrictedAPInverse.Additive.AddQuad
public import AddCombi.BSG
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Bridges to the Balog-Szemerédi-Gowers and Plünnecke-Ruzsa theorems

* `Additive.bsg_of_quadruples`: [GT] Theorem 5.2 (`GT.bsg`), derived from the energy form of AddCombi's
  Balog-Szemerédi-Gowers theorem `BSG_self'` (which has the stronger constants `2^{-4}` and `2^{14}`),
  for a finite subset of a finite abelian group.
* `Additive.plunnecke_nsmul_sub_nsmul`: [GT] Theorem 5.3 (`GT.plun`), from Mathlib's
  Plünnecke-Ruzsa inequality, for all `k, l` (not only `k, l ≥ 1`).
-/

@[expose] public section

open Finset
open scoped Pointwise BigOperators

namespace RestrictedAPInverse.Additive

section bsg

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
lemma cast_dens_eq (s : Finset G) : ((s.dens : ℚ≥0) : ℝ) = #s / Fintype.card G := by
  simp [Finset.dens]

/-- The number of additive quadruples of `A` is `N³` times its (normalised) additive energy. -/
lemma quadrupleCount_eq_energy (A : Finset G) :
    (quadrupleCount A : ℝ) = ((A.addEnergy' A : ℚ≥0) : ℝ) * (Fintype.card G : ℝ) ^ 3 := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : quadrupleCount A =
      #(((A ×ˢ A) ×ˢ A ×ˢ A).filter fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2) := by
    unfold quadrupleCount
    refine Finset.card_nbij' (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
      (fun t => (t.1.1, t.1.2, t.2.1, t.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ ht
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at ht ⊢
      tauto
    · rintro ⟨⟨a, b⟩, c, d⟩ ht
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at ht ⊢
      tauto
    · rintro ⟨a, b, c, d⟩ -; rfl
    · rintro ⟨⟨a, b⟩, c, d⟩ -; rfl
  rw [Finset.addEnergy'_eq_card_filter, ← hcard]
  push_cast
  field_simp

/-- **[GT] Theorem 5.2 (`GT.bsg`), Balog-Szemerédi-Gowers.** If `Γ` is nonempty with at least
`|Γ|³ / K` additive quadruples, `K > 0`, then there is `Γ' ⊆ Γ` with `|Γ'| ≥ 2^{-6} K^{-1} |Γ|` and
`|Γ' - Γ'| ≤ 2^{42} K^6 |Γ'|`. (Derived from `BSG_self'`, which gives the better constants
`2^{-4}` and `2^{14}`.) -/
theorem bsg_of_quadruples (Γ : Finset G) (hΓ : Γ.Nonempty) {K : ℝ} (hK : 0 < K)
    (hq : (#Γ : ℝ) ^ 3 / K ≤ quadrupleCount Γ) :
    ∃ Γ' ⊆ Γ, (#Γ : ℝ) / (2 ^ 6 * K) ≤ #Γ' ∧
      (#(Γ' - Γ') : ℝ) ≤ 2 ^ 42 * K ^ 6 * #Γ' := by
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hE : K⁻¹ * ((Γ.dens : ℚ≥0) : ℝ) ^ 3 ≤ ((Γ.addEnergy' Γ : ℚ≥0) : ℝ) := by
    have h1 := quadrupleCount_eq_energy Γ
    rw [cast_dens_eq]
    have h2 : (#Γ : ℝ) ^ 3 / K / (Fintype.card G : ℝ) ^ 3 ≤
        ((Γ.addEnergy' Γ : ℚ≥0) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact h1 ▸ hq
    calc K⁻¹ * ((#Γ : ℝ) / Fintype.card G) ^ 3
        = (#Γ : ℝ) ^ 3 / K / (Fintype.card G : ℝ) ^ 3 := by field_simp
      _ ≤ _ := h2
  obtain ⟨Γ', hsub, h1, h2⟩ := BSG_self' hK.le hΓ hE
  rw [cast_dens_eq, cast_dens_eq, ← mul_div_assoc, div_le_div_iff_of_pos_right hc] at h1
  rw [cast_dens_eq, cast_dens_eq, ← mul_div_assoc, div_le_div_iff_of_pos_right hc] at h2
  refine ⟨Γ', hsub, ?_, ?_⟩
  · calc (#Γ : ℝ) / (2 ^ 6 * K) ≤ ((2 : ℝ) ^ 4)⁻¹ * K⁻¹ * #Γ := by
          rw [div_le_iff₀ (by positivity)]
          have : (0 : ℝ) ≤ #Γ := by positivity
          have hKi : K⁻¹ * K = 1 := inv_mul_cancel₀ hK.ne'
          have : ((2 : ℝ) ^ 4)⁻¹ * K⁻¹ * #Γ * (2 ^ 6 * K) = 4 * #Γ := by
            field_simp
            norm_num
          rw [this]
          linarith
      _ ≤ _ := h1
  · calc (#(Γ' - Γ') : ℝ) ≤ 2 ^ 14 * K ^ 6 * #Γ' := h2
      _ ≤ 2 ^ 42 * K ^ 6 * #Γ' := by
          have : (0 : ℝ) ≤ K ^ 6 * #Γ' := by positivity
          nlinarith [this]

end bsg

section plun

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **[GT] Theorem 5.3 (`GT.plun`), Plünnecke inequalities.** If `|Γ' - Γ'| ≤ K |Γ'|` then
`|k Γ' - l Γ'| ≤ K^{k+l} |Γ'|` (for all `k, l : ℕ`, in particular `k, l ≥ 1`). -/
theorem plunnecke_nsmul_sub_nsmul (Γ : Finset G) (hΓ : Γ.Nonempty) {K : ℝ}
    (hd : (#(Γ - Γ) : ℝ) ≤ K * #Γ) (k l : ℕ) :
    (#(k • Γ - l • Γ) : ℝ) ≤ K ^ (k + l) * #Γ := by
  have hpos : (0 : ℝ) < #Γ := by exact_mod_cast hΓ.card_pos
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hΓ Γ k l
  have : (#(Γ - Γ) : ℝ) / #Γ ≤ K := (div_le_iff₀ hpos).2 hd
  have h0 : (0 : ℝ) ≤ (#(Γ - Γ) : ℝ) / #Γ := by positivity
  have h' := (NNRat.cast_le (K := ℝ)).2 h
  push_cast at h'
  refine h'.trans ?_
  gcongr

/-- The pure `n`-fold sumset: `|n Γ'| ≤ K^n |Γ'|` when `|Γ' - Γ'| ≤ K |Γ'|`. -/
theorem plunnecke_nsmul (Γ : Finset G) (hΓ : Γ.Nonempty) {K : ℝ}
    (hd : (#(Γ - Γ) : ℝ) ≤ K * #Γ) (n : ℕ) :
    (#(n • Γ) : ℝ) ≤ K ^ n * #Γ := by
  have hpos : (0 : ℝ) < #Γ := by exact_mod_cast hΓ.card_pos
  have h := pluennecke_ruzsa_inequality_nsmul_sub hΓ Γ n
  have : (#(Γ - Γ) : ℝ) / #Γ ≤ K := (div_le_iff₀ hpos).2 hd
  have h0 : (0 : ℝ) ≤ (#(Γ - Γ) : ℝ) / #Γ := by positivity
  have h' := (NNRat.cast_le (K := ℝ)).2 h
  push_cast at h'
  refine h'.trans ?_
  gcongr

/-- `|2Γ'| ≤ |2Γ' - Γ'|`, by translating `2Γ'` by a point of `Γ'`. -/
theorem card_two_nsmul_le_card_two_nsmul_sub (Γ : Finset G) (hΓ : Γ.Nonempty) :
    #(2 • Γ) ≤ #(2 • Γ - Γ) := by
  obtain ⟨z, hz⟩ := hΓ
  have hsub : (2 • Γ).image (fun x => x - z) ⊆ 2 • Γ - Γ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.sub_mem_sub hx hz
  calc #(2 • Γ) = #((2 • Γ).image (fun x => x - z)) :=
        (Finset.card_image_of_injective _ (sub_left_injective)).symm
    _ ≤ _ := Finset.card_le_card hsub

end plun

end RestrictedAPInverse.Additive
