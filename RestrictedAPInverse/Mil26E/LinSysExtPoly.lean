module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polynomial bounds in `r + s + log c⁻¹`
Bookkeeping for the codimension bounds `(r + s + log c⁻¹)^{O(1)}` of [Mil26] §3 (arXiv:2609.33733v2/multihom2.tex L1036,
L1061, L1102-L1119): `PBd f` says that `0 ≤ f r s c ≤ C (r + s + log c⁻¹)^D` for all `r ≥ 1`, `0 < c ≤ 1`, with
constants `C, D ≥ 1`. The class of such `f` is closed under sums, products, real powers and domination.
-/

@[expose] public noncomputable section

namespace RestrictedAPInverse.Mil26E

/-- `0 ≤ f r s c ≤ C (r + s + log c⁻¹)^D` for `r ≥ 1`, `0 < c ≤ 1`. -/
def PBd (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ (r s : ℕ) (c : ℝ), 1 ≤ r → 0 < c → c ≤ 1 →
    0 ≤ f r s c ∧ f r s c ≤ C * ((r : ℝ) + s + Real.log c⁻¹) ^ D

lemma pbd_base {r s : ℕ} {c : ℝ} (hr : 1 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ Real.log c⁻¹ ∧ (1 : ℝ) ≤ (r : ℝ) + s + Real.log c⁻¹ := by
  have hL0 : 0 ≤ Real.log c⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hc]; exact hc1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  exact ⟨hL0, by linarith⟩

lemma PBd.const (K : ℝ) (hK : 0 ≤ K) : PBd fun _ _ _ => K := by
  refine ⟨max K 1, 1, le_max_right _ _, le_rfl, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨-, hT⟩ := pbd_base (s := s) hr hc hc1
  refine ⟨hK, ?_⟩
  rw [Real.rpow_one]
  calc K ≤ max K 1 * 1 := by rw [mul_one]; exact le_max_left _ _
    _ ≤ max K 1 * ((r : ℝ) + s + Real.log c⁻¹) :=
        mul_le_mul_of_nonneg_left hT (le_trans zero_le_one (le_max_right _ _))

lemma PBd.rr : PBd fun r _ _ => (r : ℝ) := by
  refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨hL, -⟩ := pbd_base (s := s) hr hc hc1
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [Real.rpow_one]
  linarith

lemma PBd.ss : PBd fun _ s _ => (s : ℝ) := by
  refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨hL, -⟩ := pbd_base (s := s) hr hc hc1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [Real.rpow_one]
  linarith

lemma PBd.logc : PBd fun _ _ c => Real.log c⁻¹ := by
  refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨hL, -⟩ := pbd_base (s := s) hr hc hc1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  refine ⟨hL, ?_⟩
  rw [Real.rpow_one]
  linarith

lemma PBd.add {f g : ℕ → ℕ → ℝ → ℝ} (hf : PBd f) (hg : PBd g) : PBd fun r s c => f r s c + g r s c := by
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, hC₂, hD₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, D₁ + D₂, by linarith, by linarith, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨-, hT⟩ := pbd_base (s := s) hr hc hc1
  obtain ⟨hf0, hf1⟩ := h₁ r s c hr hc hc1
  obtain ⟨hg0, hg1⟩ := h₂ r s c hr hc hc1
  refine ⟨by linarith, ?_⟩
  have e1 : ((r : ℝ) + s + Real.log c⁻¹) ^ D₁ ≤ ((r : ℝ) + s + Real.log c⁻¹) ^ (D₁ + D₂) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have e2 : ((r : ℝ) + s + Real.log c⁻¹) ^ D₂ ≤ ((r : ℝ) + s + Real.log c⁻¹) ^ (D₁ + D₂) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have e3 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ C₁)
  have e4 := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ C₂)
  rw [add_mul]
  linarith

lemma PBd.mul {f g : ℕ → ℕ → ℝ → ℝ} (hf : PBd f) (hg : PBd g) : PBd fun r s c => f r s c * g r s c := by
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, hC₂, hD₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, D₁ + D₂, by nlinarith, by linarith, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨-, hT⟩ := pbd_base (s := s) hr hc hc1
  obtain ⟨hf0, hf1⟩ := h₁ r s c hr hc hc1
  obtain ⟨hg0, hg1⟩ := h₂ r s c hr hc hc1
  refine ⟨mul_nonneg hf0 hg0, ?_⟩
  have hT0 : (0 : ℝ) < (r : ℝ) + s + Real.log c⁻¹ := by linarith
  rw [Real.rpow_add hT0]
  calc f r s c * g r s c ≤ (C₁ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₁) *
        (C₂ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₂) := mul_le_mul hf1 hg1 hg0 (le_trans hf0 hf1)
    _ = _ := by ring

lemma PBd.rpow {f : ℕ → ℕ → ℝ → ℝ} (hf : PBd f) (e : ℝ) (he : 0 ≤ e) : PBd fun r s c => f r s c ^ e := by
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := hf
  refine ⟨C₁ ^ e, max (D₁ * e) 1, Real.one_le_rpow hC₁ he, le_max_right _ _, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨-, hT⟩ := pbd_base (s := s) hr hc hc1
  obtain ⟨hf0, hf1⟩ := h₁ r s c hr hc hc1
  have hT0 : (0 : ℝ) ≤ (r : ℝ) + s + Real.log c⁻¹ := by linarith
  refine ⟨Real.rpow_nonneg hf0 _, ?_⟩
  calc f r s c ^ e ≤ (C₁ * ((r : ℝ) + s + Real.log c⁻¹) ^ D₁) ^ e := Real.rpow_le_rpow hf0 hf1 he
    _ = C₁ ^ e * ((r : ℝ) + s + Real.log c⁻¹) ^ (D₁ * e) := by
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hT0 _), ← Real.rpow_mul hT0]
    _ ≤ C₁ ^ e * ((r : ℝ) + s + Real.log c⁻¹) ^ (max (D₁ * e) 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _))
          (Real.rpow_nonneg (by linarith) _)

lemma PBd.mono {f g : ℕ → ℕ → ℝ → ℝ} (hf : PBd f)
    (h : ∀ (r s : ℕ) (c : ℝ), 1 ≤ r → 0 < c → c ≤ 1 → 0 ≤ g r s c ∧ g r s c ≤ f r s c) : PBd g := by
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := hf
  refine ⟨C₁, D₁, hC₁, hD₁, ?_⟩
  intro r s c hr hc hc1
  obtain ⟨hg0, hg1⟩ := h r s c hr hc hc1
  exact ⟨hg0, hg1.trans (h₁ r s c hr hc hc1).2⟩

lemma PBd.const_mul {f : ℕ → ℕ → ℝ → ℝ} (K : ℝ) (hK : 0 ≤ K) (hf : PBd f) :
    PBd fun r s c => K * f r s c :=
  (PBd.const K hK).mul hf

/-- `C (f)^D` for nonnegative constants. -/
lemma PBd.cpow {f : ℕ → ℕ → ℝ → ℝ} (hf : PBd f) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    PBd fun r s c => C * f r s c ^ D :=
  (hf.rpow D hD).const_mul C hC

end RestrictedAPInverse.Mil26E
