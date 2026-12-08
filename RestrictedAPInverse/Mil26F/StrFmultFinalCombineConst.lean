module

public import RestrictedAPInverse.Quasipoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# [Mil26] §8: the constants of `combine-equalities`
The quasipolynomial bookkeeping of combining the equalities in the proof of [Mil26] Theorem 4 (arXiv:2609.33733v2/multihom2.tex L2019-L2021):
the exponents of the density of the combined tuples and of the codimension of the variety of the combined equality are
polynomials in `log(2/c)` of bounded degree, so they are `≤ qpUpper C e c` with `C, e` depending only on `p, k, d` and on the
constants of the upstream steps.

`QU f`: `f c ≤ qpUpper K e c` for all `0 < c ≤ 1`, for some constants `K, e ≥ 0`; closed under sums, multiplication by
nonnegative constants, nonnegative real powers and domination (`QU.add`, `QU.mul_const`, `QU.rpow`, `QU.mono`).
`const_exists`: the bounds used in the assembly.
-/

@[expose] public noncomputable section

open RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

namespace CombineConst

/-- `f` is bounded by a polylogarithmic function of `c`. -/
def QU (f : ℝ → ℝ) : Prop :=
  ∃ K e : ℝ, 0 ≤ K ∧ 0 ≤ e ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → f c ≤ qpUpper K e c

lemma QU.mono {f g : ℝ → ℝ} (hg : QU g) (h : ∀ c : ℝ, 0 < c → c ≤ 1 → f c ≤ g c) : QU f := by
  obtain ⟨K, e, hK, he, hb⟩ := hg
  exact ⟨K, e, hK, he, fun c hc hc1 => (h c hc hc1).trans (hb c hc hc1)⟩

lemma QU.const (a : ℝ) (ha : 0 ≤ a) : QU (fun _ => a) :=
  ⟨a, 0, ha, le_rfl, fun c _ _ => by simp [qpUpper]⟩

lemma QU.base (K A : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) : QU (fun c => qpUpper K A c) :=
  ⟨K, A, hK, hA, fun _ _ _ => le_rfl⟩

lemma QU.add {f g : ℝ → ℝ} (hf : QU f) (hg : QU g) : QU (fun c => f c + g c) := by
  obtain ⟨K₁, e₁, hK₁, he₁, hb₁⟩ := hf
  obtain ⟨K₂, e₂, hK₂, he₂, hb₂⟩ := hg
  refine ⟨K₁ * Real.log 2 ^ (e₁ - max e₁ e₂) + K₂ * Real.log 2 ^ (e₂ - max e₁ e₂), max e₁ e₂,
    by positivity, le_trans he₁ (le_max_left _ _), fun c hc hc1 => ?_⟩
  have h1 := (hb₁ c hc hc1).trans (qpUpper_le_of_exponent_le hK₁ (le_max_left e₁ e₂) hc hc1)
  have h2 := (hb₂ c hc hc1).trans (qpUpper_le_of_exponent_le hK₂ (le_max_right e₁ e₂) hc hc1)
  rw [← qpUpper_add]
  exact add_le_add h1 h2

lemma QU.mul_const {f : ℝ → ℝ} (a : ℝ) (ha : 0 ≤ a) (hf : QU f) : QU (fun c => a * f c) := by
  obtain ⟨K, e, hK, he, hb⟩ := hf
  refine ⟨a * K, e, by positivity, he, fun c hc hc1 => ?_⟩
  have := mul_le_mul_of_nonneg_left (hb c hc hc1) ha
  simpa [qpUpper, mul_assoc] using this

lemma QU.rpow {f : ℝ → ℝ} (D : ℝ) (hD : 0 ≤ D) (hf : QU f) (hnn : ∀ c : ℝ, 0 < c → c ≤ 1 → 0 ≤ f c) :
    QU (fun c => f c ^ D) := by
  obtain ⟨K, e, hK, he, hb⟩ := hf
  refine ⟨K ^ D, e * D, Real.rpow_nonneg hK D, by positivity, fun c hc hc1 => ?_⟩
  have hL := (log_two_div_pos hc hc1).le
  have h1 := Real.rpow_le_rpow (hnn c hc hc1) (hb c hc hc1) hD
  have h2 : qpUpper K e c ^ D = qpUpper (K ^ D) (e * D) c := by
    unfold qpUpper
    rw [Real.mul_rpow hK (Real.rpow_nonneg hL e), ← Real.rpow_mul hL]
  rw [← h2]
  exact h1

lemma qpUpper_nonneg {K A c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) : 0 ≤ qpUpper K A c :=
  mul_nonneg hK (Real.rpow_nonneg (log_two_div_pos hc hc1).le A)

lemma log_qpLower (K A c : ℝ) : Real.log (2 / qpLower K A c) = Real.log 2 + qpUpper K A c := by
  unfold qpLower qpUpper
  rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- The bounds used in the assembly of `combine-equalities`. -/
lemma const_exists (p : ℕ) (hp : 2 ≤ p) (k dd : ℕ) (K A Cg Dg Cm Dm : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hCg : 0 < Cg)
    (hDg : 0 < Dg) (hCm : 0 < Cm) (hDm : 0 < Dm) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ r₁ s s₄ r' : ℝ, 0 ≤ r₁ → 0 ≤ s → 0 ≤ s₄ → 0 ≤ r' →
      r₁ ≤ qpUpper K A c → s ≤ qpUpper K A c → s₄ ≤ qpUpper K A c → r' ≤ Cg * (2 * s₄) ^ Dg →
      (((k : ℝ) + 1) * (s₄ + r') * Real.log p + s₄ +
          16 * (s + ((2 * dd - 1 : ℕ) : ℝ) * r₁ * Real.log p + ((2 * dd : ℕ) : ℝ) * r₁) ≤ qpUpper C e c) ∧
      ((k : ℝ) * ((17 * s₄ + r' + 16 * s) +
          16 * (Cm * Real.log p * (s + Real.log (2 / qpLower K A c)) ^ Dm) +
          16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * Real.log (2 / qpLower K A c) ^ Dm)) * Real.log p ≤
        qpUpper C e c) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  set B : ℝ → ℝ := fun c => qpUpper K A c with hB
  have qB : QU B := QU.base K A hK hA
  have hBnn : ∀ c : ℝ, 0 < c → c ≤ 1 → 0 ≤ B c := fun c hc hc1 => qpUpper_nonneg hK hc hc1
  have q2B : QU (fun c => 2 * B c) := QU.mul_const 2 (by norm_num) qB
  have q2Bnn : ∀ c : ℝ, 0 < c → c ≤ 1 → 0 ≤ 2 * B c := fun c hc hc1 => by have := hBnn c hc hc1; positivity
  have qT2 : QU (fun c => Cg * (2 * B c) ^ Dg) := QU.mul_const Cg hCg.le (QU.rpow Dg hDg.le q2B q2Bnn)
  have q2Bl : QU (fun c => 2 * B c + Real.log 2) := QU.add q2B (QU.const _ hl2.le)
  have qBl : QU (fun c => B c + Real.log 2) := QU.add qB (QU.const _ hl2.le)
  have qT3 : QU (fun c => Cm * Real.log p * (2 * B c + Real.log 2) ^ Dm) :=
    QU.mul_const (Cm * Real.log p) (by positivity)
      (QU.rpow Dm hDm.le q2Bl (fun c hc hc1 => by have := hBnn c hc hc1; positivity))
  have qT4 : QU (fun c => Cm * Real.log p * (B c + Real.log 2) ^ Dm) :=
    QU.mul_const (Cm * Real.log p) (by positivity)
      (QU.rpow Dm hDm.le qBl (fun c hc hc1 => by have := hBnn c hc hc1; positivity))
  -- the two bounds as `QU` functions
  have qU1 : QU (fun c => (((k : ℝ) + 1) * Real.log p) * (B c + Cg * (2 * B c) ^ Dg) + B c +
      16 * (B c + ((((2 * dd - 1 : ℕ) : ℝ)) * Real.log p + ((2 * dd : ℕ) : ℝ)) * B c)) := by
    refine QU.add (QU.add (QU.mul_const _ (by positivity) (QU.add qB qT2)) qB)
      (QU.mul_const 16 (by norm_num) (QU.add qB (QU.mul_const _ (by positivity) qB)))
  have qU2 : QU (fun c => ((k : ℝ) * Real.log p) * (((17 * B c + Cg * (2 * B c) ^ Dg) + 16 * B c) +
      16 * (Cm * Real.log p * (2 * B c + Real.log 2) ^ Dm) +
      16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * (B c + Real.log 2) ^ Dm))) := by
    refine QU.mul_const _ (by positivity) (QU.add (QU.add (QU.add (QU.add (QU.mul_const _ (by norm_num) qB) qT2)
      (QU.mul_const _ (by norm_num) qB)) (QU.mul_const 16 (by norm_num) qT3)) (QU.mul_const _ (by positivity) qT4))
  have qU := QU.add qU1 qU2
  obtain ⟨K', e', hK', he', hb⟩ := qU
  have hl2' := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨K' * Real.log 2 ^ (e' - (e' + 1)) + 1, e' + 1, by positivity, by linarith, ?_⟩
  intro c hc hc1 r₁ s s₄ r' hr₁ hs hs₄ hr' hr₁B hsB hs₄B hr'B
  have hBc := hBnn c hc hc1
  have hup : qpUpper K' e' c ≤ qpUpper (K' * Real.log 2 ^ (e' - (e' + 1)) + 1) (e' + 1) c := by
    refine (qpUpper_le_of_exponent_le hK' (by linarith) hc hc1).trans (qpUpper_mono (by linarith) hc hc1)
  have hbc := (hb c hc hc1).trans hup
  have hlc : Real.log (2 / qpLower K A c) = Real.log 2 + B c := log_qpLower K A c
  -- monotone bounds
  have hr'2 : r' ≤ Cg * (2 * B c) ^ Dg :=
    hr'B.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hDg.le) hCg.le)
  have hn1 : ((2 * dd - 1 : ℕ) : ℝ) ≤ ((2 * dd : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hn0 : (0 : ℝ) ≤ ((2 * dd - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ ((2 * dd : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hT2 : 0 ≤ Cg * (2 * B c) ^ Dg := by positivity
  have hs2 : (s + Real.log (2 / qpLower K A c)) ≤ 2 * B c + Real.log 2 := by rw [hlc]; linarith
  have hs2' : (s + Real.log (2 / qpLower K A c)) ^ Dm ≤ (2 * B c + Real.log 2) ^ Dm :=
    Real.rpow_le_rpow (by rw [hlc]; positivity) hs2 hDm.le
  have hl2' : Real.log (2 / qpLower K A c) ^ Dm ≤ (B c + Real.log 2) ^ Dm :=
    Real.rpow_le_rpow (by rw [hlc]; positivity) (by rw [hlc]; linarith) hDm.le
  have hcm : 0 ≤ Cm * Real.log p := by positivity
  constructor
  · -- E₁ ≤ U₁ ≤ U₁ + U₂
    have e1 : ((k : ℝ) + 1) * (s₄ + r') * Real.log p + s₄ +
        16 * (s + ((2 * dd - 1 : ℕ) : ℝ) * r₁ * Real.log p + ((2 * dd : ℕ) : ℝ) * r₁) ≤
        (((k : ℝ) + 1) * Real.log p) * (B c + Cg * (2 * B c) ^ Dg) + B c +
          16 * (B c + ((((2 * dd - 1 : ℕ) : ℝ)) * Real.log p + ((2 * dd : ℕ) : ℝ)) * B c) := by
      have a1 : (s₄ + r') ≤ B c + Cg * (2 * B c) ^ Dg := add_le_add hs₄B hr'2
      have a2 : ((k : ℝ) + 1) * (s₄ + r') * Real.log p ≤ (((k : ℝ) + 1) * Real.log p) * (B c + Cg * (2 * B c) ^ Dg) := by
        have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * Real.log p)
        nlinarith [this]
      have a3 : s + ((2 * dd - 1 : ℕ) : ℝ) * r₁ * Real.log p + ((2 * dd : ℕ) : ℝ) * r₁ ≤
          B c + ((((2 * dd - 1 : ℕ) : ℝ)) * Real.log p + ((2 * dd : ℕ) : ℝ)) * B c := by
        have b1 : ((2 * dd - 1 : ℕ) : ℝ) * Real.log p * r₁ ≤ ((2 * dd - 1 : ℕ) : ℝ) * Real.log p * B c :=
          mul_le_mul_of_nonneg_left hr₁B (by positivity)
        have b2 : ((2 * dd : ℕ) : ℝ) * r₁ ≤ ((2 * dd : ℕ) : ℝ) * B c := mul_le_mul_of_nonneg_left hr₁B hn2
        nlinarith [b1, b2]
      linarith
    have hU2 : 0 ≤ ((k : ℝ) * Real.log p) * (((17 * B c + Cg * (2 * B c) ^ Dg) + 16 * B c) +
        16 * (Cm * Real.log p * (2 * B c + Real.log 2) ^ Dm) +
        16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * (B c + Real.log 2) ^ Dm)) := by positivity
    linarith
  · have e2 : (k : ℝ) * ((17 * s₄ + r' + 16 * s) +
          16 * (Cm * Real.log p * (s + Real.log (2 / qpLower K A c)) ^ Dm) +
          16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * Real.log (2 / qpLower K A c) ^ Dm)) * Real.log p ≤
        ((k : ℝ) * Real.log p) * (((17 * B c + Cg * (2 * B c) ^ Dg) + 16 * B c) +
          16 * (Cm * Real.log p * (2 * B c + Real.log 2) ^ Dm) +
          16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * (B c + Real.log 2) ^ Dm)) := by
      have c1 : (17 * s₄ + r' + 16 * s) ≤ ((17 * B c + Cg * (2 * B c) ^ Dg) + 16 * B c) := by linarith
      have c2 : Cm * Real.log p * (s + Real.log (2 / qpLower K A c)) ^ Dm ≤
          Cm * Real.log p * (2 * B c + Real.log 2) ^ Dm := mul_le_mul_of_nonneg_left hs2' hcm
      have c3 : Cm * Real.log p * Real.log (2 / qpLower K A c) ^ Dm ≤ Cm * Real.log p * (B c + Real.log 2) ^ Dm :=
        mul_le_mul_of_nonneg_left hl2' hcm
      have c4 : 16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * Real.log (2 / qpLower K A c) ^ Dm) ≤
          16 * ((2 * dd : ℕ) : ℝ) * (Cm * Real.log p * (B c + Real.log 2) ^ Dm) :=
        mul_le_mul_of_nonneg_left c3 (by positivity)
      have c5 := add_le_add (add_le_add c1 (mul_le_mul_of_nonneg_left c2 (by norm_num : (0 : ℝ) ≤ 16))) c4
      have c6 := mul_le_mul_of_nonneg_left c5 (by positivity : (0 : ℝ) ≤ (k : ℝ) * Real.log p)
      nlinarith [c6]
    have hU1 : 0 ≤ (((k : ℝ) + 1) * Real.log p) * (B c + Cg * (2 * B c) ^ Dg) + B c +
          16 * (B c + ((((2 * dd - 1 : ℕ) : ℝ)) * Real.log p + ((2 * dd : ℕ) : ℝ)) * B c) := by positivity
    linarith

end CombineConst

end RestrictedAPInverse.Mil26F
