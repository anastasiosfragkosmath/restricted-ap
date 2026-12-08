module

public import RestrictedAPInverse.Mil26F.BiasedSystem

/-!
# [Mil26] §7, the biased structure claim, (iii) case: Lemma CS

The two Cauchy-Schwarz steps of the (iii) case ([Mil26] L1562 "Two applications of the Cauchy-Schwarz inequality").

For `u, u', W : A → ℂ` on a finite abelian group with `‖u'‖, ‖W‖ ≤ 1`,
`|𝔼_{z,x} u(z) u'(x) W(z - x)|⁴ ≤ 𝔼_{z,z',h} u(z) ū(z+h) ū(z') u(z'+h) = cplxEnergy u`
(`lemma_cs`), and the mirrored form with the roles of `z` and `x` exchanged, controlled by `cplxEnergy u'` (`lemma_cs_mirror`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section CS

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The additive energy `𝔼_{z,z',h} u(z) ū(z+h) ū(z') u(z'+h)` of `u : A → ℂ` (a real number, `lemma_cs`). -/
def cplxEnergy (u : A → ℂ) : ℂ :=
  𝔼 z, 𝔼 z', 𝔼 h, u z * conj (u (z + h)) * conj (u z') * u (z' + h)

lemma expect_sub_left (z : A) (g : A → ℂ) : 𝔼 x, g x = 𝔼 x, g (z - x) :=
  (Fintype.expect_equiv (Equiv.subLeft z) (fun x => g (z - x)) g (fun _ => rfl)).symm

lemma expect_add_left (z : A) (g : A → ℂ) : 𝔼 h, g (z + h) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addLeft z) (fun h => g (z + h)) g (fun _ => rfl)

lemma norm_expect_le_one (f : A → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) : ‖𝔼 z, f z‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun z _ => hf z).trans ?_
  simp

/-- The identity `𝔼_x |𝔼_z u(z) W(z-x)|² = 𝔼_h [𝔼_z u(z) ū(z+h)] [𝔼_x W(x) W̄(x+h)]`. -/
lemma cs_identity (u W : A → ℂ) :
    ((𝔼 x, ‖𝔼 z, u z * W (z - x)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h, (𝔼 z, u z * conj (u (z + h))) * 𝔼 x, W x * conj (W (x + h)) := by
  have e1 : ((𝔼 x, ‖𝔼 z, u z * W (z - x)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x, 𝔼 z, 𝔼 z', (u z * W (z - x)) * conj (u z' * W (z' - x)) := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Finset.expect_mul_expect]
  rw [e1, Finset.expect_comm]
  have e2 : ∀ z : A, 𝔼 x, 𝔼 z', (u z * W (z - x)) * conj (u z' * W (z' - x)) =
      𝔼 x, 𝔼 h, (u z * W x) * conj (u (z + h) * W (x + h)) := by
    intro z
    rw [Finset.expect_congr rfl (fun x _ => (expect_add_left z (fun z' =>
      (u z * W (z - x)) * conj (u z' * W (z' - x)))).symm)]
    rw [expect_sub_left z]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun h _ => ?_
    have h1 : z - (z - x) = x := by abel
    have h2 : z + h - (z - x) = x + h := by abel
    rw [h1, h2]
  rw [Finset.expect_congr rfl (fun z _ => e2 z)]
  have e3 : ∀ z : A, 𝔼 x, 𝔼 h, (u z * W x) * conj (u (z + h) * W (x + h)) =
      𝔼 h, (u z * conj (u (z + h))) * 𝔼 x, W x * conj (W (x + h)) := by
    intro z
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [map_mul]; ring
  rw [Finset.expect_congr rfl (fun z _ => e3 z), Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [Finset.expect_mul]

/-- `𝔼_h |𝔼_z u(z) ū(z+h)|² = cplxEnergy u`. -/
lemma energy_eq (u : A → ℂ) :
    (((𝔼 h, ‖𝔼 z, u z * conj (u (z + h))‖ ^ 2 : ℝ)) : ℂ) = cplxEnergy u := by
  unfold cplxEnergy
  rw [Complex.ofReal_expect]
  have e1 : ∀ h : A, (((‖𝔼 z, u z * conj (u (z + h))‖ ^ 2 : ℝ)) : ℂ) =
      𝔼 z, 𝔼 z', u z * conj (u (z + h)) * conj (u z') * u (z' + h) := by
    intro h
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun z' _ => ?_
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [Finset.expect_congr rfl (fun h _ => e1 h), Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Finset.expect_comm]

/-- **Lemma CS**: `|𝔼_{z,x} u(z) u'(x) W(z - x)|⁴ ≤ 𝔼_{z,z',h} u(z) ū(z+h) ū(z') u(z'+h)`
for `u'` and `W` bounded by `1`. -/
theorem lemma_cs (u u' W : A → ℂ) (hu' : ∀ z, ‖u' z‖ ≤ 1) (hW : ∀ z, ‖W z‖ ≤ 1) :
    ‖𝔼 z, 𝔼 x, u z * u' x * W (z - x)‖ ^ 4 ≤ (cplxEnergy u).re := by
  classical
  set F : A → ℂ := fun x => 𝔼 z, u z * W (z - x) with hF
  set Q : ℝ := 𝔼 x, ‖F x‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.expect_nonneg fun x _ => sq_nonneg _
  have h1 : ‖𝔼 z, 𝔼 x, u z * u' x * W (z - x)‖ ^ 2 ≤ Q := by
    have e1 : 𝔼 z, 𝔼 x, u z * u' x * W (z - x) = 𝔼 x, u' x * F x := by
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [hF]; simp only
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun z _ => ?_
      ring
    rw [e1]
    have h2 : ‖𝔼 x, u' x * F x‖ ≤ 𝔼 x, ‖F x‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
      refine Finset.expect_le_expect fun x _ => ?_
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu' x)
    calc ‖𝔼 x, u' x * F x‖ ^ 2 ≤ (𝔼 x, ‖F x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ Q := sq_expect_le _
  have hB : ∀ h, ‖𝔼 x, W x * conj (W (x + h))‖ ≤ 1 := fun h =>
    norm_expect_le_one _ fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW x)).trans (hW _)
  have h3 : Q ^ 2 ≤ (cplxEnergy u).re := by
    have hid := cs_identity u W
    have hQ' : Q ≤ 𝔼 h, ‖𝔼 z, u z * conj (u (z + h))‖ := by
      have : (Q : ℂ) = _ := hid
      have hn : ‖(Q : ℂ)‖ = Q := by rw [Complex.norm_real, Real.norm_of_nonneg hQ0]
      rw [← hn, this]
      refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun h _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hB h)
    have := (pow_le_pow_left₀ hQ0 hQ' 2).trans (sq_expect_le _)
    have e2 : (cplxEnergy u).re = 𝔼 h, ‖𝔼 z, u z * conj (u (z + h))‖ ^ 2 := by
      rw [← energy_eq u, Complex.ofReal_re]
    rw [e2]; exact this
  calc ‖𝔼 z, 𝔼 x, u z * u' x * W (z - x)‖ ^ 4 = (‖𝔼 z, 𝔼 x, u z * u' x * W (z - x)‖ ^ 2) ^ 2 := by ring
    _ ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ _ := h3

/-- The mirrored form of Lemma CS: the roles of `z` and `x` exchanged (control by `u'`), `W` replaced by `W(-·)`. -/
theorem lemma_cs_mirror (u u' W : A → ℂ) (hu : ∀ z, ‖u z‖ ≤ 1) (hW : ∀ z, ‖W z‖ ≤ 1) :
    ‖𝔼 z, 𝔼 x, u z * u' x * W (z - x)‖ ^ 4 ≤ (cplxEnergy u').re := by
  have h := lemma_cs u' u (fun a => W (-a)) hu (fun a => hW _)
  have e : 𝔼 z, 𝔼 x, u z * u' x * W (z - x) = 𝔼 z, 𝔼 x, u' z * u x * W (-(z - x)) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun z _ => ?_
    rw [show -(x - z) = z - x by abel]
    ring
  rw [e]; exact h

end CS

end RestrictedAPInverse.Mil26F
