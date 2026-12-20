module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import RestrictedKAP.PIT.AppBDefs
public import RestrictedKAP.PIT.AppAHard
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.AppBSteps.Lift

open RestrictedKAP.PIT

section HeightTools

variable {σ : Type} {p : ℕ} [Fact p.Prime]

/-- Any (not necessarily primitive) polynomial list proportional to the minors bounds the height. -/
theorem height_le_of_list {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p))
    (w : MinorIdx r c → PolyRing σ p) (B : ℕ)
    (hc : ∃ s : RatFn σ p, s ≠ 0 ∧ ∀ i, algebraMap (PolyRing σ p) (RatFn σ p) (w i) = s * minorsList M i)
    (hB : ∀ i, (w i).totalDegree ≤ B) : height M ≤ B := by
  classical
  obtain ⟨s, hs, hw⟩ := hc
  unfold height
  apply csSup_le'
  rintro h ⟨w'', ⟨⟨s'', hs'', hw''⟩, hprim⟩, rfl⟩
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨a, b, hab, hmk⟩ := IsFractionRing.exists_reduced_fraction (PolyRing σ p) (s'' / s)
  have hb0 : (b : PolyRing σ p) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hbK : algebraMap (PolyRing σ p) (RatFn σ p) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  -- key identity in the polynomial ring: b * w'' i = a * w i, for every index
  have key : ∀ j, (b : PolyRing σ p) * w'' j = a * w j := by
    intro j
    apply IsFractionRing.injective (PolyRing σ p) (RatFn σ p)
    have h1 : algebraMap (PolyRing σ p) (RatFn σ p) a =
        s'' / s * algebraMap (PolyRing σ p) (RatFn σ p) b := by
      rw [← hmk, IsFractionRing.mk'_eq_div]
      field_simp
    simp only [map_mul]
    rw [h1, hw'', hw]
    field_simp
  have hadvd : a ∣ w'' i := by
    have : a ∣ (b : PolyRing σ p) * w'' i := ⟨w i, key i⟩
    exact hab.dvd_of_dvd_mul_left this
  have hau : IsUnit a := by
    apply hprim
    intro j
    exact hab.dvd_of_dvd_mul_left ⟨w j, key j⟩
  have ha0 : a.totalDegree = 0 := by
    have := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (f := a) (g := 1)
      (hau.dvd) one_ne_zero
    simpa using this
  by_cases h0 : w'' i = 0
  · simp [h0]
  have hdv : w'' i ∣ (b : PolyRing σ p) * w'' i := Dvd.intro_left _ rfl
  have hne : (b : PolyRing σ p) * w'' i ≠ 0 := mul_ne_zero hb0 h0
  calc (w'' i).totalDegree ≤ ((b : PolyRing σ p) * w'' i).totalDegree :=
        MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hne
    _ = (a * w i).totalDegree := by rw [key i]
    _ ≤ a.totalDegree + (w i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ B := by rw [ha0, zero_add]; exact hB i

end HeightTools

end RestrictedKAP.PIT.AppBSteps.Lift
