module

public import RestrictedKAP.PIT.RanHigh4
public import RestrictedKAP.PIT.CommonFactorsProofs
public import RestrictedKAP.PIT.RanFinalProved

@[expose] public noncomputable section

namespace RestrictedKAP.PIT

open scoped BigOperators

/-- **[PIT26, Theorem 1.3], part `Det_d`.** Fix `2 ≤ d < p`, `p ≥ 5`. For a linear map
`T : Λ → W_{[d]}` (a pencil of `d`-linear forms) there are `O_{p,d}(𝔼_a pr T_a)` fixed forms on
nonempty proper subsets of `[d]` whose ideal contains every `T_a`. -/
theorem common_physical_factors_det (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin d → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
        (T : Λ → (∀ i, G i) → ZMod p),
        (∀ a b x, T (a + b) x = T a x + T b x) →
        (∀ a, RestrictedAPInverse.IsFormOn p Finset.univ (T a)) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * 𝔼 a : Λ, (prank p (T a) : ℝ) ∧
          (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (J j) (φ j)) ∧
          ∀ a, InIdealOf p J φ (T a) := by
  have hdm : CFProofs.DetMax p d :=
    RanSteps.High4.detMax_of_lCapStmt hd
      (RanSteps.Raw.combined_of_ledger p (by omega) (RanSteps.Raw.ledger_halving p) d hd hdp).2
  exact CFProofs.det_of_detMax p d hd hdm

end RestrictedKAP.PIT

namespace RestrictedKAP.PIT.DetProved

theorem common_physical_factors_det_proved : type_of% @RestrictedKAP.PIT.common_physical_factors_det :=
  @RestrictedKAP.PIT.common_physical_factors_det

end RestrictedKAP.PIT.DetProved
