module

public import RestrictedKAP.PIT.GenAll
public import RestrictedKAP.Bounds.Polynomial

/-!
# The original-statement theorems, downstream of the general-arity proof

These declarations used to live in `RanFinal`, `AffineStepChart`, `AffineFitFinal`,
`ScalarAssembly`, `Induction`, `Main` and `Bounds/Unconditional`, where they depended on the
sorried stub `RanSteps.Raw.ledger_halving`.  They are moved here unchanged (same names, same
statements, same proofs) so that `ledger_halving` can be proved from `ledger_halving_proved`
(`GenAll.lean`).  No `sorry`.
-/

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace RestrictedKAP.PIT.RanSteps.Raw

/-- **The ledger halving** (Theorem 1.3, Ran): the ledger halving `LedgerHalvingStmt p`
proved for every prime `p` by the general-arity argument (`ledger_halving_proved`,
`GenAll.lean`). -/
theorem ledger_halving (p : ℕ) [Fact p.Prime] : LedgerHalvingStmt p :=
  ledger_halving_proved p

end RestrictedKAP.PIT.RanSteps.Raw

namespace RestrictedKAP.PIT.CommonFactors

/-- **[PIT26, Theorem 1.3], part `Ran_d`** (`pit26.txt` L108-L112); see `CommonFactorsRan`.
Proved from `RanSteps.Raw.ledger_halving`. -/
theorem common_physical_factors_ran (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d)
    (hdp : d < p) : CommonFactorsRan p d :=
  RestrictedKAP.PIT.RanSteps.Raw.commonFactorsRan_of_ledgerStmt p (by omega)
    (RestrictedKAP.PIT.RanSteps.Raw.ledger_halving p) d hd hdp

end RestrictedKAP.PIT.CommonFactors

namespace RestrictedKAP.PIT.AffineSteps.Chart

open RestrictedKAP.PIT RestrictedAPInverse
open scoped TensorProduct
set_option linter.unusedSectionVars false

theorem chart_ge2 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 2 ≤ d) (hdp : d < p) :
    ChartStmt p d :=
  chart_ge2_of p hp d hd hdp fun q hq hqd =>
    CommonFactors.common_physical_factors_ran p hp q hq (lt_of_le_of_lt hqd hdp)

theorem chart_exists_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d : ℕ) (hd : 1 ≤ d) (hdp : d < p) :
    ∃ D0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
      (V : Fin (d + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (T : G → (∀ i, V i) → ZMod p),
      (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (T h)) →
      ∀ (E : Finset (G × G × G)) (r : ℕ),
      (∀ q ∈ E, prank p (defectForm T q.1 q.2.1 q.2.2) ≤ r) →
      ∃ (X : Type) (_ : AddCommGroup X) (_ : Module (ZMod p) X) (_ : Finite X)
        (tp : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc) X)
        (Φ : G → X →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))
        (ψd : E → PMF (X →ₗ[ZMod p] X)),
        (∀ h u w, Φ h (tp u) w = T h (Fin.snoc (α := V) u w)) ∧
        (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ u,
          Φ (q : G × G × G).1 (ψ (tp u)) + Φ (q : G × G × G).2.1 (ψ (tp u)) =
            Φ (q : G × G × G).2.2 (ψ (tp u)) +
              Φ ((q : G × G × G).1 + (q : G × G × G).2.1 - (q : G × G × G).2.2) (ψ (tp u))) ∧
        (∀ q : E, ∀ ψ ∈ (ψd q).support, ∀ h,
          prank p (fun x : (∀ i, V i) =>
            T h x - Φ h (ψ (tp (Fin.init x))) (x (Fin.last d))) ≤ D0 * (1 + r)) ∧
        (∀ m : ℕ, m = 1 ∨ m = 3 → ∀ ρ : PMF (Fin m → ∀ i : Fin d, V i.castSucc),
          ∃ σ : PMF (Fin m → X), ∀ (q : E) (y : Fin m → X),
            (ρ.bind fun x => (ψd q).bind fun ψ => PMF.pure fun s => ψ (tp (x s))) y ≤
              (p : ℝ≥0∞) ^ (D0 * (1 + r)) * σ y) := by
  obtain rfl | hd2 := Nat.eq_or_lt_of_le hd
  · exact chart_one p hp
  · exact chart_ge2 p hp d hd2 hdp

end RestrictedKAP.PIT.AffineSteps.Chart

namespace RestrictedKAP.PIT.AffineSteps

open RestrictedKAP.PIT
open Classical

/-- **Proposition 6.1** (original statement), from `common_physical_factors_ran`. -/
theorem affine_fit_final (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (j : ℕ) (hj : 2 ≤ j) (hjp : j < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
        (V : Fin j → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
        [∀ i, Fintype (V i)] (H : Finset G) (T : G → (∀ i, V i) → ZMod p),
        (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (T h)) →
        ∀ (θ : ℝ) (r : ℕ), 0 < θ → θ ≤ 1 → θ ≤ defectDensity p H T r →
          ∃ (P : G → (∀ i, V i) → ZMod p) (H' : Finset G), H' ⊆ H ∧
            (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (P h)) ∧
            (∀ a b x, P (a + b) x + P 0 x = P a x + P b x) ∧
            (p : ℝ) ^ (-(C * (1 + r + Real.logb p (1 / θ)))) ≤
              (H'.card : ℝ) / Fintype.card G ∧
            ∀ h ∈ H', (prank p (fun x => T h x - P h x) : ℝ) ≤ C * (1 + r + Real.logb p (1 / θ)) :=
  affine_fit_final_of p hp j hj hjp fun q hq hqj =>
    CommonFactors.common_physical_factors_ran p hp q hq (by omega)

end RestrictedKAP.PIT.AffineSteps

namespace RestrictedKAP.PIT

section Assembly
open scoped ComplexConjugate
open RestrictedAP RestrictedKAP.PIT.Analytic RestrictedKAP.PIT.RowNorm RestrictedKAP.PIT.Symm
  RestrictedKAP.PIT.Defect

/-- **[PIT26, Proposition 1.2]** (original statement), from `common_physical_factors_ran`. -/
theorem norm_induction_of_steps (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s) (hps : s - 1 < p) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ c' C' : ℝ, 0 < c' → c' ≤ 1 → 0 ≤ C' → InverseHolds p (s - 1) c' C' →
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
            ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ s - 1 ∧
              (p : ℝ) ^ (-(D * (1 + C' + Real.logb p (1 / c')) * (1 + Real.logb p (1 / δ)))) ≤
                gowersNorm (s - 1) fun x => f x * ep p (-MvPolynomial.eval x Q) :=
  norm_induction_of_steps_of p s hs hps fun q hq hqs => by
    have hpp : p.Prime := Fact.out
    exact CommonFactors.common_physical_factors_ran p
      (by by_contra hlt; have h4 : p = 4 := by omega
          subst h4; exact absurd hpp (by norm_num)) q hq (by omega)

end Assembly

section Induction
open RestrictedAP

/-- **[PIT26, Proposition 1.2] (The induction on the norm).** Let `s ≥ 4` and `p > s - 1`.
There is `D = D_{p,s}` such that: if Theorem 1.1 holds at order `s - 1` with constants
`0 < c' ≤ 1` and `C' ≥ 0`, then with `A = D (1 + C' + log_p (1/c'))`, every `1`-bounded `f` with
`‖f‖_{U^s} ≥ δ` has some `Q` of degree at most `s - 1` with
`‖f · e_p(-Q)‖_{U^{s-1}} ≥ p^{-A (1 + log_p (1/δ))}`. -/
theorem norm_induction (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s) (hps : s - 1 < p) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ c' C' : ℝ, 0 < c' → c' ≤ 1 → 0 ≤ C' → InverseHolds p (s - 1) c' C' →
        ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ gowersNorm s f →
            ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ s - 1 ∧
              (p : ℝ) ^ (-(D * (1 + C' + Real.logb p (1 / c')) * (1 + Real.logb p (1 / δ)))) ≤
                gowersNorm (s - 1) fun x => f x * ep p (-MvPolynomial.eval x Q) :=
  norm_induction_of_steps p s hs hps

/-- The inductive step of [PIT26, Theorem 1.1]: order `s - 1` implies order `s`, for `s ≥ 4`,
`p > s - 1`. -/
theorem inverseHolds_succ (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 4 ≤ s) (hps : s - 1 < p)
    {c' C' : ℝ} (hc' : 0 < c') (hc'1 : c' ≤ 1) (hC' : 0 ≤ C')
    (hprev : InverseHolds p (s - 1) c' C') :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C := by
  obtain ⟨D, hD, H⟩ := norm_induction p s hs hps
  set A := D * (1 + C' + Real.logb p (1 / c')) with hAdef
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog : 0 ≤ Real.logb p (1 / c') :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hc']; linarith)
  have hA : 1 ≤ A := by
    have : 1 ≤ 1 + C' + Real.logb p (1 / c') := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ D * (1 + C' + Real.logb p (1 / c')) := mul_le_mul hD this zero_le_one (by linarith)
  refine ⟨c' * (p : ℝ) ^ (-(A * C')), A * C', ?_, ?_, by positivity,
    inverseHolds_of_norm_induction p s hs hc' hc'1 hC' hA hprev ?_⟩
  · have : (0 : ℝ) < p := by linarith
    positivity
  · have h1 : (p : ℝ) ^ (-(A * C')) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by nlinarith)
    calc c' * (p : ℝ) ^ (-(A * C')) ≤ 1 * 1 :=
          mul_le_mul hc'1 h1 (by positivity) zero_le_one
      _ = 1 := by ring
  · intro n f hf δ hδ hδ1 hfδ
    obtain ⟨Q, hQ, hQn⟩ := H c' C' hc' hc'1 hC' hprev n f hf δ hδ hδ1 hfδ
    exact ⟨Q, hQ, hQn⟩

end Induction

/-- **[PIT26, Theorem 1.1].** Let `s ≥ 3` and let `p > s - 1` be prime. There are
`c_{p,s}, C_{p,s}` with `0 < c_{p,s} ≤ 1` and `C_{p,s} ≥ 0` such that every `1`-bounded
`f : 𝔽_pⁿ → ℂ` with `‖f‖_{U^s} ≥ δ`, `0 < δ ≤ 1`, correlates with a classical polynomial phase
of degree at most `s - 1` by at least `c_{p,s} δ^{C_{p,s}}`, uniformly in `n`. -/
theorem polynomial_inverse_theorem (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime]
    (hps : s - 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ InverseHolds p s c C := by
  induction s, hs using Nat.le_induction with
  | base =>
    have hp : p ≠ 2 := by omega
    exact inverseHolds_three p hp
  | succ s hs ih =>
    obtain ⟨c, C, hc, hc1, hC, h⟩ := ih (by omega)
    exact inverseHolds_succ p (s + 1) (by omega) hps hc hc1 hC (by simpa using h)

end RestrictedKAP.PIT

namespace RestrictedKAP

open Filter Topology
open RestrictedAP

/-- **Theorem 1.2 of the revision, rows `4 ≤ k ≤ p`, unconditional.** There is an exponent
`B = C_{p,k-1} ≥ 0` (that of [PIT26, Theorem 1.1] at order `k - 1`) and a constant `C` with
`r_{p,k}(n) ≤ C (log log n)^{-1/(K-1)}`, `K = k (2^{k-1} + B)`, for all large `n`. -/
theorem restricted_kap_bound_polynomial_unconditional (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : 4 ≤ k) (hkp : k ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      restrictedAPDensity p k n ≤
        C * Real.log (Real.log (n : ℝ)) ^ (-(1 / (polyExponentK k B - 1))) := by
  obtain ⟨c, B, hc, -, hB, h⟩ :=
    PIT.polynomial_inverse_theorem (k - 1) (by omega) p (by omega)
  exact ⟨B, hB, restricted_kap_bound_polynomial p k hk hkp c B hc hB
    (hasInverseBound_of_inverseHolds hc hB h)⟩

end RestrictedKAP
