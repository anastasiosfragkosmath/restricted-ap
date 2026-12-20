module

public import RestrictedKAP.PIT.AffineStepChart
public import RestrictedKAP.PIT.AffineStepCells
public import RestrictedKAP.PIT.AffineStepTail
public import RestrictedKAP.PIT.AffineStepMulti
public import RestrictedKAP.PIT.AffineStepFix

/-!
# Proposition 6.1 of [PIT26], assembled from the proved step lemmas

Same proof as `AffineSteps.affine_fit_proof`, with each step lemma replaced by its proof
(`Chart`, `Cells`, `Tail`, `Multi`, `Fix`). Remaining black boxes: `chen_ye`,
`matrix_stability` (via `multilinearize`), and Prop 5.1 / Thm 1.3 Ran (via the chart).
-/

@[expose] public noncomputable section

open scoped BigOperators ENNReal

namespace RestrictedKAP.PIT.AffineSteps

open RestrictedKAP.PIT
open Classical

set_option maxHeartbeats 1600000 in
/-- **Proposition 6.1** (same statement as `affine_fit`), proved from the step lemmas
`chart_exists`, `cells_exist`, `tail_integration`, `multilinearize`, `fix_h0` and `chen_ye`.
The last paragraph of the paper's proof (threshold, Chen-Ye, restoring `T_h`) is done here. -/
theorem affine_fit_final_of (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (j : ℕ) (hj : 2 ≤ j) (hjp : j < p)
    (hRan : ∀ q, 2 ≤ q → q ≤ j - 1 → CommonFactors.CommonFactorsRan p q) :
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
            ∀ h ∈ H', (prank p (fun x => T h x - P h x) : ℝ) ≤ C * (1 + r + Real.logb p (1 / θ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  have hdp : d < p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨D0, hD0⟩ := Chart.chart_exists_proof_of p hp d hd hdp
    (fun q h1 h2 => hRan q h1 (by omega))
  obtain ⟨Cc, hCc1, hCc⟩ := Cells.cells_exist_proof p
  obtain ⟨K2, hK2, hT2⟩ := Tail.tail_integration_proof p d hd Cc hCc1
  obtain ⟨K1, hK1, hS3⟩ := Multi.multilinearize_proof p hp d
  obtain ⟨Cy, hCy, hcy⟩ := chen_ye (d + 1) (by omega)
  have hD0' : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  refine ⟨2 * ((K1 + 1) * K2 * (1 + D0)) + 1 + D0 + Cy * (2 * ((K1 + 1) * K2 * (1 + D0)) + 1),
    by positivity, ?_⟩
  intro G _ _ _ V _ _ _ H T hT θ r hθ0 hθ1 hdef
  have hG0 : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  set B : ℝ := 1 + r + Real.logb p (1 / θ) with hB
  have hlog : 0 ≤ Real.logb p (1 / θ) :=
    Real.logb_nonneg hp1 (by rw [le_div_iff₀ hθ0]; linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hB1 : 1 + (r : ℝ) ≤ B := by rw [hB]; linarith
  have hB0 : 1 ≤ B := by linarith
  -- the family of qualifying quadruples
  set E : Finset (G × G × G) := Finset.univ.filter fun q : G × G × G => q.1 ∈ H ∧ q.2.1 ∈ H ∧
    q.2.2 ∈ H ∧ q.1 + q.2.1 - q.2.2 ∈ H ∧ prank p (defectForm T q.1 q.2.1 q.2.2) ≤ r with hE
  have hEmem : ∀ q ∈ E, q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧ q.1 + q.2.1 - q.2.2 ∈ H ∧
      prank p (defectForm T q.1 q.2.1 q.2.2) ≤ r := fun q hq => (Finset.mem_filter.1 hq).2
  have hEθ : θ * (Fintype.card G : ℝ) ^ 3 ≤ E.card := by
    have h := hdef
    rw [defectDensity_eq, le_div_iff₀ (by positivity)] at h
    exact h
  have hpθ : (p : ℝ) ^ (-B) ≤ θ := by
    have h1 : (p : ℝ) ^ (-B) ≤ (p : ℝ) ^ (-Real.logb p (1 / θ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le (by rw [hB]; linarith)
    have h2 : (p : ℝ) ^ (-Real.logb p (1 / θ)) = θ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_logb (by linarith) hp1.ne' (by positivity)]
      simp
    linarith
  have hpE : (p : ℝ) ^ (-B) * (Fintype.card G : ℝ) ^ 3 ≤ E.card :=
    le_trans (mul_le_mul_of_nonneg_right hpθ (by positivity)) hEθ
  have hEG : (E.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by
    have : E.card ≤ Fintype.card (G × G × G) := Finset.card_le_univ _
    simp only [Fintype.card_prod] at this
    exact_mod_cast (this.trans (by rw [pow_succ, pow_succ, pow_one]; ring_nf; rfl))
  -- S0: the chart
  obtain ⟨X, _, _, _, tp, Φ, ψd, hΦ, hkill, hpr, hdom⟩ :=
    hD0 G V T hT E r (fun q hq => (hEmem q hq).2.2.2.2)
  have : Finite (V (Fin.last d) →ₗ[ZMod p] ZMod p) := by
    have : Module.Finite (ZMod p) (V (Fin.last d)) := Module.Finite.of_finite
    exact Module.finite_of_finite (ZMod p)
  -- S1: cells at every probe
  have hcells : ∀ v : X, ∃ lab : G × G × G → (G →ᵃ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p)),
      HasCells p (E.filter fun q => Φ q.1 v + Φ q.2.1 v = Φ q.2.2 v +
        Φ (q.1 + q.2.1 - q.2.2) v) (fun h => Φ h v) (E.card : ℝ) B Cc lab := by
    intro v
    refine hCc G (V (Fin.last d) →ₗ[ZMod p] ZMod p) H (fun h => Φ h v) _ (E.card : ℝ) B hB0
      hpE hEG ?_ ?_
    · exact_mod_cast Finset.card_filter_le _ _
    · intro q hq
      obtain ⟨hqE, hrel⟩ := Finset.mem_filter.1 hq
      have := hEmem q hqE
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, hrel⟩
  -- S2: random chart and tail integration
  obtain ⟨q0, ψ0, hψ0, C, hgpos, hsum⟩ :=
    hT2 G (fun i : Fin d => V i.castSucc) X tp (V (Fin.last d)) Φ H E B (D0 * (1 + r)) hB0 hpE
      (fun q hq => ⟨(hEmem q hq).1, (hEmem q hq).2.1, (hEmem q hq).2.2.1, (hEmem q hq).2.2.2.1⟩)
      ψd hkill hdom hcells
  -- S3: multilinearization
  obtain ⟨A, hA⟩ := hS3 (fun i : Fin d => V i.castSucc) (G × ZMod p)
    (V (Fin.last d) →ₗ[ZMod p] ZMod p) C
  -- the chart-composed table of `(d+1)`-forms
  obtain ⟨F', hF'⟩ : ∃ F' : G → (∀ i, V i) → ZMod p,
      ∀ h x, F' h x = Φ h (ψ0 (tp (Fin.init x))) (x (Fin.last d)) := ⟨_, fun _ _ => rfl⟩
  have hF'form : ∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (F' h) := by
    intro h
    have := isFormOn_snoc (p := p) V ((Φ h ∘ₗ ψ0).compMultilinearMap tp)
    have e : F' h = fun x => ((Φ h ∘ₗ ψ0).compMultilinearMap tp) (Fin.init x) (x (Fin.last d)) :=
      funext fun x => hF' h x
    rw [e]; exact this
  have hfilt : ∀ u : (∀ i : Fin d, V i.castSucc),
      (H.filter fun h => ∀ w, F' h (Fin.snoc (α := V) u w) = C u (h, 1) w) =
        H.filter fun h => Φ h (ψ0 (tp u)) = C u (h, 1) := by
    intro u
    refine Finset.filter_congr fun h _ => ?_
    simp only [hF', Fin.init_snoc, Fin.snoc_last]
    exact ⟨fun hh => LinearMap.ext hh, fun hh w => by rw [hh]⟩
  have hgle : ∀ u : (∀ i : Fin d, V i.castSucc),
      (((H.filter fun h => Φ h (ψ0 (tp u)) = C u (h, 1)).card : ℝ) / Fintype.card G) ≤ 1 := by
    intro u
    rw [div_le_one hG0]
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_univ _)
  have ha : 0 ≤ 𝔼 u : (∀ i : Fin d, V i.castSucc), Real.logb p
      (1 / (((H.filter fun h => Φ h (ψ0 (tp u)) = C u (h, 1)).card : ℝ) / Fintype.card G)) :=
    Finset.expect_nonneg fun u _ => Real.logb_nonneg hp1 (one_le_one_div (hgpos u) (hgle u))
  have hs : 0 ≤ ∑ i : Fin d, 𝔼 u : (∀ i : Fin d, V i.castSucc), 𝔼 x : V i.castSucc,
      (lrank (C u + C (Function.update u i x) - C (Function.update u i (u i + x))) : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.expect_nonneg fun u _ =>
      Finset.expect_nonneg fun x _ => Nat.cast_nonneg _
  -- S4: Cauchy-Schwarz classification and fixing h0
  have hDB : ((D0 * (1 + r) : ℕ) : ℝ) ≤ D0 * B := by
    push_cast
    exact mul_le_mul_of_nonneg_left hB1 hD0'
  set K : ℝ := (K1 + 1) * (K2 * (B + ((D0 * (1 + r) : ℕ) : ℝ))) with hK
  have hKB : K ≤ ((K1 + 1) * K2 * (1 + D0)) * B := by
    rw [hK]
    have : K2 * (B + ((D0 * (1 + r) : ℕ) : ℝ)) ≤ K2 * ((1 + D0) * B) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hK2.le
    calc (K1 + 1) * (K2 * (B + ((D0 * (1 + r) : ℕ) : ℝ))) ≤ (K1 + 1) * (K2 * ((1 + D0) * B)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have hK0 : 0 ≤ K := by
    rw [hK]; have : (0 : ℝ) ≤ ((D0 * (1 + r) : ℕ) : ℝ) := Nat.cast_nonneg _
    positivity
  have hKexp : (𝔼 u : (∀ i : Fin d, V i.castSucc), ((lrank (C u - A u) : ℝ) +
      Real.logb p (1 / (((H.filter fun h => ∀ w, F' h (Fin.snoc (α := V) u w) = C u (h, 1) w).card : ℝ) /
        Fintype.card G)))) ≤ K := by
    simp only [hfilt]
    rw [Finset.expect_add_distrib]
    have := hA
    nlinarith [hsum, ha, hs, hK1]
  obtain ⟨P, hPform, hPaff, hPbias⟩ := Fix.fix_h0_proof p d G V H F' hF'form C A K
    (by simpa only [hfilt] using hgpos) hKexp
  -- S5: threshold, Chen-Ye, restoring `T_h`
  set ε0 : ℝ := (p : ℝ) ^ (-(2 * K)) with hε0
  have hε0pos : 0 < ε0 := Real.rpow_pos_of_pos (by linarith) _
  set H' : Finset G := H.filter fun h =>
    ε0 / 2 ≤ (RestrictedAPInverse.bias p (fun x => F' h x - P h x)).re with hH'
  set Kc : ℝ := (K1 + 1) * K2 * (1 + D0) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hCB : 2 * K + 1 ≤ (2 * Kc + 1) * B := by nlinarith
  refine ⟨P, H', Finset.filter_subset _ _, hPform, hPaff, ?_, ?_⟩
  · have h1 : ∑ h : G, (if h ∈ H then
        (RestrictedAPInverse.bias p (fun x => F' h x - P h x)).re else 0) ≤
        ∑ h : G, ((if h ∈ H' then (1 : ℝ) else 0) + ε0 / 2) := by
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hH : h ∈ H
      · by_cases h' : h ∈ H'
        · have := bias_re_le_one (p := p) (fun x => F' h x - P h x)
          simp only [hH, h', ite_true]
          linarith
        · have : (RestrictedAPInverse.bias p (fun x => F' h x - P h x)).re < ε0 / 2 := by
            by_contra hc
            exact h' (Finset.mem_filter.2 ⟨hH, not_lt.1 hc⟩)
          simp only [hH, h', ite_true, ite_false]
          linarith
      · simp only [hH, ite_false]
        split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h1
    have h2 : ∑ h : G, (if h ∈ H' then (1 : ℝ) else 0) = H'.card := by
      rw [Finset.sum_boole]; simp
    rw [h2] at h1
    have h3 := hPbias
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, le_div_iff₀ hG0] at h3
    have h4 : ε0 / 2 ≤ (H'.card : ℝ) / Fintype.card G := by
      rw [le_div_iff₀ hG0]
      simp only [nsmul_eq_mul] at h1
      nlinarith
    refine le_trans ?_ h4
    have h5 : (p : ℝ) ^ (-(2 * K + 1)) ≤ ε0 / 2 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_add (by linarith), Real.rpow_one, hε0,
        Real.rpow_neg (by linarith)]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hpos : 0 < ((p : ℝ) ^ (2 * K)) := Real.rpow_pos_of_pos (by linarith) _
      rw [mul_inv]
      have h2' : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hp2
      calc ((p : ℝ) ^ (2 * K))⁻¹ * (p : ℝ)⁻¹ ≤ ((p : ℝ) ^ (2 * K))⁻¹ * (1 / 2) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = ((p : ℝ) ^ (2 * K))⁻¹ / 2 := by ring
    refine le_trans ?_ h5
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have hC : 2 * K + 1 ≤ (2 * Kc + 1 + D0 + Cy * (2 * Kc + 1)) * B := by
      have hB' : 0 ≤ B := by linarith
      have h0 : 0 ≤ (D0 + Cy * (2 * Kc + 1)) * B := by positivity
      have e : (2 * Kc + 1 + D0 + Cy * (2 * Kc + 1)) * B =
          (2 * Kc + 1) * B + (D0 + Cy * (2 * Kc + 1)) * B := by ring
      linarith
    linarith
  · intro h hh
    obtain ⟨hhH, hbias⟩ := Finset.mem_filter.1 hh
    have hform1 : RestrictedAPInverse.IsFormOn p Finset.univ (fun x => T h x - F' h x) :=
      isFormOn_sub (hT h) (hF'form h)
    have hform2 : RestrictedAPInverse.IsFormOn p Finset.univ (fun x => F' h x - P h x) :=
      isFormOn_sub (hF'form h) (hPform h)
    have hform3 : RestrictedAPInverse.IsFormOn p Finset.univ (fun x => T h x - P h x) :=
      isFormOn_sub (hT h) (hPform h)
    have e : (fun x => (T h x - F' h x) + (F' h x - P h x)) = fun x => T h x - P h x :=
      funext fun x => by ring
    have hform3' : RestrictedAPInverse.IsFormOn p Finset.univ
        (fun x => (T h x - F' h x) + (F' h x - P h x)) := by rw [e]; exact hform3
    have hadd := CFProofs.prank_add_le (by omega : 2 ≤ d + 1) _ _ hform1 hform2 hform3'
    rw [e] at hadd
    have hb1 : prank p (fun x => T h x - F' h x) ≤ D0 * (1 + r) := by
      have := hpr q0 ψ0 hψ0 h
      have e2 : (fun x => T h x - F' h x) =
          fun x : (∀ i, V i) => T h x - Φ h (ψ0 (tp (Fin.init x))) (x (Fin.last d)) :=
        funext fun x => by rw [hF']
      rw [e2]; exact this
    have hcyh := (hcy p V (fun x => F' h x - P h x) hform2).2
    have hpos : 0 < ε0 / 2 := by positivity
    have harank : RestrictedAPInverse.arank p (fun x => F' h x - P h x) ≤ 2 * K + 1 := by
      unfold RestrictedAPInverse.arank
      have h6 := Real.logb_le_logb_of_le hp1 hpos hbias
      rw [Real.logb_div hε0pos.ne' two_ne_zero, hε0, Real.logb_rpow (by linarith) hp1.ne'] at h6
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have h7 : Real.logb p 2 ≤ 1 := by
        have := Real.logb_le_logb_of_le hp1 two_pos hp2
        rwa [Real.logb_self_eq_one hp1] at this
      linarith
    have hcast : (prank p (fun x => T h x - P h x) : ℝ) ≤ D0 * (1 + r) +
        Cy * (2 * K + 1) := by
      have h8 : (prank p (fun x => T h x - P h x) : ℝ) ≤
          (prank p (fun x => T h x - F' h x) : ℝ) + prank p (fun x => F' h x - P h x) := by
        exact_mod_cast hadd
      have h9 : (prank p (fun x => T h x - F' h x) : ℝ) ≤ D0 * (1 + r) := by exact_mod_cast hb1
      have h10 : (prank p (fun x => F' h x - P h x) : ℝ) ≤ Cy * (2 * K + 1) :=
        hcyh.trans (mul_le_mul_of_nonneg_left harank hCy.le)
      linarith
    refine hcast.trans ?_
    have hB' : 0 ≤ B := by linarith
    have h11 : (D0 : ℝ) * (1 + r) ≤ D0 * B := mul_le_mul_of_nonneg_left hB1 hD0'
    have h12 : Cy * (2 * K + 1) ≤ Cy * ((2 * Kc + 1) * B) :=
      mul_le_mul_of_nonneg_left hCB hCy.le
    have e : (2 * Kc + 1 + D0 + Cy * (2 * Kc + 1)) * B =
        (2 * Kc + 1) * B + D0 * B + Cy * ((2 * Kc + 1) * B) := by ring
    linarith

-- `affine_fit_final` moved to `RestrictedKAP/PIT/RanFinalProved.lean`.

end RestrictedKAP.PIT.AffineSteps
