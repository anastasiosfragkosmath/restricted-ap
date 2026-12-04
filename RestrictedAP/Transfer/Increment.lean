module

public import RestrictedAP.Transfer.Step1
public import RestrictedAP.Transfer.Local
public import RestrictedAP.Prob.Chernoff
public import RestrictedAP.Prob.Parameters
public import RestrictedAP.Basic.GowersNorm
public import RestrictedAP.Toolbox.GowersRecursion
public import RestrictedAP.Comb.Embedding
public import RestrictedAP.Frozen.HasInverseBound
public import RestrictedAP.Frozen.RestrictedAPDensity
import Mathlib.Algebra.BigOperators.Expect

/-!
# Proposition 5.1: density-increment transfer (conditional on Theorem 3.1)

Lines 1372-1576. The conclusion of Theorem 3.1 enters as the hypothesis `LocalCubeConclusion p k`;
everything else (Steps 1-5) is proved here.
-/

@[expose] public section

open scoped BigOperators

namespace RestrictedAP

/-- A weighted average (weights `≥ 0` of total mass `≤ 1`) that is at least `Δ > 0` is attained on
an atom of positive weight. -/
theorem exists_pos_weight_ge {ι : Type*} [Fintype ι] (w F : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i ≤ 1) {Δ : ℝ} (hΔ : 0 < Δ) (h : Δ ≤ ∑ i, w i * F i) :
    ∃ i, 0 < w i ∧ Δ ≤ F i := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i ∈ (Finset.univ : Finset ι), w i * F i ≤ w i * Δ := by
    intro i _
    rcases (hw i).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hcon i h0).le (hw i)
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i * F i := by
    by_contra hh
    push Not at hh
    have := Finset.sum_nonpos (s := Finset.univ) (f := fun i => w i * F i) fun i _ => hh i
    linarith
  have hwi : 0 < w i := by
    rcases (hw i).eq_or_lt with h0 | h0
    · rw [← h0] at hi; simp at hi
    · exact h0
  have h2 : w i * F i < w i * Δ := mul_lt_mul_of_pos_left (hcon i hwi) hwi
  have h3 := Finset.sum_lt_sum h1 ⟨i, Finset.mem_univ _, h2⟩
  rw [← Finset.sum_mul] at h3
  nlinarith

theorem sum_indReal {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) :
    ∑ x : Fin n → ZMod p, indReal A x = (A.card : ℝ) := by
  simp only [indReal, Finset.sum_boole]
  simp

theorem abs_indReal_sub_le {p n : ℕ} (A : Finset (Fin n → ZMod p)) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (x : Fin n → ZMod p) : |indReal A x - α| ≤ 1 := by
  unfold indReal
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- **Proposition 5.1 (density-increment transfer), with the pullback statement.** -/
theorem density_increment_of_localCube_free {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k)
    (hkp : k ≤ p) (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p k κ c₀ m₀)
    {n : ℕ} (A : Finset (Fin n → ZMod p)) (hA : IsRestrictedAPFree p k n A)
    (hα : 0 < (A.card : ℝ) / p ^ n)
    (hn : incrThreshold p k m₀ ((A.card : ℝ) / p ^ n) ≤ n) :
    ∃ (h : ℕ) (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p), IsCombDirections v ∧
      incrSigma p k c₀ κ * (n : ℝ) ^ κ ≤ h ∧
      (A.card : ℝ) / p ^ n + incrDelta I k ((A.card : ℝ) / p ^ n) ≤
        ((Finset.univ.filter fun t => affineCombMap a v t ∈ A).card : ℝ) / p ^ h ∧
      IsRestrictedAPFree p k h (Finset.univ.filter fun t => affineCombMap a v t ∈ A) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hθ0, hθ1⟩ := thetaPK_mem_Ioo hp2 hk
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = (A.card : ℝ) / (p : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hαdef] at hα hn ⊢
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one (by have : 0 < p := by omega
                              positivity)]
    have h : A.card ≤ p ^ n := by simpa [ZMod.card] using Finset.card_le_univ A
    exact_mod_cast h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hε0 : 0 < incrEps k α := by unfold incrEps; positivity
  have hε1 : incrEps k α ≤ 1 := by
    unfold incrEps
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [pow_le_one₀ hα.le hα1 (n := k)]
  have hbpos : 0 < incrB I k α := hIpos _ ⟨by unfold incrEps at hε0 ⊢; positivity, by linarith⟩
  -- the four entries of the threshold
  have hmax := Nat.ceil_le.1 hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hmax)
  have hn2 : 2 * (m₀ : ℝ) / thetaPK p k ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hmax)
  have hn3 : (Real.log 2 + ((k : ℝ) - 1) * Real.log (1 / α)) / Real.log k ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have hn4 : 8 / thetaPK p k * Real.log (4 / incrEps k α ^ (2 ^ (k - 1))) ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hmax)
  -- Step 1
  have hkn := two_le_of_threshold hk hα hn3
  obtain ⟨i, hi⟩ := exists_large_summand hk hkp hA hαdef hα hkn
  -- Step 2: the local cube inequality
  obtain ⟨f', hf'⟩ : ∃ f' : Fin k → (Fin n → ZMod p) → ℂ, f' = fun j =>
      if j < i then (fun x => ((indReal A x : ℝ) : ℂ))
      else if j = i then (fun x => ((indReal A x - α : ℝ) : ℂ)) else (fun _ => (α : ℂ)) :=
    ⟨_, rfl⟩
  rw [← hf'] at hi
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → ZMod p) → ℝ, g = fun x => indReal A x - α := ⟨_, rfl⟩
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x; rw [hgdef]; exact abs_indReal_sub_le A hα.le hα1 x
  have hind1 : ∀ x, |indReal A x| ≤ 1 := by
    intro x; unfold indReal; split_ifs <;> simp
  have hbd : ∀ j x, ‖f' j x‖ ≤ 1 := by
    intro j x
    rw [hf']
    dsimp only
    split_ifs
    · simpa [Complex.norm_real] using hind1 x
    · rw [Complex.norm_real, Real.norm_eq_abs]; have := hg1 x; rw [hgdef] at this; exact this
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]; exact hα1
  have hfi : f' i = fun x => ((g x : ℝ) : ℂ) := by
    rw [hf', hgdef]; simp
  have hFGM : incrEps k α ^ (2 ^ (k - 1)) ≤
      faceGowersMass p n (k - 1) (thetaPK p k) (fun x => ((g x : ℝ) : ℂ)) := by
    have := hLC n i f' hbd
    rw [hfi] at this
    exact (pow_le_pow_left₀ hε0.le hi _).trans this
  -- Step 2: faces carrying a large Gowers mass
  have hεM : 0 < incrEps k α ^ (2 ^ (k - 1)) := by positivity
  obtain ⟨gn, hgn⟩ : ∃ gn : ∀ S : Finset (Fin n), ((Sᶜ : Finset (Fin n)) → ZMod p) → ℝ,
      gn = fun S z => gowersNorm (k - 1) (faceRestrict S z (fun x => ((g x : ℝ) : ℂ))) :=
    ⟨_, rfl⟩
  have hFGM' : incrEps k α ^ (2 ^ (k - 1)) ≤ bernoulliMaskExpect n (thetaPK p k)
      (fun S => 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gn S z ^ (2 ^ (k - 1))) := by
    subst hgn; exact hFGM
  have hs1 : 1 ≤ k - 1 := by omega
  have hgn0 : ∀ S z, 0 ≤ gn S z := by
    intro S z; rw [hgn]
    exact (gowersCubeAvg_eq_ofReal (k - 1) hs1 _).1
  have hgn1 : ∀ S z, gn S z ≤ 1 := by
    intro S z; rw [hgn]
    refine gowersNorm_le_of_norm_le (k - 1) hs1 _ zero_le_one fun u => ?_
    unfold faceRestrict
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hg1 _
  have hM4 : (4 : ℝ) ≤ 2 ^ (2 ^ (k - 1)) := by
    have h1 : 2 ≤ 2 ^ (k - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hs1
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 ^ (k - 1)) := pow_le_pow_right₀ (by norm_num) h1
  have hgoodX : ∀ S z, incrEps k α ^ (2 ^ (k - 1)) / 2 ≤ gn S z ^ (2 ^ (k - 1)) →
      incrEps k α / 2 < gn S z := by
    intro S z h
    by_contra hle
    push Not at hle
    have h1 : gn S z ^ (2 ^ (k - 1)) ≤ (incrEps k α / 2) ^ (2 ^ (k - 1)) :=
      pow_le_pow_left₀ (hgn0 S z) hle _
    rw [div_pow] at h1
    have h2 : incrEps k α ^ (2 ^ (k - 1)) / 2 ^ (2 ^ (k - 1)) ≤
        incrEps k α ^ (2 ^ (k - 1)) / 4 :=
      div_le_div_of_nonneg_left hεM.le (by norm_num) hM4
    linarith
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ∀ S : Finset (Fin n), ((Sᶜ : Finset (Fin n)) → ZMod p) → ℝ,
      Gi = fun S z => if incrEps k α ^ (2 ^ (k - 1)) / 2 ≤ gn S z ^ (2 ^ (k - 1)) then 1 else 0 :=
    ⟨_, rfl⟩
  have hGi0 : ∀ S z, 0 ≤ Gi S z := by intro S z; rw [hGi]; dsimp only; split_ifs <;> simp
  have hGi1 : ∀ S z, Gi S z ≤ 1 := by intro S z; rw [hGi]; dsimp only; split_ifs <;> simp
  have hGile : ∀ S z, gn S z ^ (2 ^ (k - 1)) ≤ incrEps k α ^ (2 ^ (k - 1)) / 2 + Gi S z := by
    intro S z
    rw [hGi]; dsimp only
    split_ifs with h
    · have := pow_le_one₀ (hgn0 S z) (hgn1 S z) (n := 2 ^ (k - 1)); linarith
    · push Not at h; linarith
  have hconst : ∀ c : ℝ, bernoulliMaskExpect n (thetaPK p k) (fun _ => c) = c := by
    intro c
    have := bernoulliMaskExpect_const_mul n (thetaPK p k) c (fun _ => 1)
    simpa [bernoulliMaskExpect_one] using this
  have hPG : incrEps k α ^ (2 ^ (k - 1)) / 2 ≤ bernoulliMaskExpect n (thetaPK p k)
      (fun S => 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z) := by
    have h1 : bernoulliMaskExpect n (thetaPK p k)
        (fun S => 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gn S z ^ (2 ^ (k - 1))) ≤
        bernoulliMaskExpect n (thetaPK p k) (fun S => incrEps k α ^ (2 ^ (k - 1)) / 2 +
          𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z) := by
      refine bernoulliMaskExpect_mono hθ0.le hθ1.le fun S => ?_
      calc 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, gn S z ^ (2 ^ (k - 1))
          ≤ 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p,
              (incrEps k α ^ (2 ^ (k - 1)) / 2 + Gi S z) :=
            Finset.expect_le_expect fun z _ => hGile S z
        _ = incrEps k α ^ (2 ^ (k - 1)) / 2 + 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z := by
            rw [Finset.expect_add_distrib, Fintype.expect_const]
    rw [bernoulliMaskExpect_add, hconst] at h1
    linarith
  -- Step 2: the mask is large with high probability
  have hPL : bernoulliMaskExpect n (thetaPK p k)
      (fun S => if (S.card : ℝ) < thetaPK p k * n / 2 then (1 : ℝ) else 0) ≤
        incrEps k α ^ (2 ^ (k - 1)) / 4 := by
    refine (bernoulliMaskExpect_card_lt_half_le_exp n hθ0.le hθ1.le).trans ?_
    have hlog : Real.log (4 / incrEps k α ^ (2 ^ (k - 1))) ≤ thetaPK p k * n / 8 := by
      have h := hn4
      rw [div_mul_eq_mul_div, div_le_iff₀ hθ0] at h
      linarith
    calc Real.exp (-(thetaPK p k * n) / 8)
        = Real.exp (-(thetaPK p k * n / 8)) := by congr 1; ring
      _ ≤ Real.exp (-Real.log (4 / incrEps k α ^ (2 ^ (k - 1)))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = incrEps k α ^ (2 ^ (k - 1)) / 4 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hPGL : incrEps k α ^ (2 ^ (k - 1)) / 4 ≤ bernoulliMaskExpect n (thetaPK p k)
      (fun S => if (S.card : ℝ) < thetaPK p k * n / 2 then 0
        else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z) := by
    have h1 : bernoulliMaskExpect n (thetaPK p k)
        (fun S => 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z) ≤
        bernoulliMaskExpect n (thetaPK p k)
          (fun S => (if (S.card : ℝ) < thetaPK p k * n / 2 then 0
            else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z) +
            (if (S.card : ℝ) < thetaPK p k * n / 2 then (1 : ℝ) else 0)) := by
      refine bernoulliMaskExpect_mono hθ0.le hθ1.le fun S => ?_
      by_cases hL : (S.card : ℝ) < thetaPK p k * n / 2
      · simp only [hL, ite_true, zero_add]
        exact Finset.expect_le (by simp) (fun z _ => hGi1 S z) |>.trans (by simp)
      · simp [hL]
    rw [bernoulliMaskExpect_add] at h1
    linarith
  -- Step 3-4: per face data
  have hface : ∀ (S : Finset (Fin n)) (z : (Sᶜ : Finset (Fin n)) → ZMod p), ∃ e₁ e₂ : ℝ,
      ¬ ((S.card : ℝ) < thetaPK p k * n / 2) →
      (0 ≤ e₁ ∧ 0 ≤ e₂ ∧ e₁ - e₂ = 𝔼 u : S → ZMod p,
        g (fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩) ∧
      (incrEps k α / 2 < gn S z → I (incrEps k α / 2) ≤ e₁ + e₂) ∧
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ e₁ → ∃ (d : ℕ) (a : Fin n → ZMod p) (V : Fin d → Fin n → ZMod p),
        IsCombDirections V ∧ c₀ * (S.card : ℝ) ^ κ ≤ d ∧
          Δ ≤ 𝔼 u : Fin d → ZMod p, g (affineCombMap a V u)) := by
    intro S z
    by_cases hL : (S.card : ℝ) < thetaPK p k * n / 2
    · exact ⟨0, 0, fun h => absurd hL h⟩
    · have hnpos : (0 : ℝ) < n := by linarith
      have hm0 : (m₀ : ℝ) ≤ thetaPK p k * n / 2 := by
        have h := hn2
        rw [div_le_iff₀ hθ0] at h
        linarith
      have hS0 : m₀ ≤ S.card := by exact_mod_cast hm0.trans (not_lt.1 hL)
      have hS1 : 1 ≤ S.card := by
        have : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) (not_lt.1 hL)
        exact_mod_cast this
      obtain ⟨e₁, e₂, h1, h2, h3, h4, h5⟩ := face_data hpart hI g hg1
        (t := incrEps k α / 2) (by positivity) (by linarith) S hS0 hS1 z
      exact ⟨e₁, e₂, fun _ => ⟨h1, h2, h3, fun hh => h4 (by rw [hgn] at hh; exact hh), h5⟩⟩
  choose e₁ e₂ hE using hface
  have hmean0 : 𝔼 x : Fin n → ZMod p, g x = 0 := by
    rw [Finset.expect_eq_sum_div_card, hgdef]
    simp only [Finset.sum_sub_distrib, sum_indReal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    rw [hαdef]
    have : (0 : ℝ) < p ^ n := by have : 0 < p := by omega
                                 positivity
    field_simp
    simp
  -- Steps 3-4: global averaging over retained faces
  obtain ⟨E1, hE1⟩ : ∃ E1 : Finset (Fin n) → ℝ, E1 = fun S =>
      if (S.card : ℝ) < thetaPK p k * n / 2 then 0
      else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, e₁ S z := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : Finset (Fin n) → ℝ, E2 = fun S =>
      if (S.card : ℝ) < thetaPK p k * n / 2 then 0
      else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, e₂ S z := ⟨_, rfl⟩
  have hdiff : bernoulliMaskExpect n (thetaPK p k) E1 = bernoulliMaskExpect n (thetaPK p k) E2 := by
    have h0 : bernoulliMaskExpect n (thetaPK p k) (fun S => E1 S - E2 S) = 0 := by
      have : (fun S => E1 S - E2 S) = fun _ => (0 : ℝ) := by
        funext S
        rw [hE1, hE2]
        dsimp only
        by_cases hL : (S.card : ℝ) < thetaPK p k * n / 2
        · simp [hL]
        · simp only [hL, ite_false, ← Finset.expect_sub_distrib]
          have : ∀ z : (Sᶜ : Finset (Fin n)) → ZMod p, e₁ S z - e₂ S z =
              𝔼 u : S → ZMod p,
                g (fun i => if h : i ∈ S then u ⟨i, h⟩ else z ⟨i, Finset.mem_compl.mpr h⟩) :=
            fun z => (hE S z hL).2.2.1
          simp only [this]
          rw [expect_expect_face S g, hmean0]
      rw [this]
      simp [bernoulliMaskExpect_def]
    rw [bernoulliMaskExpect_sub] at h0
    linarith
  have hsumE : incrB I k α * (incrEps k α ^ (2 ^ (k - 1)) / 4) ≤
      bernoulliMaskExpect n (thetaPK p k) E1 + bernoulliMaskExpect n (thetaPK p k) E2 := by
    rw [← bernoulliMaskExpect_add]
    have h1 := bernoulliMaskExpect_const_mul n (thetaPK p k) (incrB I k α)
      (fun S => if (S.card : ℝ) < thetaPK p k * n / 2 then 0
        else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z)
    have h2 : bernoulliMaskExpect n (thetaPK p k) (fun S => incrB I k α *
        (if (S.card : ℝ) < thetaPK p k * n / 2 then 0
          else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z)) ≤
        bernoulliMaskExpect n (thetaPK p k) (fun S => E1 S + E2 S) := by
      refine bernoulliMaskExpect_mono hθ0.le hθ1.le fun S => ?_
      rw [hE1, hE2]
      dsimp only
      by_cases hL : (S.card : ℝ) < thetaPK p k * n / 2
      · simp [hL]
      · simp only [hL, ite_false]
        rw [← Finset.expect_add_distrib, Finset.mul_expect]
        refine Finset.expect_le_expect fun z _ => ?_
        obtain ⟨h1, h2, -, h4, -⟩ := hE S z hL
        rw [hGi]
        dsimp only
        split_ifs with hG
        · have := h4 (hgoodX S z hG)
          have hb : incrB I k α = I (incrEps k α / 2) := rfl
          rw [hb]; linarith
        · simp; linarith
    have h3 : incrB I k α * (incrEps k α ^ (2 ^ (k - 1)) / 4) ≤
        incrB I k α * bernoulliMaskExpect n (thetaPK p k)
          (fun S => if (S.card : ℝ) < thetaPK p k * n / 2 then 0
            else 𝔼 z : (Sᶜ : Finset (Fin n)) → ZMod p, Gi S z) :=
      mul_le_mul_of_nonneg_left hPGL hbpos.le
    linarith
  have hDpos : 0 < incrDelta I k α := by unfold incrDelta; positivity
  have hDle : incrDelta I k α ≤ bernoulliMaskExpect n (thetaPK p k) E1 := by
    unfold incrDelta
    linarith
  -- extraction of a face and a cell
  obtain ⟨S, hSw, hSE⟩ := exists_pos_weight_ge
    (fun S : Finset (Fin n) => thetaPK p k ^ S.card * (1 - thetaPK p k) ^ (n - S.card)) E1
    (fun S => by have := sub_pos.2 hθ1; positivity)
    (by have := bernoulliMaskExpect_one n (thetaPK p k)
        rw [bernoulliMaskExpect_def] at this
        simpa using this.le) hDpos hDle
  have hSL : ¬ ((S.card : ℝ) < thetaPK p k * n / 2) := by
    intro hL
    rw [hE1] at hSE
    simp only [hL, ite_true] at hSE
    linarith
  rw [hE1] at hSE
  simp only [hSL, ite_false] at hSE
  obtain ⟨z, -, hz⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hSE
  obtain ⟨d, a, V, hV, hd, hmean⟩ := (hE S z hSL).2.2.2.2 _ hDpos hz
  refine ⟨d, a, V, hV, ?_, ?_, hV.isRestrictedAPFree_pullback a hA⟩
  · -- dimension
    have h1 : incrSigma p k c₀ κ * (n : ℝ) ^ κ = c₀ * (thetaPK p k * n / 2) ^ κ := by
      unfold incrSigma
      rw [mul_assoc, ← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
      congr 2; ring
    rw [h1]
    refine le_trans ?_ hd
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (not_lt.1 hSL) hκ0.le) hc₀.le
  · -- density
    rw [hgdef] at hmean
    have h1 : 𝔼 u : Fin d → ZMod p, (indReal A (affineCombMap a V u) - α) =
        ((Finset.univ.filter fun t => affineCombMap a V t ∈ A).card : ℝ) / (p : ℝ) ^ d - α := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_eq_sum_div_card]
      congr 1
      simp only [indReal, Finset.sum_boole, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, Nat.cast_pow]
    simp only [] at hmean
    rw [h1] at hmean
    unfold incrDelta incrB at *
    linarith

/-- **Proposition 5.1 (density-increment transfer), conditional on Theorem 3.1.** If `A ⊆ 𝔽_p^n`
has density `α > 0`, is restricted-`k`-AP-free and `n ≥ B(α)`, then some affine combinatorial
subspace of dimension at least `σ n^κ` has `A`-density at least `α + Δ(α)`. -/
theorem density_increment_of_localCube {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p)
    (hLC : LocalCubeConclusion p k)
    {I : ℝ → ℝ} (hI : HasInverseBound p (k - 1) I) (hImono : MonotoneOn I (Set.Ioc 0 1))
    (hIpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < I t) (hIle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, I t ≤ t)
    {κ c₀ : ℝ} {m₀ : ℕ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hc₀ : 0 < c₀)
    (hpart : PartitionHyp p k κ c₀ m₀)
    {n : ℕ} (A : Finset (Fin n → ZMod p)) (hA : IsRestrictedAPFree p k n A)
    (hα : 0 < (A.card : ℝ) / p ^ n)
    (hn : incrThreshold p k m₀ ((A.card : ℝ) / p ^ n) ≤ n) :
    ∃ (h : ℕ) (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p), IsCombDirections v ∧
      incrSigma p k c₀ κ * (n : ℝ) ^ κ ≤ h ∧
      (A.card : ℝ) / p ^ n + incrDelta I k ((A.card : ℝ) / p ^ n) ≤
        ((Finset.univ.filter fun t => affineCombMap a v t ∈ A).card : ℝ) / p ^ h := by
  obtain ⟨h, a, v, h1, h2, h3, -⟩ := density_increment_of_localCube_free hk hkp hLC hI hImono
    hIpos hIle hκ0 hκ1 hc₀ hpart A hA hα hn
  exact ⟨h, a, v, h1, h2, h3⟩

end RestrictedAP
