module

public import RestrictedAPInverse.Mil26F.ZeroSetsGlobal
public import RestrictedAPInverse.Mil26F.ZeroSetsCube
public import RestrictedAPInverse.Mil26E.DenseLowCodim
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# [Mil26] §8: the lemma on MM-`r`-maps with dense zero sets

Lemma `Mil26.mmrmapszerosetslemma` (arXiv:2609.33733v2/multihom2.tex L1984-L1993) and its steps:
the cube count (L1990-L1993) and the conclusion (L1992-L1993). The global extension is `mmr_global_extension` and
the layer pigeonhole is the repaired `layer_pigeonhole_repaired`, both in `ZeroSetsGlobal.lean`.
The cube step is `key_cube` (`ZeroSetsCube.lean`) together with the box-norm lower bound `Mil26E.cube_count_le`.

* `densetolowcodim_anyH`: `Mil26E.densetolowcodim_map` for an arbitrary `F_p`-module `H` (finite-image reduction);
* `mmrmapszerosetslemma`: the lemma. **Constants.** `C, D > 0` depend on `k` only and are chosen before `p`; the bound is
  `C (log p) (r + log (2/c))^D`. The factor `log p` is the one of the source's "`O(1)` depends on `p, k`": the density
  of the dense set is `(c p^{-(kr+s)})^{2^k}`, and `Mil26E.densetolowcodim_map` is stated with the natural logarithm.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

/-- The arithmetic of the conclusion: `s + K log (2 ρ⁻¹) ≤ C (log p) (r + log (2/c))^{D₀+1}` for
`ρ = (c p^{-(kr+s)})^{2^k}` and `s ≤ C₀ (2r)^{D₀}`. -/
lemma log_two_arith (k : ℕ) (C0 D0 K : ℝ) (hC0 : 0 < C0) (hD0 : 0 < D0) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), 2 ≤ p → ∀ (r : ℕ) (c : ℝ), 0 < c → c ≤ 1 → ∀ s : ℕ,
      (s : ℝ) ≤ C0 * (2 * (r : ℝ)) ^ D0 →
      (s : ℝ) + K * Real.log (2 * ((c * ((p : ℝ) ^ (k * r + s))⁻¹) ^ 2 ^ k)⁻¹) ≤
        C * Real.log p * ((r : ℝ) + Real.log (2 / c)) ^ (D0 + 1) := by
  set a : ℝ := Real.log 2 with ha
  have ha0 : 0 < a := Real.log_pos (by norm_num)
  set D : ℝ := D0 + 1 with hD
  have hD0' : 0 < D := by linarith
  set m_s : ℝ := C0 * 2 ^ D0 / a with hms
  set m_1 : ℝ := (a ^ D)⁻¹ with hm1
  set m_t : ℝ := (a ^ D0)⁻¹ with hmt
  have hms0 : 0 < m_s := by positivity
  have hm10 : 0 < m_1 := by positivity
  have hmt0 : 0 < m_t := by positivity
  refine ⟨m_s / a + K * (m_1 + 2 ^ k * (m_t / a + k * m_t + m_s)), by positivity, ?_⟩
  intro p hp r c hc hc1 s hs
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set lp : ℝ := Real.log p with hlp
  have hlpa : a ≤ lp := by
    rw [ha, hlp]; exact Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hlp0 : 0 < lp := lt_of_lt_of_le ha0 hlpa
  set L : ℝ := Real.log (2 / c) with hL
  have hLa : a ≤ L := by
    rw [ha, hL]; exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc]; linarith)
  have hcL : Real.log c⁻¹ ≤ L := by
    rw [hL, Real.log_inv, div_eq_mul_inv, Real.log_mul (by norm_num) (by positivity), Real.log_inv, ← ha]
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set t : ℝ := (r : ℝ) + L with ht
  have hta : a ≤ t := by rw [ht]; linarith
  have ht0 : 0 < t := lt_of_lt_of_le ha0 hta
  have hrt : (r : ℝ) ≤ t := by rw [ht]; linarith
  have hLt : L ≤ t := by rw [ht]; linarith
  set u : ℝ := t ^ D with hu
  have hu0 : 0 < u := by positivity
  have hu1 : 1 ≤ m_1 * u := by
    rw [hm1, hu, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow ha0.le hta hD0'.le
  have hDt : t ^ D = t ^ D0 * t := by rw [hD, Real.rpow_add ht0, Real.rpow_one]
  have hu2 : t ≤ m_t * u := by
    rw [hmt, hu, inv_mul_eq_div, le_div_iff₀ (by positivity), hDt, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha0.le hta hD0.le) ht0.le
  have hu3 : (s : ℝ) ≤ m_s * u := by
    have h1 : (s : ℝ) ≤ C0 * 2 ^ D0 * r ^ D0 := by
      refine hs.trans ?_
      rw [Real.mul_rpow (by norm_num) hr0, mul_assoc]
    have h2 : (r : ℝ) ^ D0 ≤ t ^ D0 := Real.rpow_le_rpow hr0 hrt hD0.le
    have h3 : t ^ D0 * a ≤ u := by
      rw [hu, hDt]; exact mul_le_mul_of_nonneg_left hta (by positivity)
    have h4 : t ^ D0 ≤ u / a := by rw [le_div_iff₀ ha0]; exact h3
    calc (s : ℝ) ≤ C0 * 2 ^ D0 * t ^ D0 := h1.trans (by gcongr)
      _ ≤ C0 * 2 ^ D0 * (u / a) := by gcongr
      _ = m_s * u := by rw [hms]; ring
  have hlog : Real.log (2 * ((c * ((p : ℝ) ^ (k * r + s))⁻¹) ^ 2 ^ k)⁻¹) =
      a + 2 ^ k * (Real.log c⁻¹ + ((k : ℝ) * r + s) * lp) := by
    rw [← inv_pow, mul_inv, inv_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hB : Real.log (2 * ((c * ((p : ℝ) ^ (k * r + s))⁻¹) ^ 2 ^ k)⁻¹) ≤
      lp * (1 + 2 ^ k * (t / a + k * t + s)) := by
    rw [hlog]
    have h1 : Real.log c⁻¹ ≤ t * lp / a := by
      rw [le_div_iff₀ ha0]
      calc Real.log c⁻¹ * a ≤ t * a := by gcongr; exact hcL.trans hLt
        _ ≤ t * lp := by gcongr
    have h2 : ((k : ℝ) * r + s) * lp ≤ ((k : ℝ) * t + s) * lp := by gcongr
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    have : 2 ^ k * (Real.log c⁻¹ + ((k : ℝ) * r + s) * lp) ≤ 2 ^ k * (t * lp / a + ((k : ℝ) * t + s) * lp) := by
      gcongr
    calc a + 2 ^ k * (Real.log c⁻¹ + ((k : ℝ) * r + s) * lp) ≤ lp + 2 ^ k * (t * lp / a + ((k : ℝ) * t + s) * lp) := by
          linarith
      _ = lp * (1 + 2 ^ k * (t / a + k * t + s)) := by ring
  have hsa : (s : ℝ) ≤ s * lp / a := by
    rw [le_div_iff₀ ha0]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hBnn : 0 ≤ lp * (1 + 2 ^ k * (t / a + k * t + s)) := by positivity
  calc (s : ℝ) + K * Real.log (2 * ((c * ((p : ℝ) ^ (k * r + s))⁻¹) ^ 2 ^ k)⁻¹)
      ≤ s * lp / a + K * (lp * (1 + 2 ^ k * (t / a + k * t + s))) := by gcongr
    _ = lp * ((s : ℝ) / a + K * (1 + 2 ^ k * (t / a + k * t + s))) := by ring
    _ ≤ lp * ((m_s * u) / a + K * (m_1 * u + 2 ^ k * ((m_t * u) / a + k * (m_t * u) + m_s * u))) := by
        gcongr
    _ = (m_s / a + K * (m_1 + 2 ^ k * (m_t / a + k * m_t + m_s))) * lp * u := by ring

section Main

open Classical in
/-- `Mil26E.densetolowcodim_map` for an arbitrary `F_p`-module `H`: the values of `Φ` lie in the finite submodule they span. -/
theorem densetolowcodim_anyH (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (G : Fin n → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (Φ : (∀ i, G i) → H), IsMultilinearOn Set.univ Φ → ∀ c : ℝ, 0 < c →
      c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun x => Φ x = 0).card : ℝ) →
      ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧ (R : ℝ) ≤ C * Real.log (2 * c⁻¹) ∧
        γ.zeroSet ⊆ {x | Φ x = 0} := by
  obtain ⟨C, hC, h⟩ := Mil26E.densetolowcodim_map n
  refine ⟨C, hC, ?_⟩
  intro p _ G _ _ _ H _ _ Φ hΦ c hc hZ
  let H' : Submodule (ZMod p) H := Submodule.span (ZMod p) (Set.range Φ)
  have : FiniteDimensional (ZMod p) H' := FiniteDimensional.span_of_finite (ZMod p) (Set.finite_range Φ)
  have : Finite H' := Module.finite_of_finite (ZMod p)
  let Φ' : (∀ i, G i) → H' := fun x => ⟨Φ x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hΦ' : IsMultilinearOn Set.univ Φ' := by
    intro i x a b h1 h2 h3
    exact Subtype.ext (hΦ i x a b h1 h2 h3)
  have hz : ∀ x, Φ' x = 0 ↔ Φ x = 0 := fun x => by
    constructor
    · intro h0; exact congrArg Subtype.val h0
    · intro h0; exact Subtype.ext h0
  obtain ⟨R, γ, hγh, hR, hγ⟩ := h (Fin n) (Fintype.card_fin n) p G H' Φ' hΦ' c hc
    (by convert hZ using 3; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz])
  exact ⟨R, γ, hγh, hR, fun x hx => (hz x).1 (hγ hx)⟩

lemma isHomogeneous_append {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {r s : ℕ}
    {β : MixedLinearMap p G r} {γ : MixedLinearMap p G s} (hβ : β.IsHomogeneous) (hγ : γ.IsHomogeneous) :
    (β.append γ).IsHomogeneous := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hβ j
  · simpa [MixedLinearMap.append] using hγ j

open Classical in
/-- **`Mil26.mmrmapszerosetslemma`** ([Mil26] L1984-L1993). Let `V = {β = 0} ⊆ G_{[k]}` be a homogeneous multilinear variety
of codimension `r`, `φ` an MM-`r`-map on `V`, and `c > 0` with `|Z(φ)| ≥ c |V|`. Then `Z(φ)` contains a homogeneous multilinear
variety of codimension at most `C (log p) (r + log (2/c))^D`, `C, D > 0` depending on `k` only. -/
theorem mmrmapszerosetslemma (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (r : ℕ) (φ : MMMap p G H r),
        φ.dom.IsHomogeneous → ∀ c : ℝ, 0 < c →
        c * ((Finset.univ.filter fun x => x ∈ φ.dom.zeroSet).card : ℝ) ≤
          ((Finset.univ.filter fun x => x ∈ φ.dom.zeroSet ∧ φ.toFun x = 0).card : ℝ) →
        ∃ (R : ℕ) (γ : MixedLinearMap p G R), γ.IsHomogeneous ∧
          (R : ℝ) ≤ C * Real.log p * ((r : ℝ) + Real.log (2 / c)) ^ D ∧
          γ.zeroSet ⊆ {x | x ∈ φ.dom.zeroSet ∧ φ.toFun x = 0} := by
  obtain ⟨C0, D0, hC0, hD0, hext⟩ := mmr_global_extension k
  obtain ⟨K, hK, hdense⟩ := densetolowcodim_anyH k
  obtain ⟨C, hCpos, harith⟩ := log_two_arith k C0 D0 K hC0 hD0 hK
  refine ⟨C, D0 + 1, hCpos, by linarith, ?_⟩
  intro p _ G _ _ _ H _ _ r φ hφh c hc hZ
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨Φ, hΦ, s, α, hαh, hs, hαΦ⟩ := hext p G H r φ hφh
  have : ∀ i, Nonempty (G i) := fun i => ⟨0⟩
  have : Nonempty (∀ i, G i) := ⟨0⟩
  set N : ℕ := Fintype.card (∀ i, G i) with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  set Zset : Finset (∀ i, G i) := Finset.univ.filter fun x => x ∈ φ.dom.zeroSet ∧ φ.toFun x = 0 with hZset
  have hc1 : c ≤ 1 := by
    have h0 : (0 : ∀ i, G i) ∈ (Finset.univ.filter fun x => x ∈ φ.dom.zeroSet) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, MixedLinearMap.zero_mem_zeroSet hφh⟩
    have hV0 : (0 : ℝ) < ((Finset.univ.filter fun x => x ∈ φ.dom.zeroSet).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨_, h0⟩
    have hle : (Zset.card : ℝ) ≤ ((Finset.univ.filter fun x => x ∈ φ.dom.zeroSet).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun x hx => by
        rw [hZset, Finset.mem_filter] at hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.2.1⟩)
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨lam, hlam⟩ := layer_pigeonhole_repaired φ.dom hφh α Zset c hc.le hZ
  simp only [Fintype.card_fin] at hlam
  set T : Finset (∀ i, G i) := Zset.filter fun y => ∀ j, α.comp j y = lam j with hT
  set θ : ℝ := c * (((p : ℝ) ^ (k * r + s))⁻¹) with hθdef
  have hpos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hθ0 : 0 < θ := by positivity
  have hθT : θ * N ≤ T.card := hlam
  have hcube := Mil26E.cube_count_le T
  rw [Fintype.card_fin] at hcube
  have hθ1 : θ ≤ (T.card : ℝ) / N := by rw [le_div_iff₀ hN0]; exact hθT
  have hθp : θ ^ 2 ^ k ≤ ((T.card : ℝ) / N) ^ 2 ^ k := pow_le_pow_left₀ hθ0.le hθ1 _
  have hA : θ ^ 2 ^ k * (N : ℝ) ^ 2 ≤ Mil26E.cubeCount T := by
    have := hθp.trans hcube
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  set ZΦ : Finset (∀ i, G i) := Finset.univ.filter fun w => Φ w = 0 with hZΦ
  have hinj : Mil26E.cubeCount T ≤ ((Finset.univ : Finset (∀ i, G i)) ×ˢ ZΦ).card := by
    unfold Mil26E.cubeCount
    apply Finset.card_le_card_of_injOn (fun q => (q.2, q.1 - q.2))
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, hZΦ, Finset.mem_filter]
      refine key_cube φ.dom φ.toFun φ.isMultilinearOn α hαh Φ (fun x hx => ?_) lam q.1 q.2 fun I => ?_
      · obtain ⟨h1, h2⟩ := hαΦ hx
        exact ⟨h1, h2⟩
      · have := hq I
        simp only [hT, hZset, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine Prod.ext ?_ h1
      rw [h1] at h2
      exact sub_left_inj.1 h2
  have hB : (Mil26E.cubeCount T : ℝ) ≤ N * ZΦ.card := by
    have := hinj
    rw [Finset.card_product, Finset.card_univ (α := ∀ i, G i)] at this
    exact_mod_cast this
  have hZΦcard : θ ^ 2 ^ k * (N : ℝ) ≤ ZΦ.card := by
    have : θ ^ 2 ^ k * (N : ℝ) * N ≤ (ZΦ.card : ℝ) * N := by nlinarith
    exact le_of_mul_le_mul_right this hN0
  obtain ⟨R, γ, hγh, hR, hγ⟩ := hdense p G H Φ hΦ (θ ^ 2 ^ k) (by positivity) hZΦcard
  refine ⟨s + R, α.append γ, isHomogeneous_append hαh hγh, ?_, ?_⟩
  · push_cast
    have := harith p hp2 r c hc hc1 s hs
    have hθe : (θ ^ 2 ^ k) = (c * ((p : ℝ) ^ (k * r + s))⁻¹) ^ 2 ^ k := rfl
    rw [hθe] at hR
    linarith
  · intro x hx
    rw [MixedLinearMap.zeroSet_append] at hx
    obtain ⟨h1, h2⟩ := hαΦ hx.1
    refine ⟨h1, ?_⟩
    rw [← h2]
    exact hγ hx.2

end Main

end RestrictedAPInverse.Mil26F
