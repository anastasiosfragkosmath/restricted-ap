module

public import RestrictedAPInverse.Mil26F.Phase3AvgInst

/-!
# [Mil26] `inductivemlbogstep`, averaging choice: the set `A` and the maps `ψ_a`

Last step of the averaging of the proof of Proposition `inductivemlbogstep` (arXiv:2609.33733v2/multihom2.tex L1612-L1617, repaired),
on top of the choice `MLBogData.avg_choice_main` (`Phase3AvgInst`).

* `MLBogData.Uset lam ω a`: `U_a = ∩_i D̃_{a,x_i,y_i}` (L1614) as a set (the mixed-linear maps `D̃_{a,x_i,y_i}` have different
  numbers of components, so the intersection is taken at the level of zero sets);
* `MLBogData.RespU lam ω Ψ q`: the tuple `q` is variety-respected in the system `(ψ_a : U_a → H)`: `∑_j (-1)^j ψ_{q_j}(w) = 0` on
  `∩_j U_{q_j}`;
* `psi_exists`: for the data with `0 < ε ≤ 1/8`, `0 < η ≤ p^{-C(2 D₀ r + 1)}` (`C` depending on `k` only), `D₀ ≥ 1`, `I ≠ ∅`,
  `Adm`, `RespHyp`, `CondII`, `CondIII`, there are `ω = (x_i, y_i)_{i < 2D₀}`, a set `A ⊆ G₀` and maps `ψ_a` such that
  1. `|G₀| - |A| ≤ ((D₀+1)(2D₀(3ε+4η) + 2ε))|G₀|`;
  2. for `a ∈ A`, `ψ_a` is multilinear on `U_a` and equals `φ_{x_i+a} - φ_{x_i}` on `U_a ∩ Q_{a,x_i}` and `φ_{y_i+a} - φ_{y_i}`
     on `U_a ∩ Q_{a,y_i}`, for all `i < 2D₀` (so the `τ_{a,x_i,y_i}` agree on `U_a`);
  3. for `a ∈ A` fewer than `|G₀|/2` points `x` fail `RespTriple (a, x, x₁)` (`x₁ = (ω 0).1`), and for the other `x`,
     `ψ_a = φ_{x+a} - φ_x` on `U_a ∩ Q_{a,x₁} ∩ S_{x+a} ∩ S_x` (the repaired per-step relation);
  4. for each `dd ∈ [2, D₀]` at most `(D₀+1)(η + 2ε)|G₀|^{2dd-1}` additive `2dd`-tuples of `A` are not variety-respected in
     `(ψ_a)`.

**Deviations from the printed text.** `D₀ ≥ 1`, `ε ≤ 1/8`, `0 < η` (and `0 < ε`); the respectedness hypothesis for
`d' ∈ {2..2D₀}` and the repaired per-step relation; the threshold `η ≤ p^{-C(2D₀ r+1)}` is the combination of the
thresholds of `tau_exists`, `tau_agree`, `tau_alt_sum_zero` (with `n ≤ 2D₀`); the agreement is obtained through the pairs
`(0, j)` only (so `ψ_a := τ_{a,x_0,y_0}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Psi

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

namespace MLBogData

variable (d : MLBogData p k m r G₀ G) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))

/-- **`U_a = ∩_i D̃_{a,x_i,y_i}`** ([Mil26] L1614). -/
def Uset {n : ℕ} (ω : Fin n → G₀ × G₀) (a : G₀) : Set (∀ i, G i) :=
  {w | ∀ i, w ∈ (d.Dtil lam a (ω i).1 (ω i).2).zeroSet}

/-- The additive tuple `q` is variety-respected in the system `(ψ_a : U_a → H)` of the proposition's conclusion. -/
def RespU {n : ℕ} (ω : Fin n → G₀ × G₀) (Ψ : G₀ → (∀ i, G i) → H) {n' : ℕ} (q : Fin n' → G₀) : Prop :=
  ∀ w, (∀ j, w ∈ d.Uset lam ω (q j)) → ∑ j : Fin n', ((-1 : ℤ) ^ (j : ℕ)) • Ψ (q j) w = 0

end MLBogData

open Classical in
/-- **The averaging choice of `inductivemlbogstep`** ([Mil26] L1612-L1617): the set `A`, the maps `ψ_a` on `U_a`, and the
respectedness of the additive tuples of `A`; see the module docstring. -/
theorem psi_exists (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] (G : Fin k → Type)
      [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H]
      [Module (ZMod p) H] (m r : ℕ) (d : MLBogData p k m r G₀ G), d.I.Nonempty → d.Adm →
      ∀ {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (sp : QrSplit lam) (φ : G₀ → (∀ i, G i) → H)
      (X : Finset G₀), (∀ x ∈ X, IsMultilinearOn (d.Svar x).zeroSet (φ x)) →
      ∀ {ε η : ℝ} {D₀ : ℕ} (hD : 1 ≤ D₀), 0 < ε → ε ≤ 1 / 8 → 0 < η → η ≤ ((p : ℝ) ^ (C * (2 * D₀ * r + 1)))⁻¹ →
      d.RespHyp φ X ε D₀ → d.CondII X (lamSpan lam) η → d.CondIII X (lamSpan lam) η D₀ →
      ∃ (ω : Fin (2 * D₀) → G₀ × G₀) (A : Finset G₀) (ψ : G₀ → (∀ i, G i) → H),
        ((Fintype.card G₀ : ℝ) - A.card ≤
          (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * (Fintype.card G₀ : ℝ)) +
            2 * ((D₀ + 1) * ε * (Fintype.card G₀ : ℝ))) ∧
        (∀ a ∈ A, IsMultilinearOn (d.Uset lam ω a) (ψ a) ∧ ∀ i, ∀ w ∈ d.Uset lam ω a,
          (w ∈ (d.Qvar sp.mu a (ω i).1).zeroSet → ψ a w = φ ((ω i).1 + a) w - φ (ω i).1 w) ∧
          (w ∈ (d.Qvar sp.mu a (ω i).2).zeroSet → ψ a w = φ ((ω i).2 + a) w - φ (ω i).2 w)) ∧
        (∀ a ∈ A,
          2 * (((Finset.univ : Finset G₀).filter fun x => ¬ d.RespTriple φ X (a, x, (ω ⟨0, by omega⟩).1)).card : ℝ) <
            (Fintype.card G₀ : ℝ) ∧
          ∀ x, d.RespTriple φ X (a, x, (ω ⟨0, by omega⟩).1) → ∀ w ∈ d.Uset lam ω a,
            w ∈ (d.Qvar sp.mu a (ω ⟨0, by omega⟩).1).zeroSet → w ∈ (d.Svar (x + a)).zeroSet →
            w ∈ (d.Svar x).zeroSet → ψ a w = φ (x + a) w - φ x w) ∧
        ∀ (dd : ℕ), 2 ≤ dd → dd ≤ D₀ →
          (((Finset.univ : Finset (Fin (2 * dd) → G₀)).filter fun a =>
              altSum a = 0 ∧ (∀ i, a i ∈ A) ∧ ¬ d.RespU lam ω ψ a).card : ℝ) ≤
            (D₀ + 1) * ((η + 2 * ε) * (Fintype.card G₀ : ℝ) ^ (2 * dd - 1)) := by
  obtain ⟨C₁, hC₁⟩ := tau_exists k hk
  obtain ⟨C₂, hC₂⟩ := tau_agree k
  obtain ⟨C₃, hC₃⟩ := tau_alt_sum_zero k
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  intro p _ G₀ _ _ G _ _ _ H _ _ m r d hI hadm s lam sp φ X hφX ε η D₀ hD hε0 hε8 hη0 hη hR hII hIII
  obtain ⟨ω, h1, h2, h3⟩ := d.avg_choice_main φ X (lamSpan lam) hD hε0 hη0 hε8 hR hII hIII
  have hN0 : (0 : ℝ) < (Fintype.card G₀ : ℝ) := avg_card_G0_pos
  have hD2 : 0 < 2 * D₀ := by omega
  set i0 : Fin (2 * D₀) := ⟨0, hD2⟩ with hi0
  -- the thresholds
  have hη1 : η ≤ ((p : ℝ) ^ (C₁ * (r + 1)))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul (by omega) (by nlinarith)) hη
  have hη2 : η ≤ ((p : ℝ) ^ (C₂ * (2 * r + 1)))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul (by omega) (by nlinarith)) hη
  have hη3 : ∀ dd : ℕ, dd ≤ D₀ → η ≤ ((p : ℝ) ^ (C₃ * (2 * dd * r + 1)))⁻¹ := fun dd hdd =>
    inv_pow_anti (Nat.mul_le_mul (by omega) (by nlinarith)) hη
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  set cnt : G₀ → ℕ := fun a => ((Finset.univ : Finset G₀).filter fun x => ¬ d.RespTriple φ X (a, x, (ω i0).1)).card
    with hcnt
  set Bad : Finset G₀ := Finset.univ.filter fun a : G₀ => (∃ i, d.AvgBs φ X (lamSpan lam) η a (ω i)) ∨
    ∃ j : Fin (2 * D₀), j.val ≠ 0 ∧ d.AvgBp φ X (lamSpan lam) η a (ω ⟨0, by omega⟩) (ω j) with hBad
  set Bad2 : Finset G₀ := Finset.univ.filter fun a : G₀ => ¬ (2 * (cnt a : ℝ) < N) with hBad2
  set A : Finset G₀ := Finset.univ.filter fun a : G₀ => a ∉ Bad ∧ (2 * (cnt a : ℝ) < N) with hA
  -- counting
  have hsum : ∑ a, cnt a = (Finset.univ.filter fun e : G₀ × G₀ =>
      ¬ d.RespTriple φ X (e.1, e.2, (ω ⟨0, by omega⟩).1)).card := by
    simp only [hcnt, Finset.card_filter, Fintype.sum_prod_type, hi0]
  have hBad2c : (Bad2.card : ℝ) * (N / 2) ≤ (D₀ + 1) * (ε * N ^ 2) := by
    have h2' : (∑ a, (cnt a : ℝ)) ≤ (D₀ + 1) * (ε * N ^ 2) := by
      rw [← Nat.cast_sum, hsum]; exact h2
    calc (Bad2.card : ℝ) * (N / 2) = ∑ _a ∈ Bad2, N / 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Bad2, (cnt a : ℝ) := Finset.sum_le_sum fun a ha => by
          simp only [hBad2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
          linarith
      _ ≤ ∑ a, (cnt a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := h2'
  have hBad2c' : (Bad2.card : ℝ) ≤ 2 * ((D₀ + 1) * ε * N) := by
    refine le_of_mul_le_mul_right ?_ hN0
    nlinarith [hBad2c]
  have hcov : (Finset.univ : Finset G₀) ⊆ A ∪ (Bad ∪ Bad2) := by
    intro a _
    by_cases ha : a ∈ Bad
    · simp [ha]
    · by_cases hb : 2 * (cnt a : ℝ) < N
      · simp [hA, ha, hb]
      · simp only [Finset.mem_union, hBad2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr hb)
  have hcard : N - A.card ≤ (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * N) +
      2 * ((D₀ + 1) * ε * N) := by
    have h0 := Finset.card_le_card hcov
    have h4 := (Finset.card_union_le A (Bad ∪ Bad2)).trans'
      h0
    have h5 := Finset.card_union_le Bad Bad2
    have h6 : (Fintype.card G₀ : ℝ) ≤ A.card + (Bad.card + Bad2.card) := by
      have : Fintype.card G₀ ≤ A.card + (Bad.card + Bad2.card) := by
        simp only [Finset.card_univ] at h4
        omega
      exact_mod_cast this
    have h1' : (Bad.card : ℝ) ≤ (D₀ + 1) * (2 * D₀ * ((ε + 3 * η) + (η + 2 * ε)) * N) := h1
    linarith
  -- the data of the triples
  have hnotBs : ∀ a ∈ A, ∀ i, ¬ d.AvgBs φ X (lamSpan lam) η a (ω i) := by
    intro a ha i
    have hA' : a ∉ Bad := (Finset.mem_filter.1 ha).2.1
    simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists] at hA'
    exact hA'.1 i
  have hnotBp : ∀ a ∈ A, ∀ j : Fin (2 * D₀), j.val ≠ 0 →
      ¬ d.AvgBp φ X (lamSpan lam) η a (ω ⟨0, by omega⟩) (ω j) := by
    intro a ha j hj
    have hA' : a ∉ Bad := (Finset.mem_filter.1 ha).2.1
    simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists] at hA'
    exact fun h => hA'.2 j ⟨hj, h⟩
  have hτex : ∀ a ∈ A, ∀ j, ∃ τ, d.TauSpec lam sp φ a (ω j).1 (ω j).2 τ := by
    intro a ha j
    obtain ⟨hrt, hg1, hg2⟩ := d.not_AvgBs φ X (lamSpan lam) η (hnotBs a ha j)
    obtain ⟨hxa, hx, hya, hy, hres⟩ := hrt
    refine hC₁ p G₀ G H m r d hI hadm lam sp φ X hφX η hη0 hη1 a _ _ hxa hx hya hy hres ?_
    by_cases hIu : d.I = Finset.univ
    · exact Or.inr ⟨hIu, hg2 hIu⟩
    · exact Or.inl ⟨hIu, hg1 hIu⟩
  have hex : ∀ a, ∃ τ : Fin (2 * D₀) → (∀ i, G i) → H,
      a ∈ A → ∀ j, d.TauSpec lam sp φ a (ω j).1 (ω j).2 (τ j) := by
    intro a
    by_cases ha : a ∈ A
    · choose τ hτ using hτex a ha
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h ha⟩
  choose τf hτf using hex
  -- agreement on `U_a`
  have hagr : ∀ a ∈ A, ∀ j, ∀ w ∈ d.Uset lam ω a, τf a i0 w = τf a j w := by
    intro a ha j w hw
    by_cases hj : j.val = 0
    · have : j = i0 := Fin.ext hj
      subst this
      rfl
    · obtain ⟨hu0, -, -⟩ := d.not_AvgBs φ X (lamSpan lam) η (hnotBs a ha i0)
      obtain ⟨huj, -, -⟩ := d.not_AvgBs φ X (lamSpan lam) η (hnotBs a ha j)
      obtain ⟨hg, hxr, hyr⟩ := d.not_AvgBp φ X (lamSpan lam) η hu0 huj (hnotBp a ha j hj)
      exact hC₂ p G₀ G H m r d hI hadm lam sp φ a _ _ _ _ η hη2 hg _ _ (hτf a ha i0) (hτf a ha j) hxr hyr w
        (hw i0) (hw j)
  refine ⟨ω, A, fun a => τf a i0, hcard, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨((hτf a ha i0).1).mono (fun w hw => hw i0), fun i w hw => ⟨fun hQ => ?_, fun hQ => ?_⟩⟩
    · show τf a i0 w = _
      rw [hagr a ha i w hw]
      exact (hτf a ha i).2.1 w (hw i) hQ
    · show τf a i0 w = _
      rw [hagr a ha i w hw]
      exact (hτf a ha i).2.2 w (hw i) hQ
  · intro a ha
    refine ⟨?_, fun x hx w hw hQ hS1 hS2 => ?_⟩
    · exact (Finset.mem_filter.1 ha).2.2
    · have hw0 := hw i0
      obtain ⟨hS3, hS4⟩ := MLBogData.mem_Svar_of_Dtil_Q (d := d) sp.bs sp.hl sp.hm hw0 hQ
      have hres := hx.2.2.2.2 w (fun j => by fin_cases j <;> simp [hS1, hS2, hS3, hS4])
      have hpsi : τf a i0 w = φ ((ω i0).1 + a) w - φ (ω i0).1 w := (hτf a ha i0).2.1 w hw0 hQ
      show τf a i0 w = _
      rw [hpsi]
      simp [Fin.sum_univ_four] at hres
      rw [← sub_eq_zero, ← neg_eq_zero, ← hres]
      abel
  · intro dd h2dd h3dd
    have hdd : 2 * dd ≤ 2 * D₀ := by omega
    refine le_trans ?_ (h3 dd h2dd h3dd)
    refine Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨hs, haA, hnr⟩ := ha
    refine ⟨hs, ?_⟩
    by_contra hBT
    apply hnr
    have hu : ∀ i, d.RespTriple φ X (a i, ω (Fin.castLE hdd i)) := fun i =>
      (d.not_AvgBs φ X (lamSpan lam) η (hnotBs (a i) (haA i) _)).1
    obtain ⟨hg, hx, hy⟩ := d.not_AvgBT φ X (lamSpan lam) η hu hBT
    intro w hw
    have key := hC₃ p G₀ G H m r d hI hadm lam sp φ (2 * dd) (fun i => (a i, ω (Fin.castLE hdd i))) η
      (hη3 dd h3dd) hg (fun i => τf (a i) (Fin.castLE hdd i)) (fun i => hτf (a i) (haA i) _) hx hy w
      ((MLBogData.mem_zeroSet_DtilTup d lam _ w).2 (fun i => hw i (Fin.castLE hdd i)))
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact hagr (a i) (haA i) _ w (hw i)

end Psi

end RestrictedAPInverse.Mil26F
