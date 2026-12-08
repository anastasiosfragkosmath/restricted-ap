module

public import RestrictedAPInverse.Mil26F.Phase3TauAux
public import RestrictedAPInverse.Mil26E.VanishGlobal
public import RestrictedAPInverse.Mil26E.SimExtAll

/-!
# [Mil26] The `τ` extension claim (part 2) and the `τ` agreement claim

Claims of `inductivemlbogstep`: the `τ` extension claim (arXiv:2609.33733v2/multihom2.tex L1576-L1600) and
the `τ` agreement claim (L1604-L1611).

* `MLBogData.TauSpec φ lam sp a x y τ`: the properties of `τ_{a,x,y}` of the claim (L1576-L1580): `τ` is multilinear on
  `D̃_{a,x,y}`, equal to `φ_{x+a} - φ_x` on `D̃_{a,x,y} ∩ Q_{a,x}` and to `φ_{y+a} - φ_y` on `D̃_{a,x,y} ∩ Q_{a,y}`;
* `tau_alt_sum_zero` (**second part of the `τ` extension claim**, L1590-L1600): for a good tuple `q = (a_i, x_i, y_i)_{i ∈ [n]}`
  (`GoodTuple`, i.e. condition (iii)) such that the `2n`-tuples `xTup q`, `yTup q` are variety-respected, any maps `τ_i` with
  `TauSpec` satisfy `∑_i (-1)^i τ_i = 0` on `∩_i D̃_{a_i,x_i,y_i}`; the constant of the quasirandomness threshold is
  `η ≤ p^{-C (n r + 1)}` with `C` depending on `k` only (a compression of the variety removes the `m` padding components);
* `tau_agree` (**the `τ` agreement claim**, L1604-L1611): the case `n = 2`, `a_0 = a_1`: `τ_{a,x_0,y_0} = τ_{a,x_1,y_1}` on
  `D̃_{a,x_0,y_0} ∩ D̃_{a,x_1,y_1}` (the agreement is the alternating sum of length two; the quadruples
  `(x_i + a, x_i, x_j, x_j + a)` of the printed proof).

**Deviations.** (i) The range is `d = n/2 ∈ {1..D_0}`; the respectedness is needed for the `4d`-tuples
`xTup q`, `yTup q` (`d' = 2d ≤ 2D_0`). (ii) The tuple order. (iii) The statements are for a given tuple; the counting of the
exceptional tuples is not in this module. (iv) `Adm` (homogeneity of the data forms), `I ≠ ∅`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Alt

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

namespace MLBogData

variable (d : MLBogData p k m r G₀ G) {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p))

/-- **The properties of `τ_{a,x,y}`** ([Mil26] L1576-L1580). -/
def TauSpec (sp : QrSplit lam) (φ : G₀ → (∀ i, G i) → H) (a x y : G₀) (τ : (∀ i, G i) → H) : Prop :=
  IsMultilinearOn (d.Dtil lam a x y).zeroSet τ ∧
    (∀ w ∈ (d.Dtil lam a x y).zeroSet, w ∈ (d.Qvar sp.mu a x).zeroSet → τ w = φ (x + a) w - φ x w) ∧
    (∀ w ∈ (d.Dtil lam a x y).zeroSet, w ∈ (d.Qvar sp.mu a y).zeroSet → τ w = φ (y + a) w - φ y w)

end MLBogData

open Classical in
/-- **The `τ` extension claim of `inductivemlbogstep`, second part** ([Mil26] L1590-L1600). -/
theorem tau_alt_sum_zero (k : ℕ) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] (G : Fin k → Type)
      [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H]
      [Module (ZMod p) H] (m r : ℕ) (d : MLBogData p k m r G₀ G), d.I.Nonempty → d.Adm →
      ∀ {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (sp : QrSplit lam) (φ : G₀ → (∀ i, G i) → H)
      (n : ℕ) (q : Fin n → G₀ × G₀ × G₀) (η : ℝ), η ≤ ((p : ℝ) ^ (C * (n * r + 1)))⁻¹ →
      d.GoodTuple η (lamSpan lam) q → ∀ τ : Fin n → (∀ i, G i) → H,
      (∀ i, d.TauSpec lam sp φ (q i).1 (q i).2.1 (q i).2.2 (τ i)) → d.Resp φ (MLBogData.xTup q) → d.Resp φ (MLBogData.yTup q) →
      ∀ w ∈ (d.DtilTup lam q).zeroSet, ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • τ i w = 0 := by
  obtain ⟨C₂, hC₂⟩ := vanishingmmmaps (Fin k)
  refine ⟨20 * C₂, ?_⟩
  intro p _ G₀ _ _ G _ _ _ H _ _ m r d hI hadm s lam sp φ n q η hη hgood τ hτ hx hy w hw
  have hs : ∀ x, s x ≤ r := fun x => by have := sp.hst x; omega
  set W := d.DtilTup lam q with hW
  set F := d.Fall sp q with hF
  have hQR : IsQuasirandomMapWrt p η (Fin.append (famP F (fun σ => MLBogData.IsXRole σ.1))
      (famP F (fun σ => ¬ MLBogData.IsXRole σ.1))) (nzVar W) :=
    isQuasirandomMapWrt_famP F _ (nzVar W) η fun u hu =>
      MLBogData.isQR_Fall d sp q (nzVar W) (piVar fun i => d.Dpair (q i).1 (q i).2.1 (q i).2.2) η hgood
        (fun g hg => MLBogData.linFn_DtilTup (LinFn.of_nzVar hg)) u hu
  -- sizes
  have hcardA : Fintype.card (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) ≤ n * (4 * r) := by
    rw [Fintype.card_sigma]
    calc ∑ ρ : Fin n × Fin 4, Fintype.card (Fin (sp.t (rolePt q ρ))) ≤ ∑ _ρ : Fin n × Fin 4, r :=
          Finset.sum_le_sum fun ρ _ => by have := sp.hst (rolePt q ρ); simp; omega
      _ = n * (4 * r) := by simp [mul_assoc]
  have hcompl := Fintype.card_subtype_compl (fun σ : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) =>
    MLBogData.IsXRole σ.1)
  have hle := Fintype.card_subtype_le (fun σ : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) =>
    MLBogData.IsXRole σ.1)
  have hsum : Fintype.card {σ : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) // MLBogData.IsXRole σ.1} +
      Fintype.card {σ : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) // ¬ MLBogData.IsXRole σ.1} ≤ n * (4 * r) := by
    omega
  have hnz : (nzIdx W).card ≤ 16 * n * r := MLBogData.card_nzIdx_DtilTup hs
  have hthr : η ≤ ((p : ℝ) ^ (C₂ * (Fintype.card {σ : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) //
      MLBogData.IsXRole σ.1} + Fintype.card {σ : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) //
      ¬ MLBogData.IsXRole σ.1} + (nzIdx W).card)))⁻¹ := by
    refine inv_pow_anti ?_ hη
    calc C₂ * _ ≤ C₂ * (20 * (n * r + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 20 * C₂ * (n * r + 1) := by ring
  have hβ : (nzVar W).IsHomogeneous := isHomogeneous_nzVar (MLBogData.Adm.dtilTup hadm hI)
  have hα : ∀ (P : (Σ ρ : Fin n × Fin 4, Fin (sp.t (rolePt q ρ))) → Prop) [DecidablePred P] l,
      IsFormOn p d.I (famP F P l) := fun P _ l => d.isFormOn_comb_alpha _ _
  have hmemW : ∀ x ∈ (nzVar W).zeroSet, ∀ i, x ∈ (d.Dtil lam (q i).1 (q i).2.1 (q i).2.2).zeroSet := fun x hx i =>
    (MLBogData.mem_zeroSet_DtilTup d lam q x).1 (by rwa [zeroSet_nzVar] at hx) i
  have hΦ : IsMultilinearOn (nzVar W).zeroSet (fun w => ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • τ i w) :=
    isMultilinearOn_sum_zsmul _ fun i => (hτ i).1.mono (fun x hx => hmemW x hx i)
  refine hC₂ p G H d.I hI _ _ (nzIdx W).card (famP F _) (famP F _) (hα _) (hα _) (nzVar W) hβ η hthr hQR _ hΦ ?_ ?_ w
    (by rwa [zeroSet_nzVar])
  · intro x hxw h1
    have hQ := (MLBogData.famP_x_zero_iff d sp q x).1 h1
    have hS : ∀ i, x ∈ (d.Svar ((q i).2.1 + (q i).1)).zeroSet ∧ x ∈ (d.Svar (q i).2.1).zeroSet := fun i =>
      MLBogData.mem_Svar_of_Dtil_Q (d := d) sp.bs sp.hl sp.hm (hmemW x hxw i) (hQ i)
    have hE : ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • τ i x = ∑ j : Fin (n * 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (MLBogData.xTup q j) x := by
      rw [MLBogData.sum_xTup]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hτ i).2.1 x (hmemW x hxw i) (hQ i)]
    rw [hE]
    refine hx x fun j => ?_
    unfold MLBogData.xTup
    split_ifs
    · exact (hS _).1
    · exact (hS _).2
  · intro x hxw h1
    have hQ := (MLBogData.famP_y_zero_iff d sp q x).1 h1
    have hS : ∀ i, x ∈ (d.Svar ((q i).2.2 + (q i).1)).zeroSet ∧ x ∈ (d.Svar (q i).2.2).zeroSet := fun i =>
      MLBogData.mem_Svar_of_Dtil_Q' (d := d) sp.bs sp.hl sp.hm (hmemW x hxw i) (hQ i)
    have hE : ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • τ i x = ∑ j : Fin (n * 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (MLBogData.yTup q j) x := by
      rw [MLBogData.sum_yTup]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hτ i).2.2 x (hmemW x hxw i) (hQ i)]
    rw [hE]
    refine hy x fun j => ?_
    unfold MLBogData.yTup
    split_ifs
    · exact (hS _).1
    · exact (hS _).2

open Classical in
/-- **The `τ` agreement claim of `inductivemlbogstep`** ([Mil26] L1604-L1611): the maps `τ_{a,x_0,y_0}` and `τ_{a,x_1,y_1}` agree on
`D̃_{a,x_0,y_0} ∩ D̃_{a,x_1,y_1}`, if the pair `((a,x_0,y_0),(a,x_1,y_1))` is good for (iii) at `d = 1` and the quadruples
`(x_0 + a, x_0, x_1, x_1 + a)`, `(y_0 + a, y_0, y_1, y_1 + a)` are variety-respected (note the order of the points). -/
theorem tau_agree (k : ℕ) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G₀ : Type) [AddCommGroup G₀] [Fintype G₀] (G : Fin k → Type)
      [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H]
      [Module (ZMod p) H] (m r : ℕ) (d : MLBogData p k m r G₀ G), d.I.Nonempty → d.Adm →
      ∀ {s : G₀ → ℕ} (lam : ∀ x, Fin (s x) → (Fin r → ZMod p)) (sp : QrSplit lam) (φ : G₀ → (∀ i, G i) → H)
      (a x₀ y₀ x₁ y₁ : G₀) (η : ℝ), η ≤ ((p : ℝ) ^ (C * (2 * r + 1)))⁻¹ →
      d.GoodTuple η (lamSpan lam) ![(a, x₀, y₀), (a, x₁, y₁)] → ∀ τ₀ τ₁ : (∀ i, G i) → H,
      d.TauSpec lam sp φ a x₀ y₀ τ₀ → d.TauSpec lam sp φ a x₁ y₁ τ₁ →
      d.Resp φ ![x₀ + a, x₀, x₁, x₁ + a] → d.Resp φ ![y₀ + a, y₀, y₁, y₁ + a] →
      ∀ w ∈ (d.Dtil lam a x₀ y₀).zeroSet, w ∈ (d.Dtil lam a x₁ y₁).zeroSet → τ₀ w = τ₁ w := by
  obtain ⟨C, hC⟩ := tau_alt_sum_zero k
  refine ⟨C, ?_⟩
  intro p _ G₀ _ _ G _ _ _ H _ _ m r d hI hadm s lam sp φ a x₀ y₀ x₁ y₁ η hη hgood τ₀ τ₁ h0 h1 hx hy w hw0 hw1
  have hxq : MLBogData.xTup (![(a, x₀, y₀), (a, x₁, y₁)] : Fin 2 → G₀ × G₀ × G₀) = ![x₀ + a, x₀, x₁, x₁ + a] := by
    funext j
    fin_cases j <;> simp [MLBogData.xTup, finProdFinEquiv, Fin.divNat, Fin.modNat]
  have hyq : MLBogData.yTup (![(a, x₀, y₀), (a, x₁, y₁)] : Fin 2 → G₀ × G₀ × G₀) = ![y₀ + a, y₀, y₁, y₁ + a] := by
    funext j
    fin_cases j <;> simp [MLBogData.yTup, finProdFinEquiv, Fin.divNat, Fin.modNat]
  have := hC p G₀ G H m r d hI hadm lam sp φ 2 ![(a, x₀, y₀), (a, x₁, y₁)] η hη hgood ![τ₀, τ₁]
    (fun i => by fin_cases i <;> simpa using ‹_›) (by rw [hxq]; exact hx) (by rw [hyq]; exact hy) w
    ((MLBogData.mem_zeroSet_DtilTup d lam _ w).2 (fun i => by fin_cases i <;> simpa using ‹_›))
  exact sub_eq_zero.1 (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using this)

end Alt

end RestrictedAPInverse.Mil26F
