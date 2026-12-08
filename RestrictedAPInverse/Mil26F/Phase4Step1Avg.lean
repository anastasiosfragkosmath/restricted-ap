module

public import RestrictedAPInverse.Mil26F.Phase4Step1Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [Mil26] Phase 4, `ph4step1`: averaging over `y` and Cauchy-Schwarz

The part of the proof of `Mil26.ph4step1` on the respected quadruples in `X'` ([Mil26] L1782-L1792) after the map `ψ` is given: "after averaging
over `y` and an application of the Cauchy-Schwarz inequality, we get `φ_{x+a} - φ_x - φ_{z+a} + φ_z = 0` on
`(U ∩ V_y) ∩ V_x ∩ V_z ∩ V_a` for `(c/2)^{O(1)} |G_0|³` additive quadruples `(x+a, x, z+a, z)` in `X'`". The map `ψ` itself
(the extension claim for quadruples, the extension claim of `Mil26.ph4step1` with `L = 4`) needs `linsystextns`, so it is a hypothesis
here (`hψ`), under distinct names.

* `ph4s1_avg_core`: the combinatorial core. If `T` is a set of at least `δ |G_0|³` triples `(a, x, y)` then there is `y` and a set
  `T'` of at least `δ² |G_0|³` triples `(a, x, z)` with `(a, x, y), (a, z, y) ∈ T` (Cauchy-Schwarz in `(x, z)` for fixed `(a, y)`,
  then the popular `y`).
* `ph4s1_avg`: the system `(φ_x : (U ∩ V_y) ∩ V_x → H)_{x ∈ G_0}` has at least `δ² |G_0|³` variety-respected additive
  quadruples `(x+a, x, z, z+a)` in `X'`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open RestrictedAPInverse RestrictedAPInverse.Mil26E

section Core

variable {G₀ : Type} [AddCommGroup G₀] [Fintype G₀]

open Classical in
/-- Cauchy-Schwarz in `(x, z)` for fixed `(a, y)`, then a popular `y`. -/
lemma ph4s1_avg_core (T : Finset (G₀ × G₀ × G₀)) (δ : ℝ) (hδ : 0 ≤ δ) (hT : δ * (Fintype.card G₀ : ℝ) ^ 3 ≤ T.card) :
    ∃ y : G₀, δ ^ 2 * (Fintype.card G₀ : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun t : G₀ × G₀ × G₀ => (t.1, t.2.1, y) ∈ T ∧ (t.1, t.2.2, y) ∈ T).card : ℝ) := by
  set N : ℝ := (Fintype.card G₀ : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let ι : G₀ × G₀ × G₀ → ℝ := fun t => if t ∈ T then 1 else 0
  let n : G₀ → G₀ → ℝ := fun a y => ∑ x, ι (a, x, y)
  have hn0 : ∀ a y, 0 ≤ n a y := fun a y => Finset.sum_nonneg fun x _ => by simp only [ι]; split_ifs <;> norm_num
  have hTsum : (T.card : ℝ) = ∑ a, ∑ y, n a y := by
    have h1 : (T.card : ℝ) = ∑ t : G₀ × G₀ × G₀, ι t := by
      simp only [ι, Finset.sum_boole]
      simp
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  -- Cauchy-Schwarz
  have hCS : (∑ a, ∑ y, n a y) ^ 2 ≤ N * N * ∑ a, ∑ y, (n a y) ^ 2 := by
    have h1 : (∑ g : G₀ × G₀, n g.1 g.2) ^ 2 ≤ (Fintype.card (G₀ × G₀) : ℝ) * ∑ g : G₀ × G₀, (n g.1 g.2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have e1 : ∑ g : G₀ × G₀, n g.1 g.2 = ∑ a, ∑ y, n a y := Fintype.sum_prod_type _
    have e2 : ∑ g : G₀ × G₀, (n g.1 g.2) ^ 2 = ∑ a, ∑ y, (n a y) ^ 2 := Fintype.sum_prod_type (fun g => (n g.1 g.2) ^ 2)
    rw [e1, e2, Fintype.card_prod] at h1
    simpa [hN] using h1
  -- the popular `y`
  set S2 : ℝ := ∑ a, ∑ y, (n a y) ^ 2 with hS2
  have hS2' : S2 = ∑ y, ∑ a, (n a y) ^ 2 := Finset.sum_comm
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := G₀))
    (f := fun _ => S2 / N) (g := fun y => ∑ a, (n a y) ^ 2)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, mul_div_cancel₀ _ hNpos.ne', hS2'])
  refine ⟨y, ?_⟩
  have hcard : ((Finset.univ.filter fun t : G₀ × G₀ × G₀ => (t.1, t.2.1, y) ∈ T ∧ (t.1, t.2.2, y) ∈ T).card : ℝ) =
      ∑ a, (n a y) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum]
    have e : ∀ t : G₀ × G₀ × G₀, ((if (t.1, t.2.1, y) ∈ T ∧ (t.1, t.2.2, y) ∈ T then 1 else 0 : ℕ) : ℝ) =
        ι (t.1, t.2.1, y) * ι (t.1, t.2.2, y) := by
      intro t
      simp only [ι]
      by_cases h1 : (t.1, t.2.1, y) ∈ T <;> by_cases h2 : (t.1, t.2.2, y) ∈ T <;> simp [h1, h2]
    simp only [e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [n, sq]
    rw [Finset.sum_mul_sum]
  rw [hcard]
  refine le_trans ?_ hy
  -- `δ² N³ ≤ S2 / N`
  have hT2 : δ ^ 2 * N ^ 6 ≤ (T.card : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hT 2
    nlinarith
  rw [hTsum] at hT2
  have h3 : δ ^ 2 * N ^ 6 ≤ N * N * S2 := hT2.trans hCS
  rw [le_div_iff₀ hNpos]
  nlinarith [pow_pos hNpos 3, pow_pos hNpos 2]

end Core

section Avg

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {G₀ : Type} [AddCommGroup G₀] [Fintype G₀] {H : Type} [AddCommGroup H] {s r : ℕ}

open Classical in
/-- **Averaging over `y` and Cauchy-Schwarz** ([Mil26] L1782-L1792, second half). Let `Φ_x = φ_x : W ∩ V_x → H` be a system,
`U ⊆ W` a variety, `ψ` a map, and `T` a set of at least `δ |G_0|³` triples `(a, x, y)` with `x + a, x, y + a, y ∈ X'`
and `φ_{x+a} - φ_x - φ_{y+a} + φ_y = ψ` on `U ∩ V_x ∩ V_y ∩ V_a`. Then for some `y` the system
`(φ_x : (U ∩ V_y) ∩ V_x → H)_{x ∈ G_0}` (MM-`((s+r)+r)`-maps) has at least `δ² |G_0|³` variety-respected additive quadruples
`(x + a, x, z, z + a)` in `X'`. -/
theorem ph4s1_avg (W : MixedLinearMap p G r) (α : LinSys p G₀ G r) (Φ : G₀ → MMMap p G H (r + r))
    (hdom : ∀ x, (Φ x).dom.zeroSet = W.zeroSet ∩ α.zeroSet x) (U : MixedLinearMap p G s)
    (hU : U.zeroSet ⊆ W.zeroSet) (X' : Finset G₀) (ψ : (∀ i, G i) → H) (δ : ℝ) (hδ : 0 ≤ δ)
    (T : Finset (G₀ × G₀ × G₀)) (hT : δ * (Fintype.card G₀ : ℝ) ^ 3 ≤ T.card)
    (hTX : ∀ t ∈ T, t.2.1 + t.1 ∈ X' ∧ t.2.1 ∈ X' ∧ t.2.2 + t.1 ∈ X' ∧ t.2.2 ∈ X')
    (hψ : ∀ t ∈ T, ∀ z ∈ U.zeroSet, z ∈ α.zeroSet t.2.1 → z ∈ α.zeroSet t.2.2 → z ∈ α.zeroSet t.1 →
      (Φ (t.2.1 + t.1)).toFun z - (Φ t.2.1).toFun z - (Φ (t.2.2 + t.1)).toFun z + (Φ t.2.2).toFun z = ψ z) :
    ∃ (y : G₀) (Φ'' : G₀ → MMMap p G H ((s + r) + r)), (∀ x, (Φ'' x).toFun = (Φ x).toFun) ∧
      (∀ x, (Φ'' x).dom.zeroSet = (U.zeroSet ∩ α.zeroSet y) ∩ α.zeroSet x) ∧
      δ ^ 2 * (Fintype.card G₀ : ℝ) ^ 3 ≤ ((Finset.univ.filter fun w : Fin 4 → G₀ =>
        (∀ i, w i ∈ X') ∧ IsAdditiveTuple w ∧ IsVarietyRespected Φ'' w).card : ℝ) := by
  obtain ⟨y, hy⟩ := ph4s1_avg_core T δ hδ hT
  have hφ'' : ∀ x, IsMultilinearOn ((U.append (linSysAt α y)).zeroSet ∩ α.zeroSet x) (fun z => (Φ x).toFun z) := by
    intro x
    have h1 := (Φ x).isMultilinearOn
    rw [hdom x] at h1
    refine h1.mono (Set.inter_subset_inter_left _ ?_)
    rw [MixedLinearMap.zeroSet_append, zeroSet_linSysAt]
    exact fun z hz => hU hz.1
  set Φ'' : G₀ → MMMap p G H ((s + r) + r) := sysMMMap (U.append (linSysAt α y)) α (fun a => (Φ a).toFun) hφ''
    with hΦ''
  have hdom'' : ∀ x, (Φ'' x).dom.zeroSet = (U.zeroSet ∩ α.zeroSet y) ∩ α.zeroSet x := by
    intro x
    rw [hΦ'', sysMMMap_dom_zeroSet, MixedLinearMap.zeroSet_append, zeroSet_linSysAt]
  refine ⟨y, Φ'', fun x => rfl, hdom'', ?_⟩
  set T' := Finset.univ.filter fun t : G₀ × G₀ × G₀ => (t.1, t.2.1, y) ∈ T ∧ (t.1, t.2.2, y) ∈ T with hT'
  let e : G₀ × G₀ × G₀ → (Fin 4 → G₀) := fun t => ![t.2.1 + t.1, t.2.1, t.2.2, t.2.2 + t.1]
  have he : Function.Injective e := by
    intro t t' h
    have h1 : t.2.1 + t.1 = t'.2.1 + t'.1 := congrFun h 0
    have h2 : t.2.1 = t'.2.1 := congrFun h 1
    have h3 : t.2.2 = t'.2.2 := congrFun h 2
    have h4 : t.1 = t'.1 := by
      rw [h2] at h1
      exact add_left_cancel h1
    exact Prod.ext h4 (Prod.ext h2 h3)
  have hsub : (↑(T'.image e) : Set (Fin 4 → G₀)) ⊆ ↑(Finset.univ.filter fun w : Fin 4 → G₀ =>
        (∀ i, w i ∈ X') ∧ IsAdditiveTuple w ∧ IsVarietyRespected Φ'' w) := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    obtain ⟨a, x, z⟩ := t
    simp only [hT', Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hTX _ ht1
    obtain ⟨hz1, hz2, -, -⟩ := hTX _ ht2
    simp only at hx1 hx2 hy1 hy2 hz1 hz2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx1
      · exact hx2
      · exact hz2
      · exact hz1
    · simp only [IsAdditiveTuple, altSum, Fin.sum_univ_four, e]
      simp
    · intro w hw
      have h0 := hw 0
      have h1 := hw 1
      have h2 := hw 2
      have h3 := hw 3
      simp only [e, hdom'', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hVa : w ∈ α.zeroSet a := by
        have := linSys_mem_sub α h0.2 h1.2
        simpa using this
      have e1 := hψ (a, x, y) ht1 w h1.1.1 h1.2 h1.1.2 hVa
      have e2 := hψ (a, z, y) ht2 w h1.1.1 h2.2 h1.1.2 hVa
      simp only at e1 e2
      have key : (Φ (x + a)).toFun w - (Φ x).toFun w - (Φ (z + a)).toFun w + (Φ z).toFun w = 0 := by
        have h := sub_eq_zero.2 (e1.trans e2.symm)
        rw [← h]; abel
      have hs : ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • (Φ'' (e (a, x, z) j)).toFun w =
          (Φ (x + a)).toFun w - (Φ x).toFun w - (Φ (z + a)).toFun w + (Φ z).toFun w := by
        simp [Fin.sum_univ_four, e, Φ'', sysMMMap]
        abel
      rw [hs]
      exact key
  have hcard : T'.card ≤ (Finset.univ.filter fun w : Fin 4 → G₀ =>
        (∀ i, w i ∈ X') ∧ IsAdditiveTuple w ∧ IsVarietyRespected Φ'' w).card := by
    calc T'.card = (T'.image e).card := (Finset.card_image_of_injective _ he).symm
      _ ≤ _ := Finset.card_le_card (by exact_mod_cast hsub)
  exact le_trans hy (by exact_mod_cast hcard)

end Avg

end RestrictedAPInverse.Mil26F
