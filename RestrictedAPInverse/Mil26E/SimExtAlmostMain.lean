module

public import RestrictedAPInverse.Mil26E.SimExtAlmost
public import RestrictedAPInverse.Mil26E.SimExtGlue

/-!
# [Mil26] §4: almost multilinear maps, the count taken inside the slice
`almost_multilinear_maps_weak` (and, in `SimExtAlmostExt.lean`, `almost_multilinear_extension_weak`): the statements of
`almost_multilinear_maps` (`AlmostMultilinear.lean`) and `almost_multilinear_extension` (`SimExtGlue.lean`) in which a base
point `a ∈ V^{([k]∖{d})}` is good if at most `ε|G_d|²` pairs `(x, y)` of the slice `V_a² ⊆ G_d²` do not give a respected
triple (see the introduction of `SimExtAlmost.lean` for why the reading with `(1 - ε)|G_d|²` pairs of `G_d²` cannot be
used for a general variety). The proofs are those of the originals, with `slice_choice_weak`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

open Classical in
/-- **`almost-multilinear-maps`** ([Mil26] L830-L838) with the count inside the slice: a base point
`a ∈ V^{([k]∖{d})}` (`a_d = 0`) is *bad* in direction `d` if more than `ε|G_d|²` pairs `(x, y)` with
`a[d := x], a[d := y] ∈ V` do not give a respected triple `R d a x y`. All but `ε|G_{[k]∖{d}}|` base points are good. Then
there is `A' ⊆ A`, `|A'| ≥ (1 - C ε^a)|V|`, such that every `φ` respecting all related triples is multilinear on `A'`;
`A'` depends only on `R`. Constants as in `almost_multilinear_maps` (`C₁ = 2k + 7`, `C = 2k`, `a = 1/4`). -/
theorem almost_multilinear_maps_weak (k : ℕ) (hk : 0 < k) :
    ∃ C₁ : ℕ, ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε → ε ≤ ((p : ℝ) ^ (C₁ * (r + 1)))⁻¹ →
        ∀ A : Finset (∀ i, G i), (∀ x ∈ A, x ∈ β.zeroSet) →
        ∀ R : (d : Fin k) → (∀ i, G i) → G d → G d → Prop,
          (∀ d a x y, R d a x y → Function.update a d x ∈ A ∧ Function.update a d y ∈ A ∧
            Function.update a d (x + y) ∈ A) →
          (∀ d : Fin k, ((Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧
              ε * (Fintype.card (G d) : ℝ) ^ 2 <
                ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ β.zeroSet ∧
                  Function.update a d q.2 ∈ β.zeroSet ∧ ¬ R d a q.1 q.2).card : ℝ)).card : ℝ) ≤
            ε * (Finset.univ.filter fun a : ∀ i, G i => a d = 0).card) →
          ∃ A' : Finset (∀ i, G i), A' ⊆ A ∧
            (1 - C * ε ^ a) * ((Finset.univ.filter fun x : ∀ i, G i => x ∈ β.zeroSet).card : ℝ) ≤ A'.card ∧
            ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
              (∀ d a x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
                φ (Function.update a d (x + y))) →
              IsMultilinearOn (A' : Set (∀ i, G i)) φ := by
  refine ⟨2 * k + 7, 2 * k, 1 / 4, by positivity, by norm_num, ?_⟩
  intro p _ G _ _ _ r β hβ ε hε hεp A hA R hR hcount
  have hq2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨ha1, ha2, ha3⟩ := almost_ml_arith k r (p : ℝ) ε hq2 hε hεp
  set V : Set (∀ i, G i) := β.zeroSet with hV
  set ε' := ε * ((p : ℝ) ^ r) ^ 2 with hε'
  set ρ := Real.sqrt ε' with hρ
  let Bad : Fin k → Finset (∀ i, G i) := fun d =>
    Finset.univ.filter fun a : ∀ i, G i => a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧
      ε * (Fintype.card (G d) : ℝ) ^ 2 <
        ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ β.zeroSet ∧
          Function.update a d q.2 ∈ β.zeroSet ∧ ¬ R d a q.1 q.2).card : ℝ)
  have key : ∀ (d : Fin k) (a : ∀ i, G i), ∃ S : Finset (G d),
      (a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧ a ∉ Bad d) →
      ((∀ s ∈ S, Function.update a d s ∈ A) ∧ (∀ s ∈ S, Function.update a d s ∈ β.zeroSet) ∧
      (1 - ρ) * ((fibV V d a).card : ℝ) ≤ S.card ∧
      ∀ (H : Type) [AddCommGroup H] (φ : (∀ i, G i) → H),
        (∀ x y, R d a x y → φ (Function.update a d x) + φ (Function.update a d y) =
          φ (Function.update a d (x + y))) →
        ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S →
          φ (Function.update a d s) + φ (Function.update a d t) = φ (Function.update a d (s + t))) := by
    intro d a
    by_cases h : a d = 0 ∧ a ∈ β.subZeroSet {d}ᶜ ∧ a ∉ Bad d
    · obtain ⟨h1, h2, h3⟩ := h
      have hgood : ((Finset.univ.filter fun q : G d × G d => Function.update a d q.1 ∈ β.zeroSet ∧
          Function.update a d q.2 ∈ β.zeroSet ∧ ¬ R d a q.1 q.2).card : ℝ) ≤
            ε * (Fintype.card (G d) : ℝ) ^ 2 := by
        by_contra hlt
        exact h3 (by simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2, not_le.1 hlt⟩)
      obtain ⟨S, hS⟩ := slice_choice_weak β d a ε hε ha1 A hA R hR h1 h2 hgood
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose Sset hSset using key
  let A' : Finset (∀ i, G i) := Finset.univ.filter fun x =>
    x ∈ V ∧ ∀ d, Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0)
  have hmemA' : ∀ x, x ∈ A' ↔ x ∈ V ∧ ∀ d, Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0) := by
    intro x; simp [A']
  have hbase : ∀ (x : ∀ i, G i) (d : Fin k), x ∈ V → Function.update x d 0 ∉ Bad d →
      ((Function.update x d 0) d = 0 ∧ Function.update x d 0 ∈ β.subZeroSet {d}ᶜ ∧
        Function.update x d 0 ∉ Bad d) := fun x d hx hb =>
    ⟨by simp, update_zero_mem_subZeroSet β d hx, hb⟩
  refine ⟨A', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxV, hxd⟩ := (hmemA' x).1 hx
    let d : Fin k := ⟨0, hk⟩
    obtain ⟨hb, hs⟩ := hxd d
    have := (hSset d _ (hbase x d hxV hb)).1 _ hs
    rwa [Function.update_idem, Function.update_eq_self] at this
  · set Vc : ℝ := ((Finset.univ.filter fun x : ∀ i, G i => x ∈ V).card : ℝ) with hVc
    set F : Fin k → Finset (∀ i, G i) := fun d => Finset.univ.filter fun x : ∀ i, G i => x ∈ V ∧
      ¬ (Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0)) with hFdef
    have hF : ∀ d, ((F d).card : ℝ) ≤ ε * Fintype.card (∀ i, G i) + ρ * Vc := by
      intro d
      refine failing_card V d ε ρ hε.le (Real.sqrt_nonneg _) (Bad d) ?_ (hcount d) (Sset d) ?_
      · intro a ha
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.1
      · intro a had haB hne
        obtain ⟨x, hx⟩ := hne
        simp only [fibV, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hsub : a ∈ β.subZeroSet {d}ᶜ := by rw [← hx.2]; exact update_zero_mem_subZeroSet β d hx.1
        obtain ⟨h1, h2, h3, h4⟩ := hSset d a ⟨had, hsub, haB⟩
        exact ⟨h2, h3⟩
    have hcover : (Finset.univ.filter fun x : ∀ i, G i => x ∈ V) ⊆
        A' ∪ Finset.univ.biUnion F := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases h : ∀ d, Function.update x d 0 ∉ Bad d ∧ x d ∈ Sset d (Function.update x d 0)
      · exact Finset.mem_union_left _ ((hmemA' x).2 ⟨hx, h⟩)
      · obtain ⟨d, hd⟩ := not_forall.1 h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, ?_⟩)
        simp only [hFdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx, hd⟩
    have hcard1 : Vc ≤ (A'.card : ℝ) + ∑ d : Fin k, ((F d).card : ℝ) := by
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le A' (Finset.univ.biUnion F)
      have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := F)
      have : (Finset.univ.filter fun x : ∀ i, G i => x ∈ V).card ≤ A'.card + ∑ d : Fin k, (F d).card :=
        h1.trans (h2.trans (by omega))
      rw [hVc]; exact_mod_cast this
    have hsumF : ∑ d : Fin k, ((F d).card : ℝ) ≤ k * (ε * Fintype.card (∀ i, G i) + ρ * Vc) := by
      calc ∑ d : Fin k, ((F d).card : ℝ) ≤ ∑ _d : Fin k, (ε * Fintype.card (∀ i, G i) + ρ * Vc) :=
            Finset.sum_le_sum fun d _ => hF d
        _ = k * (ε * Fintype.card (∀ i, G i) + ρ * Vc) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlow := lowcodsize β hβ
    simp only [Fintype.card_fin] at hlow
    have hG : (Fintype.card (∀ i, G i) : ℝ) ≤ (p : ℝ) ^ (k * r) * Vc := by
      have hp0 : (0 : ℝ) < (p : ℝ) ^ (k * r) := by positivity
      have := mul_le_mul_of_nonneg_left hlow hp0.le
      rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul] at this
      exact this
    have hVc0 : 0 ≤ Vc := Nat.cast_nonneg _
    have hu0 : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε.le _
    have hkk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hεG : ε * Fintype.card (∀ i, G i) ≤ ε ^ (1 / 4 : ℝ) * Vc := by
      calc ε * Fintype.card (∀ i, G i) ≤ ε * ((p : ℝ) ^ (k * r) * Vc) :=
            mul_le_mul_of_nonneg_left hG hε.le
        _ = (ε * (p : ℝ) ^ (k * r)) * Vc := by ring
        _ ≤ ε ^ (1 / 4 : ℝ) * Vc := mul_le_mul_of_nonneg_right ha2 hVc0
    have hρu : ρ * Vc ≤ ε ^ (1 / 4 : ℝ) * Vc := mul_le_mul_of_nonneg_right ha3 hVc0
    have : Vc ≤ (A'.card : ℝ) + k * (2 * (ε ^ (1 / 4 : ℝ) * Vc)) := by
      have h5 : (k : ℝ) * (ε * Fintype.card (∀ i, G i) + ρ * Vc) ≤ k * (2 * (ε ^ (1 / 4 : ℝ) * Vc)) :=
        mul_le_mul_of_nonneg_left (by linarith) hkk
      linarith
    nlinarith
  · intro H _ φ hφ i x a b ha hb hab
    obtain ⟨hxa, hda⟩ := (hmemA' _).1 ha
    obtain ⟨hxb, hdb⟩ := (hmemA' _).1 hb
    obtain ⟨hxab, hdab⟩ := (hmemA' _).1 hab
    obtain ⟨hba, hsa⟩ := hda i
    obtain ⟨hbb, hsb⟩ := hdb i
    obtain ⟨hbab, hsab⟩ := hdab i
    simp only [Function.update_idem, Function.update_self] at hsa hsb hsab hba hbb hbab
    have hsub := update_zero_mem_subZeroSet β i hxa
    rw [Function.update_idem] at hsub
    have hbs : (Function.update x i 0) i = 0 ∧ Function.update x i 0 ∈ β.subZeroSet {i}ᶜ ∧
        Function.update x i 0 ∉ Bad i := ⟨by simp, hsub, hba⟩
    have := (hSset i _ hbs).2.2.2 H φ (fun x y h => hφ i _ x y h) a hsa b hsb hsab
    simpa [Function.update_idem] using this

end RestrictedAPInverse.Mil26E
