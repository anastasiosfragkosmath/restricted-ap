module

public import RestrictedAPInverse.Mil26E.TrivExtDenseBasic

/-!
# [Mil26] §3: Lemma U (strong uniqueness) of the corrected proof of `trivialextensionsverydense`

Step `well-definedness` of `trivialextensionsverydense` ("Lemma U"): a multilinear map on
a variety of codimension at most `r` in `G_J` (`|J| = k`) that is nonzero at at most `δ_U(k, r)|G| = 2^{-k-1} p^{-kr}|G|`
points vanishes. The proof is the induction on `k`: the induction starts at `k = 0` (then `V` is the whole
space and `Ψ` is a constant), the step takes the fibres `V_x` in a direction `i0 ∈ J`: for a good `x` (the zero set of
`Ψ` is more than half of the fibre) the fibre map vanishes on the whole fibre (`half_subgroup`); at most
`2 p^r δ|G|` points are bad (`sum_fibS` and Markov), and every slice `Ψ(·, t)` is nonzero only at bad points, so the induction
hypothesis (codimension `r`, `|J ∖ {i0}| = k - 1`) applies to every slice.

All sets live in the full product; `Ψ` depends on the coordinates of `J` only (`DepOn`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E.TED

open Classical

section U

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]

/-- The threshold of Lemma U: `δ_U(k, r) = 2^{-k-1} p^{-kr}`. -/
def deltaU (p k r : ℕ) : ℝ := ((2 : ℝ) ^ (k + 1) * (p : ℝ) ^ (k * r))⁻¹

lemma deltaU_pos (hp : 0 < p) (k r : ℕ) : 0 < deltaU p k r := by
  unfold deltaU; positivity

lemma deltaU_succ (hp : 0 < p) (k r : ℕ) :
    2 * (p : ℝ) ^ r * deltaU p (k + 1) r = deltaU p k r := by
  unfold deltaU
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have : (2 : ℝ) ^ (k + 1 + 1) * (p : ℝ) ^ ((k + 1) * r) =
      2 * (p : ℝ) ^ r * ((2 : ℝ) ^ (k + 1) * (p : ℝ) ^ (k * r)) := by
    rw [pow_succ 2 (k + 1), add_mul, one_mul, pow_add]; ring
  rw [this, mul_inv]
  field_simp

lemma deltaU_anti (hp : 1 ≤ p) (k : ℕ) {r r' : ℕ} (h : r ≤ r') : deltaU p k r' ≤ deltaU p k r := by
  unfold deltaU
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  apply inv_anti₀ (by positivity)
  gcongr

lemma fibS_update (S : Set (∀ i, G i)) (i : ι) (x : ∀ i, G i) (s : G i) :
    fibS S i (Function.update x i s) = fibS S i x := by
  ext t; simp [fibS]

/-- **Lemma U** (strong uniqueness): a map `Ψ` that is multilinear (in the coordinates of `J`) on the
variety `V = {β = 0}` of a mixed-linear map with at most `r` components on the coordinates of `J` (each component with a
nonempty coordinate set, or zero), depends only on `J`, and is nonzero on at most `δ_U(|J|, r)|G|` points of `V`, vanishes on
`V`. -/
theorem uniq_sparse (r : ℕ) : ∀ (k : ℕ) (J : Finset ι), J.card = k → ∀ (β : MixedLinearMap p G r),
    (∀ j, β.supp j ⊆ J) → HomOrZero β → ∀ (Ψ : (∀ i, G i) → H), DepOn J Ψ →
    IsMultilinearOnCoords (J : Set ι) β.zeroSet Ψ →
    (cnt {x | x ∈ β.zeroSet ∧ Ψ x ≠ 0} : ℝ) ≤ deltaU p k r * Fintype.card (∀ i, G i) →
    ∀ x ∈ β.zeroSet, Ψ x = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  intro k
  induction k with
  | zero =>
    intro J hJ β hβJ hβ Ψ hΨd hΨ hsp x hx
    have hJ0 : J = ∅ := Finset.card_eq_zero.1 hJ
    subst hJ0
    by_contra hne
    have hN : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
    have hall : {x | x ∈ β.zeroSet ∧ Ψ x ≠ 0} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨?_, ?_⟩
      · intro j
        rcases hβ j with hne' | hz
        · exfalso; obtain ⟨i, hi⟩ := hne'; exact absurd (hβJ j hi) (by simp)
        · exact hz y
      · rw [hΨd y x (by simp)]; exact hne
    have : cnt {x | x ∈ β.zeroSet ∧ Ψ x ≠ 0} = Fintype.card (∀ i, G i) := by
      rw [hall]; unfold cnt; simp
    rw [this] at hsp
    simp only [deltaU, zero_add, pow_one, zero_mul, pow_zero, mul_one] at hsp
    have hN' : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast hN
    have : ((2 : ℝ))⁻¹ * Fintype.card (∀ i, G i) < Fintype.card (∀ i, G i) := by linarith
    nlinarith
  | succ k ih =>
    intro J hJ β hβJ hβ Ψ hΨd hΨ hsp
    obtain ⟨i0, hi0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    have hJ' : (J.erase i0).card = k := by rw [Finset.card_erase_of_mem hi0]; omega
    set V := β.zeroSet with hV
    set NZ : Set (∀ i, G i) := {x | x ∈ V ∧ Ψ x ≠ 0} with hNZ
    set N := Fintype.card (∀ i, G i) with hN
    -- the bad points
    let Bad : Set (∀ i, G i) := {x | (∃ s, Function.update x i0 s ∈ V) ∧
      (fibS V i0 x).card ≤ 2 * (fibS NZ i0 x).card}
    have bad_update : ∀ x t, Function.update x i0 t ∈ Bad ↔ x ∈ Bad := by
      intro x t
      simp only [Bad, Set.mem_ofPred_eq, Function.update_idem, fibS_update]
    have hcardF : ∀ x, (∃ s, Function.update x i0 s ∈ V) → (fibS V i0 x).card = Nat.card (Kx β i0 x) :=
      fun x hne => card_fibS_zeroSet hne
    -- good points have Ψ x = 0
    have hgood : ∀ x ∈ V, x ∉ Bad → Ψ x = 0 := by
      intro x hxV hxB
      have hne : ∃ s, Function.update x i0 s ∈ V := ⟨x i0, by simpa using hxV⟩
      let f : G i0 → H := fun t => Ψ (Function.update x i0 t)
      have hadd : ∀ a ∈ Kx β i0 x, ∀ b ∈ Kx β i0 x, a + b ∈ Kx β i0 x → f a + f b = f (a + b) := by
        intro a ha b hb hab
        rw [mem_Kx hne] at ha hb hab
        exact hΨ i0 (Finset.mem_coe.2 hi0) x a b ha hb hab
      have h0K : (0 : G i0) ∈ Kx β i0 x := (Kx β i0 x).zero_mem
      have hf0 : f 0 = 0 := by
        have := hadd 0 h0K 0 h0K (by simpa using h0K)
        simpa using this
      let Z : AddSubgroup (G i0) :=
        { carrier := {t | t ∈ Kx β i0 x ∧ f t = 0}
          add_mem' := by
            rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
            refine ⟨(Kx β i0 x).add_mem ha hb, ?_⟩
            rw [← hadd a ha b hb ((Kx β i0 x).add_mem ha hb), ha0, hb0, add_zero]
          zero_mem' := ⟨h0K, hf0⟩
          neg_mem' := by
            rintro a ⟨ha, ha0⟩
            refine ⟨(Kx β i0 x).neg_mem ha, ?_⟩
            have := hadd a ha (-a) ((Kx β i0 x).neg_mem ha) (by simpa using h0K)
            rw [add_neg_cancel, hf0, ha0, zero_add] at this
            exact this }
      have hZK : Z ≤ Kx β i0 x := fun t ht => ht.1
      have hmemZ : ∀ t, t ∈ Z ↔ t ∈ Kx β i0 x ∧ f t = 0 := fun t => Iff.rfl
      have hset : (univ.filter fun t => t ∈ Kx β i0 x ∧ t ∉ Z) = fibS NZ i0 x := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fibS, hNZ, Set.mem_ofPred_eq, hmemZ]
        constructor
        · rintro ⟨hk, hnz⟩
          exact ⟨(mem_Kx hne t).1 hk, fun h => hnz ⟨hk, h⟩⟩
        · rintro ⟨hk, hnz⟩
          exact ⟨(mem_Kx hne t).2 hk, fun ⟨_, h⟩ => hnz h⟩
      have hcard : 2 * (univ.filter fun t => t ∈ Kx β i0 x ∧ t ∉ Z).card < Nat.card (Kx β i0 x) := by
        rw [hset, ← hcardF x hne]
        by_contra hh
        exact hxB ⟨hne, by omega⟩
      have := half_subgroup (Kx β i0 x) Z hZK hcard (x i0) ((mem_Kx hne _).2 (by simpa using hxV))
      simpa [f] using this.2
    -- count of bad points
    have hbadcount : ((univ.filter fun x => x ∈ Bad).card : ℝ) ≤ 2 * (p : ℝ) ^ r * cnt NZ := by
      have hGpos : (0 : ℝ) < Fintype.card (G i0) := by exact_mod_cast Fintype.card_pos
      have hpr : (0 : ℝ) < (p : ℝ) ^ r := by positivity
      set c : ℝ := Fintype.card (G i0) / (2 * (p : ℝ) ^ r) with hc
      have hcpos : 0 < c := by positivity
      have hsub : (univ.filter fun x => x ∈ Bad) ⊆ univ.filter fun x => c ≤ ((fibS NZ i0 x).card : ℝ) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨hne, hle⟩ := hx
        have h1 := card_Kx_ge (β := β) i0 x
        rw [← hcardF x hne] at h1
        have h2 : ((fibS V i0 x).card : ℝ) ≤ 2 * (fibS NZ i0 x).card := by exact_mod_cast hle
        rw [hc, div_le_iff₀ (by positivity)]
        nlinarith
      have hm := markov (fun x => (fibS NZ i0 x).card) c
      have hcard := Finset.card_le_card hsub
      have hsum : ∑ x, ((fibS NZ i0 x).card : ℝ) = (cnt NZ : ℝ) * Fintype.card (G i0) := by
        rw [← Nat.cast_sum, sum_fibS]; push_cast; ring
      have h3 : ((univ.filter fun x => x ∈ Bad).card : ℝ) * c ≤ (cnt NZ : ℝ) * Fintype.card (G i0) := by
        calc _ ≤ ((univ.filter fun x => c ≤ ((fibS NZ i0 x).card : ℝ)).card : ℝ) * c := by
              gcongr
          _ ≤ _ := by rw [← hsum]; exact hm
      rw [hc] at h3
      have : ((univ.filter fun x => x ∈ Bad).card : ℝ) * (Fintype.card (G i0) / (2 * (p : ℝ) ^ r)) =
          ((univ.filter fun x => x ∈ Bad).card : ℝ) / (2 * (p : ℝ) ^ r) * Fintype.card (G i0) := by ring
      rw [this] at h3
      have h4 := le_of_mul_le_mul_right h3 hGpos
      rw [div_le_iff₀ (by positivity)] at h4
      nlinarith
    have hbad : (cnt Bad : ℝ) ≤ deltaU p k r * N := by
      have e : cnt Bad = (univ.filter fun x => x ∈ Bad).card := by unfold cnt; convert rfl
      rw [e]
      calc _ ≤ 2 * (p : ℝ) ^ r * cnt NZ := hbadcount
        _ ≤ 2 * (p : ℝ) ^ r * (deltaU p (k + 1) r * N) := by gcongr
        _ = deltaU p k r * N := by rw [← mul_assoc, deltaU_succ hp]
    intro x hxV
    have hne : ∃ y0, Function.update y0 i0 (x i0) ∈ V := ⟨x, by simpa using hxV⟩
    have key := ih (J.erase i0) hJ' (vt β i0 (x i0)) (vt_supp_subset β i0 (x i0) hβJ)
      (homOrZero_vt hβ i0 (x i0) hne) (fun y => Ψ (Function.update y i0 (x i0)))
      (by
        intro y y' h
        apply hΨd
        intro i hi
        by_cases hii : i = i0
        · subst hii; simp
        · simp only [Function.update_of_ne hii]
          exact h i (Finset.mem_erase.2 ⟨hii, hi⟩))
      (by
        have := isMultilinearOnCoords_slice hΨ i0 (x i0)
        have e : {y | Function.update y i0 (x i0) ∈ β.zeroSet} = (vt β i0 (x i0)).zeroSet := by
          ext y; simp [mem_vt]
        rw [← e]; exact this)
      (by
        have hsub : {y | y ∈ (vt β i0 (x i0)).zeroSet ∧
            (fun y => Ψ (Function.update y i0 (x i0))) y ≠ 0} ⊆ Bad := by
          intro y hy
          simp only [Set.mem_ofPred_eq, mem_vt] at hy
          by_contra hyB
          have : Function.update y i0 (x i0) ∉ Bad := fun h => hyB ((bad_update y _).1 h)
          exact hy.2 (hgood _ hy.1 this)
        exact le_trans (Nat.cast_le.2 (cnt_mono hsub)) hbad)
      x (by simpa [mem_vt] using hxV)
    simpa using key

end U

end RestrictedAPInverse.Mil26E.TED
