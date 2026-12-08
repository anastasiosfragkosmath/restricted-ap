module

public import RestrictedAPInverse.Mil26E.DichotomyQrSub
public import RestrictedAPInverse.Mil26E.QuasiRest

/-!
# [Mil26] §3: the extension on the quasirandom slices

Step `extension-to-X-slices` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1172-L1181):

* `extension_to_X_slices_exists` / `extension_to_X_slices_unique`: `t'` applications of the quasirandom extension
  (`qr_extension_sub`, `qr_unique_sub`). `M` is the (sliced) mixed-linear map of `V_{x_{I^c}} ∩ {β = 0}`, supported in
  `I`; the stage `c` is `{M = 0} ∩ {ρ_j = 0 : j ≥ c}`, and the `c`-th application removes `ρ_c = 0` with the prescribed value
  `0` at `e^{(c)}`; `ρ_c` is quasirandom with respect to the forms of `M` and `ρ_j` (`j > c`) because `ρ` is a quasirandom
  map with respect to `M` (`stage_qr`).
* `bad_slices_card`: the set `X` of the source: `quasirandomrest` for the combined map `ρ` (all `p^{t'}` combinations).
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Iter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma isFormOn_zero' (I : Finset ι) : IsFormOn p I (fun _ : ∀ i, G i => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

/-- The forms `ρ_j` with `j ≥ c`, as a mixed-linear map with `t` components (the others are the zero form). -/
def cutMap (I : Finset ι) {t : ℕ} (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) (c : ℕ) :
    MixedLinearMap p G t where
  supp _ := I
  comp j x := if c ≤ j.val then ρ j x else 0
  isFormOn j := by
    by_cases h : c ≤ j.val
    · simpa only [h, ↓reduceIte] using hρ j
    · simpa only [h, ↓reduceIte] using isFormOn_zero' (G := G) (p := p) I

/-- The `c`-th stage of the iterated extension: `{M = 0} ∩ {ρ_j = 0 : j ≥ c}`. -/
def stageSet {s t : ℕ} (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p) (c : ℕ) : Set (∀ i, G i) :=
  {x | x ∈ M.zeroSet ∧ ∀ j : Fin t, c ≤ j.val → ρ j x = 0}

lemma zeroSet_stage {s t : ℕ} (I : Finset ι) (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p)
    (hρ : ∀ l, IsFormOn p I (ρ l)) (c : ℕ) : (M.append (cutMap I ρ hρ c)).zeroSet = stageSet M ρ c := by
  ext x
  simp only [MixedLinearMap.zeroSet_append, Set.mem_inter_iff, stageSet, Set.mem_ofPred_eq]
  refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h j => ?_⟩
  · have := h j
    simpa only [cutMap, hj, ↓reduceIte] using this
  · by_cases hj : c ≤ j.val
    · simpa only [cutMap, hj, ↓reduceIte] using h j hj
    · simp only [cutMap, hj, ↓reduceIte]

lemma stage_inter {s t : ℕ} (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p) (c : Fin t) :
    {x | x ∈ stageSet M ρ (c.val + 1) ∧ ρ c x = 0} = stageSet M ρ c.val := by
  ext x
  simp only [stageSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hM, h⟩, h0⟩
    refine ⟨hM, fun j hj => ?_⟩
    rcases hj.eq_or_lt with hj | hj
    · have : j = c := Fin.ext hj.symm
      rw [this]; exact h0
    · exact h j hj
  · rintro ⟨hM, h⟩
    exact ⟨⟨hM, fun j hj => h j (by omega)⟩, h c le_rfl⟩

lemma stage_zero {s t : ℕ} (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p) :
    stageSet M ρ 0 = {x | x ∈ M.zeroSet ∧ ∀ l, ρ l x = 0} := by
  ext x
  simp [stageSet]

lemma stage_top {s t : ℕ} (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p) :
    stageSet M ρ t = M.zeroSet := by
  ext x
  simp only [stageSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _ j hj
  exact absurd j.2 (by omega)

lemma isMultilinearOnCoords_mono {J : Set ι} {S T : Set (∀ i, G i)} {f : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords J T f) (hST : S ⊆ T) : IsMultilinearOnCoords J S f :=
  fun i hi x a b ha hb hab => hf i hi x a b (hST ha) (hST hb) (hST hab)

lemma e_mem_stage {s t : ℕ} (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p)
    (e : Fin t → ∀ i, G i) (he : ∀ l, e l ∈ M.zeroSet) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    (l : Fin t) {c : ℕ} (hl : l.val < c) : e l ∈ stageSet M ρ c := by
  refine ⟨he l, fun j hj => ?_⟩
  rw [heρ]
  have : l ≠ j := fun h => by rw [h] at hl; omega
  simp [this]

lemma stage_supp {s t : ℕ} (I : Finset ι) (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p)
    (hρ : ∀ l, IsFormOn p I (ρ l)) (hM : ∀ j, M.supp j ⊆ I) (c : ℕ) :
    ∀ j, (M.append (cutMap I ρ hρ c)).supp j ⊆ I := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [MixedLinearMap.append] using hM j
  · simp [MixedLinearMap.append, cutMap]

/-- The quasirandomness needed at the `c`-th application of the extension criterion. -/
lemma stage_qr {s t : ℕ} (I : Finset ι) (M : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p)
    (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ} (hη : η ≤ qrExtThreshold p I.card (s + t))
    (hqr : IsQuasirandomMapWrt p η ρ M) (c : Fin t) (μ : Fin (s + t) → ZMod p) :
    ‖𝔼 x, ep p (ρ c x + ∑ i, μ i * (M.append (cutMap I ρ hρ (c.val + 1))).comp i x)‖ <
      qrExtThreshold p I.card (s + t) := by
  refine lt_of_lt_of_le ?_ hη
  set ν : Fin t → ZMod p := fun l => (if l = c then 1 else 0) + (if c.val + 1 ≤ l.val then μ (Fin.natAdd s l) else 0)
    with hν
  have hν0 : ν ≠ 0 := by
    intro h
    have := congrFun h c
    simp [hν] at this
  have h := hqr ν hν0 (fun j => μ (Fin.castAdd t j))
  convert h using 4 with x
  simp only [Fin.sum_univ_add, MixedLinearMap.append, Fin.append_left, Fin.append_right, cutMap, hν]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_zero]
  ring

end Iter

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- **`nonvanishing-or-variety-dichotomy` (`extension-to-X-slices`)** ([Mil26] L1172-L1181), existence: `t'`
applications of the quasirandom extension. `M` is the (sliced) mixed-linear map of `V_{x_{I^c}} ∩ {β = 0}` (supports in
`I`), `ρ_1, …, ρ_{t'}` forms on `I`, `η`-quasirandom with respect to `M` (`η ≤ qrExtThreshold p |I| (s + t')`, the
printed condition), `e^{(1)}, …, e^{(t')} ∈ {M = 0}` with `ρ_j(e^{(l)}) = 1(l = j)`. Every `θ` depending on the coordinates
of `I` only and multilinear on `{M = 0} ∩ {ρ = 0}` extends to `ψ` multilinear on `{M = 0}` with `ψ(e^{(l)}) = 0`. -/
theorem extension_to_X_slices_exists (I : Finset ι) {s t : ℕ} (M : MixedLinearMap p G s)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) (hM : ∀ j, M.supp j ⊆ I)
    {η : ℝ} (hη : η ≤ qrExtThreshold p I.card (s + t)) (hqr : IsQuasirandomMapWrt p η ρ M)
    (e : Fin t → ∀ i, G i) (he : ∀ l, e l ∈ M.zeroSet) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    {θ : (∀ i, G i) → H} (hθd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → θ x = θ y)
    (hθ : IsMultilinearOnCoords (↑I : Set ι) {x | x ∈ M.zeroSet ∧ ∀ l, ρ l x = 0} θ) :
    ∃ ψ : (∀ i, G i) → H, (∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ x = ψ y) ∧
      IsMultilinearOnCoords (↑I : Set ι) M.zeroSet ψ ∧
      (∀ x ∈ M.zeroSet, (∀ l, ρ l x = 0) → ψ x = θ x) ∧ ∀ l, ψ (e l) = 0 := by
  have key : ∀ c : ℕ, c ≤ t → ∃ ψ : (∀ i, G i) → H, (∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ x = ψ y) ∧
      IsMultilinearOnCoords (↑I : Set ι) (stageSet M ρ c) ψ ∧
      (∀ x ∈ stageSet M ρ 0, ψ x = θ x) ∧ ∀ l : Fin t, l.val < c → ψ (e l) = 0 := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨θ, hθd, ?_, fun x _ => rfl, fun l hl => absurd hl (by omega)⟩
      rw [stage_zero]; exact hθ
    | succ c ih =>
      intro hc
      obtain ⟨ψ, hψd, hψ, hψ0, hψe⟩ := ih (by omega)
      set cc : Fin t := ⟨c, by omega⟩ with hcc
      set β := M.append (cutMap I ρ hρ (c + 1)) with hβ
      have hβs : β.zeroSet = stageSet M ρ (c + 1) := zeroSet_stage I M ρ hρ (c + 1)
      have hβI : ∀ j, β.supp j ⊆ I := stage_supp I M ρ hρ hM (c + 1)
      have hset : {x | x ∈ β.zeroSet ∧ ρ cc x = 0} = stageSet M ρ c := by
        rw [hβs]; exact stage_inter M ρ cc
      have hez : e cc ∈ β.zeroSet := by
        rw [hβs]; exact e_mem_stage M ρ e he heρ cc (by simp [hcc])
      have hρz : ρ cc (e cc) ≠ 0 := by
        rw [heρ]; simp
      obtain ⟨ψ', hψ'd, hψ', hψ'a, hψ'z⟩ := qr_extension_sub I (hρ cc) β hβI
        (stage_qr I M ρ hρ hη hqr cc) hψd (by rw [hset]; exact hψ) hez hρz 0
      refine ⟨ψ', hψ'd, by rw [← hβs]; exact hψ', fun x hx => ?_, fun l hl => ?_⟩
      · have hx'' : x ∈ stageSet M ρ (c + 1) := ⟨hx.1, fun j _ => hx.2 j (Nat.zero_le _)⟩
        rw [hψ'a x (by rw [hβs]; exact hx'') (hx.2 cc (Nat.zero_le _))]
        exact hψ0 x hx
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
        · have hl1 : e l ∈ stageSet M ρ c := e_mem_stage M ρ e he heρ l hl
          have hl2 : e l ∈ β.zeroSet := by rw [hβs]; exact e_mem_stage M ρ e he heρ l (by omega)
          have hne : l ≠ cc := fun h => by
            have := congrArg Fin.val h
            simp [hcc] at this
            omega
          rw [hψ'a _ hl2 (by simp [heρ, hne])]
          exact hψe l hl
        · have : l = cc := Fin.ext hl
          rw [this]; exact hψ'z
  obtain ⟨ψ, hψd, hψ, hψ0, hψe⟩ := key t le_rfl
  refine ⟨ψ, hψd, ?_, fun x hx hρx => hψ0 x (by rw [stage_zero]; exact ⟨hx, hρx⟩), fun l => hψe l l.2⟩
  rw [← stage_top M ρ]; exact hψ

/-- **`nonvanishing-or-variety-dichotomy` (`extension-to-X-slices`)** ([Mil26] L1172-L1181), uniqueness: two maps
depending on the coordinates of `I` only, multilinear on `{M = 0}`, agreeing on `{M = 0} ∩ {ρ = 0}` and at all the points
`e^{(l)}`, agree on `{M = 0}`. -/
theorem extension_to_X_slices_unique (I : Finset ι) {s t : ℕ} (M : MixedLinearMap p G s)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) (hM : ∀ j, M.supp j ⊆ I)
    {η : ℝ} (hη : η ≤ qrExtThreshold p I.card (s + t)) (hqr : IsQuasirandomMapWrt p η ρ M)
    (e : Fin t → ∀ i, G i) (he : ∀ l, e l ∈ M.zeroSet) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    {ψ ψ' : (∀ i, G i) → H} (hψd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ x = ψ y)
    (hψ'd : ∀ x y : ∀ i, G i, (∀ i ∈ I, x i = y i) → ψ' x = ψ' y)
    (hψ : IsMultilinearOnCoords (↑I : Set ι) M.zeroSet ψ) (hψ' : IsMultilinearOnCoords (↑I : Set ι) M.zeroSet ψ')
    (heq : ∀ x ∈ M.zeroSet, (∀ l, ρ l x = 0) → ψ x = ψ' x) (hze : ∀ l, ψ (e l) = ψ' (e l)) :
    ∀ x ∈ M.zeroSet, ψ x = ψ' x := by
  have key : ∀ c : ℕ, c ≤ t → ∀ x ∈ stageSet M ρ c, ψ x = ψ' x := by
    intro c
    induction c with
    | zero =>
      intro _ x hx
      exact heq x hx.1 (fun l => hx.2 l (Nat.zero_le _))
    | succ c ih =>
      intro hc
      set cc : Fin t := ⟨c, by omega⟩ with hcc
      set β := M.append (cutMap I ρ hρ (c + 1)) with hβ
      have hβs : β.zeroSet = stageSet M ρ (c + 1) := zeroSet_stage I M ρ hρ (c + 1)
      have hset : {x | x ∈ β.zeroSet ∧ ρ cc x = 0} = stageSet M ρ c := by
        rw [hβs]; exact stage_inter M ρ cc
      have hsub : β.zeroSet ⊆ M.zeroSet := by rw [hβs]; exact fun x hx => hx.1
      have hez : e cc ∈ β.zeroSet := by
        rw [hβs]; exact e_mem_stage M ρ e he heρ cc (by simp [hcc])
      have hρz : ρ cc (e cc) ≠ 0 := by
        rw [heρ]; simp
      have := qr_unique_sub I (hρ cc) β (stage_supp I M ρ hρ hM (c + 1)) (stage_qr I M ρ hρ hη hqr cc)
        hψd hψ'd (isMultilinearOnCoords_mono hψ hsub) (isMultilinearOnCoords_mono hψ' hsub)
        (fun x hx hρx => ih (by omega) x (by rw [← hset]; exact ⟨hx, hρx⟩)) hez hρz (hze cc)
      intro x hx
      exact this x (by rw [hβs]; exact hx)
  intro x hx
  exact key t le_rfl x (by rw [stage_top]; exact hx)

open Classical in
/-- **`quasirandomrest` for the combined map** (the set `X` of `extension-to-X-slices`, [Mil26] L1172): if
`ρ = (ρ_1, …, ρ_t)` is `η`-quasirandom with respect to the mixed-linear map `V` (the forms of `V` and `β`), the number of
points `y` for which `ρ` is *not* `η^{1/4}`-quasirandom with respect to the slice `V_{y_{I^c}}` is at most
`p^t √η p^s |G|` (`p^t` combinations, `quasirandomrest` for each; the source's `p^{2s}√η |G_{I^c}|` since `t ≤ s`). -/
theorem bad_slices_card (I : Finset ι) (hI : I.Nonempty) {s t : ℕ} (V : MixedLinearMap p G s)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ}
    (hqr : IsQuasirandomMapWrt p η ρ V) :
    ((Finset.univ.filter fun y : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l z => ρ l (Iᶜ.piecewise y z)) (V.slice Iᶜ y)).card : ℝ) ≤
      (p : ℝ) ^ t * (Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i)) := by
  have hsub : (Finset.univ.filter fun y : ∀ i, G i =>
        ¬ IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun l z => ρ l (Iᶜ.piecewise y z)) (V.slice Iᶜ y)) ⊆
      (Finset.univ.filter fun μ : Fin t → ZMod p => μ ≠ 0).biUnion (fun μ =>
        Finset.univ.filter fun y : ∀ i, G i =>
          ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => (fun x => ∑ l, μ l * ρ l x) (Iᶜ.piecewise y z))
            (V.slice Iᶜ y)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsQuasirandomMapWrt, not_forall] at hy
    obtain ⟨μ, hμ, hbad⟩ := hy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨μ, hμ, hbad⟩
  refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  push_cast
  refine (Finset.sum_le_sum (g := fun _ => Real.sqrt η * (p : ℝ) ^ s * Fintype.card (∀ i, G i))
    fun μ hμ => ?_).trans ?_
  · have hα : IsFormOn p I (fun x : ∀ i, G i => ∑ l, μ l * ρ l x) :=
      Rank.isFormOn_sum _ _ (fun l _ => Rank.isFormOn_const_mul (hρ l) (μ l))
    exact quasirandomrest hα V (hqr μ (Finset.mem_filter.1 hμ).2) Iᶜ (by simpa using hI)
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter fun μ : Fin t → ZMod p => μ ≠ 0).card : ℝ) ≤ (p : ℝ) ^ t := by
      have : (Finset.univ.filter fun μ : Fin t → ZMod p => μ ≠ 0).card ≤ Fintype.card (Fin t → ZMod p) :=
        Finset.card_le_univ _
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc (by positivity)

end Main

end RestrictedAPInverse.Mil26E
