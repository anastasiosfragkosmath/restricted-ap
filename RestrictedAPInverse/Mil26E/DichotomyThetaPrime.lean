module

public import RestrictedAPInverse.Mil26E.DichotomySlices

/-!
# [Mil26] §3: assembling `θ'` across the slices and the uniqueness on a pair of slices

Step `extension-to-U` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1191-L1199), the
assembly and the pair-of-slices uniqueness (the source does not prove the uniqueness at L1196; it is proved here); the Markov count for the almost-multilinear
step and the very-dense extension are not in this module:

* `theta_prime_exists`: for each good slice `y` (`ρ` quasirandom with respect to `B_{y_{I^c}}`, `e^{(l)} ∈ B_{y_{I^c}}`) the
  extension `ψ_y` of `extension_to_X_slices_exists`, chosen as a function `Ψ y` of the `I^c`-part of `y` only
  (`θ'(y) = ψ_{y_{I^c}}(y_I)`, L1191);
* `slice_inter_subset`: `V_x ∩ V_y ⊆ V_z` for the slices at `x_d = a`, `y_d = b`, `z_d = a + b` (this is why the pair of
  slices of L1194-L1196 suffices);
* `theta_prime_triple`, `theta_prime_respects_triple`: the uniqueness on a pair of slices: if `ρ` is quasirandom (threshold
  of `qrExtension`) with respect to the pair `B_{u₁} ∩ B_{u₂}` of slices, then `ψ_{u₁} + ψ_{u₂} = ψ_{u₃}` on `B_{u₁} ∩ B_{u₂}`,
  and `θ'(u₁) + θ'(u₂) = θ'(u₃)` for points of the variety that differ only in the coordinate `d ∈ I^c` with
  `u₃,d = u₁,d + u₂,d` (a respected additive triple).
-/

@[expose] public noncomputable section

open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ThetaPrime

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

lemma slice_supp_subset {s : ℕ} (B : MixedLinearMap p G s) (I : Finset ι) (y : ∀ i, G i) (j : Fin s) :
    (B.slice Iᶜ y).supp j ⊆ I := by
  intro i hi
  simp only [MixedLinearMap.slice, Finset.mem_sdiff, Finset.mem_compl, not_not] at hi
  exact hi.2

lemma piecewise_compl_canon (I : Finset ι) (y z : ∀ i, G i) :
    Iᶜ.piecewise (Iᶜ.piecewise y (0 : ∀ i, G i)) z = Iᶜ.piecewise y z := by
  funext i
  by_cases hi : i ∈ Iᶜ
  · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
  · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]

/-- The set `{M_y = 0}` of a slice only depends on the `I^c`-part of `y`. -/
lemma mem_slice_zeroSet_congr {s : ℕ} (B : MixedLinearMap p G s) (I : Finset ι) {y y' : ∀ i, G i}
    (h : ∀ i ∉ I, y i = y' i) (z : ∀ i, G i) :
    z ∈ (B.slice Iᶜ y).zeroSet ↔ z ∈ (B.slice Iᶜ y').zeroSet := by
  have : Iᶜ.piecewise y z = Iᶜ.piecewise y' z := by
    funext i
    by_cases hi : i ∈ Iᶜ
    · simp [Finset.piecewise_eq_of_mem _ _ _ hi, h i (by simpa using hi)]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]
  rw [MixedLinearMap.mem_zeroSet_slice, MixedLinearMap.mem_zeroSet_slice, this]

/-- **`nonvanishing-or-variety-dichotomy` (`extension-to-U`)**, assembly ([Mil26] L1191): the extensions `ψ_y` of the good
slices, chosen as a function `Ψ y` of the `I^c`-part of `y` only. `B` is the mixed-linear map of `V ∩ {β = 0}`, `Sg` the
set of good points (saturated in the `I`-coordinates). -/
theorem theta_prime_exists (I : Finset ι) {s t : ℕ} (B : MixedLinearMap p G s)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l))
    {η : ℝ} (hη : η ≤ qrExtThreshold p I.card (s + t))
    (e : Fin t → ∀ i, G i) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    (θ : (∀ i, G i) → H) (Sg : Set (∀ i, G i))
    (hsat : ∀ y ∈ Sg, ∀ y', (∀ i ∉ I, y i = y' i) → y' ∈ Sg)
    (hqr : ∀ y ∈ Sg, IsQuasirandomMapWrt p η ρ (B.slice Iᶜ y))
    (he : ∀ y ∈ Sg, ∀ l, e l ∈ (B.slice Iᶜ y).zeroSet)
    (hθ : ∀ y ∈ Sg, IsMultilinearOnCoords (↑I : Set ι)
      {z | z ∈ (B.slice Iᶜ y).zeroSet ∧ ∀ l, ρ l z = 0} (fun z => θ (Iᶜ.piecewise y z))) :
    ∃ Ψ : (∀ i, G i) → (∀ i, G i) → H, (∀ y y', (∀ i ∉ I, y i = y' i) → Ψ y = Ψ y') ∧
      ∀ y ∈ Sg, (∀ z z', (∀ i ∈ I, z i = z' i) → Ψ y z = Ψ y z') ∧
        IsMultilinearOnCoords (↑I : Set ι) (B.slice Iᶜ y).zeroSet (Ψ y) ∧
        (∀ z ∈ (B.slice Iᶜ y).zeroSet, (∀ l, ρ l z = 0) → Ψ y z = θ (Iᶜ.piecewise y z)) ∧
        ∀ l, Ψ y (e l) = 0 := by
  classical
  have key : ∀ y ∈ Sg, ∃ ψ : (∀ i, G i) → H, (∀ x y' : ∀ i, G i, (∀ i ∈ I, x i = y' i) → ψ x = ψ y') ∧
      IsMultilinearOnCoords (↑I : Set ι) (B.slice Iᶜ y).zeroSet ψ ∧
      (∀ z ∈ (B.slice Iᶜ y).zeroSet, (∀ l, ρ l z = 0) → ψ z = θ (Iᶜ.piecewise y z)) ∧ ∀ l, ψ (e l) = 0 := by
    intro y hy
    have hθd : ∀ x y' : ∀ i, G i, (∀ i ∈ I, x i = y' i) → θ (Iᶜ.piecewise y x) = θ (Iᶜ.piecewise y y') := by
      intro x y' h
      congr 1
      funext i
      by_cases hi : i ∈ Iᶜ
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
      · simp [Finset.piecewise_eq_of_notMem _ _ _ hi, h i (by simpa using hi)]
    obtain ⟨ψ, h1, h2, h3, h4⟩ := extension_to_X_slices_exists I (B.slice Iᶜ y) ρ hρ (slice_supp_subset B I y) hη
      (hqr y hy) e (he y hy) heρ (θ := fun z => θ (Iᶜ.piecewise y z)) hθd (hθ y hy)
    exact ⟨ψ, h1, h2, fun z hz hρz => h3 z hz hρz, h4⟩
  let canon : (∀ i, G i) → (∀ i, G i) := fun y => Iᶜ.piecewise y 0
  have hcanon : ∀ y i, i ∉ I → canon y i = y i := by
    intro y i hi
    simp [canon, Finset.piecewise_eq_of_mem _ _ _ (by simpa using hi : i ∈ Iᶜ)]
  let Ψ : (∀ i, G i) → (∀ i, G i) → H := fun y =>
    if h : canon y ∈ Sg then (key _ h).choose else 0
  refine ⟨Ψ, fun y y' h => ?_, fun y hy => ?_⟩
  · have : canon y = canon y' := by
      funext i
      by_cases hi : i ∈ I
      · simp [canon, Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hi : i ∉ Iᶜ)]
      · rw [hcanon y i hi, hcanon y' i hi, h i hi]
    simp only [Ψ, this]
  · have hc : canon y ∈ Sg := hsat y hy _ (fun i hi => (hcanon y i hi).symm)
    have hΨ : Ψ y = (key _ hc).choose := by simp [Ψ, hc]
    obtain ⟨h1, h2, h3, h4⟩ := (key _ hc).choose_spec
    have hz : ∀ z, z ∈ (B.slice Iᶜ (canon y)).zeroSet ↔ z ∈ (B.slice Iᶜ y).zeroSet :=
      fun z => mem_slice_zeroSet_congr B I (fun i hi => hcanon y i hi) z
    have hset : (B.slice Iᶜ (canon y)).zeroSet = (B.slice Iᶜ y).zeroSet := Set.ext hz
    rw [hΨ]
    refine ⟨h1, by rw [← hset]; exact h2, fun z hz' hρz => ?_, h4⟩
    rw [h3 z ((hz z).2 hz') hρz]
    simp only [canon, piecewise_compl_canon]

lemma isMultilinearOnCoords_add {J : Set ι} {S : Set (∀ i, G i)} {f g : (∀ i, G i) → H}
    (hf : IsMultilinearOnCoords J S f) (hg : IsMultilinearOnCoords J S g) :
    IsMultilinearOnCoords J S (fun x => f x + g x) := by
  intro i hi x a b h1 h2 h3
  have e1 := hf i hi x a b h1 h2 h3
  have e2 := hg i hi x a b h1 h2 h3
  show f (Function.update x i a) + g (Function.update x i a) + (f (Function.update x i b) + g (Function.update x i b)) =
    f (Function.update x i (a + b)) + g (Function.update x i (a + b))
  rw [← e1, ← e2]
  abel

/-- The zero set of a mixed-linear map is closed under adding two values of one coordinate: if the points with
`u_d = a` and `u_d = b` lie in `{B = 0}`, so does the point with `u_d = a + b`. -/
lemma update_add_mem_zeroSet {s : ℕ} (B : MixedLinearMap p G s) (u : ∀ i, G i) (d : ι) (a b : G d)
    (h1 : Function.update u d a ∈ B.zeroSet) (h2 : Function.update u d b ∈ B.zeroSet) :
    Function.update u d (a + b) ∈ B.zeroSet := by
  intro j
  by_cases hd : d ∈ B.supp j
  · rw [(B.isFormOn j).2 d hd u a b, h1 j, h2 j, add_zero]
  · rw [(B.isFormOn j).1 (Function.update u d (a + b)) (Function.update u d a) (fun i hi => by
      have : i ≠ d := fun h => hd (h ▸ hi)
      simp [Function.update_of_ne this])]
    exact h1 j

/-- `V_x ∩ V_y ⊆ V_z` for the slices at `x_d = a`, `y_d = b`, `z_d = a + b` ([Mil26] L1194: the pair of slices suffices). -/
lemma slice_inter_subset {s : ℕ} (B : MixedLinearMap p G s) (I : Finset ι) {d : ι} (hd : d ∉ I) (u : ∀ i, G i)
    (a b : G d) (w : ∀ i, G i) (h1 : w ∈ (B.slice Iᶜ (Function.update u d a)).zeroSet)
    (h2 : w ∈ (B.slice Iᶜ (Function.update u d b)).zeroSet) :
    w ∈ (B.slice Iᶜ (Function.update u d (a + b))).zeroSet := by
  have hdc : d ∈ Iᶜ := by simpa using hd
  rw [MixedLinearMap.mem_zeroSet_slice] at h1 h2 ⊢
  have e : ∀ v : G d, Iᶜ.piecewise (Function.update u d v) w = Function.update (Iᶜ.piecewise u w) d v :=
    fun v => (Finset.update_piecewise_of_mem (s := Iᶜ) (f := u) (g := w) hdc v).symm
  rw [e] at h1 h2 ⊢
  exact update_add_mem_zeroSet B _ d a b h1 h2

/-- The properties of the extension `ψ_y` of the slice `y` ([Mil26] L1172-L1181). -/
def SliceExt (I : Finset ι) {s t : ℕ} (B : MixedLinearMap p G s) (ρ : Fin t → (∀ i, G i) → ZMod p)
    (e : Fin t → ∀ i, G i) (θ : (∀ i, G i) → H) (y : ∀ i, G i) (ψ : (∀ i, G i) → H) : Prop :=
  (∀ z z', (∀ i ∈ I, z i = z' i) → ψ z = ψ z') ∧
    IsMultilinearOnCoords (↑I : Set ι) (B.slice Iᶜ y).zeroSet ψ ∧
    (∀ z ∈ (B.slice Iᶜ y).zeroSet, (∀ l, ρ l z = 0) → ψ z = θ (Iᶜ.piecewise y z)) ∧ ∀ l, ψ (e l) = 0

/-- **Uniqueness on a pair of slices** (step `extension-to-U` of `nonvanishing-or-variety-dichotomy`, [Mil26] L1192-L1196;
the source does not prove this at L1196). Let `u₁, u₂, u₃` differ only in the coordinate `d ∉ I` with `u₃,d = u₁,d + u₂,d`, and let
`ψ_k` be extensions of the slices at `u_k` (`SliceExt`). If `θ` respects the triple on `D` (`hD`) and `ρ` is `η`-quasirandom,
`η ≤ qrExtThreshold p |I| (2s + t)`, with respect to the pair of slices `B_{u₁} ∩ B_{u₂}`, then
`ψ₁ + ψ₂ = ψ₃` on `B_{u₁} ∩ B_{u₂}`. -/
theorem theta_prime_triple (I : Finset ι) {s t : ℕ} (B : MixedLinearMap p G s)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l))
    (e : Fin t → ∀ i, G i) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    (θ : (∀ i, G i) → H) (u : ∀ i, G i) {d : ι} (hd : d ∉ I) (a b : G d)
    {η : ℝ} (hη : η ≤ qrExtThreshold p I.card ((s + s) + t))
    (hqr : IsQuasirandomMapWrt p η ρ ((B.slice Iᶜ (Function.update u d a)).append
      (B.slice Iᶜ (Function.update u d b))))
    (he1 : ∀ l, e l ∈ (B.slice Iᶜ (Function.update u d a)).zeroSet)
    (he2 : ∀ l, e l ∈ (B.slice Iᶜ (Function.update u d b)).zeroSet)
    {ψ₁ ψ₂ ψ₃ : (∀ i, G i) → H} (h1 : SliceExt I B ρ e θ (Function.update u d a) ψ₁)
    (h2 : SliceExt I B ρ e θ (Function.update u d b) ψ₂)
    (h3 : SliceExt I B ρ e θ (Function.update u d (a + b)) ψ₃)
    (hD : ∀ w ∈ ((B.slice Iᶜ (Function.update u d a)).append (B.slice Iᶜ (Function.update u d b))).zeroSet,
      (∀ l, ρ l w = 0) →
      θ (Iᶜ.piecewise (Function.update u d a) w) + θ (Iᶜ.piecewise (Function.update u d b) w) =
        θ (Iᶜ.piecewise (Function.update u d (a + b)) w)) :
    ∀ w ∈ ((B.slice Iᶜ (Function.update u d a)).append (B.slice Iᶜ (Function.update u d b))).zeroSet,
      ψ₁ w + ψ₂ w = ψ₃ w := by
  set M := (B.slice Iᶜ (Function.update u d a)).append (B.slice Iᶜ (Function.update u d b)) with hM
  have hMz : ∀ w, w ∈ M.zeroSet ↔ w ∈ (B.slice Iᶜ (Function.update u d a)).zeroSet ∧
      w ∈ (B.slice Iᶜ (Function.update u d b)).zeroSet := by
    intro w
    rw [hM, MixedLinearMap.zeroSet_append]
    rfl
  have hM1 : M.zeroSet ⊆ (B.slice Iᶜ (Function.update u d a)).zeroSet := fun w hw => ((hMz w).1 hw).1
  have hM2 : M.zeroSet ⊆ (B.slice Iᶜ (Function.update u d b)).zeroSet := fun w hw => ((hMz w).1 hw).2
  have hM3 : M.zeroSet ⊆ (B.slice Iᶜ (Function.update u d (a + b))).zeroSet := fun w hw =>
    slice_inter_subset B I hd u a b w ((hMz w).1 hw).1 ((hMz w).1 hw).2
  have hMs : ∀ j, M.supp j ⊆ I := by
    intro j
    rw [hM]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [MixedLinearMap.append, Fin.append_left]
      exact slice_supp_subset B I (Function.update u d a) j
    · simp only [MixedLinearMap.append, Fin.append_right]
      exact slice_supp_subset B I (Function.update u d b) j
  have heM : ∀ l, e l ∈ M.zeroSet := fun l => (hMz _).2 ⟨he1 l, he2 l⟩
  exact extension_to_X_slices_unique I M ρ hρ hMs hη hqr e heM heρ
    (ψ := fun w => ψ₁ w + ψ₂ w) (ψ' := ψ₃)
    (fun x y' h => by simp only [h1.1 x y' h, h2.1 x y' h]) h3.1
    (isMultilinearOnCoords_add (isMultilinearOnCoords_mono h1.2.1 hM1) (isMultilinearOnCoords_mono h2.2.1 hM2))
    (isMultilinearOnCoords_mono h3.2.1 hM3)
    (fun x hx hρx => by
      rw [h1.2.2.1 x (hM1 hx) hρx, h2.2.2.1 x (hM2 hx) hρx, h3.2.2.1 x (hM3 hx) hρx]
      exact hD x hx hρx)
    (fun l => by simp only [h1.2.2.2 l, h2.2.2.2 l, h3.2.2.2 l, add_zero])

/-- **`θ'` respects the additive triple** ([Mil26] L1191-L1196): with `θ'(u) = ψ_u(u)` (`ψ_u = Ψ u`), for points `u₁, u₂ ∈ {B = 0}`
differing only in the coordinate `d ∉ I`, `θ'(u₁) + θ'(u₂) = θ'(u₃)` for `u₃,d = u₁,d + u₂,d`, under the hypotheses of
`theta_prime_triple`. -/
theorem theta_prime_respects_triple (I : Finset ι) {s t : ℕ} (B : MixedLinearMap p G s)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l))
    (e : Fin t → ∀ i, G i) (heρ : ∀ l j, ρ j (e l) = if l = j then 1 else 0)
    (θ : (∀ i, G i) → H) (Ψ : (∀ i, G i) → (∀ i, G i) → H) (u : ∀ i, G i) {d : ι} (hd : d ∉ I) (a b : G d)
    {η : ℝ} (hη : η ≤ qrExtThreshold p I.card ((s + s) + t))
    (hqr : IsQuasirandomMapWrt p η ρ ((B.slice Iᶜ (Function.update u d a)).append
      (B.slice Iᶜ (Function.update u d b))))
    (he1 : ∀ l, e l ∈ (B.slice Iᶜ (Function.update u d a)).zeroSet)
    (he2 : ∀ l, e l ∈ (B.slice Iᶜ (Function.update u d b)).zeroSet)
    (h1 : SliceExt I B ρ e θ (Function.update u d a) (Ψ (Function.update u d a)))
    (h2 : SliceExt I B ρ e θ (Function.update u d b) (Ψ (Function.update u d b)))
    (h3 : SliceExt I B ρ e θ (Function.update u d (a + b)) (Ψ (Function.update u d (a + b))))
    (hu1 : Function.update u d a ∈ B.zeroSet) (hu2 : Function.update u d b ∈ B.zeroSet)
    (hD : ∀ w ∈ ((B.slice Iᶜ (Function.update u d a)).append (B.slice Iᶜ (Function.update u d b))).zeroSet,
      (∀ l, ρ l w = 0) →
      θ (Iᶜ.piecewise (Function.update u d a) w) + θ (Iᶜ.piecewise (Function.update u d b) w) =
        θ (Iᶜ.piecewise (Function.update u d (a + b)) w)) :
    Ψ (Function.update u d a) (Function.update u d a) + Ψ (Function.update u d b) (Function.update u d b) =
      Ψ (Function.update u d (a + b)) (Function.update u d (a + b)) := by
  have hI : ∀ (c : G d) i, i ∈ I → Function.update u d c i = u i := fun c i hi =>
    Function.update_of_ne (fun h : i = d => hd (h ▸ hi)) c u
  have hw : Function.update u d a ∈ ((B.slice Iᶜ (Function.update u d a)).append
      (B.slice Iᶜ (Function.update u d b))).zeroSet := by
    rw [MixedLinearMap.zeroSet_append]
    refine ⟨?_, ?_⟩
    · show Iᶜ.piecewise (Function.update u d a) (Function.update u d a) ∈ B.zeroSet
      rw [Finset.piecewise_same]; exact hu1
    · show Iᶜ.piecewise (Function.update u d b) (Function.update u d a) ∈ B.zeroSet
      have : Iᶜ.piecewise (Function.update u d b) (Function.update u d a) = Function.update u d b := by
        funext i
        by_cases hi : i ∈ Iᶜ
        · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
        · have hiI : i ∈ I := by simpa using hi
          simp [Finset.piecewise_eq_of_notMem _ _ _ hi, hI a i hiI, hI b i hiI]
      rw [this]; exact hu2
  have key := theta_prime_triple I B ρ hρ e heρ θ u hd a b hη hqr he1 he2 h1 h2 h3 hD _ hw
  have e2 : Ψ (Function.update u d b) (Function.update u d b) = Ψ (Function.update u d b) (Function.update u d a) :=
    h2.1 _ _ (fun i hi => by rw [hI b i hi, hI a i hi])
  have e3 : Ψ (Function.update u d (a + b)) (Function.update u d (a + b)) =
      Ψ (Function.update u d (a + b)) (Function.update u d a) :=
    h3.1 _ _ (fun i hi => by rw [hI _ i hi, hI a i hi])
  rw [e2, e3]
  exact key

end ThetaPrime

end RestrictedAPInverse.Mil26E
