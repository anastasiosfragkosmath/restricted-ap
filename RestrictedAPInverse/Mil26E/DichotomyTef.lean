module

public import RestrictedAPInverse.Mil26E.DichotomyTefPhi

/-!
# [Mil26] §3: the formula-length lemma for `trivialextensionsverydense`

The source (L1191-L1199) says that the points outside `Y'` are "reached by directional convolutions in `O(1)` steps"
but proves no bound on the length of the formula `Φ(x) = ∑ λ_j φ(y_j)`. This module proves it: the extension of
`trivialextensionsverydense` is a *sum of at most `2^k` values of `φ`* (`k = |ι|`) at points of `A'` that depend on
`x`, `A` and `V` only (`trivialextensionsverydense_formula`).

Proof: the induction `TE` of `TrivExtDenseMain.lean` carries along a formula `F` (`TEF`). At the step `k → k+1`, the
extension is `Φ(x) = E_y(x) + E_z(x)` for a decomposition `x_{i0} = y + z` into good slices (`SH.phi_eq`,
`DichotomyTefPhi.lean`), the decomposition is chosen independently of `φ` (it exists for the zero map), and the
formula is the concatenation of the formulas of the two slices, so the length doubles: `2^k`. The constants are those of
`TED.te_succ`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E.TED

open Classical

universe w u v

/-- `TE` with a formula: `Ap` and a map `F` from the points of `V` to lists of at most `2^k` points of `Ap`, such that
every multilinear `φ` has an extension `Φ` with `Φ x = ∑_{q ∈ F x} φ q` on `V`. -/
def TEF (ι : Type w) [DecidableEq ι] [Fintype ι] (k C : ℕ) (a : ℝ) : Prop :=
  ∀ (J : Finset ι), J.card = k → ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type v) [AddCommGroup H] (r : ℕ)
    (β : MixedLinearMap p G r), (∀ j, β.supp j ⊆ J) → HomOrZero β → ∀ ε : ℝ, 0 < ε →
    ε ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ → ∀ A : Set (∀ i, G i), A ⊆ β.zeroSet → CylOn J A →
    (cnt (β.zeroSet \ A) : ℝ) ≤ ε * Fintype.card (∀ i, G i) →
    ∃ Ap : Set (∀ i, G i), Ap ⊆ A ∧ CylOn J Ap ∧ (cnt (β.zeroSet \ Ap) : ℝ) ≤ ε ^ a * Fintype.card (∀ i, G i) ∧
      ∃ F : (∀ i, G i) → List (∀ i, G i),
        (∀ x ∈ β.zeroSet, (F x).length ≤ 2 ^ k ∧ ∀ q ∈ F x, q ∈ Ap) ∧
      ∀ φ : (∀ i, G i) → H, DepOn J φ → IsMultilinearOnCoords (J : Set ι) A φ →
        ∃ Φ : (∀ i, G i) → H, DepOn J Φ ∧ IsMultilinearOnCoords (J : Set ι) β.zeroSet Φ ∧ (∀ x ∈ Ap, Φ x = φ x) ∧
          ∀ x ∈ β.zeroSet, Φ x = ((F x).map φ).sum

lemma tef_zero (ι : Type w) [DecidableEq ι] [Fintype ι] : TEF.{w, u, v} ι 0 1 (1 / 2) := by
  intro J hJ p _ G _ _ _ H _ r β hβJ hβ ε hε0 hεC A hAV hAc hcardA
  have hJ0 : J = ∅ := Finset.card_eq_zero.1 hJ
  subst hJ0
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hε1 : ε < 1 := by
    refine lt_of_le_of_lt hεC ?_
    rw [one_mul]
    have : (2 : ℝ) ≤ (p : ℝ) ^ (r + 1) := by
      calc (2 : ℝ) ≤ p := hp2
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc ((p : ℝ) ^ (r + 1))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) this
      _ < 1 := by norm_num
  have hVall : β.zeroSet = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    intro j
    rcases hβ j with hne | hz
    · exfalso; obtain ⟨i, hi⟩ := hne; exact absurd (hβJ j hi) (by simp)
    · exact hz y
  have hNpos : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have hAuniv : A = Set.univ := by
    by_contra hne
    have hA0 : A = ∅ := by
      by_contra hne'
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hne'
      apply hne
      ext y
      simp only [Set.mem_univ, iff_true]
      exact (hAc a y (by simp)).1 ha
    rw [hVall, hA0] at hcardA
    have : cnt (Set.univ \ (∅ : Set (∀ i, G i))) = Fintype.card (∀ i, G i) := by
      simp [cnt]
    rw [this] at hcardA
    nlinarith
  refine ⟨A, subset_rfl, hAc, ?_, fun x => [x], ?_, ?_⟩
  · rw [hVall, hAuniv]
    have : cnt (Set.univ \ (Set.univ : Set (∀ i, G i))) = 0 := by simp [cnt]
    rw [this]
    simp only [Nat.cast_zero]
    positivity
  · intro x _
    refine ⟨by simp, ?_⟩
    intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq, hAuniv]; trivial
  · intro φ hφd _
    refine ⟨φ, hφd, ?_, fun x _ => rfl, fun x _ => by simp⟩
    intro i hi
    simp at hi

/-- The induction step `TEF(k) → TEF(k+1)` with the constants of `te_succ` and the formula length `2^{k+1}`. -/
theorem tef_succ (ι : Type w) [DecidableEq ι] [Fintype ι] (k C' : ℕ) {a' : ℝ} (ha0 : 0 < a') (ha1 : a' ≤ 1 / 2)
    (h : TEF.{w, u, v} ι k C' a') :
    TEF.{w, u, v} ι (k + 1) (2 * C' + 10 + ⌈2 * (7 * k + 6) / a'⌉₊) (a' / 4) := by
  intro J hJ p _ G _ _ _ H _ r β hβJ hβ ε hε0 hεC A hAV hAc hcardA
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hN1, hN2, hN3, hN4⟩ := ted_numeric k C' ha0 ha1 p r hp2 ε hε0 hεC
  set η := Real.sqrt ε with hη
  have hηpos : 0 < η := Real.sqrt_pos.2 hε0
  have hηε : ε = η * η := (Real.mul_self_sqrt hε0.le).symm
  obtain ⟨i0, hi0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  have hJk : (J.erase i0).card = k := by rw [Finset.card_erase_of_mem hi0]; omega
  set N : ℝ := (Fintype.card (∀ i, G i) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set V := β.zeroSet with hV
  set X : Set (G i0) := {t | (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧
    (cnt {y | Function.update y i0 t ∈ β.zeroSet ∧ Function.update y i0 t ∉ A} : ℝ) ≤ η * N} with hX
  set θ : ℝ := η ^ a' with hθ
  have hagree : ∀ (y y' : ∀ i, G i) (t : G i0), (∀ i ∈ J.erase i0, y i = y' i) →
      ∀ i ∈ J, Function.update y i0 t i = Function.update y' i0 t i := by
    intro y y' t hyy i hi
    by_cases hii : i = i0
    · subst hii; simp
    · simp [Function.update_of_ne hii, hyy i (Finset.mem_erase.2 ⟨hii, hi⟩)]
  -- the induction hypothesis on the slices
  have hIHt : ∀ t ∈ X, ∃ Apt : Set (∀ i, G i), Apt ⊆ {y | Function.update y i0 t ∈ A} ∧
      CylOn (J.erase i0) Apt ∧ (cnt ((vt β i0 t).zeroSet \ Apt) : ℝ) ≤ θ * N ∧
      ∃ F : (∀ i, G i) → List (∀ i, G i),
        (∀ y ∈ (vt β i0 t).zeroSet, (F y).length ≤ 2 ^ k ∧ ∀ q ∈ F y, q ∈ Apt) ∧
      ∀ φ' : (∀ i, G i) → H, DepOn (J.erase i0) φ' →
        IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) {y | Function.update y i0 t ∈ A} φ' →
        ∃ Φ' : (∀ i, G i) → H, DepOn (J.erase i0) Φ' ∧
          IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) (vt β i0 t).zeroSet Φ' ∧
          (∀ y ∈ Apt, Φ' y = φ' y) ∧ ∀ y ∈ (vt β i0 t).zeroSet, Φ' y = ((F y).map φ').sum := by
    intro t ht
    have hne : ∃ y, Function.update y i0 t ∈ β.zeroSet := ht.1
    have hAt : {y | Function.update y i0 t ∈ A} ⊆ (vt β i0 t).zeroSet := fun y hy => by
      rw [mem_vt]; exact hAV hy
    have hcyl : CylOn (J.erase i0) {y | Function.update y i0 t ∈ A} := by
      intro y y' hyy
      exact hAc _ _ (hagree y y' t hyy)
    have hcard : (cnt ((vt β i0 t).zeroSet \ {y | Function.update y i0 t ∈ A}) : ℝ) ≤ η * N := by
      have e : (vt β i0 t).zeroSet \ {y | Function.update y i0 t ∈ A} =
          {y | Function.update y i0 t ∈ β.zeroSet ∧ Function.update y i0 t ∉ A} := by
        ext y; simp [mem_vt]
      rw [e]; exact ht.2
    exact h (J.erase i0) hJk p G H r (vt β i0 t) (vt_supp_subset β i0 t hβJ) (homOrZero_vt hβ i0 t hne) η
      hηpos hN1 {y | Function.update y i0 t ∈ A} hAt hcyl hcard
  choose! Apf hApf using hIHt
  have hFex : ∀ t ∈ X, ∃ F : (∀ i, G i) → List (∀ i, G i),
        (∀ y ∈ (vt β i0 t).zeroSet, (F y).length ≤ 2 ^ k ∧ ∀ q ∈ F y, q ∈ Apf t) ∧
      ∀ φ' : (∀ i, G i) → H, DepOn (J.erase i0) φ' →
        IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) {y | Function.update y i0 t ∈ A} φ' →
        ∃ Φ' : (∀ i, G i) → H, DepOn (J.erase i0) Φ' ∧
          IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) (vt β i0 t).zeroSet Φ' ∧
          (∀ y ∈ Apf t, Φ' y = φ' y) ∧ ∀ y ∈ (vt β i0 t).zeroSet, Φ' y = ((F y).map φ').sum :=
    fun t ht => (hApf t ht).2.2.2
  choose! Ff hFf using hFex
  let Ap : Set (∀ i, G i) := {x | x i0 ∈ X ∧ x ∈ Apf (x i0)}
  have hApfcyl : ∀ t ∈ X, ∀ y : ∀ i, G i, Function.update y i0 t ∈ Apf t ↔ y ∈ Apf t := by
    intro t ht y
    refine (hApf t ht).2.1 _ _ (fun i hi => ?_)
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hmemAp : ∀ t ∈ X, ∀ q ∈ Apf t, Function.update q i0 t ∈ Ap := by
    intro t ht q hq
    refine ⟨by simpa using ht, ?_⟩
    show Function.update q i0 t ∈ Apf (Function.update q i0 t i0)
    rw [Function.update_self]
    exact (hApfcyl t ht q).2 hq
  -- A' ⊆ A
  have hApA : Ap ⊆ A := by
    intro x hx
    have := (hApf (x i0) hx.1).1 hx.2
    simpa using this
  -- cylinder
  have hApcyl : CylOn J Ap := by
    have key : ∀ x y : ∀ i, G i, (∀ i ∈ J, x i = y i) → x ∈ Ap → y ∈ Ap := by
      intro x y hxy hx
      have e : y i0 = x i0 := (hxy i0 hi0).symm
      refine ⟨by rw [e]; exact hx.1, ?_⟩
      show y ∈ Apf (y i0)
      rw [e]
      exact ((hApf _ hx.1).2.1 x y (fun i hi => hxy i (Finset.mem_of_mem_erase hi))).1 hx.2
    intro x y hxy
    exact ⟨key x y hxy, key y x (fun i hi => (hxy i hi).symm)⟩
  -- size
  have hη1 : η ≤ 1 := by
    refine hN1.trans ?_
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp2.trans' (by norm_num)))
  have hε1 : ε ≤ 1 := by rw [hηε]; nlinarith
  have hηa : θ = ε ^ (a' / 2) := by
    rw [hθ, hη, Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le]; congr 1; ring
  have hηθ : η ≤ θ := by
    calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
      _ ≤ η ^ a' := Real.rpow_le_rpow_of_exponent_ge hηpos hη1 (by linarith)
  have hbad := card_bad_core (i0 := i0) (β := β) (A := A) (X := X) (ε := ε) (η := η) hηpos hηε hX hcardA
  have hGpos : (0 : ℝ) < Fintype.card (G i0) := by exact_mod_cast Fintype.card_pos
  have hS1 : (cnt {x | x ∈ β.zeroSet ∧ x i0 ∉ X} : ℝ) ≤ η * N := by
    have hs := sum_slice {x | x ∈ β.zeroSet ∧ x i0 ∉ X} i0
    have hterm : ∀ t : G i0, (cnt {x | Function.update x i0 t ∈ {x | x ∈ β.zeroSet ∧ x i0 ∉ X}} : ℝ) ≤
        if (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X then N else 0 := by
      intro t
      by_cases htB : (∃ y, Function.update y i0 t ∈ β.zeroSet) ∧ t ∉ X
      · rw [if_pos htB]; exact Nat.cast_le.2 (cnt_le_card _)
      · rw [if_neg htB]
        have : {x | Function.update x i0 t ∈ {x | x ∈ β.zeroSet ∧ x i0 ∉ X}} = (∅ : Set (∀ i, G i)) := by
          ext x
          simp only [Set.mem_ofPred_eq, Function.update_self, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hxV
          by_contra hxX
          exact htB ⟨⟨x, hxV⟩, hxX⟩
        rw [this]; simp [cnt]
    have hsum := Finset.sum_le_sum (s := (univ : Finset (G i0))) (fun t _ => hterm t)
    rw [← Nat.cast_sum, hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    push_cast at hsum
    have h2 : (cnt {x | x ∈ β.zeroSet ∧ x i0 ∉ X} : ℝ) * Fintype.card (G i0) ≤ (η * N) * Fintype.card (G i0) := by
      calc _ ≤ _ := hsum
        _ ≤ (η * Fintype.card (G i0)) * N := by
            convert mul_le_mul_of_nonneg_right hbad hNpos.le using 3
            congr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hGpos
  have hS2 : (cnt {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)} : ℝ) ≤ θ * N := by
    have hs := sum_slice {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)} i0
    have hθN : (0 : ℝ) ≤ θ * N := by
      have : 0 ≤ θ := by rw [hθ]; positivity
      positivity
    have hterm : ∀ t : G i0, (cnt {x | Function.update x i0 t ∈
        {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)}} : ℝ) ≤ θ * N := by
      intro t
      by_cases ht : t ∈ X
      · refine le_trans (Nat.cast_le.2 (cnt_mono ?_)) (hApf t ht).2.2.1
        intro x hx
        simp only [Set.mem_ofPred_eq, Function.update_self] at hx
        obtain ⟨hxV, _, hxA⟩ := hx
        refine ⟨(mem_vt β i0 t x).2 hxV, fun hh => hxA ((hApfcyl t ht x).2 hh)⟩
      · have : {x | Function.update x i0 t ∈
            {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)}} = (∅ : Set (∀ i, G i)) := by
          ext x
          simp only [Set.mem_ofPred_eq, Function.update_self, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h; exact absurd h ht
        rw [this]; simpa [cnt] using hθN
    have hsum := Finset.sum_le_sum (s := (univ : Finset (G i0))) (fun t _ => hterm t)
    rw [← Nat.cast_sum, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    push_cast at hsum
    have h2 : (cnt {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)} : ℝ) * Fintype.card (G i0) ≤
        (θ * N) * Fintype.card (G i0) := by linarith
    exact le_of_mul_le_mul_right h2 hGpos
  have hsub : β.zeroSet \ Ap ⊆ {x | x ∈ β.zeroSet ∧ x i0 ∉ X} ∪ {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)} := by
    intro x hx
    obtain ⟨hxV, hxA⟩ := hx
    by_cases hX' : x i0 ∈ X
    · right; exact ⟨hxV, hX', fun hh => hxA ⟨hX', hh⟩⟩
    · left; exact ⟨hxV, hX'⟩
  have hsize : (cnt (β.zeroSet \ Ap) : ℝ) ≤ ε ^ (a' / 4) * N := by
    have h1 : (cnt (β.zeroSet \ Ap) : ℝ) ≤ η * N + θ * N := by
      calc (cnt (β.zeroSet \ Ap) : ℝ) ≤ (cnt ({x | x ∈ β.zeroSet ∧ x i0 ∉ X} ∪
          {x | x ∈ β.zeroSet ∧ x i0 ∈ X ∧ x ∉ Apf (x i0)}) : ℝ) := by exact_mod_cast cnt_mono hsub
        _ ≤ _ := by exact_mod_cast cnt_union_le _ _
        _ ≤ _ := add_le_add hS1 hS2
    have hy : ε ^ (a' / 2) = ε ^ (a' / 4) * ε ^ (a' / 4) := by
      rw [← Real.rpow_add hε0]; congr 1; ring
    have hy0 : 0 ≤ ε ^ (a' / 4) := by positivity
    calc (cnt (β.zeroSet \ Ap) : ℝ) ≤ η * N + θ * N := h1
      _ ≤ θ * N + θ * N := by gcongr
      _ = 2 * ε ^ (a' / 2) * N := by rw [hηa]; ring
      _ ≤ ε ^ (a' / 4) * N := by
          rw [hy]
          have : 2 * (ε ^ (a' / 4) * ε ^ (a' / 4)) ≤ ε ^ (a' / 4) := by nlinarith
          nlinarith
  -- the structure SH for any data
  have mk : ∀ (φ : (∀ i, G i) → H) (E : G i0 → (∀ i, G i) → H), IsMultilinearOnCoords (J : Set ι) A φ →
      (∀ t ∈ X, DepOn (J.erase i0) (E t)) →
      (∀ t ∈ X, IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι)
        {y | Function.update y i0 t ∈ β.zeroSet} (E t)) →
      (∀ t ∈ X, ∀ y ∈ Apf t, E t y = φ (Function.update y i0 t)) →
      SH J i0 β A φ X Apf E ε η θ := by
    intro φ E hφm hEd hEm hEe
    have hres : SH J i0 β A φ X Apf E ε η θ :=
    { hi0 := hi0, hβJ := hβJ, hβ := hβ, hAV := hAV, hφ := hφm, hη := hηpos, hε := hηε, hX := hX,
      hcardA := hcardA,
      hApA := fun t ht y hy => (hApf t ht).1 hy,
      hApcnt := fun t ht => by
        have e : (vt β i0 t).zeroSet \ Apf t = {y | Function.update y i0 t ∈ β.zeroSet ∧ y ∉ Apf t} := by
          ext y; simp [mem_vt]
        have := (hApf t ht).2.2.1
        rwa [e] at this,
      hEdep := hEd,
      hEml := hEm,
      hEext := hEe,
      hnumRel := by
        have : J.card - 1 = k := by omega
        rw [this]; exact hN4,
      hnumDec := hN3 }
    exact hres
  -- the decomposition, independent of `φ`
  have D0 := mk (fun _ => (0 : H)) (fun _ _ => 0) (by intro i _ x a b _ _ _; simp)
    (fun t _ _ _ _ => rfl) (fun t _ i _ x a b _ _ _ => by simp) (fun t _ y _ => rfl)
  have hdec : ∀ x : ∀ i, G i, ∃ q : G i0 × G i0, x ∈ β.zeroSet →
      (q.1 ∈ X ∧ q.2 ∈ X ∧ Function.update x i0 q.1 ∈ β.zeroSet ∧ Function.update x i0 q.2 ∈ β.zeroSet ∧
        q.1 + q.2 = x i0) := by
    intro x
    by_cases hx : x ∈ β.zeroSet
    · obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := D0.dec_at x (x i0) (by simpa using hx)
      exact ⟨(y, z), fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hx⟩
  choose Y hY using hdec
  let Fn : (∀ i, G i) → List (∀ i, G i) := fun x =>
    (Ff (Y x).1 x).map (fun q => Function.update q i0 (Y x).1) ++
      (Ff (Y x).2 x).map (fun q => Function.update q i0 (Y x).2)
  refine ⟨Ap, hApA, hApcyl, hsize, Fn, ?_, ?_⟩
  · intro x hx
    obtain ⟨hy, hz, hyV, hzV, hyz⟩ := hY x hx
    have hF1 := (hFf _ hy).1 x ((mem_vt β i0 _ x).2 hyV)
    have hF2 := (hFf _ hz).1 x ((mem_vt β i0 _ x).2 hzV)
    refine ⟨?_, ?_⟩
    · simp only [Fn, List.length_append, List.length_map]
      rw [pow_succ]
      omega
    · intro q hq
      simp only [Fn, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · exact hmemAp _ hy q' (hF1.2 q' hq')
      · exact hmemAp _ hz q' (hF2.2 q' hq')
  · intro φ hφd hφm
    have hEx : ∀ t ∈ X, ∃ Et : (∀ i, G i) → H, DepOn (J.erase i0) Et ∧
        IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) (vt β i0 t).zeroSet Et ∧
        (∀ y ∈ Apf t, Et y = φ (Function.update y i0 t)) ∧
        ∀ y ∈ (vt β i0 t).zeroSet, Et y = ((Ff t y).map fun w => φ (Function.update w i0 t)).sum := by
      intro t ht
      exact (hFf t ht).2 (fun y => φ (Function.update y i0 t))
        (fun y y' hyy => hφd _ _ (hagree y y' t hyy)) (isMultilinearOnCoords_slice hφm i0 t)
    choose! E hE using hEx
    have hSH : SH J i0 β A φ X Apf E ε η θ := by
      refine mk φ E hφm (fun t ht => (hE t ht).1) (fun t ht => ?_) (fun t ht y hy => (hE t ht).2.2.1 y hy)
      have e : (vt β i0 t).zeroSet = {y | Function.update y i0 t ∈ β.zeroSet} := by
        ext y; exact mem_vt β i0 t y
      have := (hE t ht).2.1
      rwa [e] at this
    obtain ⟨Φ, hΦd, hΦm, hΦe⟩ := hSH.exists_phi
    refine ⟨Φ, hΦd, hΦm, fun x hx => hΦe x hx.1 hx.2, ?_⟩
    intro x hx
    obtain ⟨hy, hz, hyV, hzV, hyz⟩ := hY x hx
    rw [hSH.phi_eq hApfcyl Φ hΦd hΦm hΦe x hx _ _ hy hz hyV hzV hyz]
    have e1 := (hE _ hy).2.2.2 x ((mem_vt β i0 _ x).2 hyV)
    have e2 := (hE _ hz).2.2.2 x ((mem_vt β i0 _ x).2 hzV)
    rw [e1, e2]
    simp only [Fn, List.map_append, List.sum_append, List.map_map]
    rfl

theorem tef_exists (ι : Type w) [DecidableEq ι] [Fintype ι] (k : ℕ) :
    ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 / 2 ∧ TEF.{w, u, v} ι k C a := by
  induction k with
  | zero => exact ⟨1, 1 / 2, by norm_num, le_rfl, tef_zero ι⟩
  | succ k ih =>
    obtain ⟨C', a', ha0, ha1, h⟩ := ih
    exact ⟨_, a' / 4, by positivity, by linarith, tef_succ ι k C' ha0 ha1 h⟩

end RestrictedAPInverse.Mil26E.TED

namespace RestrictedAPInverse.Mil26E

open Classical in
/-- **The formula-length lemma for `Mil26.trivialextensionsverydense`** ([Mil26] L761-L765, L806-L826; used at L1191-L1199):
the statement of `trivialextensionsverydense` with the extension given by a formula. The set `A'` and a map `F` from
points of `V` to lists of points of `A'`, of length at most `2^k` (`k = |ι|`), depend on `A` and `V` only, and every
multilinear `φ` on `A` has the extension `Φ(x) = ∑_{q ∈ F x} φ(q)` (so `Φ` is a sum of at most `2^k` values of `φ` at
points of `A'`, independent of `φ`); `Φ` is multilinear on `V`, equals `φ` on `A'`, and is unique in the sense of
`trivialextensionsverydense`. Constants `C`, `a` before `p` and the spaces. -/
theorem trivialextensionsverydense_formula (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] (r : ℕ) (β : MixedLinearMap p G r), β.IsHomogeneous →
        ∀ ε : ℝ, 0 < ε → ε ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
        ∀ A : Finset (∀ i, G i), (∀ x ∈ A, x ∈ β.zeroSet) →
        ((univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A).card : ℝ) ≤ ε * Fintype.card (∀ i, G i) →
        ∃ A' : Finset (∀ i, G i), A' ⊆ A ∧
          ((univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ A').card : ℝ) ≤ ε ^ a * Fintype.card (∀ i, G i) ∧
          ∃ F : (∀ i, G i) → List (∀ i, G i),
            (∀ x ∈ β.zeroSet, (F x).length ≤ 2 ^ Fintype.card ι ∧ ∀ q ∈ F x, q ∈ A') ∧
          ∀ φ : (∀ i, G i) → H, IsMultilinearOn (A : Set (∀ i, G i)) φ →
            ∃ Φ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Φ ∧ (∀ x ∈ A', Φ x = φ x) ∧
              (∀ x ∈ β.zeroSet, Φ x = ((F x).map φ).sum) ∧
              ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn β.zeroSet Ψ → (∀ x ∈ A', Ψ x = φ x) →
                ∀ x ∈ β.zeroSet, Ψ x = Φ x := by
  obtain ⟨C₀, a, ha0, ha1, hTE⟩ := TED.tef_exists.{0, 0, 0} ι (Fintype.card ι)
  refine ⟨C₀ + ⌈((2 * Fintype.card ι + 1 : ℕ) : ℝ) / a⌉₊, a, ha0, ha1, ?_⟩
  intro p _ G _ _ _ H _ r β hβ ε hε0 hεC A hAV hcard
  set k := Fintype.card ι with hk
  set C : ℕ := C₀ + ⌈((2 * k + 1 : ℕ) : ℝ) / a⌉₊ with hC
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hεC₀ : ε ≤ ((p : ℝ) ^ (C₀ * (r + 1)))⁻¹ := by
    refine hεC.trans ?_
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ (by omega))
  have hCa : ((2 * k + 1 : ℕ) : ℝ) ≤ C * a := by
    have h1 : ((2 * k + 1 : ℕ) : ℝ) / a ≤ ⌈((2 * k + 1 : ℕ) : ℝ) / a⌉₊ := Nat.le_ceil _
    have h2 : ((⌈((2 * k + 1 : ℕ) : ℝ) / a⌉₊ : ℕ) : ℝ) ≤ C := by
      rw [hC]; push_cast; linarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ C₀)]
    have := h1.trans h2
    rwa [div_le_iff₀ ha0] at this
  have hεδ : ε ^ a ≤ TED.deltaU p k r := TED.eps_pow_le_deltaU k C ha0 hε0 r hCa hεC
  have hcyl : ∀ S : Set (∀ i, G i), TED.CylOn Finset.univ S := by
    intro S x y h
    have : x = y := funext fun i => h i (Finset.mem_univ i)
    rw [this]
  have hcntdiff : ∀ B : Finset (∀ i, G i), TED.cnt (β.zeroSet \ (B : Set (∀ i, G i))) =
      (univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ B).card := by
    intro B
    rw [TED.cnt_eq_card]
    congr 1
    ext x
    simp
  obtain ⟨Ap, hApA, _, hsize, F, hF, hφ⟩ := hTE Finset.univ Finset.card_univ p G H r β
    (fun j => Finset.subset_univ _)
    (TED.HomOrZero.of_homogeneous hβ) ε hε0 hεC₀ (A : Set (∀ i, G i)) (fun x hx => hAV x (Finset.mem_coe.1 hx))
    (hcyl _) (by rw [hcntdiff]; exact hcard)
  refine ⟨univ.filter fun x => x ∈ Ap, ?_, ?_, F, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_coe.1 (hApA hx)
  · have h1 : TED.cnt (β.zeroSet \ Ap) = (univ.filter fun x => x ∈ β.zeroSet ∧ x ∉ (univ.filter fun x => x ∈ Ap)).card := by
      rw [TED.cnt_eq_card]
      congr 1
      ext x
      simp
    rw [h1] at hsize
    exact hsize
  · intro x hx
    refine ⟨(hF x hx).1, fun q hq => ?_⟩
    simpa using (hF x hx).2 q hq
  · intro φ hφm
    have hφd : TED.DepOn Finset.univ φ := fun x y h => by
      have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    obtain ⟨Φ, hΦd, hΦm, hΦe, hΦF⟩ := hφ φ hφd (by rw [Finset.coe_univ]; exact isMultilinearOnCoords_univ_iff.2 hφm)
    have hΦm' : IsMultilinearOn β.zeroSet Φ := by
      rw [Finset.coe_univ] at hΦm; exact isMultilinearOnCoords_univ_iff.1 hΦm
    refine ⟨Φ, hΦm', fun x hx => ?_, hΦF, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hΦe x hx
    · intro Ψ hΨ hΨe x hx
      have hD : IsMultilinearOn β.zeroSet (fun y => Ψ y - Φ y) :=
        isMultilinearOnCoords_univ_iff.1 (TED.isMultilinearOnCoords_sub (isMultilinearOnCoords_univ_iff.2 hΨ)
          (isMultilinearOnCoords_univ_iff.2 hΦm'))
      have hsp : ((univ.filter fun y => y ∈ β.zeroSet ∧ (Ψ y - Φ y) ≠ 0).card : ℝ) ≤
          ((2 : ℝ) ^ (Fintype.card ι + 1) * (p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i) := by
        have hsub : (univ.filter fun y => y ∈ β.zeroSet ∧ (Ψ y - Φ y) ≠ 0) ⊆
            univ.filter fun y => y ∈ β.zeroSet ∧ y ∉ Ap := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨hy.1, fun hyA => hy.2 ?_⟩
          rw [hΨe y (by simpa using hyA), hΦe y hyA, sub_self]
        have hNn : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
        calc ((univ.filter fun y => y ∈ β.zeroSet ∧ (Ψ y - Φ y) ≠ 0).card : ℝ) ≤
            ((univ.filter fun y => y ∈ β.zeroSet ∧ y ∉ Ap).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card hsub)
          _ = (TED.cnt (β.zeroSet \ Ap) : ℝ) := by
              rw [TED.cnt_eq_card]; congr 2; ext y; simp
          _ ≤ ε ^ a * Fintype.card (∀ i, G i) := hsize
          _ ≤ TED.deltaU p k r * Fintype.card (∀ i, G i) := mul_le_mul_of_nonneg_right hεδ hNn
          _ = _ := by rw [hk]; rfl
      have := TED.uniq_sparse_full β hβ _ hD hsp x hx
      exact sub_eq_zero.1 this

end RestrictedAPInverse.Mil26E
