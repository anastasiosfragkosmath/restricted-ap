module

public import RestrictedAPInverse.Mil26E.TrivExtDenseRel
public import RestrictedAPInverse.Mil26E.TrivExtDenseNum

/-!
# [Mil26] §3: the induction of the corrected proof of `trivialextensionsverydense`

Step `induction-extension-construction` of `trivialextensionsverydense` and the
main induction. The statement `TE ι k C a` is the lemma for active sets `J` of size `k`: for every variety
`V = {β = 0}` with components on the coordinates of `J` (`HomOrZero`: nonempty coordinate set or zero), every `ε ≤ p^{-C(r+1)}`
and every `J`-cylinder `A ⊆ V` with `|V ∖ A| ≤ ε|G|`, there is a `J`-cylinder `A' ⊆ A` (not depending on the map) with
`|V ∖ A'| ≤ ε^a |G|` such that every `J`-dependent `φ` that is multilinear on `A` agrees on `A'` with a `J`-dependent map
that is multilinear on `V`.

* `te_zero`: `k = 0` (then `V` is the whole space, `A` a cylinder over no coordinate, so `A = V`);
* `te_succ`: the step `k → k + 1`: the good slices `X`, the induction hypothesis for every slice
  `V_t` (codimension `r`, parameter `η = √ε`), `A' = ⋃_{t ∈ X} A'_t × {t}`, its size (`ε^{a'/4}`), and the extension
  by `SH.exists_phi`; the constants `C = 2C' + 10 + ⌈2(7k+6)/a'⌉`, `a = a'/4` (`ted_numeric`);
* `te_exists`: the constants for every `k`;
* `uniq_sparse_full`: Lemma U for the full product.

Route deviation: the induction starts at `k = 0`, where it is trivial, and so the lemma
`triviallinearextension` is not needed: the case `k = 1` is the general step (Lemma Ch gives the linear extension).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E.TED

open Classical

universe w u v

/-- The statement `E(k)` of the induction: constants `C`, `a`; `J` with `|J| = k`; all sets are cylinders over the
coordinates outside `J` and all maps depend on `J` only. -/
def TE (ι : Type w) [DecidableEq ι] [Fintype ι] (k C : ℕ) (a : ℝ) : Prop :=
  ∀ (J : Finset ι), J.card = k → ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type u) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type v) [AddCommGroup H] (r : ℕ)
    (β : MixedLinearMap p G r), (∀ j, β.supp j ⊆ J) → HomOrZero β → ∀ ε : ℝ, 0 < ε →
    ε ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ → ∀ A : Set (∀ i, G i), A ⊆ β.zeroSet → CylOn J A →
    (cnt (β.zeroSet \ A) : ℝ) ≤ ε * Fintype.card (∀ i, G i) →
    ∃ Ap : Set (∀ i, G i), Ap ⊆ A ∧ CylOn J Ap ∧ (cnt (β.zeroSet \ Ap) : ℝ) ≤ ε ^ a * Fintype.card (∀ i, G i) ∧
      ∀ φ : (∀ i, G i) → H, DepOn J φ → IsMultilinearOnCoords (J : Set ι) A φ →
        ∃ Φ : (∀ i, G i) → H, DepOn J Φ ∧ IsMultilinearOnCoords (J : Set ι) β.zeroSet Φ ∧ ∀ x ∈ Ap, Φ x = φ x

lemma te_zero (ι : Type w) [DecidableEq ι] [Fintype ι] : TE.{w, u, v} ι 0 1 (1 / 2) := by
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
  refine ⟨A, subset_rfl, hAc, ?_, ?_⟩
  · rw [hVall, hAuniv]
    have : cnt (Set.univ \ (Set.univ : Set (∀ i, G i))) = 0 := by simp [cnt]
    rw [this]
    simp only [Nat.cast_zero]
    positivity
  · intro φ hφd _
    refine ⟨φ, hφd, ?_, fun x _ => rfl⟩
    intro i hi
    simp at hi

lemma cnt_eq_card {ι : Type w} [DecidableEq ι] [Fintype ι] {G : ι → Type u} [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (S : Set (∀ i, G i)) : cnt S = (univ.filter fun x => x ∈ S).card := by
  unfold cnt; convert rfl

/-- The induction step `E(k) → E(k+1)` with the constants `C = 2C' + 10 + ⌈2(7k+6)/a'⌉` and `a = a'/4`. -/
theorem te_succ (ι : Type w) [DecidableEq ι] [Fintype ι] (k C' : ℕ) {a' : ℝ} (ha0 : 0 < a') (ha1 : a' ≤ 1 / 2)
    (h : TE.{w, u, v} ι k C' a') :
    TE.{w, u, v} ι (k + 1) (2 * C' + 10 + ⌈2 * (7 * k + 6) / a'⌉₊) (a' / 4) := by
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
      ∀ φ' : (∀ i, G i) → H, DepOn (J.erase i0) φ' →
        IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) {y | Function.update y i0 t ∈ A} φ' →
        ∃ Φ' : (∀ i, G i) → H, DepOn (J.erase i0) Φ' ∧
          IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) (vt β i0 t).zeroSet Φ' ∧
          ∀ y ∈ Apt, Φ' y = φ' y := by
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
  let Ap : Set (∀ i, G i) := {x | x i0 ∈ X ∧ x ∈ Apf (x i0)}
  have hApfcyl : ∀ t ∈ X, ∀ y : ∀ i, G i, Function.update y i0 t ∈ Apf t ↔ y ∈ Apf t := by
    intro t ht y
    refine (hApf t ht).2.1 _ _ (fun i hi => ?_)
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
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
  refine ⟨Ap, hApA, hApcyl, hsize, ?_⟩
  intro φ hφd hφm
  have hEx : ∀ t ∈ X, ∃ Et : (∀ i, G i) → H, DepOn (J.erase i0) Et ∧
      IsMultilinearOnCoords ((J.erase i0 : Finset ι) : Set ι) (vt β i0 t).zeroSet Et ∧
      ∀ y ∈ Apf t, Et y = φ (Function.update y i0 t) := by
    intro t ht
    exact (hApf t ht).2.2.2 (fun y => φ (Function.update y i0 t))
      (fun y y' hyy => hφd _ _ (hagree y y' t hyy)) (isMultilinearOnCoords_slice hφm i0 t)
  choose! E hE using hEx
  have hSH : SH J i0 β A φ X Apf E ε η θ :=
    { hi0 := hi0, hβJ := hβJ, hβ := hβ, hAV := hAV, hφ := hφm, hη := hηpos, hε := hηε, hX := hX,
      hcardA := hcardA,
      hApA := fun t ht y hy => (hApf t ht).1 hy,
      hApcnt := fun t ht => by
        have e : (vt β i0 t).zeroSet \ Apf t = {y | Function.update y i0 t ∈ β.zeroSet ∧ y ∉ Apf t} := by
          ext y; simp [mem_vt]
        have := (hApf t ht).2.2.1
        rwa [e] at this,
      hEdep := fun t ht => (hE t ht).1,
      hEml := fun t ht => by
        have e : (vt β i0 t).zeroSet = {y | Function.update y i0 t ∈ β.zeroSet} := by
          ext y; exact mem_vt β i0 t y
        have := (hE t ht).2.1
        rwa [e] at this,
      hEext := fun t ht y hy => (hE t ht).2.2 y hy,
      hnumRel := by
        have : J.card - 1 = k := by omega
        rw [this]; exact hN4,
      hnumDec := hN3 }
  obtain ⟨Φ, hΦd, hΦm, hΦe⟩ := hSH.exists_phi
  exact ⟨Φ, hΦd, hΦm, fun x hx => hΦe x hx.1 hx.2⟩

theorem te_exists (ι : Type w) [DecidableEq ι] [Fintype ι] (k : ℕ) :
    ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 / 2 ∧ TE.{w, u, v} ι k C a := by
  induction k with
  | zero => exact ⟨1, 1 / 2, by norm_num, le_rfl, te_zero ι⟩
  | succ k ih =>
    obtain ⟨C', a', ha0, ha1, h⟩ := ih
    exact ⟨_, a' / 4, by positivity, by linarith, te_succ ι k C' ha0 ha1 h⟩

section Final

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H]
  {r : ℕ}

/-- **Lemma U for the whole product** (the strong uniqueness clause of
`trivialextensionsverydense`): a multilinear map on a (homogeneous) multilinear variety `V = {β = 0} ⊆ G_{[k]}`
of codimension at most `r` that is nonzero at at most `2^{-k-1} p^{-kr}|G_{[k]}|` points of `V` vanishes on `V`. -/
theorem uniq_sparse_full (β : MixedLinearMap p G r) (hβ : β.IsHomogeneous) (Ψ : (∀ i, G i) → H)
    (hΨ : IsMultilinearOn β.zeroSet Ψ)
    (hsp : ((univ.filter fun x => x ∈ β.zeroSet ∧ Ψ x ≠ 0).card : ℝ) ≤
      ((2 : ℝ) ^ (Fintype.card ι + 1) * (p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i)) :
    ∀ x ∈ β.zeroSet, Ψ x = 0 := by
  refine uniq_sparse r (Fintype.card ι) Finset.univ Finset.card_univ β (fun j => Finset.subset_univ _)
    (HomOrZero.of_homogeneous hβ) Ψ (fun x y h => by
      have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]) ?_ ?_
  · rw [Finset.coe_univ]; exact isMultilinearOnCoords_univ_iff.2 hΨ
  · rw [cnt_eq_card]; simpa [deltaU, Set.mem_ofPred_eq] using hsp

lemma eps_pow_le_deltaU (k C : ℕ) {a ε : ℝ} (ha0 : 0 < a) (hε0 : 0 < ε) (r : ℕ)
    (hC : ((2 * k + 1 : ℕ) : ℝ) ≤ C * a) (hεC : ε ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹) :
    ε ^ a ≤ deltaU p k r := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  set q : ℝ := (p : ℝ) ^ (r + 1) with hq
  have hq2 : 2 ≤ q := by
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ q := pow_le_pow_right₀ (by linarith) (by omega)
  have hq1 : 1 ≤ q := by linarith
  have hpr : (p : ℝ) ^ r ≤ q := pow_le_pow_right₀ (by linarith) (by omega)
  have hεq : ε ≤ (q ^ C)⁻¹ := by
    have : (p : ℝ) ^ (C * (r + 1)) = q ^ C := by rw [hq, ← pow_mul, mul_comm]
    rw [← this]; exact hεC
  have h1 := rpow_le_inv_pow hq1 hε0 hεq ha0.le hC
  refine h1.trans ?_
  unfold deltaU
  apply inv_anti₀ (by positivity)
  have h2 : (2 : ℝ) ^ (k + 1) ≤ q ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hq2 _
  have h3 : (p : ℝ) ^ (k * r) ≤ q ^ k := by
    calc (p : ℝ) ^ (k * r) = ((p : ℝ) ^ r) ^ k := by rw [← pow_mul]; congr 1; ring
      _ ≤ q ^ k := pow_le_pow_left₀ (by positivity) hpr _
  calc (2 : ℝ) ^ (k + 1) * (p : ℝ) ^ (k * r) ≤ q ^ (k + 1) * q ^ k := by gcongr
    _ = q ^ (2 * k + 1) := by rw [← pow_add]; congr 1; ring

end Final

end RestrictedAPInverse.Mil26E.TED
