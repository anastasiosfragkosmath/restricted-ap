module

public import RestrictedAPInverse.Mil26F.Phase2Ext

/-!
# [Mil26] Phase 2 (`changecategorystep`), Lemma G: the profile identity

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419), proof of Lemma G.
Pure algebra.

Forms on `G_{[k+1]∖A}` are functions `X : G_{[k]} → H → F_p` with `IsFormOnD p Aᶜ X`.  A `Decomp` is a list of terms
`μ_t(y_{J_t}) ν_t(y_{[k+1]∖A∖J_t})` with `J_t ⊆ [k] ∖ A` non-empty, whose second factors contain the coordinate `h`
(`k+1`).  Given a choice `D` of one decomposition `D A X` for each form (`GoodChoice`), and a form `T = X_∅`, the forms
`X_S(z)` are defined by the recursion `X_S = [S = ∅] T + ∑_{A ⊊ S} P_{A→S}` with
`P_{A→S} = ∑_{t ∈ D(X_A), A ∪ J_t = S} μ_t(z) ν_t`.
Slicing `T` at `z_S` gives `X_S` plus the broken terms (those with `J_t ⊄ S`): `profile_identity`.  For `S = [k]`
there are no broken terms: `T(z, h) = X_{[k]}(z)(·, h)` (`profile_top`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Profile

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {H : Type}
  [AddCommGroup H]

/-- A form-like function on `G_{[k]} × H`. -/
abbrev Frm (p : ℕ) (G : ι → Type) (H : Type) := (∀ i, G i) → H → ZMod p

/-- Data of a decomposition `∑_t μ_t(y_{J_t}) ν_t(y_{[k+1]∖A∖J_t})` (the `A` is only in `Valid`). -/
structure Decomp (G : ι → Type) (H : Type) where
  n : ℕ
  J : Fin n → Finset ι
  μ : Fin n → (∀ i, G i) → ZMod p
  ν : Fin n → (∀ i, G i) → H → ZMod p

/-- `d` is a decomposition of `X`, a form on `G_{[k+1]∖A}`, with first factors on non-empty subsets of `[k] ∖ A`
and `h` on the right. -/
def Decomp.Valid (A : Finset ι) (X : Frm p G H) (d : Decomp (p := p) G H) : Prop :=
  (∀ t, (d.J t).Nonempty ∧ Disjoint (d.J t) A ∧ IsFormOn p (d.J t) (d.μ t) ∧
      IsFormOnD p (A ∪ d.J t)ᶜ (d.ν t)) ∧
    ∀ y h, X y h = ∑ t, d.μ t y * d.ν t y h

/-- `P_{A→B}`: the combination of the `ν`-factors of `d` of type `B ∖ A`, with the scalars `μ_t(z)`. -/
def Decomp.Pc (d : Decomp (p := p) G H) (z : ∀ i, G i) (A B : Finset ι) : Frm p G H :=
  fun y h => ∑ t ∈ univ.filter (fun t => A ∪ d.J t = B), d.μ t z * d.ν t y h

/-- The broken terms of `d` at `S`: those with `J_t ⊄ S`, evaluated at `(z_S, y_{[k]∖S})`. -/
def Decomp.Br (d : Decomp (p := p) G H) (z : ∀ i, G i) (S : Finset ι) : Frm p G H :=
  fun y h => ∑ t ∈ univ.filter (fun t => ¬ d.J t ⊆ S),
    d.μ t (S.piecewise z y) * d.ν t (S.piecewise z y) h

variable (D : Finset ι → Frm p G H → Decomp (p := p) G H) (T : Frm p G H) (z : ∀ i, G i)

/-- The forms `X_S(z)` of the profile: `X_S = [S = ∅] T + ∑_{A ⊊ S} P_{A→S}` with respect to
`D A (X_A)`. -/
def Xf (S : Finset ι) : Frm p G H :=
  fun y h => (if S = ∅ then T y h else 0) +
    ∑ A ∈ S.ssubsets.attach, (D A.1 (Xf A.1)).Pc z A.1 S y h
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.1 A.2)

lemma Xf_eq (S : Finset ι) (y : ∀ i, G i) (h : H) :
    Xf D T z S y h = (if S = ∅ then T y h else 0) + ∑ A ∈ S.ssubsets, (D A (Xf D T z A)).Pc z A S y h := by
  rw [Xf, Finset.sum_attach S.ssubsets (fun A => (D A (Xf D T z A)).Pc z A S y h)]

lemma Xf_empty (y : ∀ i, G i) (h : H) : Xf D T z ∅ y h = T y h := by
  rw [Xf_eq]
  have : (∅ : Finset ι).ssubsets = ∅ := by simp [Finset.ssubsets]
  simp [this]

lemma Xf_ne_empty {S : Finset ι} (hS : S ≠ ∅) (y : ∀ i, G i) (h : H) :
    Xf D T z S y h = ∑ A ∈ S.ssubsets, (D A (Xf D T z A)).Pc z A S y h := by
  rw [Xf_eq]; simp [hS]

/-! ### Closure of `IsFormOnD` -/

lemma IsFormOnD.zero_form (J : Finset ι) : IsFormOnD (G := G) (H := H) p J (fun _ _ => 0) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp, fun _ _ _ => by simp⟩

lemma IsFormOnD.add_form {J : Finset ι} {f g : Frm p G H} (hf : IsFormOnD p J f) (hg : IsFormOnD p J g) :
    IsFormOnD p J (fun y h => f y h + g y h) := by
  refine ⟨fun y y' hy h => by
    show f y h + g y h = f y' h + g y' h
    rw [hf.1 y y' hy h, hg.1 y y' hy h], fun i hi y a b h => ?_, fun y h h' => ?_⟩
  · simp only [hf.2.1 i hi, hg.2.1 i hi]; ring
  · simp only [hf.2.2, hg.2.2]; ring

lemma IsFormOnD.const_mul_form {J : Finset ι} {f : Frm p G H} (hf : IsFormOnD p J f) (c : ZMod p) :
    IsFormOnD p J (fun y h => c * f y h) := by
  refine ⟨fun y y' hy h => by
    show c * f y h = c * f y' h
    rw [hf.1 y y' hy h], fun i hi y a b h => ?_, fun y h h' => ?_⟩
  · simp only [hf.2.1 i hi]; ring
  · simp only [hf.2.2]; ring

lemma IsFormOnD.sum_form {κ : Type} {J : Finset ι} (s : Finset κ) {f : κ → Frm p G H}
    (hf : ∀ a ∈ s, IsFormOnD p J (f a)) : IsFormOnD p J (fun y h => ∑ a ∈ s, f a y h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsFormOnD.zero_form (G := G) (H := H) (p := p) J
  | insert a s ha ih =>
    have := IsFormOnD.add_form (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using this

lemma IsFormOnD.congr_set {J J' : Finset ι} {f : Frm p G H} (hf : IsFormOnD p J f) (h : J = J') :
    IsFormOnD p J' f := h ▸ hf

lemma ssubset_ne_univ {A S : Finset ι} (h : A ⊂ S) : A ≠ univ := fun hA =>
  not_ssubset_of_subset (Finset.subset_univ S) (hA ▸ h)

/-- Hypothesis on the choice `D`: it picks a decomposition of every form on `G_{[k+1]∖A}` (`A ≠ [k]`). -/
def GoodChoice (D : Finset ι → Frm p G H → Decomp (p := p) G H) : Prop :=
  ∀ A X, A ≠ univ → IsFormOnD p Aᶜ X → (D A X).Valid A X

/-- Each `X_S(z)` is a form on `G_{[k+1]∖S}`. -/
theorem isFormOnD_Xf (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (S : Finset ι) :
    IsFormOnD p Sᶜ (Xf D T z S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hfun : Xf D T z S = fun y h => (if S = ∅ then T y h else 0) +
        ∑ A ∈ S.ssubsets, (D A (Xf D T z A)).Pc z A S y h := by
      funext y h; exact Xf_eq D T z S y h
    rw [hfun]
    refine IsFormOnD.add_form ?_ (IsFormOnD.sum_form _ fun A hA => ?_)
    · by_cases hS : S = ∅
      · subst hS; simpa using hT
      · simpa [hS] using IsFormOnD.zero_form (G := G) (H := H) (p := p) Sᶜ
    · have hAS := Finset.mem_ssubsets.1 hA
      have hv := hD A _ (ssubset_ne_univ hAS) (ih A hAS)
      refine IsFormOnD.sum_form _ fun t ht => ?_
      have hJ : A ∪ (D A (Xf D T z A)).J t = S := (Finset.mem_filter.1 ht).2
      have := (hv.1 t).2.2.2.const_mul_form ((D A (Xf D T z A)).μ t z)
      exact this.congr_set (by rw [hJ])

/-! ### Slicing and the identity -/

lemma slice_eq_of_valid {A S : Finset ι} {X : Frm p G H} {d : Decomp (p := p) G H} (hv : d.Valid A X)
    (hAS : A ⊆ S) (y : ∀ i, G i) (h : H) :
    X (S.piecewise z y) h =
      ∑ B ∈ S.powerset.filter (fun B => A ⊂ B), d.Pc z A B (S.piecewise z y) h + d.Br z S y h := by
  have hμ : ∀ t, d.J t ⊆ S → d.μ t (S.piecewise z y) = d.μ t z := fun t ht =>
    (hv.1 t).2.2.1.1 _ _ fun i hi => Finset.piecewise_eq_of_mem _ _ _ (ht hi)
  rw [hv.2, ← Finset.sum_filter_add_sum_filter_not univ (fun t => d.J t ⊆ S)]
  congr 1
  calc ∑ t ∈ univ.filter (fun t => d.J t ⊆ S), d.μ t (S.piecewise z y) * d.ν t (S.piecewise z y) h
      = ∑ t ∈ univ.filter (fun t => d.J t ⊆ S), d.μ t z * d.ν t (S.piecewise z y) h :=
        Finset.sum_congr rfl fun t ht => by rw [hμ t (Finset.mem_filter.1 ht).2]
    _ = ∑ B ∈ S.powerset.filter (fun B => A ⊂ B),
          ∑ t ∈ (univ.filter (fun t => d.J t ⊆ S)).filter (fun t => A ∪ d.J t = B),
            d.μ t z * d.ν t (S.piecewise z y) h := by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun t => A ∪ d.J t) (fun t ht => ?_) _).symm
        have hJS : d.J t ⊆ S := (Finset.mem_filter.1 ht).2
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.union_subset hAS hJS, ?_⟩
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun hEq => ?_⟩
        obtain ⟨i, hi⟩ := (hv.1 t).1
        have h1 : i ∈ A := by rw [hEq]; exact Finset.mem_union_right _ hi
        exact Finset.disjoint_left.1 (hv.1 t).2.1 hi h1
    _ = _ := by
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBS : B ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1
        unfold Decomp.Pc
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun t _ => ?_) fun _ _ => rfl
        constructor
        · exact fun h2 => h2.2
        · intro h2
          refine ⟨?_, h2⟩
          intro i hi
          exact hBS (h2 ▸ Finset.mem_union_right _ hi)

/-- **The profile identity**: slicing `T` at `z_S` gives `X_S(z)` plus the broken terms of the decompositions
`D(X_A)`, `A ⊊ S`. -/
theorem profile_identity (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (S : Finset ι)
    (y : ∀ i, G i) (h : H) :
    T (S.piecewise z y) h = Xf D T z S y h +
      ∑ A ∈ S.ssubsets, (D A (Xf D T z A)).Br z S y h := by
  by_cases hS : S = ∅
  · subst hS
    have : (∅ : Finset ι).ssubsets = ∅ := by simp [Finset.ssubsets]
    simp [this, Xf_empty]
  set w := S.piecewise z y with hw
  -- the slice equation (1) for each A ⊊ S
  have h1 : ∀ A ∈ S.ssubsets, Xf D T z A w h =
      ∑ B ∈ S.powerset.filter (fun B => A ⊂ B), (D A (Xf D T z A)).Pc z A B w h +
        (D A (Xf D T z A)).Br z S y h := fun A hA => by
    have hAS := Finset.mem_ssubsets.1 hA
    exact slice_eq_of_valid z (hD A _ (ssubset_ne_univ hAS) (isFormOnD_Xf D T z hD hT A)) hAS.subset y h
  have h2 := Finset.sum_congr rfl h1
  rw [Finset.sum_add_distrib] at h2
  -- exchange of sums
  have h3 : ∑ A ∈ S.ssubsets, ∑ B ∈ S.powerset.filter (fun B => A ⊂ B), (D A (Xf D T z A)).Pc z A B w h =
      ∑ B ∈ S.powerset.erase ∅, ∑ A ∈ B.ssubsets, (D A (Xf D T z A)).Pc z A B w h := by
    refine Finset.sum_comm' fun A B => ?_
    simp only [Finset.mem_ssubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
    constructor
    · rintro ⟨hAS, hBS, hAB⟩
      refine ⟨hAB, ?_, hBS⟩
      intro hB
      subst hB
      exact (Finset.ssubset_iff_subset_ne.1 hAB).2 (Finset.subset_empty.1 (Finset.ssubset_iff_subset_ne.1 hAB).1)
    · rintro ⟨hAB, hB, hBS⟩
      exact ⟨Finset.ssubset_of_ssubset_of_subset hAB hBS, hBS, hAB⟩
  have h4 : ∀ B ∈ S.powerset.erase ∅, ∑ A ∈ B.ssubsets, (D A (Xf D T z A)).Pc z A B w h = Xf D T z B w h :=
    fun B hB => (Xf_ne_empty D T z (Finset.mem_erase.1 hB).1 w h).symm
  rw [h3, Finset.sum_congr rfl h4] at h2
  have h5 := Finset.add_sum_erase S.powerset (fun B => Xf D T z B w h) (Finset.mem_powerset.2 (Finset.Subset.refl S))
  have h6 := Finset.add_sum_erase S.powerset (fun B => Xf D T z B w h) (Finset.empty_mem_powerset S)
  have h7 : S.ssubsets = S.powerset.erase S := rfl
  rw [← h7] at h5
  rw [← Xf_empty D T z w h]
  have h9 : Xf D T z ∅ w h = Xf D T z S w h + ∑ A ∈ S.ssubsets, (D A (Xf D T z A)).Br z S y h := by
    linear_combination h6 - h5 + h2
  have h10 : Xf D T z S w h = Xf D T z S y h :=
    (isFormOnD_Xf D T z hD hT S).1 w y (fun i hi => Finset.piecewise_eq_of_notMem _ _ _
      (by simpa using hi)) h
  rw [h9, h10]

lemma Br_univ (d : Decomp (p := p) G H) (y : ∀ i, G i) (h : H) : d.Br z univ y h = 0 := by
  unfold Decomp.Br
  simp

/-- At `S = [k]` there are no broken terms: `T(z, h) = X_{[k]}(z)(·, h)`. -/
theorem profile_top (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (y : ∀ i, G i) (h : H) :
    T z h = Xf D T z univ y h := by
  have := profile_identity D T z hD hT univ y h
  simpa [Br_univ] using this

end Profile

end RestrictedAPInverse.Mil26F
