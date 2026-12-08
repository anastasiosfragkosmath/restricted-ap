module

public import RestrictedAPInverse.Mil26F.Phase2Profile

/-!
# [Mil26] Phase 2 (`changecategorystep`), Lemma G: the finite family

Random subspaces in `changecategorystep` (arXiv:2609.33733v2/multihom2.tex L1417-L1419), with padding of the decompositions.

* `minDecomp p A Y`: a decomposition of `Y` of minimal length (the choice function `D`, a function of the form
  alone); `exists_decomp`: every form on `G_{[k+1]∖A}`, `A ≠ [k]`, has a decomposition with `h` on the right.  Hence
  `GoodChoice (minDecomp p)` (see `goodChoice_minDecomp`) and the minimality `minDecomp_le`.
  Deviation from the source argument: `D(T)` is also the minimal decomposition (not "the root"); its length is `≤` that of the root one.
* `Yk D T κ S`: the forms `Y^κ_S`, for an arbitrary scalar rule `κ`;
  `Yk_congr`: `Y^κ_S` depends on `κ_A`, `A ⊊ S`, only; `isFormOnD_Yk`.
* `kapZ`, `Xf_eq_Yk`: the profile `X_S(z)` of `Phase2Profile` is `Y^{κ(z)}_S`, `κ(z)_{A,t} = μ^A_t(z)`.
* `fam D T ρ S`: the image of the padded scalar tuples `Kap p ι ρ = ∏_A F_p^{ρ(|A|)}`;
  `card_fam_le` (Lemma 3(b), `|𝔛_S| ≤ p^{∑_{A ⊊ S} ρ(|A|)}`), `Xf_mem_fam` (Lemma 3(c)).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section MinDecomp

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

open Classical in
/-- A decomposition of `Y` (as a form on `G_{[k+1]∖A}`) of minimal length, when one exists. -/
def minDecomp (p : ℕ) (A : Finset ι) (Y : Frm p G H) : Decomp (p := p) G H :=
  if h : ∃ d : Decomp (p := p) G H, d.Valid A Y then
    Classical.choose (Nat.find_spec (p := fun n => ∃ d : Decomp (p := p) G H, d.Valid A Y ∧ d.n = n)
      (let ⟨d, hd⟩ := h; ⟨d.n, d, hd, rfl⟩))
  else ⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩

open Classical in
lemma minDecomp_valid {A : Finset ι} {Y : Frm p G H} (h : ∃ d : Decomp (p := p) G H, d.Valid A Y) :
    (minDecomp p A Y).Valid A Y := by
  unfold minDecomp
  rw [dif_pos h]
  exact (Classical.choose_spec (Nat.find_spec (p := fun n => ∃ d : Decomp (p := p) G H, d.Valid A Y ∧ d.n = n)
      (let ⟨d, hd⟩ := h; ⟨d.n, d, hd, rfl⟩))).1

open Classical in
lemma minDecomp_le {A : Finset ι} {Y : Frm p G H} {d : Decomp (p := p) G H} (hd : d.Valid A Y) :
    (minDecomp p A Y).n ≤ d.n := by
  have h : ∃ d : Decomp (p := p) G H, d.Valid A Y := ⟨d, hd⟩
  unfold minDecomp
  rw [dif_pos h]
  have hex : ∃ n, ∃ d : Decomp (p := p) G H, d.Valid A Y ∧ d.n = n := ⟨d.n, d, hd, rfl⟩
  have := (Classical.choose_spec (Nat.find_spec hex)).2
  rw [this]
  exact Nat.find_min' hex ⟨d, hd, rfl⟩

/-- Every form on `G_{[k+1]∖A}`, `A ≠ [k]`, has a decomposition with `h` on the right (expand along one coordinate
`i ∉ A` in a basis). -/
lemma exists_decomp {A : Finset ι} (hA : A ≠ univ) {Y : Frm p G H} (hY : IsFormOnD p Aᶜ Y) :
    ∃ d : Decomp (p := p) G H, d.Valid A Y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A := by
    by_contra h
    push Not at h
    exact hA (Finset.eq_univ_of_forall h)
  haveI : Module.Finite (ZMod p) (G i) := Module.Finite.of_finite
  let b := Module.Free.chooseBasis (ZMod p) (G i)
  haveI : Fintype (Module.Free.ChooseBasisIndex (ZMod p) (G i)) := Fintype.ofFinite _
  let ee := Fintype.equivFin (Module.Free.ChooseBasisIndex (ZMod p) (G i))
  refine ⟨⟨Fintype.card (Module.Free.ChooseBasisIndex (ZMod p) (G i)), fun _ => {i},
    fun t y => (b.coord (ee.symm t)) (y i), fun t y h => Y (Function.update y i (b (ee.symm t))) h⟩, ?_, ?_⟩
  · intro t
    refine ⟨⟨i, Finset.mem_singleton_self i⟩, ?_, ?_, ?_⟩
    · simpa using hi
    · refine ⟨fun x y hxy => ?_, fun j hj x a a' => ?_⟩
      · show (b.coord (ee.symm t)) (x i) = (b.coord (ee.symm t)) (y i)
        rw [hxy i (Finset.mem_singleton_self i)]
      · have : j = i := Finset.mem_singleton.1 hj
        subst this
        show (b.coord (ee.symm t)) (Function.update x j (a + a') j) =
          (b.coord (ee.symm t)) (Function.update x j a j) + (b.coord (ee.symm t)) (Function.update x j a' j)
        simp
    · refine ⟨fun x y hxy h => ?_, fun j hj x a a' h => ?_, fun x h h' => ?_⟩
      · show Y (Function.update x i _) h = Y (Function.update y i _) h
        refine hY.1 _ _ (fun j hj => ?_) h
        by_cases hji : j = i
        · subst hji; simp
        · simp only [Function.update_of_ne hji]
          exact hxy j (Finset.mem_compl.2 (by simp [hji, Finset.mem_compl.1 hj]))
      · show Y (Function.update (Function.update x j (a + a')) i _) h =
          Y (Function.update (Function.update x j a) i _) h + Y (Function.update (Function.update x j a') i _) h
        have hji : j ≠ i := by
          intro hh; subst hh
          simp at hj
        have hjA : j ∈ Aᶜ := by
          simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, not_or] at hj
          simpa using hj.1
        rw [Function.update_comm hji, Function.update_comm hji, Function.update_comm hji]
        exact hY.2.1 j hjA _ a a' h
      · exact hY.2.2 _ h h'
  · intro y h
    -- expand y i in the basis
    have hsum : y i = ∑ t : Fin (Fintype.card (Module.Free.ChooseBasisIndex (ZMod p) (G i))),
        (b.coord (ee.symm t)) (y i) • b (ee.symm t) := by
      conv_lhs => rw [← b.sum_repr (y i)]
      exact (Equiv.sum_comp ee.symm (fun u => b.repr (y i) u • b u)).symm
    have hf : IsFormOn p Aᶜ (fun y' => Y y' h) := hY.fix_h h
    have hiA : i ∈ Aᶜ := by simpa using hi
    set φ : G i →+ ZMod p := AddMonoidHom.mk' (fun a => Y (Function.update y i a) h)
      (fun a a' => hY.2.1 i hiA y a a' h) with hφ
    have h1 : Y y h = φ (y i) := by
      simp [hφ]
    rw [h1]
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hf.map_update_smul hiA y ((b.coord (ee.symm t)) (y i)) (b (ee.symm t))
    simpa [hφ] using this

/-- The minimal-length choice is a good choice (it decomposes every form on `G_{[k+1]∖A}`, `A ≠ [k]`). -/
lemma goodChoice_minDecomp : GoodChoice (minDecomp p (ι := ι) (G := G) (H := H)) :=
  fun _ _ hA hY => minDecomp_valid (exists_decomp hA hY)

end MinDecomp

section Family

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  {H : Type} [AddCommGroup H]

variable (D : Finset ι → Frm p G H → Decomp (p := p) G H) (T : Frm p G H)

/-- The forms `Y^κ_S` of the family, for a scalar rule `κ A t` (the scalar of the `t`-th term of
`D(Y^κ_A)`): `Y_S = [S = ∅] T + ∑_{A ⊊ S} ∑_{t : A ∪ J_t = S} κ_{A,t} ν_t`. -/
def Yk (κ : Finset ι → ℕ → ZMod p) (S : Finset ι) : Frm p G H :=
  fun y h => (if S = ∅ then T y h else 0) +
    ∑ A ∈ S.ssubsets.attach,
      ∑ t ∈ univ.filter (fun t : Fin (D A.1 (Yk κ A.1)).n => A.1 ∪ (D A.1 (Yk κ A.1)).J t = S),
        κ A.1 t.val * (D A.1 (Yk κ A.1)).ν t y h
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.1 A.2)

lemma Yk_eq (κ : Finset ι → ℕ → ZMod p) (S : Finset ι) (y : ∀ i, G i) (h : H) :
    Yk D T κ S y h = (if S = ∅ then T y h else 0) +
      ∑ A ∈ S.ssubsets, ∑ t ∈ univ.filter (fun t : Fin (D A (Yk D T κ A)).n => A ∪ (D A (Yk D T κ A)).J t = S),
        κ A t.val * (D A (Yk D T κ A)).ν t y h := by
  rw [Yk, Finset.sum_attach S.ssubsets (fun A => ∑ t ∈ univ.filter
    (fun t : Fin (D A (Yk D T κ A)).n => A ∪ (D A (Yk D T κ A)).J t = S),
        κ A t.val * (D A (Yk D T κ A)).ν t y h)]

/-- Each `Y^κ_S` is a form on `G_{[k+1]∖S}`. -/
theorem isFormOnD_Yk (hD : GoodChoice D) (hT : IsFormOnD p (∅ : Finset ι)ᶜ T) (κ : Finset ι → ℕ → ZMod p)
    (S : Finset ι) : IsFormOnD p Sᶜ (Yk D T κ S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hfun : Yk D T κ S = fun y h => (if S = ∅ then T y h else 0) +
        ∑ A ∈ S.ssubsets, ∑ t ∈ univ.filter (fun t : Fin (D A (Yk D T κ A)).n => A ∪ (D A (Yk D T κ A)).J t = S),
          κ A t.val * (D A (Yk D T κ A)).ν t y h := by
      funext y h; exact Yk_eq D T κ S y h
    rw [hfun]
    refine IsFormOnD.add_form ?_ (IsFormOnD.sum_form _ fun A hA => ?_)
    · by_cases hS : S = ∅
      · subst hS; simpa using hT
      · simpa [hS] using IsFormOnD.zero_form (G := G) (H := H) (p := p) Sᶜ
    · have hAS := Finset.mem_ssubsets.1 hA
      have hv := hD A _ (ssubset_ne_univ hAS) (ih A hAS)
      refine IsFormOnD.sum_form _ fun t ht => ?_
      have hJ : A ∪ (D A (Yk D T κ A)).J t = S := (Finset.mem_filter.1 ht).2
      have := (hv.1 t).2.2.2.const_mul_form (κ A t.val)
      exact this.congr_set (by rw [hJ])

/-- `Y^κ_S` depends on the scalars `κ_A` for `A ⊊ S` only. -/
theorem Yk_congr (κ κ' : Finset ι → ℕ → ZMod p) (S : Finset ι)
    (h : ∀ A ⊂ S, ∀ t, κ A t = κ' A t) : Yk D T κ S = Yk D T κ' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    funext y h'
    rw [Yk_eq, Yk_eq]
    congr 1
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS := Finset.mem_ssubsets.1 hA
    have hih : Yk D T κ A = Yk D T κ' A := ih A hAS fun B hB t => h B (hB.trans hAS) t
    rw [hih]
    exact Finset.sum_congr rfl fun t _ => by rw [h A hAS t.val]

/-- The scalars of the profile at `z`: `κ_{A,t} = μ^A_t(z)` for the `t`-th term of `D(X_A(z))`. -/
def kapZ (z : ∀ i, G i) (A : Finset ι) (t : ℕ) : ZMod p :=
  if h : t < (D A (Xf D T z A)).n then (D A (Xf D T z A)).μ ⟨t, h⟩ z else 0

/-- The profile `X_S(z)` is the family member with the scalars `κ_{A,t} = μ^A_t(z)`. -/
theorem Xf_eq_Yk (z : ∀ i, G i) (S : Finset ι) : Xf D T z S = Yk D T (kapZ D T z) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    funext y h
    rw [Xf_eq, Yk_eq]
    congr 1
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS := Finset.mem_ssubsets.1 hA
    have e := ih A hAS
    simp only [kapZ, Decomp.Pc]
    rw [e]
    exact Finset.sum_congr rfl fun t _ => by simp

variable (ρ : ℕ → ℕ)

/-- The padded scalar index set: `ρ(|A|)` scalars for each `A`. -/
abbrev Kap (p : ℕ) (ι : Type) [DecidableEq ι] (ρ : ℕ → ℕ) := ∀ A : Finset ι, Fin (ρ A.card) → ZMod p

/-- The scalar rule of a padded tuple. -/
def kapN (κ : Kap p ι ρ) (A : Finset ι) (t : ℕ) : ZMod p :=
  if h : t < ρ A.card then κ A ⟨t, h⟩ else 0

open Classical in
/-- The finite family `𝔛_S`: all `Y^κ_S`, `κ` a padded scalar tuple. -/
def fam (S : Finset ι) : Finset (Frm p G H) :=
  (Finset.univ : Finset (Kap p ι ρ)).image fun κ => Yk D T (kapN ρ κ) S

open Classical in
/-- **Lemma 3(b)**: `|𝔛_S| ≤ p^{∑_{A ⊊ S} ρ(|A|)}`. -/
theorem card_fam_le (S : Finset ι) :
    (fam D T ρ S).card ≤ p ^ (∑ A ∈ S.ssubsets, ρ A.card) := by
  let KS := ∀ a : {A // A ∈ S.ssubsets}, Fin (ρ a.1.card) → ZMod p
  let ext : KS → Kap p ι ρ := fun κ' A => if h : A ∈ S.ssubsets then κ' ⟨A, h⟩ else 0
  have hsub : fam D T ρ S ⊆ (Finset.univ : Finset KS).image fun κ' => Yk D T (kapN ρ (ext κ')) S := by
    intro Y hY
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hY
    refine Finset.mem_image.2 ⟨fun a => κ a.1, Finset.mem_univ _, ?_⟩
    refine (Yk_congr D T _ _ S fun A hA t => ?_).symm
    have hAm : A ∈ S.ssubsets := Finset.mem_ssubsets.2 hA
    simp [kapN, ext, hAm, hA]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_pi]
  have : ∀ a : {A // A ∈ S.ssubsets}, Fintype.card (Fin (ρ a.1.card) → ZMod p) = p ^ ρ a.1.card := fun a => by
    simp [ZMod.card]
  rw [Finset.prod_congr rfl fun a _ => this a, Finset.prod_pow_eq_pow_sum]
  exact le_of_eq (by rw [Finset.sum_coe_sort S.ssubsets (fun A => ρ A.card)])

open Classical in
lemma exists_kap_of_mem_fam {S : Finset ι} {Y : Frm p G H} (h : Y ∈ fam D T ρ S) :
    ∃ κ : Kap p ι ρ, Yk D T (kapN ρ κ) S = Y := by
  obtain ⟨κ, -, hκ⟩ := Finset.mem_image.1 h
  exact ⟨κ, hκ⟩

open Classical in
/-- **Lemma 3(c)**: if the decompositions `D(X_A(z))` have length `≤ ρ(|A|)` for `A ⊊ S`, then `X_S(z) ∈ 𝔛_S`. -/
theorem Xf_mem_fam (z : ∀ i, G i) (S : Finset ι)
    (hρ : ∀ A ⊂ S, (D A (Xf D T z A)).n ≤ ρ A.card) : Xf D T z S ∈ fam D T ρ S := by
  refine Finset.mem_image.2 ⟨fun A t => kapZ D T z A t.val, Finset.mem_univ _, ?_⟩
  rw [Xf_eq_Yk]
  refine (Yk_congr D T _ _ S fun A hA t => ?_)
  symm
  by_cases ht : t < ρ A.card
  · simp [kapN, ht]
  · have : ¬ t < (D A (Xf D T z A)).n := fun h => ht (lt_of_lt_of_le h (hρ A hA))
    simp [kapN, ht, kapZ, this]

end Family

end RestrictedAPInverse.Mil26F
