module

public import RestrictedAPInverse.Mil26F.Phase2Ext

/-!
# [Mil26] Phase 2: the induction invariant and the splitting of its right-hand side

Displays (arXiv:2609.33733v2/multihom2.tex):

* `eq:controlledprankeqonvars` (L1386-L1388): `ControlledPRankEq` (with `PShape`, the shape of the right-hand side);
* `eq:controlledprankeqonvarsNewRHS` (L1397): `controlledprankeqonvars_newRHS`.

**Reading of the invariant.** The forms `φ̃_x(y_{[k]}, h)` of the proof are a family `Φ : G₀ → G_{[k]} → H → F_p`
(`Φ x y h = φ_x(y) · h` in the application, `Phase2Base`). A system of varieties is a family `V : G₀ → MixedLinearMap p G r`
(`r` components each; `x ↦ V x`), whose components are *admissible*: a component has a non-empty coordinate set, or is the zero
form (padding of the codimension; `trivialVar`). The decomposition of the display is
`∑_i (-1)^i Φ_{x_i}(y,h) = ∑_{j < t} β_j(y_{I_j}) γ_j(y_{[k] ∖ I_j}, h)` for `y ∈ ∩ V_{x_i}` and all `h`, with `t ≤ r`,
`I_j ∈ 𝒫`, `β_j` a form on `I_j` and `γ_j` a form (`IsFormOnD`) of `[k] ∖ I_j` and `h`. The condition `k+1 ∉ I_{q,j}` is built
in: `I_j ⊆ [k]` and `h` always belongs to the second factor.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Var

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- A component is admissible if it has a non-empty coordinate set or is the zero form. -/
def AdmVar {r : ℕ} (β : MixedLinearMap p G r) : Prop :=
  ∀ j, (β.supp j).Nonempty ∨ ∀ x, β.comp j x = 0

/-- The variety `G_{[k]}`, written with `r` zero components of empty coordinate set (padding). -/
def trivialVar (p : ℕ) (G : ι → Type) [∀ i, AddCommGroup (G i)] (r : ℕ) : MixedLinearMap p G r where
  supp _ := ∅
  comp _ _ := 0
  isFormOn _ := ⟨fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩

@[simp] lemma zeroSet_trivialVar {r : ℕ} : (trivialVar p G r).zeroSet = Set.univ := by
  ext x
  simp [MixedLinearMap.zeroSet, trivialVar]

lemma trivialVar_isAdm {r : ℕ} : AdmVar (trivialVar p G r) := fun _ => Or.inr fun _ => rfl

lemma AdmVar.zero_mem {r : ℕ} {β : MixedLinearMap p G r} (hβ : AdmVar β) :
    (0 : ∀ i, G i) ∈ β.zeroSet := by
  intro j
  rcases hβ j with ⟨i, hi⟩ | hj
  · have h0 := (β.isFormOn j).map_update_zero hi 0
    have e : Function.update (0 : ∀ i, G i) i (0 : G i) = 0 := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    rwa [e] at h0
  · exact hj 0

end Var

section Shape

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {H : Type}
  [AddCommGroup H] {G₀ : Type} [AddCommGroup G₀]

/-- The shape of the right-hand side of `controlledprankeqonvars`: `L(y, h) = ∑_{j<t} β_j(y_{I_j}) γ_j(y_{[k]∖I_j}, h)` with
`t ≤ r` and `I_j ∈ 𝒫`. -/
def PShape (p : ℕ) (P : Finset (Finset ι)) (r : ℕ) (L : (∀ i, G i) → H → ZMod p) : Prop :=
  ∃ (t : ℕ) (_ : t ≤ r) (I : Fin t → Finset ι) (β : Fin t → (∀ i, G i) → ZMod p)
    (γ : Fin t → (∀ i, G i) → H → ZMod p),
    (∀ j, I j ∈ P ∧ IsFormOn p (I j) (β j) ∧ IsFormOnD p (I j)ᶜ (γ j)) ∧ ∀ y h, L y h = ∑ j, β j y * γ j y h

/-- **The display `eq:controlledprankeqonvars`** ([Mil26] L1386-L1388): for the additive `2d`-tuple `q = x_{[n]}`, with
`V_q = ∩ V_{x_i}`, the sum `∑ (-1)^i φ̃_{x_i}(y, h)` equals, for all `y ∈ V_q` and all `h`, a right-hand side of the shape
`PShape p 𝒫 r` (at most `r` terms `β_j(y_{I_j}) γ_j(y_{[k+1] ∖ I_j})` with `k + 1 ∉ I_j ∈ 𝒫`). The varieties `V_x` have `r`
components (codimension at most `r`, padded); `t_q ≤ r`. -/
def ControlledPRankEq (p : ℕ) {n r : ℕ} (Φ : G₀ → (∀ i, G i) → H → ZMod p) (P : Finset (Finset ι))
    (V : G₀ → MixedLinearMap p G r) (q : Fin n → G₀) : Prop :=
  ∃ L : (∀ i, G i) → H → ZMod p, PShape p P r L ∧ ∀ (y : ∀ i, G i) (h : H), (∀ i, y ∈ (V (q i)).zeroSet) →
    ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • Φ (q i) y h = L y h

/-- Re-indexing a sub-sum of `Fin t` by `Fin s.card`. -/
lemma exists_reindex {t : ℕ} (s : Finset (Fin t)) :
    ∃ e : Fin s.card → Fin t, Function.Injective e ∧ (∀ j, e j ∈ s) ∧
      ∀ {M : Type} [AddCommMonoid M] (f : Fin t → M), ∑ j ∈ s, f j = ∑ m, f (e m) := by
  refine ⟨s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).injective, fun j => s.orderEmbOfFin_mem rfl j, ?_⟩
  intro M _ f
  have h : (Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding) = s := Finset.map_orderEmbOfFin_univ s rfl
  calc ∑ j ∈ s, f j = ∑ j ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f j := by rw [h]
    _ = _ := Finset.sum_map _ _ _

/-- **The display `eq:controlledprankeqonvarsNewRHS`** ([Mil26] L1397): reordering the terms, the right-hand side of
`controlledprankeqonvars` is `∑_{j<t'} β_j(y_{I}) γ_j(y_{[k+1]∖I}) + L(y,h)` where the first `t'` terms are those with coordinate
set exactly `I` (the maximal set), and `L` has the shape for `𝒫 ∖ {I}` with the remaining `r - t'` terms (`t' ≤ r`). -/
theorem controlledprankeqonvars_newRHS {n r : ℕ} {Φ : G₀ → (∀ i, G i) → H → ZMod p} {P : Finset (Finset ι)}
    {V : G₀ → MixedLinearMap p G r} {q : Fin n → G₀} (hdec : ControlledPRankEq p Φ P V q) (I0 : Finset ι) :
    ∃ (t' : ℕ) (_ : t' ≤ r) (β : Fin t' → (∀ i, G i) → ZMod p) (γ : Fin t' → (∀ i, G i) → H → ZMod p)
      (L : (∀ i, G i) → H → ZMod p),
      (∀ j, IsFormOn p I0 (β j) ∧ IsFormOnD p I0ᶜ (γ j)) ∧ PShape p (P.erase I0) (r - t') L ∧
      ∀ (y : ∀ i, G i) (h : H), (∀ i, y ∈ (V (q i)).zeroSet) →
        ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • Φ (q i) y h = ∑ j, β j y * γ j y h + L y h := by
  classical
  obtain ⟨L0, ⟨t, ht, I, β, γ, hform, hL0⟩, hS⟩ := hdec
  set s1 : Finset (Fin t) := Finset.univ.filter fun j => I j = I0 with hs1
  set s2 : Finset (Fin t) := Finset.univ.filter fun j => ¬ I j = I0 with hs2
  obtain ⟨e1, he1, hm1, hsum1⟩ := exists_reindex s1
  obtain ⟨e2, he2, hm2, hsum2⟩ := exists_reindex s2
  have hcard : s1.card + s2.card = t := by
    rw [hs1, hs2, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h1r : s1.card ≤ r := by omega
  refine ⟨s1.card, h1r, fun m => β (e1 m), fun m => γ (e1 m),
    fun y h => ∑ m, β (e2 m) y * γ (e2 m) y h, ?_, ?_, ?_⟩
  · intro m
    have hm := hm1 m
    have : I (e1 m) = I0 := (Finset.mem_filter.1 hm).2
    obtain ⟨_, hb, hg⟩ := hform (e1 m)
    rw [this] at hb hg
    exact ⟨hb, hg⟩
  · refine ⟨s2.card, by omega, fun m => I (e2 m), fun m => β (e2 m), fun m => γ (e2 m), fun m => ?_,
      fun y h => rfl⟩
    have hm := hm2 m
    have hne : I (e2 m) ≠ I0 := (Finset.mem_filter.1 hm).2
    obtain ⟨hP, hb, hg⟩ := hform (e2 m)
    exact ⟨Finset.mem_erase.2 ⟨hne, hP⟩, hb, hg⟩
  · intro y h hy
    rw [hS y h hy, hL0 y h]
    have : ∑ j, β j y * γ j y h = ∑ j ∈ s1, β j y * γ j y h + ∑ j ∈ s2, β j y * γ j y h := by
      rw [hs1, hs2]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [this, hsum1 (fun j => β j y * γ j y h), hsum2 (fun j => β j y * γ j y h)]

end Shape

end RestrictedAPInverse.Mil26F
