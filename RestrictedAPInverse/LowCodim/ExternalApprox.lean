module

public import RestrictedAPInverse.LowCodim.Basic
public import RestrictedAPInverse.Rank.Bohr

/-!
# [LukaLowCodim] Lemma `externalApprox`

The specialisation and the statement of `externalApprox` (`arXiv:2512.14529v1/ml-vars.tex` L211,
"Lemma 12 in [LukaRank]").

* `externalApprox_specialize` (the specialisation): a multiaffine map `A` that is linear in every coordinate has a multiaffine
  `φ` with the `BohrApprox` properties that is again linear in every coordinate (`Rank.bohrApprox` with `J = univ`).
* `externalApprox` (the printed statement): for a multilinear map `Φ : G_{[k]} → H` and every `s` there is a multilinear
  `φ : G_{[k]} → F_p^s` with `{Φ = 0} ⊆ {φ = 0}` and `|{φ = 0} ∖ {Φ = 0}| ≤ p^{-s}|G_{[k]}|`.
* `externalApproxMixed` (**the form that the application in the inductive step of `weakinverse` needs**; amended, see below):
  `V = zeroOf Ψ` for a finite set `Ψ` of forms on subsets of `S` (the *multilinear variety* of the source, whose defining
  forms are *not* linear in the coordinates they ignore), `V ≠ ∅`. For every `s` there is a system `Φ` of forms on
  subsets of `S` with at most `2^{|S|} s` forms, `V ⊆ {Φ = 0}`, and `|({Φ = 0} ∖ V) ∩ G_S| ≤ 2^{|S|} p^{-s} |G_S|`.

**Why the amendment.** The inductive step applies `externalApprox` to `Ṽ`, the zero set of forms on proper subsets
of the coordinates. These are not linear in the coordinates they ignore, so `externalApprox` (stated for a map linear in
every coordinate) does not apply, and `Rank.bohrApprox` for the multiaffine map `A = (forms)` produces `φ = ℓ ∘ A`, a
*sum* of forms with different supports, which is multiaffine but not a form on any coordinate set; its zero set is not
shown to be a multilinear variety. The repair implemented here applies the core lemma (`Rank.exists_functionals`, the
dependent random choice of [LukaRank] L299-L301) separately to the forms with the same coordinate set `I` and takes
`φ_{I,m} = ℓ_{I,m} ∘ (forms on I)`, which is again a form on `I`. The price is the factor `2^{|S|}` in the codimension
and in the error density (one block per coordinate set `I ⊆ S`), which depends on `k` only.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace RestrictedAPInverse.LowCodim

section Multilinear

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H] [Module (ZMod p) H] [Finite H]

/-- A map additive in every coordinate is multiaffine. -/
lemma isMultiaffine_of_isMultilinearOn {Φ : (∀ i, G i) → H} (hΦ : IsMultilinearOn Set.univ Φ) : IsMultiaffine Φ := by
  intro d x a b c
  have h := hΦ d (Function.update x d (a + b - c)) (a + b - c) c trivial trivial trivial
  simp only [Function.update_idem, sub_add_cancel] at h
  have h2 := hΦ d x a b trivial trivial trivial
  have h3 : Φ (Function.update x d (a + b - c)) = Φ (Function.update x d a) + Φ (Function.update x d b) -
      Φ (Function.update x d c) := by
    rw [eq_sub_iff_add_eq, h, h2]
  exact h3

open Classical in
/-- **Specialisation of `externalApprox`** ([LukaLowCodim] L211): the multilinear case of `Rank.bohrApprox`. A
multiaffine `A` that is linear in every coordinate has a multiaffine `φ : G_{[k]} → F_p^s` that is linear in every
coordinate, with `{A = 0} ⊆ {φ = 0}` and `|{φ = 0} ∖ {A = 0}| ≤ p^{-s}|G_{[k]}|`. -/
theorem externalApprox_specialize (A : (∀ i, G i) → H) (hA : IsMultiaffine A) (hlin : IsMultilinearOn Set.univ A)
    (s : ℕ) :
    ∃ φ : (∀ i, G i) → (Fin s → ZMod p), IsMultiaffine φ ∧ IsMultilinearOn Set.univ φ ∧
      {x | A x = 0} ⊆ {x | φ x = 0} ∧
      ((Finset.univ.filter fun x => φ x = 0 ∧ A x ≠ 0).card : ℝ) ≤ ((p : ℝ) ^ s)⁻¹ * Fintype.card (∀ i, G i) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := Rank.bohrApprox (p := p) A hA s
  refine ⟨φ, h1, ?_, h2, h3⟩
  exact isMultilinearOnCoords_univ_iff.1 (h4 Set.univ (isMultilinearOnCoords_univ_iff.2 hlin))

open Classical in
/-- **`LowCodim.externalApprox`** ([LukaLowCodim] L211, Lemma `externalApprox`): approximating the zero set of a
multilinear map externally by a multilinear map to `F_p^s`. -/
theorem externalApprox (Φ : (∀ i, G i) → H) (hΦ : IsMultilinearOn Set.univ Φ) (s : ℕ) :
    ∃ φ : (∀ i, G i) → (Fin s → ZMod p), IsMultilinearOn Set.univ φ ∧ {x | Φ x = 0} ⊆ {x | φ x = 0} ∧
      ((Finset.univ.filter fun x => φ x = 0 ∧ Φ x ≠ 0).card : ℝ) ≤ ((p : ℝ) ^ s)⁻¹ * Fintype.card (∀ i, G i) := by
  obtain ⟨φ, -, h2, h3, h4⟩ := externalApprox_specialize (p := p) Φ (isMultiaffine_of_isMultilinearOn hΦ) hΦ s
  exact ⟨φ, h2, h3, h4⟩

end Multilinear

section Mixed

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **`externalApprox`, mixed-linear form** (the amendment; see the module docstring). -/
theorem externalApproxMixed {S : Finset ι} {Ψ : Set ((∀ i, G i) → ZMod p)} (hΨ : IsFormSet p S Ψ)
    (hne : (zeroOf Ψ).Nonempty) (x₀ : ∀ i, G i) (s : ℕ) :
    ∃ Φ : Set ((∀ i, G i) → ZMod p), IsSys p S Φ ∧ Φ.ncard ≤ 2 ^ S.card * s ∧ zeroOf Ψ ⊆ zeroOf Φ ∧
      (((Rank.slab S x₀).filter fun x => x ∈ zeroOf Φ ∧ x ∉ zeroOf Ψ).card : ℝ) ≤
        (2 : ℝ) ^ S.card * ((p : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card := by
  obtain ⟨v, hv⟩ := hne
  -- the block of forms on `I`
  let ΨI : Finset ι → Set ((∀ i, G i) → ZMod p) := fun I => {f | f ∈ Ψ ∧ IsFormOn p I f}
  have hΨIfin : ∀ I, (ΨI I).Finite := fun I => hΨ.1.subset fun f hf => hf.1
  let A : (I : Finset ι) → ↥(Rank.slab S x₀) → (ΨI I → ZMod p) := fun I x f => f.1 x.1
  have hfin : ∀ I, Finite (ΨI I) := fun I => (hΨIfin I).to_subtype
  have hex : ∀ I : Finset ι, ∃ L : Fin s → Module.Dual (ZMod p) (ΨI I → ZMod p),
      (((Finset.univ : Finset ↥(Rank.slab S x₀)).filter fun x => (∀ i, L i (A I x) = 0) ∧ A I x ≠ 0).card : ℝ) ≤
        ((p : ℝ) ^ s)⁻¹ * Fintype.card ↥(Rank.slab S x₀) := by
    intro I
    haveI := hfin I
    obtain ⟨L, hL⟩ := Rank.exists_functionals (p := p) (A I) s
    refine ⟨L, ?_⟩
    convert hL using 3
    ext x
    simp only [Finset.mem_filter]
  choose L hL using hex
  -- the forms `ℓ ∘ (forms on I)`
  let form : (I : Finset ι) → Fin s → ((∀ i, G i) → ZMod p) := fun I m x => L I m (fun f => f.1 x)
  have hform : ∀ I m, IsFormOn p I (form I m) := by
    intro I m
    refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
    · have : (fun f : ΨI I => f.1 x) = fun f => f.1 y := funext fun f => f.2.2.1 x y h
      simp only [form, this]
    · have : (fun f : ΨI I => f.1 (Function.update x i (a + b))) =
          (fun f => f.1 (Function.update x i a)) + (fun f => f.1 (Function.update x i b)) :=
        funext fun f => f.2.2.2 i hi x a b
      simp only [form, this, map_add]
  let idx : Type _ := {I : Finset ι // I ∈ S.powerset.filter fun I => I.Nonempty} × Fin s
  let Φ : Set ((∀ i, G i) → ZMod p) := Set.range fun q : idx => form q.1.1 q.2
  have hΦfin : Φ.Finite := Set.finite_range _
  have hΦ : IsSys p S Φ := by
    refine ⟨hΦfin, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hq := Finset.mem_filter.1 q.1.2
    exact ⟨q.1.1, Finset.mem_powerset.1 hq.1, hq.2, hform _ _⟩
  have hΦcard : Φ.ncard ≤ 2 ^ S.card * s := by
    calc Φ.ncard ≤ Nat.card idx := by
          have := Set.ncard_image_le (s := (Set.univ : Set idx)) (f := fun q : idx => form q.1.1 q.2) Set.finite_univ
          rw [Set.image_univ, Set.ncard_univ] at this
          exact this
      _ = (S.powerset.filter fun I => I.Nonempty).card * s := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      _ ≤ 2 ^ S.card * s := by
          refine Nat.mul_le_mul_right _ ?_
          calc (S.powerset.filter fun I => I.Nonempty).card ≤ S.powerset.card := Finset.card_filter_le _ _
            _ = 2 ^ S.card := Finset.card_powerset S
  refine ⟨Φ, hΦ, hΦcard, ?_, ?_⟩
  · intro x hx
    rintro _ ⟨q, rfl⟩
    show L q.1.1 q.2 (fun f => f.1 x) = 0
    have : (fun f : ΨI q.1.1 => f.1 x) = 0 := funext fun f => hx f.1 f.2.1
    rw [this, map_zero]
  · -- the error
    set err : Finset (∀ i, G i) := (Rank.slab S x₀).filter fun x => x ∈ zeroOf Φ ∧ x ∉ zeroOf Ψ with herr
    set Is : Finset (Finset ι) := S.powerset.filter fun I => I.Nonempty with hIs
    let errI : Finset ι → Finset (∀ i, G i) := fun I =>
      ((Finset.univ : Finset ↥(Rank.slab S x₀)).filter fun x => (∀ i, L I i (A I x) = 0) ∧ A I x ≠ 0).image Subtype.val
    have hsub : err ⊆ Is.biUnion errI := by
      intro x hx
      rw [herr, Finset.mem_filter] at hx
      obtain ⟨hxs, hxΦ, hxΨ⟩ := hx
      simp only [mem_zeroOf, not_forall] at hxΨ
      obtain ⟨f, hf, hfx⟩ := hxΨ
      obtain ⟨I, hIS, hfI⟩ := hΨ.2 f hf
      have hIne : I.Nonempty := by
        by_contra hI
        rw [Finset.not_nonempty_iff_eq_empty] at hI
        subst hI
        have : f x = f v := hfI.1 x v (fun i hi => absurd hi (Finset.notMem_empty i))
        exact hfx (this.trans (hv f hf))
      have hIs' : I ∈ Is := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIS, hIne⟩
      refine Finset.mem_biUnion.2 ⟨I, hIs', ?_⟩
      refine Finset.mem_image.2 ⟨⟨x, hxs⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun m => ?_, ?_⟩
      · have := hxΦ (form I m) ⟨⟨⟨I, hIs'⟩, m⟩, rfl⟩
        exact this
      · intro h0
        have := congrFun h0 ⟨f, hf, hfI⟩
        exact hfx this
    calc (err.card : ℝ) ≤ (Is.biUnion errI).card := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ I ∈ Is, ((errI I).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ I ∈ Is, ((p : ℝ) ^ s)⁻¹ * Fintype.card ↥(Rank.slab S x₀) := by
          refine Finset.sum_le_sum fun I _ => ?_
          calc ((errI I).card : ℝ) ≤ (((Finset.univ : Finset ↥(Rank.slab S x₀)).filter fun x => (∀ i, L I i (A I x) = 0) ∧
              A I x ≠ 0).card : ℝ) := by exact_mod_cast Finset.card_image_le
            _ ≤ _ := hL I
      _ = Is.card * (((p : ℝ) ^ s)⁻¹ * Fintype.card ↥(Rank.slab S x₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ S.card * ((p : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card := by
          have h1 : (Is.card : ℝ) ≤ (2 : ℝ) ^ S.card := by
            have : Is.card ≤ 2 ^ S.card :=
              (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_powerset S))
            exact_mod_cast this
          have h2 : (Fintype.card ↥(Rank.slab S x₀) : ℝ) = (Rank.slab S x₀).card := by
            simp
          rw [h2]
          have h3 : (0 : ℝ) ≤ ((p : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card := by positivity
          calc (Is.card : ℝ) * (((p : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card)
              ≤ (2 : ℝ) ^ S.card * (((p : ℝ) ^ s)⁻¹ * (Rank.slab S x₀).card) :=
                mul_le_mul_of_nonneg_right h1 h3
            _ = _ := by ring

end Mixed

end RestrictedAPInverse.LowCodim
