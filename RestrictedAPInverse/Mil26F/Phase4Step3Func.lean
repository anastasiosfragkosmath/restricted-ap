module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

/-!
# [Mil26] Phase 4, `ph4step3`: test functionals and counting

The test vectors in `ph4step3` (arXiv:2609.33733v2/multihom2.tex L1940) and the counting of
the random `μ` (L1942, L1957).

* `ph4s3_functionals`: for `m < p^n` nonzero vectors `v_j` of an `F_p`-vector space `H` there are `n` linear functionals
  `h_1, …, h_n : H → F_p` such that every `v_j` has some `h_i(v_j) ≠ 0` (the "elements `h_i ∈ H`" of the source,
  `ψ_j(x)·h_i`, are replaced by functionals, since `H` carries no dot product; with `n = ⌊log_p m⌋ + 1` this is the
  printed `n = O(log m)`). The proof counts: a nonzero vector is killed by `p^{(e-1) n}` of the
  `p^{e n}` tuples of functionals on its span.
* `ph4s3_alt_sum_zero`: `∑_{i < 2d} (-1)^i = 0`, the "alternating sum of `μ_{ι i'}` is zero" of the printed claim.
* `ph4s3_fiber`: the pigeonhole `∃ y, |s|/|t| ≤ |{a ∈ s : f a = y}|`.
-/

@[expose] public noncomputable section

open Finset Matrix

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

section Func

variable {p : ℕ} [Fact p.Prime]

/-- The kernel of a nonzero functional `x ↦ x ⬝ w` on `F_p^e` has `p^e / p` elements. -/
lemma ph4s3_dot_ker (e : ℕ) (w : Fin e → ZMod p) (hw : w ≠ 0) :
    (Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w = 0).card * p = p ^ e := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, w l ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  let f : (Fin e → ZMod p) →+ ZMod p := AddMonoidHom.mk' (fun x => x ⬝ᵥ w) (fun a b => add_dotProduct a b w)
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨Pi.single l (c * (w l)⁻¹), ?_⟩
    show (Pi.single l (c * (w l)⁻¹)) ⬝ᵥ w = c
    simp only [single_dotProduct]
    field_simp
  have h := AddSubgroup.card_ker_mul_card_of_surjective hsurj
  have hr : Nat.card (ZMod p) = p := by simp
  have hk : Nat.card f.ker = (Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  rw [hr] at h
  rw [← hk, h]
  simp

/-- A set of vectors in `F_p^e` indexed by `J` with `|J| < p^n` is detected by some `n` functionals. -/
lemma ph4s3_func_count (e n : ℕ) {J : Type} [Fintype J] (w : J → Fin e → ZMod p) (hw : ∀ j, w j ≠ 0)
    (hJ : Fintype.card J < p ^ n) :
    ∃ u : Fin n → Fin e → ZMod p, ∀ j, ∃ i, u i ⬝ᵥ w j ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hp : 0 < p := (Fact.out : p.Prime).pos
  -- every tuple of functionals kills some vector
  have hsub : (Finset.univ : Finset (Fin n → Fin e → ZMod p)) ⊆
      Finset.univ.biUnion fun j : J => Fintype.piFinset fun _ : Fin n =>
        Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w j = 0 := by
    intro u _
    obtain ⟨j, hj⟩ := hcon u
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    simpa using hj i
  have hcard : (Fintype.card (Fin n → Fin e → ZMod p)) ≤
      ∑ j : J, ((Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w j = 0).card) ^ n := by
    calc Fintype.card (Fin n → Fin e → ZMod p) = (Finset.univ : Finset (Fin n → Fin e → ZMod p)).card := by simp
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j : J, (Fintype.piFinset fun _ : Fin n =>
            Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w j = 0).card := Finset.card_biUnion_le
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.card_piFinset]
        simp
  have hk : ∀ j, ((Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w j = 0).card) * p = p ^ e :=
    fun j => ph4s3_dot_ker e (w j) (hw j)
  have he : 1 ≤ e := by
    by_contra h
    have : e = 0 := by omega
    subst this
    by_cases hJe : Nonempty J
    · obtain ⟨j⟩ := hJe
      exact hw j (Subsingleton.elim _ _)
    · have : Fintype.card J = 0 := by
        rw [Fintype.card_eq_zero_iff]; exact ⟨fun j => hJe ⟨j⟩⟩
      have hn0 : (Fintype.card (Fin n → Fin 0 → ZMod p)) = 1 := by simp
      have : IsEmpty J := ⟨fun j => hJe ⟨j⟩⟩
      rw [hn0] at hcard
      simp at hcard
  -- the number of vectors in each kernel is p^(e-1)
  have hk' : ∀ j, (Finset.univ.filter fun x : Fin e → ZMod p => x ⬝ᵥ w j = 0).card = p ^ (e - 1) := by
    intro j
    have := hk j
    have hpe : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hpe] at this
    exact Nat.eq_of_mul_eq_mul_right hp this
  simp only [hk', Finset.sum_const, Finset.card_univ] at hcard
  have hcard' : p ^ (e * n) ≤ Fintype.card J * (p ^ (e - 1)) ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm] using hcard
  have hpe : p ^ (e * n) = p ^ n * (p ^ (e - 1)) ^ n := by
    rw [← pow_mul, ← pow_add]; congr 1
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [hpe] at hcard'
  have hpos : 0 < (p ^ (e - 1)) ^ n := by positivity
  have := Nat.le_of_mul_le_mul_right hcard' hpos
  omega

end Func

section Functionals

variable {p : ℕ} [Fact p.Prime] {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- **The test vectors in `ph4step3`** ([Mil26] L1940): `m < p^n` nonzero vectors are detected by `n` linear functionals. -/
lemma ph4s3_functionals (n : ℕ) {J : Type} [Fintype J] (v : J → H) (hv : ∀ j, v j ≠ 0)
    (hJ : Fintype.card J < p ^ n) :
    ∃ g : Fin n → H →ₗ[ZMod p] ZMod p, ∀ j, ∃ i, g i (v j) ≠ 0 := by
  classical
  set S : Submodule (ZMod p) H := Submodule.span (ZMod p) (Set.range v) with hS
  have : Module.Finite (ZMod p) S := by
    have : Finite (Set.range v) := Set.finite_range v
    exact Module.Finite.span_of_finite (ZMod p) (Set.finite_range v)
  let b := Module.finBasis (ZMod p) S
  have hmem : ∀ j, v j ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  let w : J → Fin (Module.finrank (ZMod p) S) → ZMod p := fun j => fun l => b.repr ⟨v j, hmem j⟩ l
  have hw : ∀ j, w j ≠ 0 := by
    intro j hj
    have : b.repr ⟨v j, hmem j⟩ = 0 := by
      ext l
      exact congrFun hj l
    have h0 : (⟨v j, hmem j⟩ : S) = 0 := by simpa using this
    exact hv j (congrArg Subtype.val h0)
  obtain ⟨u, hu⟩ := ph4s3_func_count (Module.finrank (ZMod p) S) n w hw hJ
  let f : Fin n → S →ₗ[ZMod p] ZMod p := fun i => ∑ l, u i l • b.coord l
  have hex : ∀ i, ∃ g : H →ₗ[ZMod p] ZMod p, g.comp S.subtype = f i := fun i => LinearMap.exists_extend (f i)
  choose g hg using hex
  refine ⟨g, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hu j
  refine ⟨i, ?_⟩
  have h1 : g i (v j) = f i ⟨v j, hmem j⟩ := by
    have := congrArg (fun φ => φ ⟨v j, hmem j⟩) (hg i)
    simpa using this
  rw [h1]
  have h2 : f i ⟨v j, hmem j⟩ = u i ⬝ᵥ w j := by
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, dotProduct, w]
  rw [h2]
  exact hi

end Functionals

section Misc

/-- `∑_{i < 2d} (-1)^i = 0`. -/
lemma ph4s3_alt_sum_zero (d : ℕ) : ∑ i : Fin (2 * d), ((-1 : ℤ) ^ (i : ℕ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i)) (2 * d)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ]

/-- Pigeonhole with a real-valued density: some fibre of `f : s → t` has at least `|s|/|t|` elements. -/
lemma ph4s3_fiber {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (ht : t.Nonempty) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) :
    ∃ y ∈ t, (s.card : ℝ) / t.card ≤ (s.filter fun a => f a = y).card := by
  have hsum : ∑ y ∈ t, ((s.filter fun a => f a = y).card : ℝ) = s.card := by
    have := Finset.card_eq_sum_card_fiberwise hf
    exact_mod_cast this.symm
  have htpos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.2 ht
  obtain ⟨y, hy, h⟩ := Finset.exists_le_of_sum_le ht
    (f := fun _ => (s.card : ℝ) / t.card) (g := fun y => ((s.filter fun a => f a = y).card : ℝ))
    (by rw [hsum, Finset.sum_const, nsmul_eq_mul]; field_simp; exact le_refl _)
  exact ⟨y, hy, h⟩

end Misc

end RestrictedAPInverse.Mil26F
