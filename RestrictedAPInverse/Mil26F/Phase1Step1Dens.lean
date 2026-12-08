module

public import RestrictedAPInverse.Mil26F.Basic
public import RestrictedAPInverse.Mil26F.RandomProduct
public import RestrictedAPInverse.Mil26E.PosCor
public import RestrictedAPInverse.Quadruples.AbsgZ
public import RestrictedAPInverse.Multilinear.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# [Mil26] Phase 1, Step 1.1: zero-density bookkeeping

Helpers for `Mil26.phase1step1prop` (arXiv:2609.33733v2/multihom2.tex L1234-L1260).

* `ZD f δ`: `f : G_{[k]} → H` is a global multilinear map with `|Z(f)| ≥ δ |G_{[k]}|`.
* `poscor_maps` and `ZD.add`/`ZD.sub`: [Mil26] Lemma `poscorvars` (`Mil26E.poscorvars`, for zero sets of `F_p`-valued
  forms) transferred to maps into a finite `F_p`-vector space `H` through the coordinates in a basis of `H`:
  `|Z(f)||Z(g)| ≤ |Z(f) ∩ Z(g)||G_{[k]}|`, hence `ZD f δ → ZD g ε → ZD (f + g) (δε)`.
* `sgnMap φ a = ∑_i (-1)^{i+1} φ_{a_i}`: the signed sum with the signs of `absgZ` (it is `- altMap φ a`, so it has the
  same zero set).
* `zd_absgZ`: the unpacking of the abstract BSG conclusion (the unpacking of tuples in `phase1step1prop`): if every quadruple
  of the collection `Q` has `ZD (φ_{q₁} - φ_{q₂} - φ_{q₃} + φ_{q₄}) δ`, then every `y ∈ 𝒵_{ℓ+1}^{(a)}` has
  `ZD (∑ (-1)^{i+1} φ_{a_i} - ∑ (-1)^{i+1} φ_{y_i}) δ^{2ℓ+1}`. The induction follows the recursion of `absgZ`: the
  difference of the relations for `ℓ` and `ℓ - 1` is `± (q₂ + q₃)` for the two quadruples of the recursion (`sgn_step`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Closure

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {W : Type} [AddCommGroup W]

/-- The zero map is multilinear. -/
lemma mlon_zero : IsMultilinearOn (G := G) Set.univ (fun _ : (∀ i, G i) => (0 : W)) := by
  intro i x a b _ _ _; simp

/-- Sums of global multilinear maps are multilinear. -/
lemma mlon_add {f g : (∀ i, G i) → W} (hf : IsMultilinearOn Set.univ f) (hg : IsMultilinearOn Set.univ g) :
    IsMultilinearOn Set.univ (fun z => f z + g z) := by
  intro i x a b _ _ _
  have h1 := hf i x a b trivial trivial trivial
  have h2 := hg i x a b trivial trivial trivial
  simp only
  rw [← h1, ← h2]; abel

/-- Integer multiples of global multilinear maps are multilinear. -/
lemma mlon_zsmul {f : (∀ i, G i) → W} (hf : IsMultilinearOn Set.univ f) (n : ℤ) :
    IsMultilinearOn Set.univ (fun z => n • f z) := by
  intro i x a b _ _ _
  have h1 := hf i x a b trivial trivial trivial
  simp only
  rw [← smul_add, h1]

/-- Negatives of global multilinear maps are multilinear. -/
lemma mlon_neg {f : (∀ i, G i) → W} (hf : IsMultilinearOn Set.univ f) :
    IsMultilinearOn Set.univ (fun z => - f z) := by
  have := mlon_zsmul hf (-1)
  simpa using this

/-- Differences of global multilinear maps are multilinear. -/
lemma mlon_sub {f g : (∀ i, G i) → W} (hf : IsMultilinearOn Set.univ f) (hg : IsMultilinearOn Set.univ g) :
    IsMultilinearOn Set.univ (fun z => f z - g z) := by
  have := mlon_add hf (mlon_neg hg)
  simpa [sub_eq_add_neg] using this

/-- Finite sums of global multilinear maps are multilinear. -/
lemma mlon_sum {κ : Type} (s : Finset κ) {f : κ → (∀ i, G i) → W}
    (hf : ∀ k ∈ s, IsMultilinearOn Set.univ (f k)) :
    IsMultilinearOn Set.univ (fun z => ∑ k ∈ s, f k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mlon_zero
  | insert a s ha ih =>
    have := mlon_add (hf a (Finset.mem_insert_self _ _)) (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert ha] using this

end Closure

section Poscor

variable (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

/-- The multilinear variety `{f = 0}` of a global multilinear map, as the zero set of a mixed-linear map (coordinates
of `f` in a basis of `H`). -/
noncomputable def toMixed (f : (∀ i, G i) → H) (hf : IsMultilinearOn Set.univ f) :
    MixedLinearMap p G (Module.finrank (ZMod p) H) where
  supp := fun _ => Finset.univ
  comp := fun j z => (Module.finBasis (ZMod p) H).coord j (f z)
  isFormOn := fun j => by
    refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ _)
      rw [this]
    · have := hf i x a b trivial trivial trivial
      simp only
      rw [← this, map_add]

/-- The zero set of `toMixed f` is `{f = 0}`. -/
lemma mem_toMixed_zeroSet (f : (∀ i, G i) → H) (hf : IsMultilinearOn Set.univ f) (z : ∀ i, G i) :
    z ∈ (toMixed p f hf).zeroSet ↔ f z = 0 := by
  simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, toMixed]
  constructor
  · intro h
    have : (Module.finBasis (ZMod p) H).repr (f z) = 0 := by
      ext j
      simpa using h j
    simpa using this
  · intro h j
    simp [h]

include p in
open Classical in
/-- [Mil26] Lemma `poscorvars` for global multilinear maps into `H`: `|Z(f)| |Z(g)| ≤ |Z(f) ∩ Z(g)| |G_{[k]}|`. -/
theorem poscor_maps {f g : (∀ i, G i) → H} (hf : IsMultilinearOn Set.univ f) (hg : IsMultilinearOn Set.univ g) :
    ((univ.filter fun z => f z = 0).card : ℝ) * (univ.filter fun z => g z = 0).card ≤
      (univ.filter fun z => f z = 0 ∧ g z = 0).card * Fintype.card (∀ i, G i) := by
  have h := Mil26E.poscorvars (toMixed p f hf) (toMixed p g hg) (fun _ => rfl) (fun _ => rfl)
  simpa only [mem_toMixed_zeroSet p] using h

end Poscor

section ZDdef

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H]

open Classical in
/-- `f` is a global multilinear map with `|Z(f)| ≥ δ |G_{[k]}|` (zero-density at least `δ`). -/
def ZD (f : (∀ i, G i) → H) (δ : ℝ) : Prop :=
  IsMultilinearOn Set.univ f ∧
    δ * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun z => f z = 0).card : ℝ)

end ZDdef

section Poscor2

variable (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

include p in
/-- Zero-densities multiply under sums (`Mil26.poscorvars`): `Z(f) ∩ Z(g) ⊆ Z(f + g)`. -/
lemma ZD.add {f g : (∀ i, G i) → H} {δ ε : ℝ} (hε : 0 ≤ ε) (hf : ZD f δ) (hg : ZD g ε) :
    ZD (fun z => f z + g z) (δ * ε) := by
  classical
  refine ⟨mlon_add hf.1 hg.1, ?_⟩
  have h := poscor_maps p hf.1 hg.1
  have hG : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  have h1 := hf.2
  have h2 := hg.2
  have hsub : (univ.filter fun z => f z = 0 ∧ g z = 0) ⊆ (univ.filter fun z => f z + g z = 0) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [hz.1, hz.2, add_zero]
  have h3 : ((univ.filter fun z => f z = 0 ∧ g z = 0).card : ℝ) ≤ (univ.filter fun z => f z + g z = 0).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h4 : (δ * Fintype.card (∀ i, G i)) * (ε * Fintype.card (∀ i, G i)) ≤
      ((univ.filter fun z => f z = 0).card : ℝ) * (univ.filter fun z => g z = 0).card :=
    mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  have h5 : (δ * ε) * Fintype.card (∀ i, G i) * Fintype.card (∀ i, G i) ≤
      ((univ.filter fun z => f z + g z = 0).card : ℝ) * Fintype.card (∀ i, G i) := by
    calc _ = (δ * Fintype.card (∀ i, G i)) * (ε * Fintype.card (∀ i, G i)) := by ring
      _ ≤ _ := h4
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hG.le
  exact le_of_mul_le_mul_right h5 hG

/-- Negation preserves zero-density. -/
lemma ZD.neg {f : (∀ i, G i) → H} {δ : ℝ} (hf : ZD f δ) : ZD (fun z => - f z) δ := by
  classical
  refine ⟨mlon_neg hf.1, ?_⟩
  have := hf.2
  simpa using this

include p in
/-- Zero-densities multiply under differences. -/
lemma ZD.sub {f g : (∀ i, G i) → H} {δ ε : ℝ} (hε : 0 ≤ ε) (hf : ZD f δ) (hg : ZD g ε) :
    ZD (fun z => f z - g z) (δ * ε) := by
  have := ZD.add p hε hf hg.neg
  simpa [sub_eq_add_neg] using this

/-- Pointwise equal maps have the same zero-density. -/
lemma ZD.congr {f g : (∀ i, G i) → H} {δ : ℝ} (hf : ZD f δ) (h : ∀ z, f z = g z) : ZD g δ := by
  have : f = g := funext h
  rw [← this]; exact hf

/-- Zero-density is monotone in the density. -/
lemma ZD.mono {f : (∀ i, G i) → H} {δ ε : ℝ} (hf : ZD f δ) (h : ε ≤ δ) : ZD f ε := by
  classical
  refine ⟨hf.1, le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hf.2⟩

/-- Multiplying by `±1` preserves zero-density. -/
lemma ZD.zsmul_unit {f : (∀ i, G i) → H} {δ : ℝ} (hf : ZD f δ) (u : ℤ) (hu : u = 1 ∨ u = -1) :
    ZD (fun z => u • f z) δ := by
  rcases hu with rfl | rfl
  · exact hf.congr fun z => by simp
  · exact (hf.neg).congr fun z => by simp

end Poscor2

section Sgn

variable {G₀ : Type} {ι : Type} {G : ι → Type} {H : Type} [AddCommGroup H]

/-- The signed sum `∑_i (-1)^{i+1} φ_{a_i}` (the signs of `absgZ`, with `a` indexed from `0`). -/
def sgnMap {n : ℕ} (φ : G₀ → (∀ i, G i) → H) (a : Fin n → G₀) (z : ∀ i, G i) : H :=
  ∑ i : Fin n, ((-1 : ℤ) ^ (i.val + 1)) • φ (a i) z

/-- Peeling off the last term of a signed sum. -/
lemma sgnMap_succ {n : ℕ} (φ : G₀ → (∀ i, G i) → H) (a : Fin (n + 1) → G₀) (z : ∀ i, G i) :
    sgnMap φ a z = sgnMap φ (Fin.init a) z + ((-1 : ℤ) ^ (n + 1)) • φ (a (Fin.last n)) z := by
  simp only [sgnMap]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.init]

/-- The signed sum with the signs of `absgZ` is `- altMap` (the signs of `Mil26F.Basic`, indexed from `0`). -/
lemma sgnMap_eq_neg_altMap {n : ℕ} (φ : G₀ → (∀ i, G i) → H) (a : Fin n → G₀) (z : ∀ i, G i) :
    sgnMap φ a z = - altMap φ a z := by
  simp only [sgnMap, altMap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]; simp

end Sgn

section Step

variable {G₀ : Type} [AddCommGroup G₀] {ι : Type} {G : ι → Type} {H : Type} [AddCommGroup H]

/-- The recursion step of `absgZ` on the level of maps: the relation for `(a, y)` is the relation for the shorter pair
`(a_{[ℓ]}, y')` (`y'` ends in `a_{ℓ+1} + y_{3ℓ+3} - y_{3ℓ+4} + y_{3ℓ+5} - y_{3ℓ+6}`) plus `± (q₂ + q₃)`, where `q₂`, `q₃`
are the two quadruples of the recursion. -/
lemma sgn_step (φ : G₀ → (∀ i, G i) → H) (ℓ : ℕ) (a : Fin (ℓ + 2) → G₀) (y : Fin (3 * (ℓ + 2)) → G₀)
    (z : ∀ i, G i) :
    sgnMap φ a z - sgnMap φ y z =
      (sgnMap φ (Fin.init a) z - sgnMap φ
        (Fin.snoc (α := fun _ => G₀) (fun j : Fin (3 * ℓ + 2) => y (Fin.castLE (by omega) j))
          (a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
            - y ⟨3 * ℓ + 5, by omega⟩) : Fin (3 * (ℓ + 1)) → G₀) z) +
      ((-1 : ℤ) ^ ℓ) • ((φ (a (Fin.last _)) z
          - φ (a (Fin.last _) + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩) z
          - φ (y ⟨3 * ℓ + 5, by omega⟩) z + φ (y ⟨3 * ℓ + 4, by omega⟩) z) +
        (φ (y ⟨3 * ℓ + 2, by omega⟩) z
          - φ (y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩
            + a (Fin.last _)) z
          - φ (y ⟨3 * ℓ + 3, by omega⟩) z
          + φ (y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩ + a (Fin.last _)) z)) := by
  have e1 := sgnMap_succ φ a z
  have e2 := sgnMap_succ (n := 3 * ℓ + 5) φ y z
  have e3 := sgnMap_succ (n := 3 * ℓ + 4) φ (Fin.init y) z
  have e4 := sgnMap_succ (n := 3 * ℓ + 3) φ (Fin.init (Fin.init y)) z
  have e5 := sgnMap_succ (n := 3 * ℓ + 2) φ (Fin.init (Fin.init (Fin.init y))) z
  have e6 := sgnMap_succ (n := 3 * ℓ + 2) φ
    (Fin.snoc (α := fun _ => G₀) (fun j : Fin (3 * ℓ + 2) => y (Fin.castLE (by omega) j))
          (a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
            - y ⟨3 * ℓ + 5, by omega⟩) : Fin (3 * (ℓ + 1)) → G₀) z
  have h1 : (Fin.init (Fin.init (Fin.init y))) (Fin.last (3 * ℓ + 2)) = y ⟨3 * ℓ + 2, by omega⟩ := rfl
  have h2 : (Fin.init (Fin.init y)) (Fin.last (3 * ℓ + 3)) = y ⟨3 * ℓ + 3, by omega⟩ := rfl
  have h3 : (Fin.init y) (Fin.last (3 * ℓ + 4)) = y ⟨3 * ℓ + 4, by omega⟩ := rfl
  have h4 : y (Fin.last (3 * ℓ + 5)) = y ⟨3 * ℓ + 5, by omega⟩ := rfl
  have h5 : Fin.init (Fin.snoc (α := fun _ => G₀) (fun j : Fin (3 * ℓ + 2) => y (Fin.castLE (by omega) j))
          (a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
            - y ⟨3 * ℓ + 5, by omega⟩) : Fin (3 * (ℓ + 1)) → G₀) =
      Fin.init (Fin.init (Fin.init (Fin.init y))) := by
    funext j
    simp only [Fin.init_snoc]
    rfl
  have h6 : (Fin.snoc (α := fun _ => G₀) (fun j : Fin (3 * ℓ + 2) => y (Fin.castLE (by omega) j))
          (a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
            - y ⟨3 * ℓ + 5, by omega⟩) : Fin (3 * (ℓ + 1)) → G₀) (Fin.last (3 * ℓ + 2)) =
      a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
            - y ⟨3 * ℓ + 5, by omega⟩ := Fin.snoc_last _ _
  rw [h1] at e5
  rw [h2] at e4
  rw [h3] at e3
  rw [h4] at e2
  rw [h5, h6] at e6
  have hw : a (Fin.last _) + y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
      - y ⟨3 * ℓ + 5, by omega⟩ = y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩
        - y ⟨3 * ℓ + 5, by omega⟩ + a (Fin.last _) := by abel
  have hb : a (Fin.last _) + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩ =
      y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩ + a (Fin.last _) := by abel
  rw [hb, ← hw]
  rw [e1, e2, e3, e4, e5, e6]
  have p3 : (-1 : ℤ) ^ (3 * ℓ) = (-1) ^ ℓ := by rw [pow_mul]; norm_num
  have q0 : (-1 : ℤ) ^ (ℓ + 1 + 1) = (-1) ^ ℓ := by rw [pow_add, pow_add]; norm_num
  have q1 : (-1 : ℤ) ^ (3 * ℓ + 2 + 1) = -(-1) ^ ℓ := by rw [pow_add, pow_add, p3]; norm_num
  have q2 : (-1 : ℤ) ^ (3 * ℓ + 3 + 1) = (-1) ^ ℓ := by rw [pow_add, pow_add, p3]; norm_num
  have q3 : (-1 : ℤ) ^ (3 * ℓ + 4 + 1) = -(-1) ^ ℓ := by rw [pow_add, pow_add, p3]; norm_num
  have q4 : (-1 : ℤ) ^ (3 * ℓ + 5 + 1) = (-1) ^ ℓ := by rw [pow_add, pow_add, p3]; norm_num
  rw [q0, q1, q2, q3, q4]
  module

end Step

section Unpack

variable (p : ℕ) [Fact p.Prime] {G₀ : Type} [AddCommGroup G₀] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

include p in
/-- The density bookkeeping of the unpacking step of `Mil26.phase1step1prop`: if every quadruple of `Q`
has `ZD (φ_{q₁} - φ_{q₂} - φ_{q₃} + φ_{q₄}) δ`, then every `y ∈ 𝒵_{ℓ+1}^{(a)}` (`absgZ`) satisfies
`ZD (∑ (-1)^{i+1} φ_{a_i} - ∑ (-1)^{i+1} φ_{y_i}) δ^{2ℓ+1}` (two quadruples are added per recursion step). -/
theorem zd_absgZ (φ : G₀ → (∀ i, G i) → H) (A : Set G₀) (Q : Set (G₀ × G₀ × G₀ × G₀)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hQ : ∀ q ∈ Q, ZD (fun z => φ q.1 z - φ q.2.1 z - φ q.2.2.1 z + φ q.2.2.2 z) δ) :
    ∀ (ℓ : ℕ) (a : Fin (ℓ + 1) → G₀), ∀ y ∈ absgZ A Q ℓ a,
      ZD (fun z => sgnMap φ a z - sgnMap φ y z) (δ ^ (2 * ℓ + 1)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro a y hy
    have hq : (a 0, y 0, y 2, y 1) ∈ Q := hy.2
    have h := (hQ _ hq).neg
    have h' : ZD (fun z => sgnMap φ a z - sgnMap φ y z) δ := h.congr fun z => by
      simp [sgnMap, Fin.sum_univ_succ]
      abel
    simpa using h'
  | succ ℓ ih =>
    intro a y hy
    obtain ⟨hA, hsum, hq2, hq3, hrec⟩ := hy
    have ih' := ih (Fin.init a) _ hrec
    have h2 := hQ _ hq2
    have h3 := hQ _ hq3
    have hE : ZD (fun z => ((-1 : ℤ) ^ ℓ) • ((φ (a (Fin.last _)) z
        - φ (a (Fin.last _) + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩) z
        - φ (y ⟨3 * ℓ + 5, by omega⟩) z + φ (y ⟨3 * ℓ + 4, by omega⟩) z) +
        (φ (y ⟨3 * ℓ + 2, by omega⟩) z
          - φ (y ⟨3 * ℓ + 2, by omega⟩ - y ⟨3 * ℓ + 3, by omega⟩ + y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩
            + a (Fin.last _)) z
          - φ (y ⟨3 * ℓ + 3, by omega⟩) z
          + φ (y ⟨3 * ℓ + 4, by omega⟩ - y ⟨3 * ℓ + 5, by omega⟩ + a (Fin.last _)) z)))
        (δ * δ) := by
      refine ZD.zsmul_unit (ZD.add p (by positivity) h2 h3) _ ?_
      rcases neg_one_pow_eq_or ℤ ℓ with h | h <;> simp [h]
    have hfin := ZD.add p (by positivity : 0 ≤ δ * δ) ih' hE
    have hpow : δ ^ (2 * (ℓ + 1) + 1) = δ ^ (2 * ℓ + 1) * (δ * δ) := by ring
    rw [hpow]
    exact hfin.congr fun z => (sgn_step φ ℓ a y z).symm

end Unpack

end RestrictedAPInverse.Mil26F
