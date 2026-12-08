module

public import RestrictedAPInverse.Mil26F.RandomProduct
public import RestrictedAPInverse.Mil26F.Halving
public import RestrictedAPInverse.Multilinear.Basic
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# [Mil26] Phase 1, Step 1.2: the random pair and the greedy iteration

Steps of `phase1step2prop` (arXiv:2609.33733v2/multihom2.tex L1281-L1296):

* the random pair claim (L1281-L1293): `claim_random_pair`;
* the iteration (L1295-L1296): `iteration`.

**Random model (a deviation from the source).** The source takes `P = W_1 × ⋯ × W_k` with `W_i ≤ G_i` a uniformly
random `r`-dimensional subspace, which needs `dim G_i ≥ r` (not discussed). Here `W_i = span(e_{i,1}, …, e_{i,r})` for
`e_{i,j} ∈ G_i` uniform and independent, so `dim W_i ≤ r` and the model also covers `dim G_i < r`. The random projection
`π : H → F_p^s` is uniform over all additive maps (additive maps between `F_p`-vector spaces are `F_p`-linear). A "random
choice" is, as in `RandomProduct`, a count over the finite set `RPair p G H r s = (∏_i G_i^r) × Hom(H, F_p^s)`.

The bound `ℙ(x ∈ P) ≤ ∏_i (p^r - 1)/|G_i| ≤ p^{kr}/|G_{[k]}|` for `x` with all `x_i ≠ 0` is a union bound over the non-zero
coefficient vectors `λ ∈ F_p^r ∖ {0}` with `∑_j λ_j e_{i,j} = x_i` (`card_mem_span_mul`); `ℙ(π(v) = 0) = p^{-s}` for
`v ≠ 0` (`card_proj_zero`). The two probabilities `≥ 3/4` combine to `≥ 9/16 ≥ 1/2`.

The conclusion of `claim_random_pair` is stated as `|Ω| ≤ 2 |{ω : ω kills ψ}|`, the hypothesis of `halving_cover`
(`Mil26F/Halving.lean`), which gives `iteration` with `ℓ ≤ ⌊log₂ |J|⌋ + 1` (the printed `log₂ m` is off by one).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Proj

variable {p : ℕ} [Fact p.Prime] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H] {s : ℕ}

/-- The finite set of additive maps `H → F_p^s` (a `Fintype` structure, since both sides are finite). -/
instance instFintypeAddHomProj : Fintype (H →+ (Fin s → ZMod p)) :=
  @Fintype.ofFinite _ (DFunLike.finite _)

/-- Evaluation of a projection at a point, as an additive map. -/
def projEvalAt (v : H) : (H →+ (Fin s → ZMod p)) →+ (Fin s → ZMod p) where
  toFun π := π v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For `v ≠ 0` every value in `F_p^s` is attained by a projection at `v`. -/
lemma projEvalAt_surjective {v : H} (hv : v ≠ 0) :
    Function.Surjective (projEvalAt (p := p) (s := s) v) := by
  intro w
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hv
  refine ⟨
    { toFun := fun h => f h • w
      map_zero' := by simp
      map_add' := by intro a b; simp [add_smul] }, ?_⟩
  simp [projEvalAt, hf]

open Classical in
/-- `ℙ(π v = 0) = p^{-s}` for `v ≠ 0`, as a count. -/
lemma card_proj_zero {v : H} (hv : v ≠ 0) :
    (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => π v = 0).card * p ^ s =
      Fintype.card (H →+ (Fin s → ZMod p)) := by
  have := card_fiber_mul_card (projEvalAt (p := p) (s := s) v) (projEvalAt_surjective hv) 0
  have h2 : Fintype.card (Fin s → ZMod p) = p ^ s := by simp [ZMod.card]
  rw [h2] at this
  convert this using 3
  congr 1

open Classical in
/-- Union bound over a set `T` of nonzero values. -/
lemma card_proj_union_mul (T : Finset H) (hT : ∀ v ∈ T, v ≠ 0) :
    (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => ∃ v ∈ T, π v = 0).card * p ^ s ≤
      T.card * Fintype.card (H →+ (Fin s → ZMod p)) := by
  have hsub : (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => ∃ v ∈ T, π v = 0) ⊆
      T.biUnion fun v => Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => π v = 0 := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨v, hv, h⟩ := hπ
    exact Finset.mem_biUnion.2 ⟨v, hv, by simpa using h⟩
  calc _ ≤ (T.biUnion fun v => Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => π v = 0).card * p ^ s :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ v ∈ T, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => π v = 0).card) * p ^ s :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ v ∈ T, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => π v = 0).card * p ^ s := by
        rw [Finset.sum_mul]
    _ = ∑ v ∈ T, Fintype.card (H →+ (Fin s → ZMod p)) :=
        Finset.sum_congr rfl fun v hv => card_proj_zero (hT v hv)
    _ = _ := by simp

end Proj

section Coord

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] {r : ℕ}

/-- The linear combination `e ↦ ∑_j l_j e_j` with fixed coefficients, as an additive map. -/
def spanLinHom (l : Fin r → ZMod p) : (Fin r → V) →+ V where
  toFun e := ∑ j, l j • e j
  map_zero' := by simp
  map_add' a b := by simp [smul_add, Finset.sum_add_distrib]

/-- For a nonzero coefficient vector, `spanLinHom l` is surjective. -/
lemma spanLinHom_surjective (l : Fin r → ZMod p) (hl : l ≠ 0) :
    Function.Surjective (spanLinHom (V := V) l) := by
  intro x
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hl
  refine ⟨Pi.single j ((l j)⁻¹ • x), ?_⟩
  simp only [spanLinHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
  simp only [Pi.single_eq_same]
  rw [smul_inv_smul₀ (by simpa using hj)]

open Classical in
/-- Per-coordinate count: a nonzero `g` lies in the span of `e_1, …, e_r` for at most `(p^r - 1) |V|^{r-1}` choices of
`e` (stated multiplied by `|V|`). -/
lemma card_mem_span_mul {g : V} (hg : g ≠ 0) :
    (Finset.univ.filter fun e : Fin r → V => g ∈ Submodule.span (ZMod p) (Set.range e)).card * Fintype.card V ≤
      (p ^ r - 1) * Fintype.card V ^ r := by
  have hsub : (Finset.univ.filter fun e : Fin r → V => g ∈ Submodule.span (ZMod p) (Set.range e)) ⊆
      (nz p r).biUnion fun l => Finset.univ.filter fun e : Fin r → V => ∑ j, l j • e j = g := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 he
    refine Finset.mem_biUnion.2 ⟨l, ?_, by simpa using hl⟩
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro rfl
    simp at hl
    exact hg hl.symm
  calc _ ≤ ((nz p r).biUnion fun l => Finset.univ.filter fun e : Fin r → V => ∑ j, l j • e j = g).card *
          Fintype.card V := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ l ∈ nz p r, (Finset.univ.filter fun e : Fin r → V => ∑ j, l j • e j = g).card) * Fintype.card V :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ l ∈ nz p r, (Finset.univ.filter fun e : Fin r → V => ∑ j, l j • e j = g).card * Fintype.card V := by
        rw [Finset.sum_mul]
    _ = ∑ l ∈ nz p r, Fintype.card V ^ r := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl0 : l ≠ 0 := by simpa [nz] using hl
        have := card_fiber_mul_card (spanLinHom (V := V) l) (spanLinHom_surjective l hl0) g
        have h2 : Fintype.card (Fin r → V) = Fintype.card V ^ r := by simp
        rw [h2] at this
        convert this using 3
        congr 1
    _ = _ := by rw [Finset.sum_const, card_nz]; simp

open Classical in
/-- The span of `r` vectors has at most `p^r` elements. -/
lemma card_span_le (e : Fin r → V) :
    (Finset.univ.filter fun g : V => g ∈ Submodule.span (ZMod p) (Set.range e)).card ≤ p ^ r := by
  have hsub : (Finset.univ.filter fun g : V => g ∈ Submodule.span (ZMod p) (Set.range e)) ⊆
      Finset.univ.image fun l : Fin r → ZMod p => ∑ j, l j • e j := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hg
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ Fintype.card (Fin r → ZMod p) := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r → ZMod p)))
          (f := fun l : Fin r → ZMod p => ∑ j, l j • e j)
    _ = p ^ r := by simp [ZMod.card]

end Coord

section Prod

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- The product `P(e) = ∏_i span(e_{i,1}, …, e_{i,r})` of the spans of `r` vectors in each coordinate (the random
product of subspaces of dimension at most `r`; a deviation from the source). -/
def InProd (e : ∀ i, Fin r → G i) (x : ∀ i, G i) : Prop :=
  ∀ i, x i ∈ Submodule.span (ZMod p) (Set.range (e i))

open Classical in
/-- `ℙ(x ∈ P) ≤ ∏_i (p^r - 1)/|G_i|` for `x` with all `x_i ≠ 0`, as a count (multiplied by `|G_{[k]}|`). -/
lemma card_inProd_mul (x : ∀ i, G i) (hx : ∀ i, x i ≠ 0) :
    (Finset.univ.filter fun e : ∀ i, Fin r → G i => InProd (p := p) e x).card * Fintype.card (∀ i, G i) ≤
      (p ^ r - 1) ^ Fintype.card ι * Fintype.card (∀ i, Fin r → G i) := by
  have heq : (Finset.univ.filter fun e : ∀ i, Fin r → G i => InProd (p := p) e x) =
      Fintype.piFinset fun i => Finset.univ.filter fun e : Fin r → G i =>
        x i ∈ Submodule.span (ZMod p) (Set.range e) := by
    ext e
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp [InProd]
  rw [heq, Fintype.card_piFinset, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  calc _ ≤ ∏ i : ι, ((p ^ r - 1) * Fintype.card (G i) ^ r) :=
        Finset.prod_le_prod fun i _ => card_mem_span_mul (hx i)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        simp

open Classical in
/-- Union bound over a set `T` of points with all coordinates nonzero. -/
lemma card_exists_inProd_mul (T : Finset (∀ i, G i)) (hT : ∀ x ∈ T, ∀ i, x i ≠ 0) :
    (Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x).card *
        Fintype.card (∀ i, G i) ≤
      T.card * ((p ^ r - 1) ^ Fintype.card ι * Fintype.card (∀ i, Fin r → G i)) := by
  have hsub : (Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x) ⊆
      T.biUnion fun x => Finset.univ.filter fun e : ∀ i, Fin r → G i => InProd (p := p) e x := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨x, hx, h⟩ := he
    exact Finset.mem_biUnion.2 ⟨x, hx, by simpa using h⟩
  calc _ ≤ (T.biUnion fun x => Finset.univ.filter fun e : ∀ i, Fin r → G i => InProd (p := p) e x).card *
          Fintype.card (∀ i, G i) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ x ∈ T, (Finset.univ.filter fun e : ∀ i, Fin r → G i => InProd (p := p) e x).card) *
          Fintype.card (∀ i, G i) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ x ∈ T, (Finset.univ.filter fun e : ∀ i, Fin r → G i => InProd (p := p) e x).card *
          Fintype.card (∀ i, G i) := by rw [Finset.sum_mul]
    _ ≤ ∑ x ∈ T, (p ^ r - 1) ^ Fintype.card ι * Fintype.card (∀ i, Fin r → G i) :=
        Finset.sum_le_sum fun x hx => card_inProd_mul x (hT x hx)
    _ = _ := by simp

open Classical in
/-- `P ∖ 𝖹` has at most `p^{kr}` points. -/
lemma card_nonzeroProd_le (e : ∀ i, Fin r → G i) :
    (Finset.univ.filter fun x : ∀ i, G i => InProd (p := p) e x ∧ ∀ i, x i ≠ 0).card ≤
      (p ^ r) ^ Fintype.card ι := by
  have hsub : (Finset.univ.filter fun x : ∀ i, G i => InProd (p := p) e x ∧ ∀ i, x i ≠ 0) ⊆
      Fintype.piFinset fun i => Finset.univ.filter fun g : G i =>
        g ∈ Submodule.span (ZMod p) (Set.range (e i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx.1
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = ∏ i, (Finset.univ.filter fun g : G i => g ∈ Submodule.span (ZMod p) (Set.range (e i))).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _i : ι, p ^ r := Finset.prod_le_prod fun i _ => card_span_le (e i)
    _ = _ := by simp

end Prod

section Claim

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
  {r s : ℕ}

/-- The random pair `(P, π)` of [Mil26] L1281-L1283: `e_{i,1..r} ∈ G_i` (so that `P = ∏_i span(e_i)`) and a linear
projection `π : H → F_p^s` (an additive map, which is `F_p`-linear). -/
abbrev RPair (p : ℕ) [Fact p.Prime] {ι : Type} (G : ι → Type) (H : Type) [AddCommGroup H] [Module (ZMod p) H]
    (r s : ℕ) : Type :=
  (∀ i, Fin r → G i) × (H →+ (Fin s → ZMod p))

/-- The pair `(P, π)` kills `ψ`: `Z(π ∘ ψ) ∩ P ⊆ 𝖹`, i.e. every `x ∈ P` with `π (ψ x) = 0` has some `x_i = 0`. -/
def PairKills (ψ : (∀ i, G i) → H) (ω : RPair p G H r s) : Prop :=
  ∀ x : ∀ i, G i, InProd (p := p) ω.1 x → ω.2 (ψ x) = 0 → ∃ i, x i = 0

open Classical in
/-- For a fixed `e` with `Z(ψ) ∩ P(e) ⊆ 𝖹`, at least `3/4` of the projections `π` kill `ψ` (given `s ≥ kr + 2`). -/
lemma kill_count_fixed (hs : Fintype.card ι * r + 2 ≤ s) (ψ : (∀ i, G i) → H) (e : ∀ i, Fin r → G i)
    (he : ∀ x : ∀ i, G i, InProd (p := p) e x → ψ x = 0 → ∃ i, x i = 0) :
    3 * Fintype.card (H →+ (Fin s → ZMod p)) ≤
      4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
        PairKills ψ ((e, π) : RPair p G H r s)).card := by
  set Q : Finset (∀ i, G i) := Finset.univ.filter fun x => InProd (p := p) e x ∧ ∀ i, x i ≠ 0 with hQ
  set V : Finset H := Q.image ψ with hV
  have hV0 : ∀ v ∈ V, v ≠ 0 := by
    intro v hv hv0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := he x hx.1 hv0
    exact hx.2 i hi
  have hQcard : Q.card ≤ (p ^ r) ^ Fintype.card ι := card_nonzeroProd_le (p := p) e
  have hbad := card_proj_union_mul (p := p) (s := s) V hV0
  set Bad := Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => ∃ v ∈ V, π v = 0 with hBad
  set Pc := Fintype.card (H →+ (Fin s → ZMod p)) with hPc
  have hVcard : V.card ≤ (p ^ r) ^ Fintype.card ι := le_trans Finset.card_image_le hQcard
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpow : 4 * (p ^ r) ^ Fintype.card ι ≤ p ^ s := by
    have h1 : 4 ≤ p ^ 2 := by
      have := (Fact.out : p.Prime).two_le
      nlinarith
    have e1 : (p ^ r) ^ Fintype.card ι = p ^ (r * Fintype.card ι) := (pow_mul p r _).symm
    have hs' : r * Fintype.card ι + 2 ≤ s := by rw [mul_comm]; exact hs
    calc 4 * (p ^ r) ^ Fintype.card ι = 4 * p ^ (r * Fintype.card ι) := by rw [e1]
      _ ≤ p ^ 2 * p ^ (r * Fintype.card ι) := Nat.mul_le_mul_right _ h1
      _ = p ^ (r * Fintype.card ι + 2) := by ring
      _ ≤ p ^ s := Nat.pow_le_pow_right hp0 hs'
  have hmain : 4 * Bad.card ≤ Pc := by
    have h1 : Bad.card * p ^ s ≤ (p ^ r) ^ Fintype.card ι * Pc :=
      le_trans hbad (Nat.mul_le_mul_right _ hVcard)
    have hpos : 0 < (p ^ r) ^ Fintype.card ι := by positivity
    have h2 : (4 * Bad.card) * (p ^ r) ^ Fintype.card ι ≤ Pc * (p ^ r) ^ Fintype.card ι := by
      calc (4 * Bad.card) * (p ^ r) ^ Fintype.card ι = Bad.card * (4 * (p ^ r) ^ Fintype.card ι) := by ring
        _ ≤ Bad.card * p ^ s := Nat.mul_le_mul_left _ hpow
        _ ≤ _ := by linarith
    exact Nat.le_of_mul_le_mul_right h2 hpos
  have hsub : (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => ¬ ∃ v ∈ V, π v = 0) ⊆
      Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => PairKills ψ ((e, π) : RPair p G H r s) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro x hx hx0
    by_contra hcon
    push Not at hcon
    exact hπ ⟨ψ x, Finset.mem_image.2 ⟨x, by
      simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx, hcon⟩, rfl⟩, hx0⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (H →+ (Fin s → ZMod p))))
    (fun π : H →+ (Fin s → ZMod p) => ∃ v ∈ V, π v = 0)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hsum
  have : Bad.card + (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) => ¬ ∃ v ∈ V, π v = 0).card = Pc := hsum
  omega

open Classical in
/-- Counting over a product of finite types, fibre by fibre. -/
lemma card_pair_filter {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) :
    (Finset.univ.filter fun ω : A × B => P ω).card =
      ∑ a : A, (Finset.univ.filter fun b : B => P (a, b)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

open Classical in
/-- **The random pair claim of `phase1step2prop`** ([Mil26] L1281-L1293), the counting form: let `η ≤ (1/4) p^{-kr}`,
`s ≥ kr + 2` and `|Z(ψ)| ≤ η |G_{[k]}|`. Among all pairs `(e, π)` (with `e = (e_{i,j}) ∈ ∏ G_i^r`, `P = ∏ span(e_i)`,
and `π : H → F_p^s` linear) at least half satisfy `Z(π ∘ ψ) ∩ P ⊆ 𝖹`. (`ψ` is an arbitrary map: its multilinearity is
not used.) -/
theorem claim_random_pair (r s : ℕ) (η : ℝ) (hη : η ≤ 1 / 4 * ((p : ℝ) ^ (Fintype.card ι * r))⁻¹)
    (hs : Fintype.card ι * r + 2 ≤ s) (ψ : (∀ i, G i) → H)
    (hZ : ((Finset.univ.filter fun x => ψ x = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i)) :
    Fintype.card (RPair p G H r s) ≤
      2 * (Finset.univ.filter fun ω : RPair p G H r s => PairKills ψ ω).card := by
  set k := Fintype.card ι with hk
  set T : Finset (∀ i, G i) := Finset.univ.filter fun x => ψ x = 0 ∧ ∀ i, x i ≠ 0 with hT
  have hTcard : T.card ≤ (Finset.univ.filter fun x => ψ x = 0).card :=
    Finset.card_le_card fun x hx => by
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
  have hGpos : 0 < Fintype.card (∀ i, G i) := Fintype.card_pos
  have hΩpos : 0 < Fintype.card (∀ i, Fin r → G i) := Fintype.card_pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp0R : (0 : ℝ) < p := by exact_mod_cast hp0
  have hGposR : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast hGpos
  have hηnn : 0 ≤ η := by
    have : (0 : ℝ) ≤ η * Fintype.card (∀ i, G i) := le_trans (Nat.cast_nonneg _) hZ
    by_contra hneg
    push Not at hneg
    nlinarith
  have hPpos : (0 : ℝ) < (p : ℝ) ^ (k * r) := by positivity
  have hηP : η * (p : ℝ) ^ (k * r) ≤ 1 / 4 := by
    calc η * (p : ℝ) ^ (k * r) ≤ 1 / 4 * ((p : ℝ) ^ (k * r))⁻¹ * (p : ℝ) ^ (k * r) :=
          mul_le_mul_of_nonneg_right hη hPpos.le
      _ = 1 / 4 := by field_simp
  -- step 1: most `e` have `Z(ψ) ∩ P(e) ⊆ 𝖹`
  have h1 : 4 * (Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x).card ≤
      Fintype.card (∀ i, Fin r → G i) := by
    have hm := card_exists_inProd_mul (p := p) (r := r) T
      (fun x hx i => by
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2 i)
    have hNat : (p ^ r - 1) ^ k ≤ p ^ (k * r) := by
      calc (p ^ r - 1) ^ k ≤ (p ^ r) ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = p ^ (k * r) := by rw [← pow_mul, mul_comm]
    have hNatR : (((p ^ r - 1) ^ k : ℕ) : ℝ) ≤ (p : ℝ) ^ (k * r) := by exact_mod_cast hNat
    have hmR : ((Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x).card : ℝ) *
        Fintype.card (∀ i, G i) ≤
          (T.card : ℝ) * ((((p ^ r - 1) ^ k : ℕ) : ℝ) * Fintype.card (∀ i, Fin r → G i)) := by
      exact_mod_cast hm
    have hTR : (T.card : ℝ) ≤ η * Fintype.card (∀ i, G i) :=
      le_trans (by exact_mod_cast hTcard) hZ
    have hΩR : (0 : ℝ) < (Fintype.card (∀ i, Fin r → G i) : ℝ) := Nat.cast_pos.2 hΩpos
    have h2 : (T.card : ℝ) * ((((p ^ r - 1) ^ k : ℕ) : ℝ) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) ≤
        (η * Fintype.card (∀ i, G i)) * ((p : ℝ) ^ (k * r) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) :=
      mul_le_mul hTR (mul_le_mul_of_nonneg_right hNatR hΩR.le) (by positivity) (by positivity)
    have h3 : (η * Fintype.card (∀ i, G i)) * ((p : ℝ) ^ (k * r) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) ≤
        (1 / 4) * Fintype.card (∀ i, G i) * (Fintype.card (∀ i, Fin r → G i) : ℝ) := by
      have : (η * (p : ℝ) ^ (k * r)) * (Fintype.card (∀ i, G i) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) ≤
          1 / 4 * (Fintype.card (∀ i, G i) * (Fintype.card (∀ i, Fin r → G i) : ℝ)) :=
        mul_le_mul_of_nonneg_right hηP (by positivity)
      linarith
    have h4 : (4 * ((Finset.univ.filter fun e : ∀ i, Fin r → G i =>
          ∃ x ∈ T, InProd (p := p) e x).card : ℝ)) * Fintype.card (∀ i, G i) ≤
        (Fintype.card (∀ i, Fin r → G i) : ℝ) * Fintype.card (∀ i, G i) := by linarith
    have h5 := le_of_mul_le_mul_right h4 hGposR
    exact_mod_cast h5
  -- step 2: fixed good `e`
  have h2 : ∀ e : ∀ i, Fin r → G i, (¬ ∃ x ∈ T, InProd (p := p) e x) →
      3 * Fintype.card (H →+ (Fin s → ZMod p)) ≤
        4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
          PairKills ψ ((e, π) : RPair p G H r s)).card := by
    intro e he
    refine kill_count_fixed hs ψ e fun x hx hx0 => ?_
    by_contra hcon
    push Not at hcon
    exact he ⟨x, by simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx0, hcon⟩, hx⟩
  -- step 3: sum over `e`
  rw [card_pair_filter]
  set Pc := Fintype.card (H →+ (Fin s → ZMod p)) with hPc
  set Good := Finset.univ.filter fun e : ∀ i, Fin r → G i => ¬ ∃ x ∈ T, InProd (p := p) e x with hGood
  have hGsum : (Finset.univ.filter fun e : ∀ i, Fin r → G i => ∃ x ∈ T, InProd (p := p) e x).card + Good.card =
      Fintype.card (∀ i, Fin r → G i) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hG4 : 3 * Fintype.card (∀ i, Fin r → G i) ≤ 4 * Good.card := by omega
  have hlow : Good.card * (3 * Pc) ≤
      4 * ∑ e : ∀ i, Fin r → G i, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
        PairKills ψ ((e, π) : RPair p G H r s)).card := by
    calc Good.card * (3 * Pc) = ∑ _e ∈ Good, 3 * Pc := by simp
      _ ≤ ∑ e ∈ Good, 4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
            PairKills ψ ((e, π) : RPair p G H r s)).card :=
          Finset.sum_le_sum fun e he => h2 e (by simpa [hGood] using he)
      _ ≤ ∑ e : ∀ i, Fin r → G i, 4 * (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
            PairKills ψ ((e, π) : RPair p G H r s)).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by rw [Finset.mul_sum]
  rw [Fintype.card_prod]
  set S := ∑ e : ∀ i, Fin r → G i, (Finset.univ.filter fun π : H →+ (Fin s → ZMod p) =>
        PairKills ψ ((e, π) : RPair p G H r s)).card
  nlinarith [Nat.zero_le S, Nat.zero_le Pc, Nat.zero_le Good.card]

open Classical in
/-- **`Mil26.phase1step2prop#iteration`** ([Mil26] L1295-L1296): if `|Z(ψ_j)| ≤ η |G_{[k]}|` for every `j ∈ J`
(with `η ≤ (1/4) p^{-kr}`, `s ≥ kr + 2`), there are pairs `(P_i, π_i)_{i < ℓ}` with `ℓ ≤ ⌊log₂ |J|⌋ + 1` such that
every `j ∈ J` is killed by some pair. (The count `⌊log₂ |J|⌋ + 1` is the sharp form of the printed `log₂ m`.) -/
theorem iteration (r s : ℕ) (η : ℝ) (hη : η ≤ 1 / 4 * ((p : ℝ) ^ (Fintype.card ι * r))⁻¹)
    (hs : Fintype.card ι * r + 2 ≤ s) {J : Type} (ψ : J → (∀ i, G i) → H) (Js : Finset J)
    (hJ : ∀ j ∈ Js, ((Finset.univ.filter fun x => ψ j x = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i)) :
    ∃ ℓ : ℕ, ℓ ≤ Nat.log 2 Js.card + 1 ∧ ∃ ω : Fin ℓ → RPair p G H r s,
      ∀ j ∈ Js, ∃ a : Fin ℓ, PairKills (ψ j) (ω a) := by
  have : Nonempty (RPair p G H r s) := ⟨((fun _ _ => 0, 0) : RPair p G H r s)⟩
  obtain ⟨L, hL, hcov⟩ := halving_cover (Ω := RPair p G H r s) (fun ω j => PairKills (ψ j) ω) Js
    (fun j hj => claim_random_pair r s η hη hs (ψ j) (hJ j hj))
  refine ⟨L.length, hL, fun a => L.get a, fun j hj => ?_⟩
  obtain ⟨ω, hω, hk⟩ := hcov j hj
  obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hω
  exact ⟨a, hk⟩

end Claim

end RestrictedAPInverse.Mil26F
