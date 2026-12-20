module

public import RestrictedKAP.PIT.RanHigh4
public import RestrictedKAP.PIT.RAssertionBridge

/-!
# The crossing lemma at arity four

Target: [PIT26, §4.1, L653-L683] (`CommonFactors.crossing_lemma`, `sorry` there) for `d = 4`:
`crossing_four` below (no `sorry`), from `Ran_2` (`Raw.combined_two`).

## Statement

`α` is a 4-linear form, `I = {i₁, i₂}`, `J = Iᶜ = {j₁, j₂}`.  If `α` has flattening rank `≤ u`
on `I | J` and is a sum of `≤ u` products on other cuts, then `α` is in the ideal of `O(u)`
unary forms (the only nonempty strict subsets of `I`, `J` are singletons).  Equivalently
(`ideal_of_box`): `α` vanishes on a box `Y₁ × Y₂ × Y₃ × Y₄` of total codimension `O(u)`.

## Proof (pen and paper; this is what is formalized)

Write `α = ∑_{k < u'} A_k(x_I) B_k(x_J)` and `α = ∑_{j < w'} β_j γ_j` (the products on the other
cuts `S_j | S_jᶜ`).  Every `S_j` is of one of four kinds:

* (A), (B) `S_j` contains exactly one of `i₁, i₂`.  Then for every fixed point `y` of the
  `J`-slots, `β_j γ_j (·, y)` is a product `f(x_{i₁}) g(x_{i₂})`: rank one on `I`.
* (C) `I ⊆ S_j`.  As `S_j ≠ I`, `S_jᶜ` is a singleton of `J`: `γ_j` is unary in a `J`-slot.
* (D) `S_j ∩ I = ∅`.  As `S_j ≠ J`, `S_j` is a singleton of `J`: `β_j` is unary in a `J`-slot.

Let `Y₃ ≤ G_{j₁}`, `Y₄' ≤ G_{j₂}` be the common kernels of the unary forms of the kinds (C), (D)
(codimension `≤ 2w'` each, counting crudely).  For `y₃ ∈ Y₃`, `y₄ ∈ Y₄'` the products of the
kinds (C), (D) vanish, so `α(·, y₃, y₄)` has partition rank `≤ w'` as a bilinear form on `I`.

*Pencil.*  `Λ = 𝔽_p^{u'}`, `T_λ = ∑_k λ_k A_k` (bilinear forms on `I`).
*Random subspace.*  For `y₄` uniform in `Y₄'` let
`K(y₄) = { (B_k(y₃, y₄))_k : y₃ ∈ Y₃ } ≤ Λ`, a subspace because `B_k` is linear in `y₃`.
For `λ = (B_k(y₃, y₄))_k ∈ K(y₄)`, `T_λ = α(·, y₃, y₄)` has partition rank `≤ w'`.
`Ran_2` gives a fixed list of `m ≤ C(1 + w')` unary forms on the slots of `I`, cutting out a box
`Y₁ × Y₂`, with `Pr_{y₄ ∈ Y₄'} [ T(K(y₄)) ⊆ ideal ] ≥ p^{-C(1 + u')}` (`dim Λ = u'`).

*The event is a subspace.*  Let
`Y₄ = { y₄ ∈ Y₄' : α(x₁, x₂, y₃, y₄) = 0 for all x₁ ∈ Y₁, x₂ ∈ Y₂, y₃ ∈ Y₃ }`.
This is a subspace of `Y₄'` (linearity of `α` in the slot `j₂`), and it contains the event (a
form in the ideal of the list vanishes on `Y₁ × Y₂`).  So `|Y₄| / |Y₄'| ≥ p^{-C(1+u')}`, i.e.
`codim(Y₄ ≤ Y₄') ≤ C(1 + u')`.  By construction `α` vanishes on `Y₁ × Y₂ × Y₃ × Y₄`, of
codimensions `≤ m, m, 2w', 2w' + C(1 + u')`.  ∎

Compared with the sketch in `RanHigh4.lean` this uses neither Chen–Ye nor `DetMax`: at `d = 4`
the event "the random subspace is captured" is itself a subspace of the slot `j₂`, of density
`≥ p^{-O(1+u)}`, hence of codimension `O(1 + u)`.

## Status of `Ran_4` (read this)

Proved here (no `sorry`, axioms `propext, Classical.choice, Quot.sound`):

* `crossing_four` / `crossing_four_of_ran`: obstacle (A) of `RanHigh4.lean` at `d = 4`, i.e. the
  statement of `CommonFactors.crossing_lemma` for `d = 4`, for every prime `p ≥ 3`;
* `crossing_four_box`: the same in the dual language (vanishing on a box, every side of
  codimension `≤ C (1 + u + w)`, with separate parameters `u` for the flattening rank and `w`
  for the number of products on other cuts), the form in which a stage argument would use it;
* `ideal_of_box` (any arity): a form vanishing on a box is in the ideal of `∑ codim` unaries;
* `exists_uniform_image`: the random subspace `f a`, `a` uniform in a finite type.

**Not proved: `Ran_4`.**  The halving at arity four (`Cross.MeanStmtFour p` in `RanCrossEight.lean`, i.e.
`∃ L₀ C₀ N, 0 < C₀ ∧ N ≤ C₀ ∧ Raw.RawHalvingMean p 4 L₀ C₀ N`) is open, on paper and in Lean;
no counterexample was found.  `RanCrossEight.lean` proves
`MeanStmtFour p ⟹ Combined p 4 ⟹ RanUpTo p 4 ⟹` Theorem 1.1 for `s ≤ 7` and Theorem 1.2 for
`k ≤ 8`.  What is missing is obstacle (B): the syzygies of a strong old list.

## Obstacle (B) at `d = 4`: what was checked on paper (not formalized)

Notation: a strong list on a box `Y` has binary label spaces `𝒬^{st}` (six pairs; slope `L`:
every `t`-dimensional subspace has an element of matrix rank `> L t` on `Y`) and ternary label
spaces `𝒯^{stu}` (four triples; slope `L` for the relative slice rank on the triple modulo
`∑_{pairs ⊂ triple} 𝒬^{pair} ⊗ X^*`).  A syzygy on a box `Y' ≤ Y` of codimension `c` with error
`w` is `∑_{st} Φτ^{st} + ∑_v Φτ^{v^c} = E` on `Y'`, `τ^{st} ∈ 𝒬^{st} ⊗ W_{uv}`,
`τ^{v^c} ∈ 𝒯^{v^c} ⊗ X_v^*`, `pr E ≤ w`.  There are Koszul syzygies
`Q(x_s,x_t) Q'(x_u,x_v) - Q'(x_u,x_v) Q(x_s,x_t)`, so the right statement (Theorem 1.4 of [PIT26]
at this level) is

  (B2)  `τ^{st} ∈ 𝒬^{st} ⊗ 𝒬^{uv} + (tuple rank ≤ C₂ (w + c/L))`, `C₂` independent of `L`,
  (B3)  `rk τ^{v^c} ≤ C₃ (w + c/L)`,

where the tuple rank of `τ ∈ 𝒬^{st} ⊗ W_{uv}` is its partition rank as a 3-tensor on
(label, `x_u`, `x_v`).

1. *(B3) follows from (B2)* (checked).  Restrict each slot `v` to the kernel of the unary
   coefficients of `τ^{v^c}` (total codimension `λ = ∑ λ_v`, `λ_v = rk τ^{v^c}`); the ternary
   terms vanish and (B2) on the smaller box, lifted back, gives tuple rank
   `κ ≤ C₂ (w + (c + λ)/L) + λ` for every `τ^{st}`.  Now write `τ^{234} = ∑_{i ≤ λ₁} Q_i ⊗ ℓ_i`
   and fix `x₁` with `ℓ(x₁) = γ` (outside the `≤ w` slot-1 unaries of `E`).  As 3-forms in
   `x₂,x₃,x₄`: the other ternary terms are `λ₂ + λ₃ + λ₄` slices, the terms of `𝒬^{st}`,
   `s,t ≠ 1`, are in the lower ideal of the triple, `E(x₁,·)` is `≤ w` slices, and by (B2) the
   terms of `𝒬^{1t}` are in the lower ideal (`Q^{1t}(x₁,x_t) Q^{uv}(x_u,x_v)`) plus `3κ` slices.
   So every combination of the `Q_i` has relative rank `≤ c + w + λ + 3κ` on `Y`, and the slope
   gives `L (λ₁ - w) ≤ c + w + λ + 3κ`; summing over the four slots, `λ = O(w + c/L)`.
2. *Special cases of (B2)* (checked).  If only the two pairs of one cut occur, (B2) is linear
   algebra (`∑_k a_k ⊗ b_k = 0` with `n` terms forces `dim span a + dim span b ≤ n`, and at most
   `c/L` label directions die on `Y'`).  If no pair meets a slot `v` (e.g. only `𝒬^{12}`,
   `𝒬^{13}`, `𝒬^{23}`), fixing `x_v` gives a syzygy at arity three, Lemma Z (`RanThree.lean`)
   bounds the rank of every `x_v`-slice of `τ^{st}` by `3(c+w)/(L-2)` (for `x_v` in the kernel
   of the `≤ w` slot-`v` unaries of `E`), and `matrix_space_vanishes_on_restrictions` turns this
   into tuple rank `O(w + c/L)`.
3. *What is open in (B2).*  With all six pairs present, every slot is met by three of them;
   after fixing `x_v` the terms of the pairs meeting `v` are slices
   `Q^{sv}_k(x_s, x_v) P_k(x_t,x_u)` in *unboundedly many* unary directions, and Lemma Z then only
   gives tuple rank `O((N + c + w)/L)` with `N` the total label rank of the syzygy (reduced
   modulo Koszul terms).  A bootstrap (restrict to the box produced by the matrix-space lemma,
   repeat) loses `O(N/L)` lifted products at each round and does not close: a bound independent
   of `N` is exactly the quantitative freeness of Theorem 1.4.

With (B2), (B3) and `crossing_four_box`, the stages over packings of [PIT26, §4.3] at `d = 4`
(blocks: singletons and the pairs of a balanced cut) are the analogue of the stages of
`RanThree.lean`; they were not carried out.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.RanSteps.Cross
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedKAP.PIT.CFProofs
  RestrictedAPInverse RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Three

/-! ### Vanishing on a box and unary ideals (any arity) -/

section Box

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- **A form vanishing on a box lies in the ideal of the unary forms cutting the box**, with as
many unary forms as the total codimension of the box. -/
theorem ideal_of_box {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α)
    (Y : ∀ i, Submodule (ZMod p) (G i)) (hv : ∀ x, (∀ i, x i ∈ Y i) → α x = 0) :
    ∃ (m : ℕ) (J : Fin m → Finset (Fin d)) (φ : Fin m → (∀ i, G i) → ZMod p),
      m = ∑ i, cdim ⊤ (Y i) ∧ (∀ j, ∃ i, J j = {i}) ∧ (∀ j, IsFormOn p (J j) (φ j)) ∧
      InIdealOf p J φ α := by
  classical
  choose n ℓ hn hℓ using fun i => exists_cutmap (⊤ : Submodule (ZMod p) (G i)) (Y i)
  obtain ⟨g, hg, hsum⟩ := decomp (I := Finset.univ) ℓ Finset.univ (Finset.Subset.refl _) α hα
    (fun x hx => hv x (fun i => hℓ i (x i) trivial (hx i (Finset.mem_univ i))))
  let θ : Type := Σ i, Fin (n i)
  let e : θ ≃ Fin (Fintype.card θ) := Fintype.equivFin θ
  refine ⟨Fintype.card θ, fun j => {(e.symm j).1},
    fun j x => ℓ (e.symm j).1 (x (e.symm j).1) (e.symm j).2, ?_, fun j => ⟨_, rfl⟩, fun j => ?_,
    fun j => g (e.symm j).1 (e.symm j).2, fun j => ?_, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    simp [hn]
  · exact isFormOn_slot (e.symm j).1 ((LinearMap.proj (e.symm j).2) ∘ₗ ℓ (e.symm j).1)
  · have := hg (e.symm j).1 (Finset.mem_univ _) (e.symm j).2
    rwa [← Finset.compl_eq_univ_sdiff] at this
  · rw [hsum x, Equiv.sum_comp e.symm (fun q : θ => ℓ q.1 (x q.1) q.2 * g q.1 q.2 x),
      Finset.sum_sigma']
    rfl

/-- The kernel of a map to `κ → F` has codimension `≤ |κ|`. -/
theorem cdim_top_ker_le {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {κ : Type*} [Fintype κ] (f : E →ₗ[F] (κ → F)) :
    cdim ⊤ (LinearMap.ker f) ≤ Fintype.card κ := by
  have h1 := cdim_add (⊤ : Submodule F E) (LinearMap.ker f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 : finrank F (LinearMap.range f) ≤ Fintype.card κ := by
    have := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  rw [inf_top_eq] at h1
  rw [finrank_top] at h1
  omega

end Box

/-! ### Bilinear forms on a pair of slots -/

section Two

variable {p : ℕ} [Fact p.Prime] {G : Fin 2 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A bilinear form in the ideal of a list of proper (hence unary) factors vanishes on the box
cut out by the factors. -/
theorem vanish_of_ideal {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) {f : (∀ i, G i) → ZMod p} (h : InIdealOf p J φ f) (z : ∀ i, G i)
    (h0 : ∀ k, slotLin (φ k) 0 (z 0) = 0) (h1 : ∀ k, slotLin (φ k) 1 (z 1) = 0) : f z = 0 := by
  obtain ⟨ψ, -, hf⟩ := h
  rw [hf]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  obtain ⟨hne, hc, hform⟩ := hP k
  rcases fin2_cases (J k) hne hc with hk | hk
  · rw [hk] at hform
    rw [← slotLin_eq hform z, h0 k, zero_mul]
  · rw [hk] at hform
    rw [← slotLin_eq hform z, h1 k, zero_mul]

/-- The map of the unary factors of a list in the slot `i`. -/
def boxL {m : ℕ} (φ : Fin m → (∀ i, G i) → ZMod p) (i : Fin 2) :
    G i →ₗ[ZMod p] (Fin m → ZMod p) :=
  LinearMap.pi fun k => slotLin (φ k) i

theorem vanish_of_ideal' {m : ℕ} {J : Fin m → Finset (Fin 2)} {φ : Fin m → (∀ i, G i) → ZMod p}
    (hP : ProperFactors p J φ) {f : (∀ i, G i) → ZMod p} (h : InIdealOf p J φ f) (z : ∀ i, G i)
    (h0 : z 0 ∈ LinearMap.ker (boxL φ 0)) (h1 : z 1 ∈ LinearMap.ker (boxL φ 1)) : f z = 0 :=
  vanish_of_ideal hP h z (fun k => congrFun (LinearMap.mem_ker.1 h0) k)
    (fun k => congrFun (LinearMap.mem_ker.1 h1) k)

end Two

/-! ### Inserting a point of the pair `{i₁, i₂}` -/

section Ins

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The slot types of the pair `(i₁, i₂)`. -/
abbrev G2 (G : Fin d → Type) (i1 i2 : Fin d) : Fin 2 → Type := fun k => G (![i1, i2] k)

/-- The point with the coordinates `z` in the slots `i₁, i₂` and those of `y` elsewhere. -/
def ins (i1 i2 : Fin d) (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) : ∀ i, G i :=
  Function.update (Function.update y i1 (z 0)) i2 (z 1)

variable {i1 i2 : Fin d}

theorem ins_i2 (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) : ins i1 i2 z y i2 = z 1 :=
  Function.update_self i2 _ _

theorem ins_i1 (h12 : i1 ≠ i2) (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) :
    ins i1 i2 z y i1 = z 0 :=
  (Function.update_of_ne h12 _ _).trans (Function.update_self i1 _ _)

theorem ins_of_ne (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) {i : Fin d} (h1 : i ≠ i1)
    (h2 : i ≠ i2) : ins i1 i2 z y i = y i :=
  (Function.update_of_ne h2 _ _).trans (Function.update_of_ne h1 _ _)

theorem ins_update0 (h12 : i1 ≠ i2) (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) (a : G i1) :
    ins i1 i2 (Function.update z 0 a) y = Function.update (ins i1 i2 z y) i1 a := by
  funext i
  by_cases h2 : i = i2
  · subst h2
    refine (ins_i2 _ _).trans ?_
    refine Eq.trans ?_ (Function.update_of_ne (Ne.symm h12) _ _).symm
    exact (Function.update_of_ne (by decide) _ _).trans (ins_i2 z y).symm
  · by_cases h1 : i = i1
    · subst h1
      refine (ins_i1 h12 _ _).trans ?_
      exact (Function.update_self _ _ _).trans (Function.update_self _ _ _).symm
    · refine (ins_of_ne _ _ h1 h2).trans ?_
      exact ((Function.update_of_ne h1 _ _).trans (ins_of_ne _ _ h1 h2)).symm

theorem ins_update1 (h12 : i1 ≠ i2) (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) (b : G i2) :
    ins i1 i2 (Function.update z 1 b) y = Function.update (ins i1 i2 z y) i2 b := by
  funext i
  by_cases h2 : i = i2
  · subst h2
    refine (ins_i2 _ _).trans ?_
    exact (Function.update_self _ _ _).trans (Function.update_self _ _ _).symm
  · by_cases h1 : i = i1
    · subst h1
      refine (ins_i1 h12 _ _).trans ?_
      refine Eq.trans ?_ (Function.update_of_ne h12 _ _).symm
      exact (Function.update_of_ne (by decide) _ _).trans (ins_i1 h12 z y).symm
    · refine (ins_of_ne _ _ h1 h2).trans ?_
      exact ((Function.update_of_ne h2 _ _).trans (ins_of_ne _ _ h1 h2)).symm

theorem ins_update_y (z : ∀ k, G2 G i1 i2 k) (y : ∀ i, G i) {j : Fin d} (h1 : j ≠ i1)
    (h2 : j ≠ i2) (c : G j) :
    ins i1 i2 z (Function.update y j c) = Function.update (ins i1 i2 z y) j c := by
  have e1 : Function.update (Function.update y j c) i1 (z 0) =
      Function.update (Function.update y i1 (z 0)) j c := Function.update_comm h1 c (z 0) y
  exact (congrArg (fun q => Function.update q i2 (z 1)) e1).trans
    (Function.update_comm h2 c (z 1) _)

theorem ins_self (h12 : i1 ≠ i2) (x : ∀ i, G i) :
    ins i1 i2 (fun k => x (![i1, i2] k)) x = x := by
  funext i
  by_cases h2 : i = i2
  · subst h2
    rw [ins_i2]
    rfl
  · by_cases h1 : i = i1
    · subst h1
      rw [ins_i1 h12]
      rfl
    · rw [ins_of_ne _ _ h1 h2]

/-- A form whose support contains `i₁` and not `i₂` is, in the pair, a form on the slot `0`. -/
theorem form_ins0 (h12 : i1 ≠ i2) {S : Finset (Fin d)} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (h1 : i1 ∈ S) (h2 : i2 ∉ S) (y : ∀ i, G i) :
    IsFormOn p ({0} : Finset (Fin 2)) (fun z : ∀ k, G2 G i1 i2 k => f (ins i1 i2 z y)) := by
  refine ⟨fun z z' h => hf.1 _ _ (fun i hi => ?_), fun k hk z a b => ?_⟩
  · have hi2 : i ≠ i2 := fun e => h2 (e ▸ hi)
    by_cases hi1 : i = i1
    · subst hi1
      rw [ins_i1 h12, ins_i1 h12]
      exact h 0 (Finset.mem_singleton_self _)
    · rw [ins_of_ne _ _ hi1 hi2, ins_of_ne _ _ hi1 hi2]
  · obtain rfl := Finset.mem_singleton.1 hk
    have e := ins_update0 h12 z y
    exact (congrArg f (e (a + b))).trans ((hf.2 i1 h1 _ a b).trans
      (congrArg₂ (· + ·) (congrArg f (e a)).symm (congrArg f (e b)).symm))

/-- A form whose support contains `i₂` and not `i₁` is, in the pair, a form on the slot `1`. -/
theorem form_ins1 (h12 : i1 ≠ i2) {S : Finset (Fin d)} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (h1 : i1 ∉ S) (h2 : i2 ∈ S) (y : ∀ i, G i) :
    IsFormOn p ({1} : Finset (Fin 2)) (fun z : ∀ k, G2 G i1 i2 k => f (ins i1 i2 z y)) := by
  refine ⟨fun z z' h => hf.1 _ _ (fun i hi => ?_), fun k hk z a b => ?_⟩
  · have hi1 : i ≠ i1 := fun e => h1 (e ▸ hi)
    by_cases hi2 : i = i2
    · subst hi2
      rw [ins_i2, ins_i2]
      exact h 1 (Finset.mem_singleton_self _)
    · rw [ins_of_ne _ _ hi1 hi2, ins_of_ne _ _ hi1 hi2]
  · obtain rfl := Finset.mem_singleton.1 hk
    have e := ins_update1 h12 z y
    exact (congrArg f (e (a + b))).trans ((hf.2 i2 h2 _ a b).trans
      (congrArg₂ (· + ·) (congrArg f (e a)).symm (congrArg f (e b)).symm))

/-- A form whose support contains `i₁` and `i₂` is, in the pair, a bilinear form. -/
theorem form_ins_univ (h12 : i1 ≠ i2) {S : Finset (Fin d)} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (h1 : i1 ∈ S) (h2 : i2 ∈ S) (y : ∀ i, G i) :
    IsFormOn p (Finset.univ : Finset (Fin 2))
      (fun z : ∀ k, G2 G i1 i2 k => f (ins i1 i2 z y)) := by
  refine ⟨fun z z' h => ?_, fun k hk z a b => ?_⟩
  · have : z = z' := funext fun k => h k (Finset.mem_univ k)
    rw [this]
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · have e := ins_update0 h12 z y
      exact (congrArg f (e (a + b))).trans ((hf.2 i1 h1 _ a b).trans
        (congrArg₂ (· + ·) (congrArg f (e a)).symm (congrArg f (e b)).symm))
    · have e := ins_update1 h12 z y
      exact (congrArg f (e (a + b))).trans ((hf.2 i2 h2 _ a b).trans
        (congrArg₂ (· + ·) (congrArg f (e a)).symm (congrArg f (e b)).symm))

end Ins

/-! ### The uniform image of a finite type as a random subspace -/

section Uniform

open Classical in
/-- The random subspace `f a`, `a` uniform in the finite type `A`. -/
theorem exists_uniform_image {p : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (ZMod p) Λ]
    {A : Type} [Fintype A] [Nonempty A] (f : A → Submodule (ZMod p) Λ) :
    ∃ μ : RandomSubspace p Λ, (∀ K ∈ μ.supp, ∃ a, f a = K) ∧
      ∀ F : Set (Submodule (ZMod p) Λ),
        μ.prob F = ((Finset.univ.filter fun a => f a ∈ F).card : ℝ) / Fintype.card A := by
  set c : ℝ := (Fintype.card A : ℝ)⁻¹ with hc
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 ≤ c := by positivity
  let T : Finset (Submodule (ZMod p) Λ) := Finset.univ.image f
  let w : Submodule (ZMod p) Λ → ℝ := fun S => ∑ a, if f a = S then c else 0
  have hw0 : ∀ S, 0 ≤ w S := fun S =>
    Finset.sum_nonneg fun a _ => by split_ifs; exacts [hc0, le_rfl]
  have hwT : ∀ S, w S ≠ 0 → S ∈ T := by
    intro S hS
    obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    have : f a = S := by by_contra h; exact hne (by simp [h])
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, this⟩
  have key : ∀ g : Submodule (ZMod p) Λ → ℝ, ∑ S ∈ T, w S * g S = ∑ a, c * g (f a) := by
    intro g
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have hT : f a ∈ T := Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro S _ hS; simp [hS.symm]
    · intro h; exact absurd hT h
  let W : Submodule (ZMod p) Λ →₀ ℝ := Finsupp.onFinset T w hwT
  have hW : ∀ S, W S = w S := fun S => rfl
  have hWsupp : W.support ⊆ T := Finsupp.support_onFinset_subset
  have hone : W.sum (fun _ x => x) = 1 := by
    have h1 := key (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    simp only [Finsupp.sum]
    have h2 : ∑ S ∈ W.support, W S = ∑ S ∈ T, w S :=
      Finset.sum_subset hWsupp (fun S _ hS => by simpa using hS)
    rw [h2, h1, hc]
    field_simp
  refine ⟨⟨W, fun S => by rw [hW]; exact hw0 S, hone⟩, ?_, ?_⟩
  · intro K hK
    have hK' : w K ≠ 0 := hK
    obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK'
    exact ⟨a, by by_contra h; exact hne (by simp [h])⟩
  · intro F
    rw [prob_eq_sum _ T hWsupp F]
    show ∑ K ∈ T, (if K ∈ F then w K else 0) = _
    have h3 : ∀ K, (if K ∈ F then w K else 0) = w K * (if K ∈ F then 1 else 0) := by
      intro K
      split_ifs <;> simp
    simp_rw [h3]
    rw [key, Finset.card_filter]
    push_cast
    rw [div_eq_inv_mul, Finset.mul_sum]

end Uniform

/-! ### The core: vanishing on a box -/

section Core

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Fin d → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The point with coordinates `y₃, y₄` in the slots `j₁, j₂` and `0` elsewhere. -/
def yv (j1 j2 : Fin d) (y3 : G j1) (y4 : G j2) : ∀ i, G i :=
  Function.update (Function.update 0 j1 y3) j2 y4

theorem yv_j2 (j1 j2 : Fin d) (y3 : G j1) (y4 : G j2) : yv j1 j2 y3 y4 j2 = y4 :=
  Function.update_self _ _ _

theorem yv_j1 {j1 j2 : Fin d} (h : j1 ≠ j2) (y3 : G j1) (y4 : G j2) : yv j1 j2 y3 y4 j1 = y3 :=
  (Function.update_of_ne h _ _).trans (Function.update_self _ _ _)

theorem single_or {i1 i2 j1 j2 : Fin d} (h13 : i1 ≠ j1) (h14 : i1 ≠ j2) (h23 : i2 ≠ j1)
    (h24 : i2 ≠ j2) (h34 : j1 ≠ j2) (huniv : ∀ x : Fin d, x = i1 ∨ x = i2 ∨ x = j1 ∨ x = j2)
    {T : Finset (Fin d)} (hT : T.Nonempty) (h1 : i1 ∉ T) (h2 : i2 ∉ T) (hne : T ≠ {j1, j2}) :
    T = {j1} ∨ T = {j2} := by
  by_cases a : j1 ∈ T
  · by_cases b : j2 ∈ T
    · exfalso
      apply hne
      ext x
      rcases huniv x with rfl | rfl | rfl | rfl <;> simp [*]
    · left
      ext x
      rcases huniv x with rfl | rfl | rfl | rfl <;> simp [*, Ne.symm h34]
  · by_cases b : j2 ∈ T
    · right
      ext x
      rcases huniv x with rfl | rfl | rfl | rfl <;> simp [*]
    · exfalso
      obtain ⟨x, hx⟩ := hT
      rcases huniv x with rfl | rfl | rfl | rfl <;> contradiction

theorem compl_pair {i1 i2 j1 j2 : Fin d} (h13 : i1 ≠ j1) (h14 : i1 ≠ j2) (h23 : i2 ≠ j1)
    (h24 : i2 ≠ j2) (huniv : ∀ x : Fin d, x = i1 ∨ x = i2 ∨ x = j1 ∨ x = j2) :
    ({j1, j2} : Finset (Fin d))ᶜ = {i1, i2} := by
  ext x
  rcases huniv x with rfl | rfl | rfl | rfl <;>
    simp [*, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24]

end Core

section Core4

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **The crossing lemma at arity four, box form.**  See the file docstring. -/
theorem core {C : ℝ} (hC : 0 < C)
    (hRan : ∀ (G : Fin 2 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
      [∀ i, Fintype (G i)] (Λ : Type) [AddCommGroup Λ] [Module (ZMod p) Λ] [Fintype Λ]
      (T : Λ → (∀ i, G i) → ZMod p), IsTensorPencil p T →
      ∀ (μ : RandomSubspace p Λ) (r : ℕ),
        (∀ K ∈ μ.supp, ∀ a ∈ K, prank p (T a) ≤ r) →
        ∃ (m : ℕ) (J : Fin m → Finset (Fin 2)) (φ : Fin m → (∀ i, G i) → ZMod p),
          (m : ℝ) ≤ C * (1 + r) ∧ ProperFactors p J φ ∧
          (p : ℝ) ^ (-(C * (1 + (Module.finrank (ZMod p) Λ : ℝ)))) ≤
            μ.prob {K | ∀ a ∈ K, InIdealOf p J φ (T a)})
    {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p Finset.univ α)
    {i1 i2 j1 j2 : Fin 4} (h12 : i1 ≠ i2) (h13 : i1 ≠ j1) (h14 : i1 ≠ j2) (h23 : i2 ≠ j1)
    (h24 : i2 ≠ j2) (h34 : j1 ≠ j2) (huniv : ∀ x : Fin 4, x = i1 ∨ x = i2 ∨ x = j1 ∨ x = j2)
    {u' : ℕ} (βc γc : Fin u' → (∀ i, G i) → ZMod p)
    (hβc : ∀ k, IsFormOn p {i1, i2} (βc k)) (hγc : ∀ k, IsFormOn p {j1, j2} (γc k))
    (hcut : ∀ x, α x = ∑ k, βc k x * γc k x)
    {w' : ℕ} (S : Fin w' → Finset (Fin 4)) (β γ : Fin w' → (∀ i, G i) → ZMod p)
    (hS : ∀ j, (S j).Nonempty ∧ (S j)ᶜ.Nonempty ∧ S j ≠ {i1, i2} ∧ S j ≠ {j1, j2} ∧
      IsFormOn p (S j) (β j) ∧ IsFormOn p (S j)ᶜ (γ j))
    (hoff : ∀ x, α x = ∑ j, β j x * γ j x) :
    ∃ Y : ∀ i, Submodule (ZMod p) (G i), (∀ x, (∀ i, x i ∈ Y i) → α x = 0) ∧
      ∀ i, (cdim ⊤ (Y i) : ℝ) ≤ C * (1 + w') + 2 * w' + C * (1 + u') := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  -- the boxes in the slots of `J`
  set L3 : G j1 →ₗ[ZMod p] (Fin w' ⊕ Fin w' → ZMod p) :=
    LinearMap.pi (Sum.elim (fun j => slotLin (β j) j1) (fun j => slotLin (γ j) j1)) with hL3
  set L4 : G j2 →ₗ[ZMod p] (Fin w' ⊕ Fin w' → ZMod p) :=
    LinearMap.pi (Sum.elim (fun j => slotLin (β j) j2) (fun j => slotLin (γ j) j2)) with hL4
  set Y3 : Submodule (ZMod p) (G j1) := LinearMap.ker L3 with hY3
  set Y4' : Submodule (ZMod p) (G j2) := LinearMap.ker L4 with hY4'
  have hY3m : ∀ y ∈ Y3, ∀ j, slotLin (β j) j1 y = 0 ∧ slotLin (γ j) j1 y = 0 := by
    intro y hy j
    have h := LinearMap.mem_ker.1 hy
    exact ⟨by simpa [hL3] using congrFun h (Sum.inl j), by simpa [hL3] using congrFun h (Sum.inr j)⟩
  have hY4m : ∀ y ∈ Y4', ∀ j, slotLin (β j) j2 y = 0 ∧ slotLin (γ j) j2 y = 0 := by
    intro y hy j
    have h := LinearMap.mem_ker.1 hy
    exact ⟨by simpa [hL4] using congrFun h (Sum.inl j), by simpa [hL4] using congrFun h (Sum.inr j)⟩
  have hunary : ∀ {f : (∀ i, G i) → ZMod p} {T : Finset (Fin 4)}, IsFormOn p T f →
      T = {j1} ∨ T = {j2} → ∀ x : ∀ i, G i, slotLin f j1 (x j1) = 0 → slotLin f j2 (x j2) = 0 →
      f x = 0 := by
    intro f T hf hT x h3 h4
    rcases hT with rfl | rfl
    · rw [← slotLin_eq hf x, h3]
    · rw [← slotLin_eq hf x, h4]
  have hkill : ∀ j, ((i1 ∈ S j ∧ i2 ∈ S j) ∨ (i1 ∉ S j ∧ i2 ∉ S j)) → ∀ x : ∀ i, G i,
      x j1 ∈ Y3 → x j2 ∈ Y4' → β j x * γ j x = 0 := by
    intro j hj x h3 h4
    obtain ⟨hne, hcne, hnI, hnJ, hb, hg⟩ := hS j
    rcases hj with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have hT := single_or h13 h14 h23 h24 h34 huniv hcne (by simp [a1]) (by simp [a2])
        (fun e => hnI (by rw [← compl_compl (S j), e, compl_pair h13 h14 h23 h24 huniv]))
      rw [hunary hg hT x (hY3m _ h3 j).2 (hY4m _ h4 j).2, mul_zero]
    · have hT := single_or h13 h14 h23 h24 h34 huniv hne a1 a2 hnJ
      rw [hunary hb hT x (hY3m _ h3 j).1 (hY4m _ h4 j).1, zero_mul]
  -- the pencil
  let T : (Fin u' → ZMod p) → (∀ k, G2 G i1 i2 k) → ZMod p :=
    fun l z => ∑ k, l k * βc k (ins i1 i2 z 0)
  have hT : IsTensorPencil p T :=
    ⟨fun a b x => by simp only [T, Pi.add_apply, add_mul, Finset.sum_add_distrib],
      fun a => Ledger.isFormOn_sum Finset.univ (fun k z => a k * βc k (ins i1 i2 z 0))
        (fun k _ => Ledger.isFormOn_smul _ (form_ins_univ h12 (hβc k) (by simp) (by simp) 0))⟩
  have hlin : ∀ (k : Fin u') (y4 : G j2),
      IsLinearMap (ZMod p) (fun y3 : G j1 => γc k (yv j1 j2 y3 y4)) := by
    intro k y4
    have h := lin_of_form (hγc k) (show j1 ∈ ({j1, j2} : Finset (Fin 4)) by simp)
      (Function.update 0 j2 y4)
    have e : ∀ y3 : G j1, Function.update (Function.update (0 : ∀ i, G i) j2 y4) j1 y3 =
        yv j1 j2 y3 y4 := fun y3 => Function.update_comm (Ne.symm h34) _ _ _
    simpa only [e] using h
  let M : G j2 → (G j1 →ₗ[ZMod p] (Fin u' → ZMod p)) :=
    fun y4 => LinearMap.pi fun k => (hlin k y4).mk' _
  have hM : ∀ y4 y3 k, M y4 y3 k = γc k (yv j1 j2 y3 y4) := fun _ _ _ => rfl
  have hTα : ∀ y3 y4 z, T (M y4 y3) z = α (ins i1 i2 z (yv j1 j2 y3 y4)) := by
    intro y3 y4 z
    rw [hcut]
    show ∑ k, M y4 y3 k * βc k (ins i1 i2 z 0) = _
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hM, mul_comm]
    congr 1
    · refine (hβc k).1 _ _ (fun i hi => ?_)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [ins_i1 h12, ins_i1 h12]
      · obtain rfl := Finset.mem_singleton.1 hi
        rw [ins_i2, ins_i2]
    · refine (hγc k).1 _ _ (fun i hi => ?_)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact (ins_of_ne _ _ (Ne.symm h13) (Ne.symm h23)).symm
      · obtain rfl := Finset.mem_singleton.1 hi
        exact (ins_of_ne _ _ (Ne.symm h14) (Ne.symm h24)).symm
  -- the random subspace
  let Ksub : G j2 → Submodule (ZMod p) (Fin u' → ZMod p) := fun y4 => Y3.map (M y4)
  obtain ⟨μ, hμs, hμp⟩ := exists_uniform_image (p := p) (fun y4 : Y4' => Ksub y4.1)
  have hrank : ∀ K ∈ μ.supp, ∀ a ∈ K, prank p (T a) ≤ w' := by
    intro K hK a ha
    obtain ⟨y4, rfl⟩ := hμs K hK
    obtain ⟨y3, hy3, rfl⟩ := ha
    apply Bridge.prank_le_of_PRLE
    have hpt3 : ∀ z, ins i1 i2 z (yv j1 j2 y3 y4.1) j1 ∈ Y3 := fun z => by
      rw [ins_of_ne _ _ (Ne.symm h13) (Ne.symm h23), yv_j1 h34]
      exact hy3
    have hpt4 : ∀ z, ins i1 i2 z (yv j1 j2 y3 y4.1) j2 ∈ Y4' := fun z => by
      rw [ins_of_ne _ _ (Ne.symm h14) (Ne.symm h24), yv_j2]
      exact y4.2
    have hterm : ∀ j, ∃ (Ij : Finset (Fin 2)) (b g : (∀ k, G2 G i1 i2 k) → ZMod p),
        Ij.Nonempty ∧ Ijᶜ.Nonempty ∧ IsFormOn p Ij b ∧ IsFormOn p Ijᶜ g ∧
        ∀ z, β j (ins i1 i2 z (yv j1 j2 y3 y4.1)) * γ j (ins i1 i2 z (yv j1 j2 y3 y4.1)) =
          b z * g z := by
      intro j
      obtain ⟨-, -, -, -, hb, hg⟩ := hS j
      have hzero : ((i1 ∈ S j ∧ i2 ∈ S j) ∨ (i1 ∉ S j ∧ i2 ∉ S j)) →
          ∃ (Ij : Finset (Fin 2)) (b g : (∀ k, G2 G i1 i2 k) → ZMod p),
          Ij.Nonempty ∧ Ijᶜ.Nonempty ∧ IsFormOn p Ij b ∧ IsFormOn p Ijᶜ g ∧
          ∀ z, β j (ins i1 i2 z (yv j1 j2 y3 y4.1)) * γ j (ins i1 i2 z (yv j1 j2 y3 y4.1)) =
            b z * g z := fun h =>
        ⟨{0}, fun _ => 0, fun _ => 0, by decide, by decide, Ledger.isFormOn_zero _,
          Ledger.isFormOn_zero _, fun z => by
            rw [hkill j h _ (hpt3 z) (hpt4 z), zero_mul]⟩
      by_cases a1 : i1 ∈ S j <;> by_cases a2 : i2 ∈ S j
      · exact hzero (Or.inl ⟨a1, a2⟩)
      · refine ⟨{0}, fun z => β j (ins i1 i2 z (yv j1 j2 y3 y4.1)),
          fun z => γ j (ins i1 i2 z (yv j1 j2 y3 y4.1)), by decide, by decide,
          form_ins0 h12 hb a1 a2 _, ?_, fun z => rfl⟩
        rw [compl_zero]
        exact form_ins1 h12 hg (by simp [a1]) (by simp [a2]) _
      · refine ⟨{1}, fun z => β j (ins i1 i2 z (yv j1 j2 y3 y4.1)),
          fun z => γ j (ins i1 i2 z (yv j1 j2 y3 y4.1)), by decide, by decide,
          form_ins1 h12 hb a1 a2 _, ?_, fun z => rfl⟩
        rw [compl_one]
        exact form_ins0 h12 hg (by simp [a1]) (by simp [a2]) _
      · exact hzero (Or.inr ⟨a1, a2⟩)
    choose Ij b g h1 h2 h3 h4 h5 using hterm
    exact ⟨w', le_rfl, Ij, b, g, fun j => ⟨h1 j, h2 j, h3 j, h4 j⟩, fun z => by
      rw [hTα, hoff]
      exact Finset.sum_congr rfl (fun j _ => h5 j z)⟩
  obtain ⟨m, Jm, φm, hm, hPm, hprob⟩ := hRan (G2 G i1 i2) (Fin u' → ZMod p) T hT μ w' hrank
  -- the box in the slots of `I`
  set L1 : G i1 →ₗ[ZMod p] (Fin m → ZMod p) := boxL φm 0 with hL1
  set L2 : G i2 →ₗ[ZMod p] (Fin m → ZMod p) := boxL φm 1 with hL2
  set Y1 : Submodule (ZMod p) (G i1) := LinearMap.ker L1 with hY1
  set Y2 : Submodule (ZMod p) (G i2) := LinearMap.ker L2 with hY2
  -- the subspace of the slot `j₂` containing the event
  have hl4 : ∀ (y3 : G j1) (z : ∀ k, G2 G i1 i2 k),
      IsLinearMap (ZMod p) (fun y4 : G j2 => α (ins i1 i2 z (yv j1 j2 y3 y4))) := by
    intro y3 z
    have h := lin_of_form hα (Finset.mem_univ j2) (ins i1 i2 z (Function.update 0 j1 y3))
    have e : ∀ y4 : G j2, Function.update (ins i1 i2 z (Function.update 0 j1 y3)) j2 y4 =
        ins i1 i2 z (yv j1 j2 y3 y4) :=
      fun y4 => (ins_update_y z _ (Ne.symm h14) (Ne.symm h24) y4).symm
    simpa only [e] using h
  let Y4 : Submodule (ZMod p) (G j2) :=
    { carrier := {y4 | y4 ∈ Y4' ∧ ∀ y3 ∈ Y3, ∀ z : ∀ k, G2 G i1 i2 k, (z 0 : G i1) ∈ Y1 →
        (z 1 : G i2) ∈ Y2 → α (ins i1 i2 z (yv j1 j2 y3 y4)) = 0}
      add_mem' := fun {a b} ha hb => ⟨Y4'.add_mem ha.1 hb.1, fun y3 hy3 z h0 h1 => by
        have h := (hl4 y3 z).map_add a b
        beta_reduce at h
        rw [h, ha.2 y3 hy3 z h0 h1, hb.2 y3 hy3 z h0 h1, add_zero]⟩
      zero_mem' := ⟨Y4'.zero_mem, fun y3 hy3 z h0 h1 => by
        have h := (hl4 y3 z).map_zero
        beta_reduce at h
        exact h⟩
      smul_mem' := fun c a ha => ⟨Y4'.smul_mem c ha.1, fun y3 hy3 z h0 h1 => by
        have h := (hl4 y3 z).map_smul c a
        beta_reduce at h
        rw [h, ha.2 y3 hy3 z h0 h1, smul_zero]⟩ }
  have hY4le : Y4 ≤ Y4' := fun y hy => hy.1
  have hev : ∀ y4 : Y4', Ksub y4.1 ∈ {K : Submodule (ZMod p) (Fin u' → ZMod p) |
      ∀ a ∈ K, InIdealOf p Jm φm (T a)} → y4.1 ∈ Y4 := by
    intro y4 h
    refine ⟨y4.2, fun y3 hy3 z h0 h1 => ?_⟩
    rw [← hTα]
    exact vanish_of_ideal' hPm (h _ (Submodule.mem_map_of_mem hy3)) z h0 h1
  -- counting
  have hcard : (p : ℝ) ^ (-(C * (1 + (u' : ℝ)))) * (Fintype.card Y4' : ℝ) ≤ Fintype.card Y4 := by
    have hfr : (Module.finrank (ZMod p) (Fin u' → ZMod p) : ℝ) = u' := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hfr, hμp] at hprob
    have hpos : (0 : ℝ) < Fintype.card Y4' := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hpos] at hprob
    refine hprob.trans ?_
    norm_cast
    rw [← Fintype.card_subtype]
    exact Fintype.card_le_of_injective
      (fun y : {y4 : Y4' // Ksub y4.1 ∈ {K : Submodule (ZMod p) (Fin u' → ZMod p) |
        ∀ a ∈ K, InIdealOf p Jm φm (T a)}} => (⟨y.1.1, hev y.1 y.2⟩ : Y4))
      (fun y y' h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h'))
  have hdim : (Module.finrank (ZMod p) Y4' : ℝ) - C * (1 + u') ≤ Module.finrank (ZMod p) Y4 := by
    have e1 : Fintype.card Y4' = p ^ Module.finrank (ZMod p) Y4' := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have e2 : Fintype.card Y4 = p ^ Module.finrank (ZMod p) Y4 := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    rw [e1, e2] at hcard
    push_cast at hcard
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)] at hcard
    have := (Real.rpow_le_rpow_left_iff hp1).1 hcard
    linarith
  have hc4 : (cdim ⊤ Y4 : ℝ) ≤ 2 * w' + C * (1 + u') := by
    have h1 := cdim_chain ⊤ Y4' Y4
    rw [inf_eq_left.2 hY4le] at h1
    have h2 := cdim_add Y4' Y4
    rw [inf_eq_left.2 hY4le] at h2
    have h3 := cdim_top_ker_le L4
    rw [Fintype.card_sum, Fintype.card_fin] at h3
    have h1' : (cdim ⊤ Y4 : ℝ) ≤ cdim ⊤ Y4' + cdim Y4' Y4 := by exact_mod_cast h1
    have h2' : (cdim Y4' Y4 : ℝ) + Module.finrank (ZMod p) Y4 = Module.finrank (ZMod p) Y4' := by
      exact_mod_cast h2
    have h3' : (cdim ⊤ Y4' : ℝ) ≤ 2 * w' := by
      have : (cdim ⊤ Y4' : ℝ) ≤ ((w' + w' : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at this
      linarith
    linarith
  have hc1 : (cdim ⊤ Y1 : ℝ) ≤ C * (1 + w') := by
    have h := cdim_top_ker_le L1
    rw [Fintype.card_fin] at h
    exact (by exact_mod_cast h : (cdim ⊤ Y1 : ℝ) ≤ m).trans hm
  have hc2 : (cdim ⊤ Y2 : ℝ) ≤ C * (1 + w') := by
    have h := cdim_top_ker_le L2
    rw [Fintype.card_fin] at h
    exact (by exact_mod_cast h : (cdim ⊤ Y2 : ℝ) ≤ m).trans hm
  have hc3 : (cdim ⊤ Y3 : ℝ) ≤ 2 * w' := by
    have h3 := cdim_top_ker_le L3
    rw [Fintype.card_sum, Fintype.card_fin] at h3
    have : (cdim ⊤ Y3 : ℝ) ≤ ((w' + w' : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this
    linarith
  -- the box
  let Y : ∀ i, Submodule (ZMod p) (G i) :=
    Function.update (Function.update (Function.update (Function.update (fun _ => ⊤) i1 Y1)
      i2 Y2) j1 Y3) j2 Y4
  have hYj2 : Y j2 = Y4 := Function.update_self _ _ _
  have hYj1 : Y j1 = Y3 := (Function.update_of_ne h34 _ _).trans (Function.update_self _ _ _)
  have hYi2 : Y i2 = Y2 := (Function.update_of_ne h24 _ _).trans
    ((Function.update_of_ne h23 _ _).trans (Function.update_self _ _ _))
  have hYi1 : Y i1 = Y1 := (Function.update_of_ne h14 _ _).trans
    ((Function.update_of_ne h13 _ _).trans ((Function.update_of_ne h12 _ _).trans
      (Function.update_self _ _ _)))
  have hw0 : (0 : ℝ) ≤ w' := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ u' := Nat.cast_nonneg _
  have hCw : 0 ≤ C * (1 + (w' : ℝ)) := by positivity
  have hCu : 0 ≤ C * (1 + (u' : ℝ)) := by positivity
  refine ⟨Y, fun x hx => ?_, fun i => ?_⟩
  · have h4 : x j2 ∈ Y4 := hYj2 ▸ hx j2
    have h3 : x j1 ∈ Y3 := hYj1 ▸ hx j1
    have h2 : x i2 ∈ Y2 := hYi2 ▸ hx i2
    have h1 : x i1 ∈ Y1 := hYi1 ▸ hx i1
    have h := h4.2 (x j1) h3 (fun k => x (![i1, i2] k)) h1 h2
    have e : ins i1 i2 (fun k => x (![i1, i2] k)) (yv j1 j2 (x j1) (x j2)) = x := by
      funext i
      rcases huniv i with rfl | rfl | rfl | rfl
      · exact ins_i1 h12 _ _
      · exact ins_i2 _ _
      · rw [ins_of_ne _ _ (Ne.symm h13) (Ne.symm h23), yv_j1 h34]
      · rw [ins_of_ne _ _ (Ne.symm h14) (Ne.symm h24), yv_j2]
    rwa [e] at h
  · rcases huniv i with rfl | rfl | rfl | rfl
    · rw [hYi1]; linarith
    · rw [hYi2]; linarith
    · rw [hYj1]; linarith
    · rw [hYj2]; linarith

end Core4

/-! ### The crossing lemma at arity four -/

section Main

open Classical in
/-- **The crossing lemma at arity four, box form, from `Ran_2`**: a 4-linear form of flattening
rank `≤ u` on a balanced cut `I | J` which is a sum of `≤ w` products on other cuts vanishes on a
box each of whose sides has codimension `≤ C (1 + u + w)`. -/
theorem crossing_four_box_of_ran (p : ℕ) [Fact p.Prime] (hRan : CommonFactorsRan p 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ (I : Finset (Fin 4)), 2 ≤ I.card → 2 ≤ Iᶜ.card → ∀ u w : ℕ,
          CutRankLE p I α u → PartitionRankOffCutLE p I α w →
          ∃ Y : ∀ i, Submodule (ZMod p) (G i), (∀ x, (∀ i, x i ∈ Y i) → α x = 0) ∧
            ∀ i, (cdim ⊤ (Y i) : ℝ) ≤ C * (1 + u + w) := by
  obtain ⟨C, hC, hR⟩ := hRan
  refine ⟨2 * C + 2, by positivity, ?_⟩
  intro G _ _ _ α hα I hI hIc u w hcut hoff
  obtain ⟨u', hu', βc, γc, hc, hcsum⟩ := hcut
  obtain ⟨w', hw', S, β, γ, hSj, hosum⟩ := hoff
  have hcc := Finset.card_compl I
  rw [Fintype.card_fin] at hcc
  have hI2 : I.card = 2 := by omega
  have hIc2 : Iᶜ.card = 2 := by omega
  obtain ⟨i1, i2, h12, rfl⟩ := Finset.card_eq_two.1 hI2
  obtain ⟨j1, j2, h34, hJ⟩ := Finset.card_eq_two.1 hIc2
  have m3 : j1 ∈ ({i1, i2} : Finset (Fin 4))ᶜ := by rw [hJ]; simp
  have m4 : j2 ∈ ({i1, i2} : Finset (Fin 4))ᶜ := by rw [hJ]; simp
  have h13 : i1 ≠ j1 := by rintro rfl; simp at m3
  have h14 : i1 ≠ j2 := by rintro rfl; simp at m4
  have h23 : i2 ≠ j1 := by rintro rfl; simp at m3
  have h24 : i2 ≠ j2 := by rintro rfl; simp at m4
  have huniv : ∀ x : Fin 4, x = i1 ∨ x = i2 ∨ x = j1 ∨ x = j2 := by
    intro x
    by_cases hx : x ∈ ({i1, i2} : Finset (Fin 4))
    · simp at hx
      tauto
    · have hx' : x ∈ ({i1, i2} : Finset (Fin 4))ᶜ := Finset.mem_compl.2 hx
      rw [hJ] at hx'
      simp at hx'
      tauto
  simp only [hJ] at hc hSj
  obtain ⟨Y, hv, hcd⟩ := core hC hR hα h12 h13 h14 h23 h24 h34 huniv βc γc
    (fun k => (hc k).1) (fun k => (hc k).2) hcsum S β γ hSj hosum
  refine ⟨Y, hv, fun i => (hcd i).trans ?_⟩
  have hw : (w' : ℝ) ≤ w := by exact_mod_cast hw'
  have hu : (u' : ℝ) ≤ u := by exact_mod_cast hu'
  have hw0 : (0 : ℝ) ≤ w' := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ u' := Nat.cast_nonneg _
  nlinarith

open Classical in
/-- **The crossing lemma at arity four from `Ran_2`** ([PIT26, §4.1, L653-L683] at `d = 4`):
the statement of `CommonFactors.crossing_lemma` for `d = 4`. -/
theorem crossing_four_of_ran (p : ℕ) [Fact p.Prime] (hRan : CommonFactorsRan p 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ (I : Finset (Fin 4)), 2 ≤ I.card → 2 ≤ Iᶜ.card → ∀ u : ℕ,
          CutRankLE p I α u → PartitionRankOffCutLE p I α u →
          ∃ (m : ℕ) (J : Fin m → Finset (Fin 4)) (φ : Fin m → (∀ i, G i) → ZMod p),
            (m : ℝ) ≤ C * u ∧
            (∀ j, (J j).Nonempty ∧ (J j ⊂ I ∨ J j ⊂ Iᶜ) ∧ IsFormOn p (J j) (φ j)) ∧
            InIdealOf p J φ α := by
  obtain ⟨C, hC, hB⟩ := crossing_four_box_of_ran p hRan
  refine ⟨12 * C, by positivity, ?_⟩
  intro G _ _ _ α hα I hI hIc u hcut hoff
  rcases Nat.eq_zero_or_pos u with rfl | hupos
  · obtain ⟨u', hu', βc, γc, hc, hcsum⟩ := hcut
    obtain rfl : u' = 0 := by omega
    refine ⟨0, fun j => j.elim0, fun j => j.elim0, by simp, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun x => ?_⟩
    rw [hcsum]
    simp
  obtain ⟨Y, hv, hcd⟩ := hB G α hα I hI hIc u u hcut hoff
  obtain ⟨m, J, φ, hm, hJs, hform, hin⟩ := ideal_of_box hα Y hv
  refine ⟨m, J, φ, ?_, fun j => ?_, hin⟩
  · have h1 : (m : ℝ) = ∑ i, (cdim ⊤ (Y i) : ℝ) := by rw [hm]; push_cast; rfl
    have h2 : ∑ i : Fin 4, (cdim ⊤ (Y i) : ℝ) ≤ ∑ _i : Fin 4, (C * (1 + u + u)) :=
      Finset.sum_le_sum fun i _ => hcd i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hupos
    rw [h1]
    refine h2.trans ?_
    push_cast
    nlinarith
  · obtain ⟨i, hi⟩ := hJs j
    refine ⟨by rw [hi]; exact Finset.singleton_nonempty i, ?_, hform j⟩
    rw [hi]
    have hcc := Finset.card_compl I
    rw [Fintype.card_fin] at hcc
    have hss : ∀ {A : Finset (Fin 4)}, 2 ≤ A.card → i ∈ A → ({i} : Finset (Fin 4)) ⊂ A := by
      intro A hA hiA
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hiA, fun e => ?_⟩
      rw [← e, Finset.card_singleton] at hA
      omega
    by_cases hiI : i ∈ I
    · exact Or.inl (hss hI hiI)
    · exact Or.inr (hss hIc (Finset.mem_compl.2 hiI))

/-- **The crossing lemma at arity four, box form**, `p ≥ 3`. -/
theorem crossing_four_box (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ (I : Finset (Fin 4)), 2 ≤ I.card → 2 ≤ Iᶜ.card → ∀ u w : ℕ,
          CutRankLE p I α u → PartitionRankOffCutLE p I α w →
          ∃ Y : ∀ i, Submodule (ZMod p) (G i), (∀ x, (∀ i, x i ∈ Y i) → α x = 0) ∧
            ∀ i, (cdim ⊤ (Y i) : ℝ) ≤ C * (1 + u + w) :=
  crossing_four_box_of_ran p (Raw.combined_two p hp).1

/-- **The crossing lemma at arity four** ([PIT26, §4.1, L653-L683] at `d = 4`), `p ≥ 3`:
a 4-linear form of flattening rank `≤ u` on a balanced cut `I | J` which is a sum of `≤ u`
products on other cuts is in the ideal of `O(u)` unary forms.  This is the statement of
`CommonFactors.crossing_lemma` at `d = 4` (there with the hypotheses `5 ≤ p`, `4 < p`, not
needed here). -/
theorem crossing_four (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Fin 4 → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (α : (∀ i, G i) → ZMod p), IsFormOn p Finset.univ α →
        ∀ (I : Finset (Fin 4)), 2 ≤ I.card → 2 ≤ Iᶜ.card → ∀ u : ℕ,
          CutRankLE p I α u → PartitionRankOffCutLE p I α u →
          ∃ (m : ℕ) (J : Fin m → Finset (Fin 4)) (φ : Fin m → (∀ i, G i) → ZMod p),
            (m : ℝ) ≤ C * u ∧
            (∀ j, (J j).Nonempty ∧ (J j ⊂ I ∨ J j ⊂ Iᶜ) ∧ IsFormOn p (J j) (φ j)) ∧
            InIdealOf p J φ α :=
  crossing_four_of_ran p (Raw.combined_two p hp).1

end Main

end RestrictedKAP.PIT.RanSteps.Cross
