module

public import RestrictedAPInverse.Rank.BiasHomog
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear algebra and the kernel-density identity ([LukaRank] L229-L237, L350-L352, L573-L581)

* `solCrit` ([LukaRank] L573-L578): solvability criterion for `x_i · y = λ_i`;
* `nonzeroObs` ([LukaRank] L350): a vector `z` orthogonal to `u_1..u_m` with `v_1·z, v_2·z ≠ 0`;
  `nonzeroObs_dual` is the same statement for linear functionals (no dot product), which the `nonzeroConn` chain uses;
* `kernelDensity` ([LukaRank] L236): `α(x_{[k]}) = A(x_{[k-1]}) · x_k` and the bias of `α`
  is the density of `{A = 0}`.

The "dot product" of [LukaRank] L237 is a nondegenerate bilinear form `dot : V →ₗ V →ₗ K` (`∀ a, (∀ y, dot a y = 0) → a = 0`);
over a finite-dimensional space such a form identifies `V` with `V^*` (`exists_dot_vector`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace RestrictedAPInverse.Rank

section Dual

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A functional outside the span of finitely many functionals does not vanish on their common kernel. -/
lemma exists_vanishing_of_notMem_span {κ : Type*} (v : Module.Dual K V) (u : κ → Module.Dual K V)
    (hv : v ∉ Submodule.span K (Set.range u)) : ∃ z : V, (∀ i, u i z = 0) ∧ v z ≠ 0 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  obtain ⟨z, rfl⟩ := (Module.evalEquiv K V).surjective f
  refine ⟨z, fun i => ?_, by simpa using hf⟩
  have : (Submodule.span K (Set.range u)).map (Module.Dual.eval K V z) = ⊥ := by simpa using hmap
  have hmem : u i ∈ Submodule.span K (Set.range u) := Submodule.subset_span ⟨i, rfl⟩
  have h' := Submodule.mem_map_of_mem (f := Module.Dual.eval K V z) hmem
  rw [this] at h'
  simpa using h'

/-- **`nonzeroObs`, dual form** ([LukaRank] L350-L352): if `v_1, v_2` are not in the
span of `u_1, …` there is `z` killed by all `u_i` with `v_1 z ≠ 0` and `v_2 z ≠ 0`. -/
theorem nonzeroObs_dual {κ : Type*} (v₁ v₂ : Module.Dual K V) (u : κ → Module.Dual K V)
    (h₁ : v₁ ∉ Submodule.span K (Set.range u)) (h₂ : v₂ ∉ Submodule.span K (Set.range u)) :
    ∃ z : V, v₁ z ≠ 0 ∧ v₂ z ≠ 0 ∧ ∀ i, u i z = 0 := by
  obtain ⟨z₁, hz₁, hv₁⟩ := exists_vanishing_of_notMem_span v₁ u h₁
  obtain ⟨z₂, hz₂, hv₂⟩ := exists_vanishing_of_notMem_span v₂ u h₂
  by_cases c1 : v₂ z₁ ≠ 0
  · exact ⟨z₁, hv₁, c1, hz₁⟩
  by_cases c2 : v₁ z₂ ≠ 0
  · exact ⟨z₂, c2, hv₂, hz₂⟩
  push Not at c1 c2
  refine ⟨z₁ + z₂, ?_, ?_, fun i => by simp [hz₁ i, hz₂ i]⟩
  · simpa [c2] using hv₁
  · simpa [c1] using hv₂

/-- A nondegenerate bilinear form on a finite-dimensional space identifies it with its dual. -/
lemma exists_dot_vector (dot : V →ₗ[K] V →ₗ[K] K) (hdot : ∀ a, (∀ y, dot a y = 0) → a = 0)
    (ℓ : Module.Dual K V) : ∃ a : V, dot a = ℓ := by
  have hinj : Function.Injective dot := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact hdot a fun y => by simpa using congrArg (fun f => f y) ha
  have hsurj : Function.Surjective dot :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hinj
  exact hsurj ℓ

/-- Every finite-dimensional space has a nondegenerate symmetric bilinear form (the coordinate dot product in a basis);
this is the "fixed dot product" of [LukaRank] L237, for consumers of `kernelDensity` and `solCrit`. -/
theorem exists_dot (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∃ dot : V →ₗ[K] V →ₗ[K] K, (∀ a, (∀ y, dot a y = 0) → a = 0) ∧ ∀ u v, dot u v = dot v u := by
  let b := Module.finBasis K V
  let dot : V →ₗ[K] V →ₗ[K] K := LinearMap.mk₂ K (fun u v => ∑ i, b.repr u i * b.repr v i)
    (fun u u' v => by simp [add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_assoc])
    (fun u v v' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_left_comm])
  refine ⟨dot, fun a ha => ?_, fun u v => ?_⟩
  · have h : ∀ j, b.repr a j = 0 := fun j => by
      have := ha (b j)
      simpa [dot, LinearMap.mk₂_apply, Finsupp.single_apply] using this
    exact b.repr.injective (Finsupp.ext fun j => by simpa using h j)
  · simp only [dot, LinearMap.mk₂_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **LukaRank.nonzeroObs** (arXiv:1902.09830v2/main.tex L350, proof L352): `G` an `F`-vector space with a dot product,
`v_1, v_2, u_1..u_m ∈ G` with `v_1, v_2 ∉ span{u_i}`. Then some `z ∈ G` has `v_1·z ≠ 0`, `v_2·z ≠ 0` and `u_i·z = 0`
for all `i`. -/
theorem nonzeroObs (dot : V →ₗ[K] V →ₗ[K] K) (hdot : ∀ a, (∀ y, dot a y = 0) → a = 0) {m : ℕ}
    (v₁ v₂ : V) (u : Fin m → V) (h₁ : v₁ ∉ Submodule.span K (Set.range u))
    (h₂ : v₂ ∉ Submodule.span K (Set.range u)) :
    ∃ z : V, dot v₁ z ≠ 0 ∧ dot v₂ z ≠ 0 ∧ ∀ i, dot (u i) z = 0 := by
  have hinj : Function.Injective dot := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact hdot a fun y => by simpa using congrArg (fun f => f y) ha
  have hspan : ∀ v : V, v ∉ Submodule.span K (Set.range u) →
      dot v ∉ Submodule.span K (Set.range fun i => dot (u i)) := by
    intro v hv hmem
    apply hv
    have : dot v ∈ (Submodule.span K (Set.range u)).map dot := by
      rw [Submodule.map_span, ← Set.range_comp]; exact hmem
    obtain ⟨w, hw, hwv⟩ := this
    exact hinj hwv ▸ hw
  exact nonzeroObs_dual (dot v₁) (dot v₂) (fun i => dot (u i)) (hspan _ h₁) (hspan _ h₂)

/-- **LukaRank.solCrit** (arXiv:1902.09830v2/main.tex L573-L578, proof L580-L581): for `x_1..x_r ∈ G` and
`λ_1..λ_r ∈ F`, there is `y` with `x_i · y = λ_i` for all `i` iff `∑ μ_i x_i = 0` implies `μ · λ = 0` for all
`μ ∈ F^r`. -/
theorem solCrit (dot : V →ₗ[K] V →ₗ[K] K) (hdot : ∀ a, (∀ y, dot a y = 0) → a = 0) {r : ℕ} (x : Fin r → V)
    (lam : Fin r → K) :
    (∃ y : V, ∀ i, dot (x i) y = lam i) ↔ ∀ μ : Fin r → K, ∑ i, μ i • x i = 0 → ∑ i, μ i * lam i = 0 := by
  constructor
  · rintro ⟨y, hy⟩ μ hμ
    have : dot (∑ i, μ i • x i) y = 0 := by rw [hμ]; simp
    simpa [map_sum, hy] using this
  · intro h
    -- the linear map `Λ : V → K^r`, `y ↦ (x_i · y)_i`
    let Λ : V →ₗ[K] (Fin r → K) := LinearMap.pi fun i => dot (x i)
    by_contra hne
    have hnot : lam ∉ LinearMap.range Λ := by
      rintro ⟨y, hy⟩
      exact hne ⟨y, fun i => by simpa [Λ] using congrFun hy i⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    set μ : Fin r → K := fun i => f (Pi.single i 1) with hμ
    have hfμ : ∀ v : Fin r → K, f v = ∑ i, μ i * v i := by
      intro v
      have hv : v = ∑ i, v i • (Pi.single i (1 : K) : Fin r → K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, hμ, mul_comm]
    -- `μ ∘ Λ = 0`
    have hvan : ∀ y, ∑ i, μ i * dot (x i) y = 0 := by
      intro y
      have : f (Λ y) = 0 := by
        have h' := Submodule.mem_map_of_mem (f := f) (LinearMap.mem_range_self Λ y)
        rw [hmap] at h'
        simpa using h'
      simpa [hfμ, Λ] using this
    have hsum : ∑ i, μ i • x i = 0 := by
      apply hdot
      intro y
      simpa [map_sum] using hvan y
    exact hf (by rw [hfμ]; exact h μ hsum)

end Dual

section KernelDensity

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **LukaRank.kernel-density** (arXiv:1902.09830v2/main.tex L236, with the dot product of L237): `α` a multilinear form on
`G_ι`, `c` the distinguished ("last") coordinate and `dot` a nondegenerate bilinear form on `G_c`. Then there is a
multilinear `A : G_{ι∖c} → G_c` (a function of the full point that ignores coordinate `c` and is additive in every other
coordinate) with `α(x) = A(x_{ι∖c}) · x_c` for all `x`, and `|{A = 0}| = (𝔼_x e_p(α(x))) |G_{ι∖c}|`, where `G_{ι∖c}` is
the slab `slab (univ.erase c) a` (any base point `a`). -/
theorem kernelDensity (c : ι) (α : (∀ i, G i) → ZMod p) (hα : IsFormOn p Finset.univ α)
    (dot : G c →ₗ[ZMod p] G c →ₗ[ZMod p] ZMod p) (hdot : ∀ a, (∀ y, dot a y = 0) → a = 0)
    (a : ∀ i, G i) :
    ∃ A : (∀ i, G i) → G c, (∀ x y, (∀ i, i ≠ c → x i = y i) → A x = A y) ∧
      (∀ i, i ≠ c → ∀ (x : ∀ i, G i) (u v : G i),
        A (Function.update x i (u + v)) = A (Function.update x i u) + A (Function.update x i v)) ∧
      (∀ x, α x = dot (A x) (x c)) ∧
      (((slab (Finset.univ.erase c) a).filter fun x => A x = 0).card : ℂ) =
        bias p α * ((slab (Finset.univ.erase c) a).card : ℂ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hinj : ∀ a b : G c, (∀ t, dot a t = dot b t) → a = b := by
    intro a b h
    have := hdot (a - b) (fun y => by simp [h y])
    exact sub_eq_zero.1 this
  -- the functional `t ↦ α(x[c := t])`
  let ℓ : (∀ i, G i) → Module.Dual (ZMod p) (G c) := fun x =>
    AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (fun t => α (Function.update x c t))
      (fun u v => hα.2 c (Finset.mem_univ c) x u v))
  have hex : ∀ x, ∃ b : G c, dot b = ℓ x := fun x => exists_dot_vector dot hdot (ℓ x)
  let A : (∀ i, G i) → G c := fun x => (hex x).choose
  have hA : ∀ x t, dot (A x) t = α (Function.update x c t) := fun x t => by
    have := congrArg (fun f => f t) (hex x).choose_spec
    simpa [ℓ] using this
  have hA0 : ∀ x, A x = 0 ↔ ∀ t, α (Function.update x c t) = 0 := by
    intro x
    constructor
    · intro h t; rw [← hA, h]; simp
    · intro h; exact hdot _ fun y => by rw [hA]; exact h y
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    refine hinj _ _ fun t => ?_
    rw [hA, hA]
    congr 1
    funext i
    by_cases hi : i = c
    · subst hi; simp
    · simp [Function.update_of_ne hi, hxy i hi]
  · intro i hi x u v
    refine hinj _ _ fun t => ?_
    rw [map_add, LinearMap.add_apply, hA, hA, hA, Function.update_comm hi, Function.update_comm hi,
      Function.update_comm hi]
    exact hα.2 i (Finset.mem_univ i) _ u v
  · intro x
    rw [hA, Function.update_eq_self]
  · -- the count
    have hsplit := sum_ep_slab_split (p := p) a (Finset.mem_univ c) (fun _ => 0) α (fun _ _ => rfl)
      (fun x u v => hα.2 c (Finset.mem_univ c) x u v)
    simp only [ep_zero, one_mul, zero_add] at hsplit
    have hbias : bias p α = (∑ x ∈ slab Finset.univ a, ep p (α x)) / ((slab Finset.univ a).card : ℂ) := by
      rw [← sbias_univ a, sbias_eq_sum_div]
    rw [slab_univ] at hbias hsplit
    have hcard := card_slab_split (G := G) a (J := Finset.univ) (Finset.mem_univ c)
    rw [slab_univ] at hcard
    have hpos : ((slab (Finset.univ.erase c) a).card : ℂ) ≠ 0 := by
      exact_mod_cast (card_slab_pos _ a).ne'
    have hGpos : (Fintype.card (G c) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hs : ∑ x ∈ Finset.univ, ep p (α x) =
        (Fintype.card (G c) : ℂ) * (((slab (Finset.univ.erase c) a).filter fun x => A x = 0).card : ℂ) := by
      rw [hsplit, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : A x = 0
      · rw [if_pos ((hA0 x).1 hx), if_pos hx]; simp
      · rw [if_neg (fun h => hx ((hA0 x).2 h)), if_neg hx]; simp
    rw [hbias, hs]
    have : ((Finset.univ : Finset (∀ i, G i)).card : ℂ) =
        ((slab (Finset.univ.erase c) a).card : ℂ) * (Fintype.card (G c) : ℂ) := by
      rw [Finset.card_univ]
      have := hcard
      rw [Finset.card_univ] at this
      exact_mod_cast this
    rw [this]
    field_simp

end KernelDensity

end RestrictedAPInverse.Rank
