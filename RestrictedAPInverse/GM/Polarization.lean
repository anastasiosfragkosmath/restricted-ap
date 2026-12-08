module

public import RestrictedAPInverse.Multilinear.Variety
public import RestrictedAPInverse.Frozen.Definitions
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic

/-!
# [GM] §12.3: the polarization identity

The polarization claim ([GM] L4279, "we may use the polarization identity"); the source does not carry it out, it is proved here.

* `GM.alt_sum_diag` — the algebraic core: for a symmetric multilinear `σ` in `r` variables over `𝔽_p`,
  `∑_{S ⊆ [r]} (-1)^{r+|S|} σ(y + ∑_{i ∈ S} x_i, …) = r! σ(x_1, …, x_r)` (multilinear expansion over the maps
  `c : [r] → {y, x_1, …, x_r}`; the signed sum over supersets kills every `c` missing some `x_i`, the surviving `c` are the
  `r!` permutations, and `σ` is symmetric).
* `GM.fwdDiff`, `GM.fwdDiffIter` — the finite-difference operators `Δ_h g(y) = g(y + h) - g(y)` and `Δ_{x_1} ⋯ Δ_{x_m}`
  (not defined in the source); `GM.fwdDiffIter_eq` is the closed form `∑_{S ⊆ [m]} (-1)^{m+|S|} g(y + ∑_S x_i)`.
* `GM.exists_poly` — `g(z) = σ(z, …, z) / r!` is a polynomial (`MvPolynomial`) of total degree `≤ r`.
* `GM.polarization` — the claim itself; `GM.polarization_backward` — the same in the backward form used for the twist `f ω^{g}`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedAPInverse
namespace GM

section polA

/-- Weight lemma: the signed sum over the supersets of `U` is `1` if `U` is everything and `0` otherwise. -/
lemma sum_sign_superset_pow {r : ℕ} (U : Finset (Fin r)) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))), (if U ⊆ S then ((-1 : ℤ) ^ (r + S.card)) else 0) =
      if U = Finset.univ then 1 else 0 := by
  classical
  by_cases hU : U = Finset.univ
  · subst hU
    simp only [ite_true]
    rw [Finset.sum_eq_single Finset.univ]
    · simp [← two_mul, pow_mul]
    · intro S _ hS
      have : ¬ Finset.univ ⊆ S := fun h => hS (Finset.univ_subset_iff.1 h)
      simp [this]
    · simp
  · simp only [hU, ite_false]
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ U := by
      by_contra h
      exact hU (Finset.eq_univ_of_forall fun i => by_contra fun hi => h ⟨i, hi⟩)
    have hu : (Finset.univ : Finset (Finset (Fin r))) = (insert i0 (Finset.univ.erase i0)).powerset := by
      rw [Finset.insert_erase (Finset.mem_univ i0)]; exact Finset.powerset_univ.symm
    rw [hu, Finset.sum_powerset_insert (by simp)]
    have key : ∀ S ∈ (Finset.univ.erase i0).powerset,
        (if U ⊆ insert i0 S then ((-1 : ℤ) ^ (r + (insert i0 S).card)) else 0) =
          - (if U ⊆ S then ((-1 : ℤ) ^ (r + S.card)) else 0) := by
      intro S hS
      have hi0S : i0 ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
      have hsub : U ⊆ insert i0 S ↔ U ⊆ S := Finset.subset_insert_iff_of_notMem hi0
      rw [Finset.card_insert_of_notMem hi0S]
      by_cases hUS : U ⊆ S
      · simp only [hsub.2 hUS, hUS, ite_true]
        rw [← add_assoc, pow_succ]; ring
      · simp [hsub, hUS]
    rw [Finset.sum_congr rfl key, Finset.sum_neg_distrib]
    ring

/-- The set of `c : Fin r → Option (Fin r)` hitting every `some i` is the set of permutations. -/
lemma filter_surj_eq_image (r : ℕ) :
    (Finset.univ : Finset (Fin r → Option (Fin r))).filter
      (fun c => (Finset.univ.filter fun i => ∃ j, c j = some i) = Finset.univ) =
    (Finset.univ : Finset (Equiv.Perm (Fin r))).image (fun π => fun j => some (π j)) := by
  classical
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hc
    have hsurj : ∀ i, ∃ j, c j = some i := by
      intro i
      have : i ∈ (Finset.univ.filter fun i => ∃ j, c j = some i) := by rw [hc]; exact Finset.mem_univ i
      simpa using this
    have hnone : ∀ j, c j ≠ none := by
      intro j0 hj0
      have hsub : Finset.insertNone (Finset.univ : Finset (Fin r)) ⊆ Finset.univ.image c := by
        intro o ho
        rw [Finset.mem_image]
        rcases o with _ | i
        · exact ⟨j0, Finset.mem_univ _, hj0⟩
        · obtain ⟨j, hj⟩ := hsurj i
          exact ⟨j, Finset.mem_univ _, hj⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insertNone, Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := c)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    let d : Fin r → Fin r := fun j => (c j).get (Option.ne_none_iff_isSome.1 (hnone j))
    have hd : ∀ j, c j = some (d j) := fun j => (Option.some_get _).symm
    have hdsurj : Function.Surjective d := by
      intro i
      obtain ⟨j, hj⟩ := hsurj i
      refine ⟨j, ?_⟩
      have := hd j
      rw [hj] at this
      exact (Option.some.inj this).symm
    have hbij : Function.Bijective d := ⟨Finite.injective_iff_surjective.2 hdsurj, hdsurj⟩
    refine ⟨Equiv.ofBijective d hbij, ?_⟩
    funext j
    exact (hd j).symm
  · rintro ⟨π, rfl⟩
    apply Finset.eq_univ_of_forall
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
    exact ⟨π.symm i, by simp⟩

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Expansion of a multilinear form on a diagonal vector `y + ∑_{i ∈ S} x_i` over the maps `c : [r] → {y, x_1..x_r}`. -/
lemma diag_expand {r : ℕ} (σ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin r => V) (ZMod p))
    (x : Fin r → V) (y : V) (S : Finset (Fin r)) :
    σ (fun _ => y + ∑ i ∈ S, x i) =
      ∑ c : Fin r → Option (Fin r),
        if (Finset.univ.filter fun i => ∃ j, c j = some i) ⊆ S then
          σ (fun j => (c j).elim y x) else 0 := by
  classical
  have e : (fun _ : Fin r => y + ∑ i ∈ S, x i) =
      fun _ => ∑ o ∈ Finset.insertNone S, (o.elim y x : V) := by
    funext _
    simp [Finset.sum_insertNone]
  rw [e, MultilinearMap.map_sum_finset σ (fun _ (o : Option (Fin r)) => (o.elim y x : V)) (fun _ => Finset.insertNone S)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp only [Fintype.mem_piFinset, Finset.mem_insertNone, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.subset_iff]
  constructor
  · intro h i ⟨j, hj⟩
    exact h j i (by simp [hj])
  · intro h j i hi
    exact h (x := i) ⟨j, by simpa using hi⟩

/-- **Polarization identity, algebraic core**: for a symmetric multilinear `σ` in `r` variables,
`∑_{S ⊆ [r]} (-1)^{r+|S|} σ(y + ∑_{i ∈ S} x_i, …, y + ∑_{i ∈ S} x_i) = r! σ(x_1, …, x_r)`. -/
theorem alt_sum_diag {r : ℕ} (σ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin r => V) (ZMod p))
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (x : Fin r → V), σ (fun j => x (π j)) = σ x) (x : Fin r → V) (y : V) :
    ∑ S : Finset (Fin r), ((-1 : ℤ) ^ (r + S.card)) • σ (fun _ => y + ∑ i ∈ S, x i) =
      (r.factorial : ZMod p) * σ x := by
  classical
  simp only [diag_expand σ x y, Finset.smul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ c : Fin r → Option (Fin r),
      ∑ S : Finset (Fin r), ((-1 : ℤ) ^ (r + S.card)) •
        (if (Finset.univ.filter fun i => ∃ j, c j = some i) ⊆ S then σ (fun j => (c j).elim y x) else 0) =
      (if (Finset.univ.filter fun i => ∃ j, c j = some i) = Finset.univ then (1 : ℤ) else 0) •
        σ (fun j => (c j).elim y x) := by
    intro c
    rw [← sum_sign_superset_pow (Finset.univ.filter fun i => ∃ j, c j = some i), Finset.sum_smul]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : (Finset.univ.filter fun i => ∃ j, c j = some i) ⊆ S <;> simp [h]
  simp only [h1]
  have h2 : ∀ c : Fin r → Option (Fin r),
      (if (Finset.univ.filter fun i => ∃ j, c j = some i) = Finset.univ then (1 : ℤ) else 0) •
        σ (fun j => (c j).elim y x) =
      if (Finset.univ.filter fun i => ∃ j, c j = some i) = Finset.univ then σ (fun j => (c j).elim y x) else 0 := by
    intro c
    by_cases h : (Finset.univ.filter fun i => ∃ j, c j = some i) = Finset.univ <;> simp [h]
  simp only [h2]
  rw [← Finset.sum_filter, filter_surj_eq_image, Finset.sum_image]
  · have h3 : ∀ π : Equiv.Perm (Fin r), σ (fun j => ((fun j => some (π j)) j).elim y x) = σ x := by
      intro π
      exact hsym π x
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [nsmul_eq_mul]
  · intro π _ π' _ h
    refine Equiv.ext fun j => ?_
    have := congrFun h j
    simpa using this

end polA

section polB

variable {p : ℕ} [Fact p.Prime] {n r : ℕ}

/-- The diagonal value of a multilinear form in the coordinates of `z`. -/
lemma diag_coord (σ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin r => Fin n → ZMod p) (ZMod p))
    (z : Fin n → ZMod p) :
    σ (fun _ => z) = ∑ c : Fin r → Fin n, (∏ j, z (c j)) * σ (fun j => Pi.single (c j) 1) := by
  classical
  have e : (fun _ : Fin r => z) = fun _ => ∑ i ∈ (Finset.univ : Finset (Fin n)), z i • (Pi.single i (1 : ZMod p) : Fin n → ZMod p) := by
    funext _
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, MultilinearMap.map_sum_finset σ (fun _ (i : Fin n) => z i • (Pi.single i (1 : ZMod p) : Fin n → ZMod p))
    (fun _ => Finset.univ)]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

/-- `z ↦ σ(z, …, z) / r!` is a polynomial of total degree at most `r`. -/
theorem exists_poly (σ : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin r => Fin n → ZMod p) (ZMod p)) :
    ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ r ∧
      ∀ z, MvPolynomial.eval z g = (r.factorial : ZMod p)⁻¹ * σ (fun _ => z) := by
  classical
  refine ⟨∑ c : Fin r → Fin n, MvPolynomial.C ((r.factorial : ZMod p)⁻¹ * σ (fun j => Pi.single (c j) 1)) *
      ∏ j, MvPolynomial.X (c j), ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (MvPolynomial.X (c j) : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ ∑ _j : Fin r, 1 :=
          Finset.sum_le_sum fun j _ => (MvPolynomial.totalDegree_X _).le
      _ = r := by simp
  · intro z
    rw [diag_coord σ z, Finset.mul_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

end polB

section polC

variable {G F : Type*} [AddCommGroup G] [AddCommGroup F]

/-- The forward difference `Δ_h g(y) = g(y + h) - g(y)` (not defined in [GM]). -/
def fwdDiff (h : G) (g : G → F) : G → F := fun y => g (y + h) - g y

/-- `Δ_{x_1} ⋯ Δ_{x_m} g`. -/
def fwdDiffIter : (m : ℕ) → (Fin m → G) → (G → F) → (G → F)
  | 0, _, g => g
  | m + 1, x, g => fwdDiff (x 0) (fwdDiffIter m (Fin.tail x) g)

section sums

variable {ι : Type*} [DecidableEq ι]

/-- `∑_{S ⊆ s} (-1)^{|s|+|S|} g(y + ∑_{i ∈ S} x_i)`. -/
def diffSum (s : Finset ι) (x : ι → G) (g : G → F) (y : G) : F :=
  ∑ S ∈ s.powerset, ((-1 : ℤ) ^ (s.card + S.card)) • g (y + ∑ i ∈ S, x i)

omit [DecidableEq ι] in
lemma diffSum_empty (x : ι → G) (g : G → F) (y : G) : diffSum (∅ : Finset ι) x g y = g y := by
  simp [diffSum]

lemma diffSum_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (x : ι → G) (g : G → F) (y : G) :
    diffSum (insert a s) x g y = diffSum s x g (y + x a) - diffSum s x g y := by
  unfold diffSum
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
  have h1 : ∀ t ∈ s.powerset, ((-1 : ℤ) ^ (s.card + 1 + (insert a t).card)) • g (y + ∑ i ∈ insert a t, x i) =
      ((-1 : ℤ) ^ (s.card + t.card)) • g (y + x a + ∑ i ∈ t, x i) := by
    intro t ht
    have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
    have hs : y + ∑ i ∈ insert a t, x i = y + x a + ∑ i ∈ t, x i := by rw [Finset.sum_insert hat, add_assoc]
    rw [Finset.card_insert_of_notMem hat, hs]
    congr 1
    rw [show s.card + 1 + (t.card + 1) = (s.card + t.card) + 2 by ring, pow_add]
    simp
  have h2 : ∀ t ∈ s.powerset, ((-1 : ℤ) ^ (s.card + 1 + t.card)) • g (y + ∑ i ∈ t, x i) =
      - (((-1 : ℤ) ^ (s.card + t.card)) • g (y + ∑ i ∈ t, x i)) := by
    intro t _
    rw [show s.card + 1 + t.card = (s.card + t.card) + 1 by ring, pow_succ]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
  abel

lemma diffSum_map {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (s : Finset κ) (x : ι → G) (g : G → F) (y : G) :
    diffSum (s.map e) x g y = diffSum s (x ∘ e) g y := by
  induction s using Finset.induction_on generalizing y with
  | empty => simp [diffSum_empty]
  | insert a s ha ih =>
    rw [Finset.map_insert, diffSum_insert (by simpa using ha), diffSum_insert ha, ih, ih]
    rfl

end sums

/-- The closed form `Δ_{x_1} ⋯ Δ_{x_m} g(y) = ∑_{S ⊆ [m]} (-1)^{m+|S|} g(y + ∑_{i ∈ S} x_i)`. -/
lemma fwdDiffIter_eq (m : ℕ) (x : Fin m → G) (g : G → F) :
    fwdDiffIter m x g = diffSum (Finset.univ : Finset (Fin m)) x g := by
  induction m with
  | zero =>
    funext y
    simp [fwdDiffIter, diffSum_empty]
  | succ m ih =>
    funext y
    have hu : (Finset.univ : Finset (Fin (m + 1))) = insert 0 (Finset.univ.map (Fin.succEmb m)) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hu, diffSum_insert (by simp)]
    simp only [diffSum_map, fwdDiffIter, fwdDiff, ih]
    rfl

end polC

section final

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "𝔾" => (Fin n → ZMod p)

/-- **Polarization** ([GM] L4279), `r = k - 1` variables, `p ≥ k` (i.e. `r < p`),
`G = 𝔽_pⁿ`: for a symmetric multilinear form `σ : G^r → 𝔽_p` (additive in each coordinate, invariant under every
permutation of the coordinates) there is a polynomial `g : 𝔽_pⁿ → 𝔽_p` of total degree at most `r` (namely
`g(x) = σ(x, …, x) / r!`) with `Δ_{x_1} ⋯ Δ_{x_r} g(y) = σ(x_1, …, x_r)` for all `x, y`, where `Δ_h g(y) = g(y + h) - g(y)`
(`fwdDiffIter`; the source does not define `Δ`). -/
theorem polarization (r : ℕ) (hr : r < p) (σ : (Fin r → 𝔾) → ZMod p) (hσ : IsFormOn p Finset.univ σ)
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (a : Fin r → 𝔾), σ (fun j => a (π j)) = σ a) :
    ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ r ∧
      ∀ (x : Fin r → 𝔾) (y : 𝔾), fwdDiffIter r x (fun z => MvPolynomial.eval z g) y = σ x := by
  let σ' : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin r => 𝔾) (ZMod p) :=
    { toFun := σ
      map_update_add' := fun {D} x i a b => by
        obtain rfl := Subsingleton.elim D (instDecidableEqFin r)
        exact hσ.2 i (Finset.mem_univ i) x a b
      map_update_smul' := fun {D} x i c a => by
        obtain rfl := Subsingleton.elim D (instDecidableEqFin r)
        simpa using hσ.map_update_smul (Finset.mem_univ i) x c a }
  obtain ⟨g, hg, hev⟩ := exists_poly σ'
  refine ⟨g, hg, fun x y => ?_⟩
  have hne : (r.factorial : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd ((Nat.Prime.dvd_factorial (Fact.out : Nat.Prime p)).1 h) (by omega)
  rw [fwdDiffIter_eq]
  unfold diffSum
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ]
  have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin r))),
      ((-1 : ℤ) ^ (r + S.card)) • MvPolynomial.eval (y + ∑ i ∈ S, x i) g =
        (r.factorial : ZMod p)⁻¹ * (((-1 : ℤ) ^ (r + S.card)) • σ' (fun _ => y + ∑ i ∈ S, x i)) := by
    intro S _
    rw [hev, zsmul_eq_mul, zsmul_eq_mul]
    ring
  have hinv : ((r.factorial : ZMod p))⁻¹ * (r.factorial : ZMod p) = 1 := inv_mul_cancel₀ hne
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, alt_sum_diag σ' hsym x y, ← mul_assoc, hinv, one_mul]
  rfl

/-- The backward form of `polarization`, the one used for the twist `f' = f ω^{g}`
(applying the induction hypothesis, [GM] L4280): `∑_{I ⊆ [r]} (-1)^{|I|} g(x - ∑_{i ∈ I} a_i) = σ(a)`
for all `a, x` (the backward difference `∇_{a_1} ⋯ ∇_{a_r} g (x)`, `∇_a g(x) = g(x) - g(x - a)`). -/
theorem polarization_backward (r : ℕ) (hr : r < p) (σ : (Fin r → 𝔾) → ZMod p) (hσ : IsFormOn p Finset.univ σ)
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (a : Fin r → 𝔾), σ (fun j => a (π j)) = σ a) :
    ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ r ∧
      ∀ (a : Fin r → 𝔾) (x : 𝔾),
        ∑ I : Finset (Fin r), ((-1 : ℤ) ^ I.card) • MvPolynomial.eval (x - ∑ i ∈ I, a i) g = σ a := by
  classical
  obtain ⟨g, hg, hd⟩ := polarization p r hr σ hσ hsym
  refine ⟨g, hg, fun a x => ?_⟩
  have h := hd a (x - ∑ i, a i)
  rw [fwdDiffIter_eq] at h
  unfold diffSum at h
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [← h]
  refine (Fintype.sum_equiv (Function.Involutive.toPerm (fun I : Finset (Fin r) => Iᶜ) compl_involutive) _ _ ?_)
  intro I
  have h1 : x - ∑ i ∈ I, a i = x - ∑ i, a i + ∑ i ∈ Iᶜ, a i := by
    have := Finset.sum_compl_add_sum I a
    rw [← this]; abel
  have h2 : (-1 : ℤ) ^ I.card = (-1 : ℤ) ^ (r + (Iᶜ).card) := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hk : I.card ≤ r := by simpa using Finset.card_le_univ I
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hk
    rw [show r + (r - I.card) = I.card + 2 * d by omega, pow_add, pow_mul]
    simp
  show ((-1 : ℤ) ^ I.card) • MvPolynomial.eval (x - ∑ i ∈ I, a i) g =
    ((-1 : ℤ) ^ (r + (Iᶜ).card)) • MvPolynomial.eval (x - ∑ i, a i + ∑ i ∈ Iᶜ, a i) g
  rw [h1, h2]

end final

end GM
end RestrictedAPInverse
