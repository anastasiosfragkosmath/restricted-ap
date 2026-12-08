module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# [Mil26] Lemma `randomproductintersection`

Lemma `randomproductintersection` (arXiv:2609.33733v2/multihom2.tex L1351-L1372): `randomproductintersection`.

"Uniformly and independently at random" is counting over all choices `e = (e_{i,j}) ∈ ∏_i G_i^s`: the probability of an
event is the number of choices in it divided by `|∏_i G_i^s|`. The proof is the printed second-moment argument:
`Λ(e)` is the set of `λ ∈ (F_p^s ∖ {0})^k` with `(∑_j λ_{ij} e_{ij})_i ∈ X` (`Ncount`);

* the first moment is exact (`sum_Ncount`): for `λ` with all coordinates nonzero, `e ↦ (∑_j λ_{ij} e_{ij})_i` is a surjective
  homomorphism (`ptHom_surjective`), so its fibres have equal size (`card_fiber_mul_card`);
* for pairs `(λ, μ)` independent in every coordinate, the pair map is surjective onto `G_{[k]}²` (`pairHom_surjective`, by the
  explicit solution `two_solve` through a nonzero `2 × 2` minor), so the joint count is exact; the other pairs are bounded by
  the single count (`sum_Ncount_sq`), and there are at most `k(p-1)(p^s-1)^{2k-1}` of them (`card_dep_le`);
* Chebyshev (`cheb_zero`) bounds the probability that `Λ(e) = ∅`.

Deviation from the printed statement: none in substance. The density `α` is read as `|X| ≥ α|G_{[k]}|` (the bound is monotone
in `α`); `Λ ≠ ∅` implies `X ∩ E_1 × ⋯ × E_k ≠ ∅`, which is all that is proved, as in the source. The hypothesis `1 ≤ s` is "s a
positive integer". The bound proved is in fact `k(p-1)α⁻¹/(p^s-1)`, which implies the printed `4pkα⁻¹/(p^s-1)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset

section Fibre

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]

open Classical in
/-- The fibres of a surjective homomorphism between finite groups have equal size. -/
lemma card_fiber_mul_card (f : A →+ B) (hf : Function.Surjective f) (b : B) :
    (Finset.univ.filter fun a => f a = b).card * Fintype.card B = Fintype.card A := by
  classical
  have h : ∀ b' : B, (Finset.univ.filter fun a => f a = b').card =
      (Finset.univ.filter fun a => f a = b).card := by
    intro b'
    obtain ⟨a₀, ha₀⟩ := hf b'
    obtain ⟨a₁, ha₁⟩ := hf b
    refine Finset.card_bij (fun a _ => a - a₀ + a₁) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_add, map_sub, ha, ha₀, ha₁]; abel
    · intro a _ a' _ h
      simpa using h
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
      refine ⟨a' - a₁ + a₀, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, map_sub, ha', ha₁, ha₀]; abel
  have := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset A)) (t := Finset.univ)
    (fun a _ => Finset.mem_univ _)
  rw [Finset.card_univ] at this
  rw [this, Finset.sum_congr rfl fun b' _ => h b']
  simp [mul_comm]

open Classical in
/-- The number of `a` with `f a ∈ T`, for a surjective homomorphism `f`. -/
lemma card_preimage_mul_card (f : A →+ B) (hf : Function.Surjective f) (T : Finset B) :
    (Finset.univ.filter fun a => f a ∈ T).card * Fintype.card B = T.card * Fintype.card A := by
  classical
  have : (Finset.univ.filter fun a => f a ∈ T) =
      T.biUnion fun b => Finset.univ.filter fun a => f a = b := by
    ext a; simp
  rw [this, Finset.card_biUnion]
  · rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun b _ => card_fiber_mul_card f hf b]
    simp
  · intro b _ b' _ hbb'
    rw [Function.onFun, Finset.disjoint_filter]
    intro a _ h1 h2
    exact hbb' (h1.symm.trans h2)

end Fibre

section Solve

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Two independent coefficient vectors `λ, μ ∈ F_p^s` can be realised with prescribed values: for all `u, v ∈ V`
there is `e : Fin s → V` with `∑ λ_j e_j = u` and `∑ μ_j e_j = v`. -/
lemma two_solve (l m : Fin s → ZMod p) (hl : l ≠ 0) (hm : ∀ t : ZMod p, m ≠ t • l) (u v : V) :
    ∃ e : Fin s → V, ∑ j, l j • e j = u ∧ ∑ j, m j • e j = v := by
  have hD : ∃ j j', l j * m j' - l j' * m j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hl
    apply hm (m j0 / l j0)
    funext j
    have := hcon j0 j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hj0]
    linear_combination this
  obtain ⟨j, j', hD⟩ := hD
  have hne : j ≠ j' := by
    rintro rfl
    exact hD (by ring)
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, r * (l j * m j' - l j' * m j) = 1 := ⟨_, inv_mul_cancel₀ hD⟩
  refine ⟨Pi.single j (r • (m j' • u - l j' • v)) + Pi.single j' (r • (-(m j • u) + l j • v)), ?_, ?_⟩
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp),
      Finset.sum_eq_single j' (by intro b _ hb; simp [hb]) (by simp)]
    simp
    match_scalars <;> first | ring1 | linear_combination hr
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp),
      Finset.sum_eq_single j' (by intro b _ hb; simp [hb]) (by simp)]
    simp
    match_scalars <;> first | ring1 | linear_combination hr

end Solve

section Pt

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)]

/-- The point `(∑_j λ_{ij} e_{ij})_i` of `G_{[k]}` determined by coefficients `λ` and vectors `e`. -/
def ptHom (l : ι → Fin s → ZMod p) : (∀ i, Fin s → G i) →+ (∀ i, G i) where
  toFun e i := ∑ j, l i j • e i j
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp [smul_add, Finset.sum_add_distrib]

lemma ptHom_apply (l : ι → Fin s → ZMod p) (e : ∀ i, Fin s → G i) (i : ι) :
    ptHom (p := p) l e i = ∑ j, l i j • e i j := rfl

lemma ptHom_surjective (l : ι → Fin s → ZMod p) (hl : ∀ i, l i ≠ 0) :
    Function.Surjective (ptHom (G := G) l) := by
  intro x
  have : ∀ i, ∃ e : Fin s → G i, ∑ j, l i j • e j = x i := by
    intro i
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hl i)
    refine ⟨Pi.single j ((l i j)⁻¹ • x i), ?_⟩
    rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
    simp only [Pi.single_eq_same]
    rw [smul_inv_smul₀ (by simpa using hj)]
  choose e he using this
  exact ⟨e, funext fun i => by rw [ptHom_apply, he]⟩

lemma pairHom_surjective (l m : ι → Fin s → ZMod p) (hl : ∀ i, l i ≠ 0)
    (hm : ∀ i (t : ZMod p), m i ≠ t • l i) :
    Function.Surjective ((ptHom (G := G) l).prod (ptHom (G := G) m)) := by
  rintro ⟨x, y⟩
  have : ∀ i, ∃ e : Fin s → G i, ∑ j, l i j • e j = x i ∧ ∑ j, m i j • e j = y i :=
    fun i => two_solve (l i) (m i) (hl i) (hm i) (x i) (y i)
  choose e he using this
  exact ⟨e, Prod.ext (funext fun i => by simp [ptHom_apply, (he i).1])
    (funext fun i => by simp [ptHom_apply, (he i).2])⟩

end Pt

section Count

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The nonzero coefficient vectors `F_p^s ∖ {0}`. -/
def nz (p s : ℕ) [Fact p.Prime] : Finset (Fin s → ZMod p) := Finset.univ.filter fun v => v ≠ 0

lemma card_nz : (nz p s).card = p ^ s - 1 := by
  classical
  unfold nz
  rw [Finset.filter_ne' Finset.univ (0 : Fin s → ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Finset.card_univ, ZMod.card]

/-- The coefficient tuples with every coordinate nonzero. -/
def Lam0 (p s : ℕ) (ι : Type*) [Fact p.Prime] [DecidableEq ι] [Fintype ι] : Finset (ι → Fin s → ZMod p) :=
  Fintype.piFinset fun _ => nz p s

lemma mem_Lam0 {l : ι → Fin s → ZMod p} : l ∈ Lam0 p s ι ↔ ∀ i, l i ≠ 0 := by
  simp [Lam0, Fintype.mem_piFinset, nz]

lemma card_Lam0 : (Lam0 p s ι).card = (p ^ s - 1) ^ Fintype.card ι := by
  simp [Lam0, Fintype.card_piFinset, card_nz]

/-- A pair `(λ, μ)` of coefficient tuples is *dependent* in coordinate `i` if `μ_i` is a multiple of `λ_i`. -/
def DepAt (i : ι) (l m : ι → Fin s → ZMod p) : Prop := ∃ t : ZMod p, m i = t • l i

open Classical in
lemma card_inner_le (i : ι) (l : ι → Fin s → ZMod p) (hl : l ∈ Lam0 p s ι) :
    ((Lam0 p s ι).filter fun m => DepAt i l m).card ≤ (p - 1) * (p ^ s - 1) ^ (Fintype.card ι - 1) := by
  classical
  have hli : l i ≠ 0 := mem_Lam0.1 hl i
  set S : Finset (Fin s → ZMod p) := (Finset.univ.erase (0 : ZMod p)).image fun t => t • l i with hS
  have hSsub : S ⊆ nz p s := by
    intro v hv
    simp only [hS, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
    exact smul_ne_zero ht hli
  have hScard : S.card ≤ p - 1 := by
    refine (Finset.card_image_le).trans ?_
    simp [ZMod.card]
  have hsub : ((Lam0 p s ι).filter fun m => DepAt i l m) ⊆
      Fintype.piFinset (Function.update (fun _ : ι => nz p s) i S) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hm0, t, ht⟩ := hm
    rw [Fintype.mem_piFinset]
    intro i'
    by_cases hi' : i' = i
    · subst hi'
      simp only [Function.update_self, hS, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨t, ?_, ht.symm⟩
      rintro rfl
      exact (mem_Lam0.1 hm0 i') (by simpa using ht)
    · simp only [Function.update_of_ne hi']
      exact (Fintype.mem_piFinset.1 hm0) i'
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (g := fun _ => (nz p s).card) (by
    intro i' hi'
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hi')])]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, card_nz]
  exact Nat.mul_le_mul hScard le_rfl

open Classical in
lemma card_dep_le_aux (i : ι) :
    (((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
      DepAt i pr.1 pr.2).card ≤ (p - 1) * (p ^ s - 1) ^ (2 * Fintype.card ι - 1) := by
  classical
  have hk : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [Finset.card_filter, Finset.sum_product]
  have : ∀ l ∈ Lam0 p s ι, (∑ m ∈ Lam0 p s ι, if DepAt i (l, m).1 (l, m).2 then 1 else 0) ≤
      (p - 1) * (p ^ s - 1) ^ (Fintype.card ι - 1) := by
    intro l hl
    have := card_inner_le (p := p) (s := s) i l hl
    rw [Finset.card_filter] at this
    exact this
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, card_Lam0, smul_eq_mul]
  have : (p ^ s - 1) ^ Fintype.card ι * ((p - 1) * (p ^ s - 1) ^ (Fintype.card ι - 1)) =
      (p - 1) * (p ^ s - 1) ^ (2 * Fintype.card ι - 1) := by
    rw [mul_left_comm, ← pow_add]
    congr 2
    omega
  rw [this]

open Classical in
/-- The number of pairs `(λ, μ)` of nonzero-coordinate tuples that are dependent in some coordinate. -/
lemma card_dep_le :
    ((((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
      ∃ i, DepAt i pr.1 pr.2).card : ℝ) ≤
      Fintype.card ι * ((p - 1) * (p ^ s - 1) ^ (2 * Fintype.card ι - 1)) := by
  classical
  have hsub : (((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
      ∃ i, DepAt i pr.1 pr.2) ⊆
      Finset.univ.biUnion fun i : ι => ((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter
        fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) => DepAt i pr.1 pr.2 := by
    intro pr hpr
    rw [Finset.mem_filter] at hpr
    obtain ⟨h1, i, hi⟩ := hpr
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, h1, hi⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (∑ i : ι, (((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter
      fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) => DepAt i pr.1 pr.2).card) ≤
      ∑ _i : ι, (p - 1) * (p ^ s - 1) ^ (2 * Fintype.card ι - 1) :=
    Finset.sum_le_sum fun i _ => card_dep_le_aux i
  have h3 := h.trans h2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  have h4 : ((((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter
      fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) => ∃ i, DepAt i pr.1 pr.2).card : ℝ) ≤
      ((Fintype.card ι * ((p - 1) * (p ^ s - 1) ^ (2 * Fintype.card ι - 1)) : ℕ) : ℝ) := by
    exact_mod_cast h3
  refine h4.trans ?_
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hps : 1 ≤ p ^ s := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub hp, Nat.cast_sub hps]
  exact le_rfl

end Count

section Moment

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

variable (p) in
open Classical in
/-- The number of nonzero-coordinate coefficient tuples `λ` with `(∑ λ_{ij} e_{ij})_i ∈ X` (`|Λ|` of [Mil26] L1359). -/
def Ncount (X : Finset (∀ i, G i)) (e : ∀ i, Fin s → G i) : ℕ :=
  ((Lam0 p s ι).filter fun l => ptHom (p := p) l e ∈ X).card

open Classical in
lemma cnt_single (X : Finset (∀ i, G i)) (l : ι → Fin s → ZMod p) (hl : l ∈ Lam0 p s ι) :
    (Finset.univ.filter fun e : ∀ i, Fin s → G i => ptHom (p := p) l e ∈ X).card * Fintype.card (∀ i, G i) =
      X.card * Fintype.card (∀ i, Fin s → G i) := by
  convert card_preimage_mul_card (ptHom (p := p) (G := G) l) (ptHom_surjective (G := G) l (mem_Lam0.1 hl)) X

open Classical in
lemma cnt_indep (X : Finset (∀ i, G i)) (l m : ι → Fin s → ZMod p) (hl : l ∈ Lam0 p s ι)
    (h : ¬ ∃ i, DepAt i l m) :
    (Finset.univ.filter fun e : ∀ i, Fin s → G i => ptHom (p := p) l e ∈ X ∧ ptHom (p := p) m e ∈ X).card *
        Fintype.card (∀ i, G i) ^ 2 = X.card ^ 2 * Fintype.card (∀ i, Fin s → G i) := by
  have hm : ∀ i (t : ZMod p), m i ≠ t • l i := fun i t ht => h ⟨i, t, ht⟩
  have := card_preimage_mul_card ((ptHom (G := G) l).prod (ptHom (G := G) m))
    (pairHom_surjective (G := G) l m (mem_Lam0.1 hl) hm) (X ×ˢ X)
  simp only [Finset.mem_product, AddMonoidHom.prod_apply, Fintype.card_prod, Finset.card_product] at this
  rw [sq, sq]
  exact this

open Classical in
lemma sum_Ncount (X : Finset (∀ i, G i)) :
    (∑ e : ∀ i, Fin s → G i, Ncount p X e) * Fintype.card (∀ i, G i) =
      (Lam0 p s ι).card * X.card * Fintype.card (∀ i, Fin s → G i) := by
  unfold Ncount
  have : ∑ e : ∀ i, Fin s → G i, ((Lam0 p s ι).filter fun l => ptHom (p := p) l e ∈ X).card =
      ∑ l ∈ Lam0 p s ι, (Finset.univ.filter fun e : ∀ i, Fin s → G i => ptHom (p := p) l e ∈ X).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [this, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun l hl => cnt_single X l hl]
  simp [mul_assoc]

open Classical in
lemma Ncount_sq (X : Finset (∀ i, G i)) (e : ∀ i, Fin s → G i) :
    Ncount p X e ^ 2 = (((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter
      fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
        ptHom (p := p) pr.1 e ∈ X ∧ ptHom (p := p) pr.2 e ∈ X).card := by
  unfold Ncount
  rw [sq, ← Finset.card_product]
  congr 1
  ext pr
  simp [Finset.mem_product]
  tauto

open Classical in
lemma sum_Ncount_sq (X : Finset (∀ i, G i)) :
    (∑ e : ∀ i, Fin s → G i, Ncount p X e ^ 2) * Fintype.card (∀ i, G i) ^ 2 ≤
      (Lam0 p s ι).card ^ 2 * X.card ^ 2 * Fintype.card (∀ i, Fin s → G i) +
      (((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
          ∃ i, DepAt i pr.1 pr.2).card *
        (X.card * Fintype.card (∀ i, Fin s → G i) * Fintype.card (∀ i, G i)) := by
  set v := Fintype.card (∀ i, G i) with hv
  set Ω := Fintype.card (∀ i, Fin s → G i) with hΩ
  set Dset := ((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
          ∃ i, DepAt i pr.1 pr.2 with hDset
  have hswap : ∑ e : ∀ i, Fin s → G i, Ncount p X e ^ 2 =
      ∑ pr ∈ (Lam0 p s ι) ×ˢ (Lam0 p s ι),
        (Finset.univ.filter fun e : ∀ i, Fin s → G i =>
          ptHom (p := p) pr.1 e ∈ X ∧ ptHom (p := p) pr.2 e ∈ X).card := by
    simp only [Ncount_sq, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_mul]
  have hterm : ∀ pr ∈ (Lam0 p s ι) ×ˢ (Lam0 p s ι),
      (Finset.univ.filter fun e : ∀ i, Fin s → G i =>
        ptHom (p := p) pr.1 e ∈ X ∧ ptHom (p := p) pr.2 e ∈ X).card * v ^ 2 ≤
        (if pr ∈ Dset then X.card * Ω * v else 0) + X.card ^ 2 * Ω := by
    intro pr hpr
    rw [Finset.mem_product] at hpr
    by_cases hD : pr ∈ Dset
    · simp only [hD, ↓reduceIte]
      have h1 := cnt_single (p := p) X pr.1 hpr.1
      have h2 : (Finset.univ.filter fun e : ∀ i, Fin s → G i =>
          ptHom (p := p) pr.1 e ∈ X ∧ ptHom (p := p) pr.2 e ∈ X).card ≤
          (Finset.univ.filter fun e : ∀ i, Fin s → G i => ptHom (p := p) pr.1 e ∈ X).card :=
        Finset.card_le_card fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.1
      calc _ ≤ (Finset.univ.filter fun e : ∀ i, Fin s → G i => ptHom (p := p) pr.1 e ∈ X).card * v ^ 2 :=
            Nat.mul_le_mul_right _ h2
        _ = X.card * Ω * v := by rw [sq, ← mul_assoc, h1]
        _ ≤ _ := Nat.le_add_right _ _
    · simp only [hD, ↓reduceIte, zero_add]
      have hnd : ¬ ∃ i, DepAt i pr.1 pr.2 := fun h =>
        hD (by simp [hDset, Finset.mem_filter, Finset.mem_product, hpr, h])
      exact (cnt_indep (p := p) X pr.1 pr.2 hpr.1 hnd).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
    Finset.sum_const, Finset.sum_const, Finset.card_product]
  simp only [smul_eq_mul]
  have : (Lam0 p s ι).card * (Lam0 p s ι).card * (X.card ^ 2 * Ω) =
      (Lam0 p s ι).card ^ 2 * X.card ^ 2 * Ω := by
    ring
  rw [mul_comm Dset.card, this, add_comm]

end Moment

section Cheb

/-- Chebyshev: if `∑ N = m |Ω|` and `∑ N² ≤ m²|Ω| + R`, then `#{N = 0} m² ≤ R`. -/
lemma cheb_zero {Ω : Type*} [Fintype Ω] (N : Ω → ℝ) (m R : ℝ) (h1 : ∑ e, N e = m * Fintype.card Ω)
    (h2 : ∑ e, N e ^ 2 ≤ m ^ 2 * Fintype.card Ω + R) :
    ((Finset.univ.filter fun e => N e = 0).card : ℝ) * m ^ 2 ≤ R := by
  classical
  have hsum : ∑ e, (N e - m) ^ 2 = ∑ e, N e ^ 2 - m ^ 2 * Fintype.card Ω := by
    have : ∀ e, (N e - m) ^ 2 = N e ^ 2 - 2 * m * N e + m ^ 2 := fun e => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h3 : ((Finset.univ.filter fun e => N e = 0).card : ℝ) * m ^ 2 ≤ ∑ e, (N e - m) ^ 2 := by
    have : ((Finset.univ.filter fun e => N e = 0).card : ℝ) * m ^ 2 =
        ∑ e ∈ Finset.univ.filter fun e => N e = 0, (N e - m) ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ => m ^ 2)]
      · simp
      · intro e he
        simp [(Finset.mem_filter.1 he).2]
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => sq_nonneg _
  linarith

end Cheb

section Final

open Classical in
/-- **`Mil26.randomproductintersection`** ([Mil26] L1351-L1372, Lemma `randomproductintersection`): let
`e_{i,j} ∈ G_i` (`i ∈ ι`, `j ∈ [s]`, `s ≥ 1`) be chosen uniformly and independently, `E_i = ⟨e_{i,1}, …, e_{i,s}⟩`, and let
`X ⊆ G_{[k]}` have density `α` (`|X| ≥ α|G_{[k]}|`). Then `ℙ(X ∩ E_1 × ⋯ × E_k ≠ ∅) ≥ 1 - 4pkα⁻¹/(p^s - 1)`, stated as a
count over all choices `e ∈ ∏_i G_i^s`: the number of `e` with some `x ∈ X` such that `x_i ∈ E_i` for all `i` is at least
`(1 - 4pkα⁻¹/(p^s - 1))` times the number of all `e`. -/
theorem randomproductintersection (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
    (s : ℕ) (hs : 1 ≤ s) (α : ℝ) (hα : 0 < α) (X : Finset (∀ i, G i))
    (hX : α * Fintype.card (∀ i, G i) ≤ X.card) :
    (1 - 4 * p * Fintype.card ι * α⁻¹ / ((p : ℝ) ^ s - 1)) * (Fintype.card (∀ i, Fin s → G i) : ℝ) ≤
      ((Finset.univ.filter fun e : ∀ i, Fin s → G i =>
        ∃ x ∈ X, ∀ i, x i ∈ Submodule.span (ZMod p) (Set.range (e i))).card : ℝ) := by
  have hm1 : ((∑ e : ∀ i, Fin s → G i, Ncount p X e : ℕ) : ℝ) * (Fintype.card (∀ i, G i) : ℕ) =
      ((Lam0 p s ι).card : ℕ) * (X.card : ℕ) * (Fintype.card (∀ i, Fin s → G i) : ℕ) := by
    exact_mod_cast sum_Ncount (p := p) (s := s) X
  have hm2 : ((∑ e : ∀ i, Fin s → G i, Ncount p X e ^ 2 : ℕ) : ℝ) * (Fintype.card (∀ i, G i) : ℕ) ^ 2 ≤
      ((Lam0 p s ι).card : ℕ) ^ 2 * (X.card : ℕ) ^ 2 * (Fintype.card (∀ i, Fin s → G i) : ℕ) +
      ((((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
          ∃ i, DepAt i pr.1 pr.2).card : ℕ) *
        ((X.card : ℕ) * (Fintype.card (∀ i, Fin s → G i) : ℕ) * (Fintype.card (∀ i, G i) : ℕ)) := by
    exact_mod_cast sum_Ncount_sq (p := p) (s := s) X
  have hDle' := card_dep_le (p := p) (s := s) (ι := ι)
  set v : ℝ := ((Fintype.card (∀ i, G i) : ℕ) : ℝ) with hv
  set Ω : ℝ := ((Fintype.card (∀ i, Fin s → G i) : ℕ) : ℝ) with hΩ
  set x : ℝ := ((X.card : ℕ) : ℝ) with hx
  set k : ℕ := Fintype.card ι with hk
  have hvpos : 0 < v := by rw [hv]; exact_mod_cast Fintype.card_pos
  have hΩpos : 0 < Ω := by rw [hΩ]; exact_mod_cast Fintype.card_pos
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hX
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hps1 : (1 : ℝ) ≤ (p : ℝ) ^ s := one_le_pow₀ (by linarith)
  have hps2 : (2 : ℝ) ≤ (p : ℝ) ^ s := by
    calc (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ s := pow_le_pow_right₀ (by linarith) hs
  set q : ℝ := (p : ℝ) ^ s - 1 with hq
  have hqpos : 1 ≤ q := by rw [hq]; linarith
  have hL : (((Lam0 p s ι).card : ℕ) : ℝ) = q ^ k := by
    rw [card_Lam0]
    have : 1 ≤ p ^ s := Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub this]
    rfl
  set L : ℝ := (((Lam0 p s ι).card : ℕ) : ℝ) with hLdef
  have hLpos : 0 < L := by rw [hL]; positivity
  set D : ℝ := ((((Lam0 p s ι) ×ˢ (Lam0 p s ι)).filter fun pr : (ι → Fin s → ZMod p) × (ι → Fin s → ZMod p) =>
          ∃ i, DepAt i pr.1 pr.2).card : ℝ) with hD
  have hDnn : 0 ≤ D := Nat.cast_nonneg _
  have hDle : D ≤ k * ((p - 1) * q ^ (2 * k - 1)) := hDle'
  set m : ℝ := L * x / v with hm
  have hsum1 : ∑ e : ∀ i, Fin s → G i, (Ncount p X e : ℝ) = m * Fintype.card (∀ i, Fin s → G i) := by
    have : ∑ e : ∀ i, Fin s → G i, (Ncount p X e : ℝ) = ((∑ e : ∀ i, Fin s → G i, Ncount p X e : ℕ) : ℝ) := by
      push_cast; rfl
    rw [this]
    rw [hm]
    field_simp
    linarith [hm1]
  have hsum2 : ∑ e : ∀ i, Fin s → G i, (Ncount p X e : ℝ) ^ 2 ≤
      m ^ 2 * Fintype.card (∀ i, Fin s → G i) + D * x * Ω / v := by
    have : ∑ e : ∀ i, Fin s → G i, (Ncount p X e : ℝ) ^ 2 =
        ((∑ e : ∀ i, Fin s → G i, Ncount p X e ^ 2 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [this]
    rw [hm]
    have hv2 : 0 < v ^ 2 := by positivity
    rw [← sub_nonneg]
    have key : (L * x / v) ^ 2 * Ω + D * x * Ω / v -
        ((∑ e : ∀ i, Fin s → G i, Ncount p X e ^ 2 : ℕ) : ℝ) =
        (L ^ 2 * x ^ 2 * Ω + D * (x * Ω * v) -
          ((∑ e : ∀ i, Fin s → G i, Ncount p X e ^ 2 : ℕ) : ℝ) * v ^ 2) / v ^ 2 := by
      field_simp
    show 0 ≤ (L * x / v) ^ 2 * (Fintype.card (∀ i, Fin s → G i) : ℝ) + D * x * Ω / v - _
    rw [← hΩ, key]
    exact div_nonneg (by linarith [hm2]) hv2.le
  have hcheb := cheb_zero (fun e => (Ncount p X e : ℝ)) m (D * x * Ω / v) hsum1 hsum2
  set Z : ℝ := ((Finset.univ.filter fun e : ∀ i, Fin s → G i => (Ncount p X e : ℝ) = 0).card : ℝ) with hZ
  have hZnn : 0 ≤ Z := Nat.cast_nonneg _
  -- the event contains `{Ncount ≠ 0}`
  have hcov : Ω ≤ ((Finset.univ.filter fun e : ∀ i, Fin s → G i =>
        ∃ x ∈ X, ∀ i, x i ∈ Submodule.span (ZMod p) (Set.range (e i))).card : ℝ) + Z := by
    have hsub : (Finset.univ : Finset (∀ i, Fin s → G i)) ⊆
        (Finset.univ.filter fun e : ∀ i, Fin s → G i =>
          ∃ x ∈ X, ∀ i, x i ∈ Submodule.span (ZMod p) (Set.range (e i))) ∪
        (Finset.univ.filter fun e : ∀ i, Fin s → G i => (Ncount p X e : ℝ) = 0) := by
      intro e _
      by_cases h0 : (Ncount p X e : ℝ) = 0
      · exact Finset.mem_union_right _
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h0)
      · refine Finset.mem_union_left _ ?_
        have hne : Ncount p X e ≠ 0 := fun h => h0 (by simp [h])
        have : ((Lam0 p s ι).filter fun l => ptHom (p := p) l e ∈ X).Nonempty := by
          rw [← Finset.card_pos]; exact Nat.pos_of_ne_zero hne
        obtain ⟨l, hl⟩ := this
        rw [Finset.mem_filter] at hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨ptHom (p := p) l e, hl.2, fun i => ?_⟩
        rw [ptHom_apply]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ] at this
    have h' : ((Fintype.card (∀ i, Fin s → G i) : ℕ) : ℝ) ≤
        (((Finset.univ.filter fun e : ∀ i, Fin s → G i =>
          ∃ x ∈ X, ∀ i, x i ∈ Submodule.span (ZMod p) (Set.range (e i))).card : ℕ) : ℝ) +
        (((Finset.univ.filter fun e : ∀ i, Fin s → G i => (Ncount p X e : ℝ) = 0).card : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hZ]
    exact h'
  -- the bound on `Z`
  have hZ1 : Z * (L * x) ^ 2 ≤ D * x * Ω * v := by
    calc Z * (L * x) ^ 2 = (Z * (L * x / v) ^ 2) * v ^ 2 := by field_simp
      _ ≤ (D * x * Ω / v) * v ^ 2 := mul_le_mul_of_nonneg_right hcheb (sq_nonneg v)
      _ = D * x * Ω * v := by field_simp
  have hZ2 : Z * L ^ 2 * x ≤ D * Ω * v := by
    refine le_of_mul_le_mul_right ?_ hxpos
    calc Z * L ^ 2 * x * x = Z * (L * x) ^ 2 := by ring
      _ ≤ D * x * Ω * v := hZ1
      _ = D * Ω * v * x := by ring
  have hDq : D * q ≤ k * (p - 1) * L ^ 2 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have : (k : ℝ) = 0 := by exact_mod_cast hk0
      rw [this] at hDle ⊢
      have hD0 : D = 0 := le_antisymm (by simpa using hDle) hDnn
      rw [hD0]; simp
    · calc D * q ≤ (k * ((p - 1) * q ^ (2 * k - 1))) * q := mul_le_mul_of_nonneg_right hDle (by linarith)
        _ = k * (p - 1) * q ^ (2 * k) := by
          have : q ^ (2 * k) = q ^ (2 * k - 1) * q := by
            rw [← pow_succ]; congr 1; omega
          rw [this]; ring
        _ = k * (p - 1) * L ^ 2 := by rw [hL, ← pow_mul, mul_comm k 2]
  have hZ3 : Z * x * q ≤ k * (p - 1) * Ω * v := by
    have hL2 : 0 < L ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hL2
    calc Z * x * q * L ^ 2 = (Z * L ^ 2 * x) * q := by ring
      _ ≤ (D * Ω * v) * q := mul_le_mul_of_nonneg_right hZ2 (by linarith)
      _ = (D * q) * (Ω * v) := by ring
      _ ≤ (k * (p - 1) * L ^ 2) * (Ω * v) := mul_le_mul_of_nonneg_right hDq (by positivity)
      _ = k * (p - 1) * Ω * v * L ^ 2 := by ring
  have hZ4 : Z * α * q ≤ k * (p - 1) * Ω := by
    refine le_of_mul_le_mul_right ?_ hvpos
    calc Z * α * q * v = Z * (α * v) * q := by ring
      _ ≤ Z * x * q := by
          have : α * v ≤ x := hX
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hZnn) (by linarith)
      _ ≤ k * (p - 1) * Ω * v := hZ3
  have hZ5 : Z ≤ 4 * p * k * α⁻¹ / q * Ω := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have : 4 * p * k * α⁻¹ / q * Ω = (4 * p * k * Ω) / (α * q) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [hZ4, mul_nonneg hk0 hΩpos.le]
  have : (1 - 4 * p * Fintype.card ι * α⁻¹ / ((p : ℝ) ^ s - 1)) * (Fintype.card (∀ i, Fin s → G i) : ℝ) =
      Ω - 4 * p * k * α⁻¹ / q * Ω := by rw [hq, hk, hΩ]; ring
  rw [this]
  linarith

end Final

end RestrictedAPInverse.Mil26F
