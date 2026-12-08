module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# [Mil26] `multbogstep`: the binary-tree composition

The combinatorial heart of the "Moreover" clause of `multbogstep` (arXiv:2609.33733v2/multihom2.tex L1432-L1436, L1642-L1648).

Abstract setting (`TreeSetting`): an ambient finite abelian group `Γ` (the group `U`, or `G_0`), a set `W` (the points
`G_{[k]}`), a group `H`, a predicate `Var r S` ("`S ⊆ W` is a variety of codimension `≤ r`"), monotone in `r`, with `Var 0 univ`
and closed under intersection with additive codimension, and `T` rounds: round `t < T` turns the system `φ t : Γ → W → H` on the
set `A t` into the system `φ (t+1)` on `A (t+1)`, with domains `Dm (t+1) a`, such that for each `a ∈ A (t+1)` fewer than
`|Γ|/2` points `x` fail `Good t a x`: `x + a, x ∈ A t` and `φ (t+1) a = φ t (x+a) - φ t x` on some variety `S ⊆ Dm (t+1) a` of
codimension `≤ ρ t` (this is exactly the per-step relation of the `inductivemlbogstep` output).

Leaves of the tree are indexed by binary strings `Fin t → Bool`, with sign `(-1)^{#true}`.  `multbog_tree`: for `a ∈ A T`
there are at least `4^{-(2^T - 1)} |Γ|^{2^T - 1}` tuples `y : (Fin T → Bool) → Γ` with entries in `A 0`, tree-signed sum `a`,
such that `φ T a = ∑ sgn(b) φ 0 (y b)` on a variety `S ⊆ Dm T a` with `Var ((2^T - 1) R) S` if all `ρ t ≤ R`
(`cod (t+1) = ρ t + 2 cod t`, `cod T = ∑_{t<T} 2^{T-1-t} ρ t`).

This file does not use the multilinear-variety machinery; the instantiation is in `MultBogVar.lean`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace RestrictedAPInverse.Mil26F.MultBog

/-- The sign of the leaf `b`: `(-1)^{#{i | b i = true}}`. -/
def sgn {t : ℕ} (b : Fin t → Bool) : ℤ := ∏ i, if b i then (-1 : ℤ) else 1

lemma sgn_zero (b : Fin 0 → Bool) : sgn b = 1 := by simp [sgn]

lemma sgn_cons_false {t : ℕ} (b : Fin t → Bool) : sgn (Fin.cons false b : Fin (t + 1) → Bool) = sgn b := by
  simp [sgn, Fin.prod_univ_succ]

lemma sgn_cons_true {t : ℕ} (b : Fin t → Bool) : sgn (Fin.cons true b : Fin (t + 1) → Bool) = - sgn b := by
  simp [sgn, Fin.prod_univ_succ]

/-- Sum over the leaves of a tree of depth `t + 1`, split by the first bit. -/
lemma sum_leaves_succ {M : Type*} [AddCommMonoid M] {t : ℕ} (f : (Fin (t + 1) → Bool) → M) :
    ∑ b, f b = ∑ b : Fin t → Bool, f (Fin.cons false b) + ∑ b : Fin t → Bool, f (Fin.cons true b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

section Setting

variable {Γ W H : Type} [AddCommGroup Γ] [Fintype Γ] [AddCommGroup H]

/-- The join of two trees of depth `t`. -/
def joinT {t : ℕ} (u v : (Fin t → Bool) → Γ) : (Fin (t + 1) → Bool) → Γ :=
  fun b => if b 0 then v (Fin.tail b) else u (Fin.tail b)

lemma joinT_cons_false {t : ℕ} (u v : (Fin t → Bool) → Γ) (b : Fin t → Bool) :
    joinT u v (Fin.cons false b) = u b := by simp [joinT]

lemma joinT_cons_true {t : ℕ} (u v : (Fin t → Bool) → Γ) (b : Fin t → Bool) :
    joinT u v (Fin.cons true b) = v b := by simp [joinT]

lemma joinT_inj {t : ℕ} {u v u' v' : (Fin t → Bool) → Γ} (h : joinT u v = joinT u' v') : u = u' ∧ v = v' :=
  ⟨funext fun b => by simpa [joinT_cons_false] using congrFun h (Fin.cons false b),
   funext fun b => by simpa [joinT_cons_true] using congrFun h (Fin.cons true b)⟩

/-- The tree-signed sum of the leaves. -/
def ssum {t : ℕ} (y : (Fin t → Bool) → Γ) : Γ := ∑ b, sgn b • y b

lemma ssum_joinT {t : ℕ} (u v : (Fin t → Bool) → Γ) : ssum (joinT u v) = ssum u - ssum v := by
  unfold ssum
  rw [sum_leaves_succ]
  simp only [joinT_cons_false, joinT_cons_true, sgn_cons_false, sgn_cons_true, neg_smul, Finset.sum_neg_distrib]
  abel

/-- The abstract data of `T` rounds. -/
structure TreeSetting (T : ℕ) (Γ W H : Type) [AddCommGroup Γ] [Fintype Γ] [AddCommGroup H] where
  /-- "`S` is a variety of codimension `≤ r`". -/
  Var : ℕ → Set W → Prop
  Var_zero : Var 0 Set.univ
  Var_mono : ∀ {r r' S}, r ≤ r' → Var r S → Var r' S
  Var_inter : ∀ {r r' S S'}, Var r S → Var r' S' → Var (r + r') (S ∩ S')
  /-- The systems: `φ 0` is the input, `φ (t+1)` the output of round `t`. -/
  φ : ℕ → Γ → W → H
  /-- The sets of admissible points. -/
  A : ℕ → Finset Γ
  /-- The domains. -/
  Dm : ℕ → Γ → Set W
  Dm_zero : ∀ a, Dm 0 a = Set.univ
  /-- The per-round codimension bounds. -/
  ρ : ℕ → ℕ

namespace TreeSetting

variable {T : ℕ} (D : TreeSetting T Γ W H)

/-- The total codimension of the tree of depth `t`: `cod (t+1) = ρ t + 2 cod t`. -/
def cod : ℕ → ℕ
  | 0 => 0
  | t + 1 => D.ρ t + cod t + cod t

/-- `x` is good for `a` at round `t`: `x + a, x ∈ A t` and the per-step relation holds on a variety. -/
def Good (t : ℕ) (a x : Γ) : Prop :=
  x + a ∈ D.A t ∧ x ∈ D.A t ∧ ∃ S, D.Var (D.ρ t) S ∧ S ⊆ D.Dm (t + 1) a ∧
    ∀ w ∈ S, D.φ (t + 1) a w = D.φ t (x + a) w - D.φ t x w

/-- The tuples of depth `t` for `a`. -/
def Valid (t : ℕ) (a : Γ) (y : (Fin t → Bool) → Γ) : Prop :=
  (∀ b, y b ∈ D.A 0) ∧ ssum y = a ∧
    ∃ S, D.Var (D.cod t) S ∧ S ⊆ D.Dm t a ∧ ∀ w ∈ S, D.φ t a w = ∑ b, sgn b • D.φ 0 (y b) w

open Classical in
lemma valid_join {t : ℕ} {a x : Γ} (hx : D.Good t a x) {u v : (Fin t → Bool) → Γ}
    (hu : D.Valid t (x + a) u) (hv : D.Valid t x v) : D.Valid (t + 1) a (joinT u v) := by
  obtain ⟨-, -, T, hT, hTD, hTe⟩ := hx
  obtain ⟨hu1, hu2, Su, hSu, hSuD, hSue⟩ := hu
  obtain ⟨hv1, hv2, Sv, hSv, hSvD, hSve⟩ := hv
  refine ⟨fun b => ?_, ?_, T ∩ Su ∩ Sv, D.Var_inter (D.Var_inter hT hSu) hSv, ?_, ?_⟩
  · by_cases h : b 0 = true
    · simp [joinT, h, hv1]
    · simp [joinT, h, hu1]
  · rw [ssum_joinT, hu2, hv2]; abel
  · exact fun w hw => hTD hw.1.1
  · intro w hw
    rw [hTe w hw.1.1, hSue w hw.1.2, hSve w hw.2, sum_leaves_succ]
    simp only [joinT_cons_false, joinT_cons_true, sgn_cons_false, sgn_cons_true, neg_smul, Finset.sum_neg_distrib]
    abel

open Classical in
/-- The number of valid tuples (as a real number). -/
noncomputable def numValid (t : ℕ) (a : Γ) : ℝ := ((Finset.univ.filter fun y => D.Valid t a y).card : ℝ)

open Classical in
lemma numValid_step {t : ℕ} {a : Γ} (L : ℝ) (hL : 0 ≤ L)
    (hgood : ∀ x, D.Good t a x → L ≤ D.numValid t (x + a) ∧ L ≤ D.numValid t x) :
    ((Finset.univ.filter fun x => D.Good t a x).card : ℝ) * (L * L) ≤ D.numValid (t + 1) a := by
  set Gd : Finset Γ := Finset.univ.filter fun x => D.Good t a x with hGd
  let Pr : Γ → Finset (((Fin t → Bool) → Γ) × ((Fin t → Bool) → Γ)) := fun x =>
    (Finset.univ.filter fun u => D.Valid t (x + a) u) ×ˢ (Finset.univ.filter fun v => D.Valid t x v)
  let R : Finset ((Fin (t + 1) → Bool) → Γ) := Gd.biUnion fun x => (Pr x).image fun q => joinT q.1 q.2
  have hRsub : R ⊆ Finset.univ.filter fun y => D.Valid (t + 1) a y := by
    intro y hy
    simp only [R, Finset.mem_biUnion, Finset.mem_image, hGd, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨x, hx, q, hq, rfl⟩ := hy
    simp only [Pr, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simpa using D.valid_join hx hq.1 hq.2
  have hdisj : (Gd : Set Γ).PairwiseDisjoint fun x => (Pr x).image fun q => joinT q.1 q.2 := by
    intro x hx x' hx' hne
    refine Finset.disjoint_left.2 fun y hy hy' => hne ?_
    simp only [Finset.mem_image, Pr, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    obtain ⟨q, hq, rfl⟩ := hy
    obtain ⟨q', hq', hqq⟩ := hy'
    obtain ⟨-, h2⟩ := joinT_inj hqq
    have e1 := hq.2.2.1
    have e2 := hq'.2.2.1
    rw [← e1, ← e2, ← h2]
  have hcardR : (R.card : ℝ) = ∑ x ∈ Gd, D.numValid t (x + a) * D.numValid t x := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.card_image_of_injective _ (fun q q' h => Prod.ext (joinT_inj h).1 (joinT_inj h).2)]
    simp [Pr, numValid, Finset.card_product]
  have h1 : ((Gd.card : ℝ)) * (L * L) ≤ ∑ x ∈ Gd, D.numValid t (x + a) * D.numValid t x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    have := hgood x (by simpa [hGd] using hx)
    exact mul_le_mul this.1 this.2 hL (hL.trans this.1)
  have h2 : (R.card : ℝ) ≤ D.numValid (t + 1) a := by
    unfold numValid
    exact_mod_cast Finset.card_le_card hRsub
  linarith

open Classical in
/-- **The tree count.**  Under the per-round hypothesis (fewer than `|Γ|/2` bad `x` for each `a ∈ A (t+1)`), for every `a ∈ A t`
at least `4^{-(2^t-1)} |Γ|^{2^t-1}` tuples are valid. -/
theorem numValid_ge (hr : ∀ t < T, ∀ a ∈ D.A (t + 1),
      2 * (Finset.univ.filter fun x => ¬ D.Good t a x).card < Fintype.card Γ) :
    ∀ t ≤ T, ∀ a ∈ D.A t,
      ((1 : ℝ) / 4) ^ (2 ^ t - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ t - 1) ≤ D.numValid t a := by
  intro t
  induction t with
  | zero =>
    intro _ a ha
    have : ((Finset.univ.filter fun y : (Fin 0 → Bool) → Γ => D.Valid 0 a y).card : ℝ) ≥ 1 := by
      have hmem : (fun _ => a : (Fin 0 → Bool) → Γ) ∈ Finset.univ.filter fun y => D.Valid 0 a y := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun b => ha, ?_, Set.univ, D.Var_zero, by rw [D.Dm_zero], fun w _ => ?_⟩
        · simp [ssum, sgn_zero]
        · simp [sgn_zero]
      exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
    simpa [numValid] using this
  | succ t ih =>
    intro ht a ha
    have hgood : ∀ x, D.Good t a x →
        ((1 : ℝ) / 4) ^ (2 ^ t - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ t - 1) ≤ D.numValid t (x + a) ∧
        ((1 : ℝ) / 4) ^ (2 ^ t - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ t - 1) ≤ D.numValid t x :=
      fun x hx => ⟨ih (by omega) _ hx.1, ih (by omega) _ hx.2.1⟩
    have hL : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ (2 ^ t - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ t - 1) := by positivity
    have hstep := D.numValid_step _ hL hgood
    have hbad := hr t (by omega) a ha
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Γ)) (fun x => D.Good t a x)
    simp only [Finset.card_univ] at hsum
    have hgd : (Fintype.card Γ : ℝ) ≤ 2 * ((Finset.univ.filter fun x => D.Good t a x).card : ℝ) := by
      have : Fintype.card Γ ≤ 2 * (Finset.univ.filter fun x => D.Good t a x).card := by omega
      exact_mod_cast this
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ t = m + 1 := ⟨2 ^ t - 1, by have := Nat.one_le_two_pow (n := t); omega⟩
    have e1 : 2 ^ (t + 1) - 1 = 2 * m + 1 := by rw [pow_succ]; omega
    rw [e1]
    rw [hm] at hstep
    simp only [Nat.add_sub_cancel] at hstep
    set N : ℝ := (Fintype.card Γ : ℝ)
    set g : ℝ := ((Finset.univ.filter fun x => D.Good t a x).card : ℝ)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hg : 0 ≤ g := Nat.cast_nonneg _
    have hq : 0 ≤ ((1 : ℝ) / 4) ^ m * N ^ m := by positivity
    calc ((1 : ℝ) / 4) ^ (2 * m + 1) * N ^ (2 * m + 1)
        = (N / 4) * (((1 : ℝ) / 4) ^ m * N ^ m * (((1 : ℝ) / 4) ^ m * N ^ m)) * 1 := by ring
      _ ≤ g * (((1 : ℝ) / 4) ^ m * N ^ m * (((1 : ℝ) / 4) ^ m * N ^ m)) := by
          have hp : 0 ≤ ((1 : ℝ) / 4) ^ m * N ^ m * (((1 : ℝ) / 4) ^ m * N ^ m) := mul_self_nonneg _
          nlinarith
      _ ≤ _ := hstep

lemma cod_le {R : ℕ} (hρ : ∀ t < T, D.ρ t ≤ R) : ∀ t ≤ T, D.cod t ≤ (2 ^ t - 1) * R := by
  intro t
  induction t with
  | zero => intro _; simp [cod]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := hρ t (by omega)
    have h3 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have e : (2 ^ (t + 1) - 1) * R = R + 2 * ((2 ^ t - 1) * R) := by
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ t = m + 1 := ⟨2 ^ t - 1, by omega⟩
      rw [pow_succ, hm]
      simp only [Nat.add_sub_cancel]
      rw [show (m + 1) * 2 - 1 = 2 * m + 1 by omega]
      ring
    simp only [cod]
    omega

open Classical in
/-- **The tree composition of `multbogstep`**: if for each round `t < T` and each `a ∈ A (t+1)` fewer than `|Γ|/2`
points `x` fail `Good t a x`, with codimension bounds `ρ t ≤ R`, then for every `a ∈ A T` at least
`4^{-(2^T-1)} |Γ|^{2^T-1}` tuples `y` of leaves, with entries in `A 0` and tree-signed sum `a`, satisfy
`φ T a = ∑ sgn(b) φ 0 (y b)` on a variety `S ⊆ Dm T a` of codimension `≤ (2^T - 1) R`. -/
theorem multbog_tree {R : ℕ} (hρ : ∀ t < T, D.ρ t ≤ R)
    (hr : ∀ t < T, ∀ a ∈ D.A (t + 1), 2 * (Finset.univ.filter fun x => ¬ D.Good t a x).card < Fintype.card Γ)
    (a : Γ) (ha : a ∈ D.A T) :
    ((1 : ℝ) / 4) ^ (2 ^ T - 1) * (Fintype.card Γ : ℝ) ^ (2 ^ T - 1) ≤
      ((Finset.univ.filter fun y : (Fin T → Bool) → Γ => (∀ b, y b ∈ D.A 0) ∧ ssum y = a ∧
        ∃ S, D.Var ((2 ^ T - 1) * R) S ∧ S ⊆ D.Dm T a ∧
          ∀ w ∈ S, D.φ T a w = ∑ b, sgn b • D.φ 0 (y b) w).card : ℝ) := by
  refine (D.numValid_ge hr T le_rfl a ha).trans ?_
  unfold numValid
  refine Nat.cast_le.2 (Finset.card_le_card fun y hy => ?_)
  obtain ⟨h1, h2, S, hS, hSD, hSe⟩ := (Finset.mem_filter.1 hy).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, S, D.Var_mono (D.cod_le hρ T le_rfl) hS, hSD, hSe⟩

end TreeSetting

end Setting

end RestrictedAPInverse.Mil26F.MultBog
