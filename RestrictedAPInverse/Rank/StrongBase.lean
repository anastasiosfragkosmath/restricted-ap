module

public import RestrictedAPInverse.Rank.LinAlg
public import RestrictedAPInverse.Rank.Induction
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Base cases of the coupled induction of [LukaRank]
* `strongInv_zero`: `Strong(1)` (one variable): a multilinear form with positive bias vanishes (so `r = 0`); this is the
  case `k = 0` of the frozen statement, which the source (`k ≥ 2`) does not print;
* `strongInv_one` ([LukaRank] L270): `Strong(2)` by rank-nullity;
* `strongInv_imp_weakInv`: `Strong(k) ⇒ Weak(k)` (immediate: `{β = 0} ⊆ {α = 0}`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section BiasBound

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

/-- The bias has norm at most one. -/
lemma norm_bias_le_one (α : (∀ i, G i) → ZMod p) : ‖bias p α‖ ≤ 1 := by
  unfold bias
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  simp [norm_ep]

lemma bias_re_le_one (α : (∀ i, G i) → ZMod p) : (bias p α).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_bias_le_one α)

/-- `log_p(p/c) ≥ 0` whenever `0 < c ≤ 1`: used to see that the right-hand side of the size bound is nonnegative. -/
lemma logb_div_nonneg {p : ℕ} [Fact p.Prime] {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    1 ≤ Real.logb p (p / c) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Real.le_logb_iff_rpow_le hp1 (div_pos hp0 hc), Real.rpow_one, le_div_iff₀ hc]
  nlinarith

end BiasBound

/-- `Strong(1)`, the case `k = 0` of the frozen statement: a linear form of positive bias is `0`. -/
theorem strongInv_zero : StrongInv 0 := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro p _ G _ _ _ α hα c hc hcb
  have : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  obtain ⟨dot, hdot, -⟩ := exists_dot (ZMod p) (G (Fin.last 0))
  have hz : ∀ x, α x = 0 := by
    intro x
    obtain ⟨A, -, -, hA3, hA4⟩ := kernelDensity (Fin.last 0) α hα dot hdot x
    have hslab : slab (Finset.univ.erase (Fin.last 0)) x = {x} := by
      ext y
      simp only [mem_slab, Finset.mem_singleton]
      constructor
      · intro h
        funext i
        exact h i (fun hmem => (Finset.mem_erase.1 hmem).1 (Fin.ext (by have := i.2; simp)))
      · rintro rfl i hi; rfl
    rw [hslab] at hA4
    have hAx : A x = 0 := by
      by_contra hne
      have h0 : (({x} : Finset (∀ i, G i)).filter fun y => A y = 0) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; exact hne
      rw [h0] at hA4
      have hb : bias p α = 0 := by simpa using hA4.symm
      have := congrArg Complex.re hb
      simp only [Complex.zero_re] at this
      linarith
    rw [hA3, hAx]; simp
  have h1 := logb_div_nonneg (p := p) hc (hcb.trans (bias_re_le_one α))
  refine ⟨0, by simp; linarith, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simp [hz x]⟩

/-- **Base case `Strong(2)`** ([LukaRank] L270): `Strong(2)` (`= StrongInv 1`, two variables) by rank-nullity,
with `C = D = 1`. -/
theorem strongInv_one : StrongInv 1 := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro p _ G _ _ _ α hα c hc hcb
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : ∀ i, Module.Finite (ZMod p) (G i) := fun i => Module.Finite.of_finite
  obtain ⟨dot, hdot, -⟩ := exists_dot (ZMod p) (G (Fin.last 1))
  set a : ∀ i, G i := 0 with ha
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := kernelDensity (Fin.last 1) α hα dot hdot a
  have h0ne : (0 : Fin (1 + 1)) ≠ Fin.last 1 := by decide
  have hi0 : ∀ i : Fin (1 + 1), i ≠ Fin.last 1 → i = 0 := fun i hi => Fin.ext (by
    have := i.2
    have h1 : i.val ≠ 1 := fun h => hi (Fin.ext (by simpa using h))
    simp; omega)
  have hi1 : ∀ i : Fin (1 + 1), i ∉ ({0} : Finset (Fin (1 + 1))) → i = Fin.last 1 := fun i hi => by
    by_contra hne
    exact hi (by simp [hi0 i hne])
  let T : G 0 →ₗ[ZMod p] G (Fin.last 1) :=
    AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (fun u => A (Function.update a 0 u))
      (fun u v => hA2 0 h0ne a u v))
  have hTapp : ∀ u, T u = A (Function.update a 0 u) := fun u => rfl
  have hAT : ∀ x, A x = T (x 0) := fun x => by
    rw [hTapp]
    exact hA1 x _ fun i hi => by rw [hi0 i hi]; simp
  -- counting
  have hJ : (Finset.univ.erase (Fin.last 1)).erase (0 : Fin (1 + 1)) = ∅ := by decide
  have hs : slab (∅ : Finset (Fin (1 + 1))) a = {a} := by
    ext x; simp [mem_slab, funext_iff, eq_comm]
  have hmem0 : (0 : Fin (1 + 1)) ∈ Finset.univ.erase (Fin.last 1) := by simp [h0ne]
  have hcardslab : (slab (Finset.univ.erase (Fin.last 1)) a).card = Fintype.card (G 0) := by
    have h := card_slab_split (G := G) a hmem0
    rw [hJ, hs] at h
    simpa using h
  have hfilt : ((slab (Finset.univ.erase (Fin.last 1)) a).filter fun x => A x = 0).card =
      (Finset.univ.filter fun u : G 0 => T u = 0).card := by
    rw [Finset.card_filter, Finset.card_filter]
    have h := sum_slab_split (M := ℕ) a hmem0 (fun x => if A x = 0 then 1 else 0)
    rw [h, hJ, hs, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hTapp]
  rw [hfilt, hcardslab] at hA4
  have hN : ((Finset.univ.filter fun u : G 0 => T u = 0).card : ℝ) = (bias p α).re * Fintype.card (G 0) := by
    have := congrArg Complex.re hA4
    simpa using this
  have hcN : c * Fintype.card (G 0) ≤ ((Finset.univ.filter fun u : G 0 => T u = 0).card : ℝ) := by
    rw [hN]
    exact mul_le_mul_of_nonneg_right hcb (Nat.cast_nonneg _)
  -- rank-nullity
  have hnull := LinearMap.finrank_range_add_finrank_ker T
  have hG : Fintype.card (G 0) = p ^ (Module.finrank (ZMod p) (LinearMap.range T) +
      Module.finrank (ZMod p) (LinearMap.ker T)) := by
    rw [hnull, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hK : (Finset.univ.filter fun u : G 0 => T u = 0).card = p ^ Module.finrank (ZMod p) (LinearMap.ker T) := by
    have h1 : Nat.card (LinearMap.ker T) = p ^ Module.finrank (ZMod p) (LinearMap.ker T) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  set r := Module.finrank (ZMod p) (LinearMap.range T) with hr
  set n := Module.finrank (ZMod p) (LinearMap.ker T) with hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpr : (p : ℝ) ^ r ≤ p / c := by
    rw [hG, hK] at hcN
    push_cast at hcN
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 n
    have h2 : c * (p : ℝ) ^ r ≤ 1 := by
      have : (c * (p : ℝ) ^ r) * (p : ℝ) ^ n ≤ 1 * (p : ℝ) ^ n := by
        calc (c * (p : ℝ) ^ r) * (p : ℝ) ^ n = c * (p : ℝ) ^ (r + n) := by ring
          _ ≤ (p : ℝ) ^ n := hcN
          _ = 1 * (p : ℝ) ^ n := by ring
      exact le_of_mul_le_mul_right this hpn
    rw [le_div_iff₀ hc]
    nlinarith
  have hrlog : (r : ℝ) ≤ Real.logb p (p / c) := by
    rw [Real.le_logb_iff_rpow_le hp1 (div_pos hp0 hc), Real.rpow_natCast]
    exact hpr
  -- the decomposition
  let b := Module.finBasis (ZMod p) (LinearMap.range T)
  refine ⟨r, by simpa using hrlog, fun _ => {0}, fun j x => b.repr (T.rangeRestrict (x 0)) j,
    fun j x => dot (b j : G (Fin.last 1)) (x (Fin.last 1)), ?_, ?_⟩
  · intro j
    refine ⟨⟨0, by simp⟩, by simp [h0ne.symm, Finset.subset_iff], ?_, ?_⟩
    · refine ⟨fun x y h => ?_, fun i hi x a b' => ?_⟩
      · simp [h 0 (by simp)]
      · have : i = 0 := by simpa using hi
        subst this
        simp
    · refine ⟨fun x y h => ?_, fun i hi x a b' => ?_⟩
      · show dot (b j : G (Fin.last 1)) (x (Fin.last 1)) = dot (b j : G (Fin.last 1)) (y (Fin.last 1))
        rw [h (Fin.last 1) (by simp [h0ne.symm])]
      · have := hi1 i (by simpa using hi)
        subst this
        simp
  · intro x
    have h1 : α x = dot (A x) (x (Fin.last 1)) := hA3 x
    have h2 : ((T.rangeRestrict (x 0) : LinearMap.range T) : G (Fin.last 1)) = T (x 0) := rfl
    have h3 := b.sum_repr (T.rangeRestrict (x 0))
    have h4 : T (x 0) = ∑ j, b.repr (T.rangeRestrict (x 0)) j • (b j : G (Fin.last 1)) := by
      conv_lhs => rw [show T (x 0) = ((T.rangeRestrict (x 0) : LinearMap.range T) : G (Fin.last 1)) from rfl, ← h3]
      rw [Submodule.coe_sum]
      simp
    rw [h1, hAT, h4]
    simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

/-- A point set with one element is internally approximated by the empty family of layers (`s = 0`). -/
lemma intApprox_of_subsingleton {Ω : Type*} [Fintype Ω] [Subsingleton Ω] {p : ℕ} (β : Ω → Fin 0 → ZMod p)
    (X : Set Ω) {ε : ℝ} (hε : 0 ≤ ε) : IntApprox β X ε := by
  by_cases h : ∃ x, x ∈ X
  · refine ⟨Finset.univ, fun x _ => ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := h
      rwa [Subsingleton.elim x x₀]
    · have : (Finset.univ.filter fun x : Ω => x ∈ X ∧ β x ∉ (Finset.univ : Finset (Fin 0 → ZMod p))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun x _ hx => hx.2 (Finset.mem_univ _)
      rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)
  · refine ⟨∅, fun x hx => by simp at hx, ?_⟩
    have : (Finset.univ.filter fun x : Ω => x ∈ X ∧ β x ∉ (∅ : Finset (Fin 0 → ZMod p))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx => h ⟨x, hx.1⟩
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)

lemma extApprox_of_subsingleton {Ω : Type*} [Fintype Ω] [Subsingleton Ω] {p : ℕ} (β : Ω → Fin 0 → ZMod p)
    (X : Set Ω) {ε : ℝ} (hε : 0 ≤ ε) : ExtApprox β X ε := by
  by_cases h : ∃ x, x ∈ X
  · refine ⟨Finset.univ, fun x _ => Finset.mem_univ _, ?_⟩
    have : (Finset.univ.filter fun x : Ω => β x ∈ (Finset.univ : Finset (Fin 0 → ZMod p)) ∧ x ∉ X).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      obtain ⟨x₀, hx₀⟩ := h
      exact fun x _ hx => hx.2 (by rwa [Subsingleton.elim x x₀])
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)
  · refine ⟨∅, fun x hx => absurd ⟨x, hx⟩ h, ?_⟩
    have : (Finset.univ.filter fun x : Ω => β x ∈ (∅ : Finset (Fin 0 → ZMod p)) ∧ x ∉ X).card = 0 := by
      simp
    rw [this]; simpa using mul_nonneg hε (Nat.cast_nonneg _)

/-- **Base case `Columns(1)`** (the source does not prove it; [LukaRank] L251-L256 for `k = 1`): `Columns(1)` (`ColumnsInv 0`).
The set of dense columns lives in the one-point product `G_∅`, so `s = 0` and the empty family of layers
(or the single layer) approximates it exactly. `D = 2` is chosen so that the size bound is nonnegative also for `ε > p`. -/
theorem columnsInv_zero : ColumnsInv 0 := by
  refine ⟨1, 2, one_pos, two_pos, ?_⟩
  intro p _ G _ _ _ ε hε r α hα S
  have hsub : Subsingleton (∀ i : Fin 0, G i.castSucc) := ⟨fun x y => funext fun i => Fin.elim0 i⟩
  refine ⟨0, ?_, fun _ j => Fin.elim0 j, fun d => Fin.elim0 d, ?_, ?_⟩
  · simp only [Nat.cast_zero, one_mul]
    rw [Real.rpow_two]; exact sq_nonneg _
  · exact intApprox_of_subsingleton _ _ hε.le
  · exact extApprox_of_subsingleton _ _ hε.le

theorem strongInv_imp_weakInv {k : ℕ} (h : StrongInv k) : WeakInv k := by
  obtain ⟨C, D, hC, hD, H⟩ := h
  refine ⟨C, D, hC, hD, ?_⟩
  intro p _ G _ _ _ α hα c hc hcb
  obtain ⟨r, hr, I, β, γ, hIβγ, hα'⟩ := H p G α hα c hc hcb
  refine ⟨r, hr, I, β, fun j => ⟨(hIβγ j).1, (hIβγ j).2.1, (hIβγ j).2.2.1⟩, fun x hx => ?_⟩
  rw [hα' x]
  exact Finset.sum_eq_zero fun j _ => by rw [hx j, zero_mul]

end RestrictedAPInverse.Rank
