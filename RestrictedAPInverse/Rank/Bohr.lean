module

public import RestrictedAPInverse.Rank.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# External approximation of dense varieties (`BohrApprox`, `BohrApproxSim`; [LukaRank] L297-L314)

[LukaRank] approximates `{A = 0}` externally by `{φ = 0}` with `φ_i = A·h_i` for random `h_i ∈ H`. Here `H` is an
abstract finite `F_p`-vector space, so the dot product with `h_i` is replaced by a random linear functional
`ℓ_i ∈ H^*` (the same random model, without choosing a dot product): `φ_i = ℓ_i ∘ A`.

* `exists_functionals` (core): for any `A : X → H` on a finite set and every `s` there are `ℓ_1..ℓ_s ∈ H^*` with
  `{A = 0} ⊆ {ℓ ∘ A = 0}` and at most `p^{-s}|X|` further points in `{ℓ ∘ A = 0}`.
* `BohrApprox` ([LukaRank] L297): the case of a multiaffine `A`.
* `BohrApproxSim` ([LukaRank] L303): the printed proof applies the lemma to the auxiliary map
  `Φ(x, λ) = ∑ λ_i A_i(x)` on `G_{[k]} × F^r`; here the core lemma is applied to the finite set `G_{[k]} × F^r` directly.
  **Integer rounding (deviation from the printed statement):** the printed bound `s ≤ r + log_p ε⁻¹` cannot come from the
  proof when the right side is not an integer; the proof gives `s = ⌈r + log_p ε⁻¹⌉`, so `s < r + log_p ε⁻¹ + 1`,
  which is what is proved. It also needs `ε ≤ 1` (for `ε > p^r` the printed right side is negative).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section Core

variable {p : ℕ} [Fact p.Prime] {H : Type*} [AddCommGroup H] [Module (ZMod p) H] [Finite H]

instance : Finite (Module.Dual (ZMod p) H) := by
  have : Module.Finite (ZMod p) H := Module.Finite.of_finite
  have : Module.Finite (ZMod p) (Module.Dual (ZMod p) H) := Module.Finite.linearMap (ZMod p) (ZMod p) H (ZMod p)
  exact Module.finite_of_finite (ZMod p)

/-- For `v ≠ 0` exactly `|H^*|/p` functionals vanish at `v`. -/
lemma card_dual_vanishing {v : H} (hv : v ≠ 0) :
    Nat.card (Module.Dual (ZMod p) H) = p * Nat.card {ℓ : Module.Dual (ZMod p) H // ℓ v = 0} := by
  haveI : Fintype (Module.Dual (ZMod p) H) := Fintype.ofFinite _
  let e : Module.Dual (ZMod p) H →+ ZMod p := AddMonoidHom.mk' (fun ℓ => ℓ v) (fun a b => by simp)
  have hsurj : ∀ t : ZMod p, t ∈ Set.range e := by
    intro t
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual (ZMod p) H, ℓ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod p) v).1 hcon)
    refine ⟨(t / ℓ v) • ℓ, ?_⟩
    simp [e, hℓ]
  have h1 : Fintype.card (Module.Dual (ZMod p) H) = ∑ t : ZMod p, #{ℓ | e ℓ = t} := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := e) (t := Finset.univ) (fun _ _ => mem_univ _)]
  have h2 : ∀ t : ZMod p, #{ℓ | e ℓ = t} = #{ℓ | e ℓ = 0} := fun t =>
    AddMonoidHom.card_fiber_eq_of_mem_range e (hsurj t) (hsurj 0)
  have h3 : Fintype.card (ZMod p) = p := ZMod.card p
  rw [Nat.card_eq_fintype_card, h1]
  simp only [h2, Finset.sum_const, Finset.card_univ, h3, smul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [e]

/-- **Core of `BohrApprox`.** -/
theorem exists_functionals {X : Type*} [Fintype X] (A : X → H) (s : ℕ) :
    ∃ L : Fin s → Module.Dual (ZMod p) H,
      ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) ≤ ((p : ℝ) ^ s)⁻¹ * Fintype.card X := by
  haveI : Fintype (Module.Dual (ZMod p) H) := Fintype.ofFinite _
  set D : ℝ := (Fintype.card (Module.Dual (ZMod p) H) : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- number of `L` vanishing on a nonzero vector
  have hfib : ∀ v : H, v ≠ 0 →
      ((univ.filter fun L : Fin s → Module.Dual (ZMod p) H => ∀ i, L i v = 0).card : ℝ) * (p : ℝ) ^ s = D ^ s := by
    intro v hv
    have h1 := card_dual_vanishing (p := p) hv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 : (univ.filter fun L : Fin s → Module.Dual (ZMod p) H => ∀ i, L i v = 0) =
        Fintype.piFinset (fun _ : Fin s => univ.filter fun ℓ : Module.Dual (ZMod p) H => ℓ v = 0) := by
      ext L; simp [Fintype.mem_piFinset]
    rw [h2, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (D : ℝ) = (p : ℝ) * (#(univ.filter fun ℓ : Module.Dual (ZMod p) H => ℓ v = 0) : ℝ) := by
      rw [hD]; exact_mod_cast h1
    rw [h3, mul_pow]
    push_cast
    ring
  -- double counting
  set Nne : ℝ := ((univ.filter fun x : X => A x ≠ 0).card : ℝ) with hNne
  have hsum : ∑ L : Fin s → Module.Dual (ZMod p) H,
      ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) = Nne * (D ^ s / (p : ℝ) ^ s) := by
    have : ∀ L : Fin s → Module.Dual (ZMod p) H, ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) =
        ∑ x : X, if A x ≠ 0 ∧ ∀ i, L i (A x) = 0 then (1 : ℝ) else 0 := by
      intro L
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : A x ≠ 0 <;> by_cases h2 : ∀ i, L i (A x) = 0 <;> simp [h1, h2]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ x : X, (∑ L : Fin s → Module.Dual (ZMod p) H, if A x ≠ 0 ∧ ∀ i, L i (A x) = 0 then (1 : ℝ) else 0) =
        if A x ≠ 0 then D ^ s / (p : ℝ) ^ s else 0 := by
      intro x
      by_cases hx : A x ≠ 0
      · rw [Finset.sum_boole]
        have e : (univ.filter fun L : Fin s → Module.Dual (ZMod p) H => A x ≠ 0 ∧ ∀ i, L i (A x) = 0) =
            univ.filter fun L : Fin s → Module.Dual (ZMod p) H => ∀ i, L i (A x) = 0 := by
          ext L; simp [hx]
        rw [e, if_pos hx, eq_div_iff (by positivity)]
        exact hfib _ hx
      · simp [hx]
    simp only [this]
    rw [hNne, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : A x ≠ 0 <;> simp [hx]
  -- pigeonhole
  have hcardL : (Fintype.card (Fin s → Module.Dual (ZMod p) H) : ℝ) = D ^ s := by
    simp [hD]
  have hle : ∑ L : Fin s → Module.Dual (ZMod p) H,
      ((univ.filter fun x => (∀ i, L i (A x) = 0) ∧ A x ≠ 0).card : ℝ) ≤
        ∑ _L : Fin s → Module.Dual (ZMod p) H, ((p : ℝ) ^ s)⁻¹ * Fintype.card X := by
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL]
    have hNle : Nne ≤ Fintype.card X := by
      rw [hNne]; exact_mod_cast (Finset.card_le_univ _)
    have hpp : 0 < (p : ℝ) ^ s := by positivity
    have hDs : 0 < D ^ s := by positivity
    rw [show Nne * (D ^ s / (p : ℝ) ^ s) = D ^ s * (Nne * ((p : ℝ) ^ s)⁻¹) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ hDs.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNle (inv_nonneg.2 hpp.le)
  obtain ⟨L, -, hL⟩ := Finset.exists_le_of_sum_le univ_nonempty hle
  exact ⟨L, hL⟩

end Core

section Approx

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {H : Type*} [AddCommGroup H] [Module (ZMod p) H] [Finite H]

lemma isMultiaffine_comp_functional (L : Module.Dual (ZMod p) H) {A : (∀ i, G i) → H} (hA : IsMultiaffine A) :
    IsMultiaffine (fun x => L (A x)) := by
  intro d x a b c
  simp only [hA d x a b c, map_sub, map_add]

lemma isMultiaffine_pi {s : ℕ} {φ : (∀ i, G i) → (Fin s → ZMod p)} (h : ∀ i, IsMultiaffine (fun x => φ x i)) :
    IsMultiaffine φ := by
  intro d x a b c
  funext i
  simpa using h i d x a b c

lemma isMultilinearOnCoords_comp_functional (L : Module.Dual (ZMod p) H) {A : (∀ i, G i) → H} (J : Set ι)
    (hA : IsMultilinearOnCoords J Set.univ A) : IsMultilinearOnCoords J Set.univ (fun x => L (A x)) := by
  intro i hi x a b ha hb hab
  simp only [← map_add]
  exact congrArg L (hA i hi x a b ha hb hab)

/-- **LukaRank.BohrApprox** (arXiv:1902.09830v2/main.tex L297, proof L299-L301): approximating dense varieties
externally. For a multiaffine `A : G_{[k]} → H` (`H` a finite `F_p`-vector space) and every `s` there is a multiaffine
`φ : G_{[k]} → F_p^s` with `{A = 0} ⊆ {φ = 0}` and `|{φ = 0} ∖ {A = 0}| ≤ p^{-s}|G_{[k]}|`; and if `A` is linear in
the coordinates of `J` (for any set `J` of coordinates, e.g. a single coordinate `c`) so is `φ`. -/
theorem bohrApprox (A : (∀ i, G i) → H) (hA : IsMultiaffine A) (s : ℕ) :
    ∃ φ : (∀ i, G i) → (Fin s → ZMod p), IsMultiaffine φ ∧ {x | A x = 0} ⊆ {x | φ x = 0} ∧
      ((univ.filter fun x => φ x = 0 ∧ A x ≠ 0).card : ℝ) ≤ ((p : ℝ) ^ s)⁻¹ * Fintype.card (∀ i, G i) ∧
      ∀ J : Set ι, IsMultilinearOnCoords J Set.univ A → IsMultilinearOnCoords J Set.univ φ := by
  obtain ⟨L, hL⟩ := exists_functionals (p := p) A s
  refine ⟨fun x i => L i (A x), isMultiaffine_pi fun i => isMultiaffine_comp_functional (L i) hA,
    fun x hx => by
      funext i
      have : A x = 0 := hx
      simp [this], ?_, ?_⟩
  · convert hL using 3
    ext x
    simp [funext_iff]
  · intro J hJ i hi x a b ha hb hab
    funext j
    exact isMultilinearOnCoords_comp_functional (L j) J hJ i hi x a b ha hb hab

/-- **LukaRank.BohrApproxSim** (arXiv:1902.09830v2/main.tex L303, proof L305-L314): approximating dense varieties
simultaneously. For multiaffine `A_1..A_r : G_{[k]} → H` and `0 < ε ≤ 1` there are `s` and multiaffine
`φ_1..φ_r : G_{[k]} → F_p^s` such that for each `λ ∈ F_p^r`: `{λ·A = 0} ⊆ {λ·φ = 0}` and
`|{λ·φ = 0} ∖ {λ·A = 0}| ≤ ε|G_{[k]}|`. **Deviation (integer rounding):** the printed `s ≤ r + log_p ε⁻¹`
is replaced by `s < r + log_p ε⁻¹ + 1` (`s = ⌈r + log_p ε⁻¹⌉`), the bound that the printed proof yields; `ε ≤ 1` is
added since for `ε > p^r` the printed bound is negative. -/
theorem bohrApproxSim (r : ℕ) (A : Fin r → (∀ i, G i) → H) (hA : ∀ m, IsMultiaffine (A m)) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ s : ℕ, (s : ℝ) < r + Real.logb p ε⁻¹ + 1 ∧
      ∃ φ : Fin r → (∀ i, G i) → (Fin s → ZMod p), (∀ m, IsMultiaffine (φ m)) ∧
        ∀ lam : Fin r → ZMod p,
          {x | ∑ m, lam m • A m x = 0} ⊆ {x | ∑ m, lam m • φ m x = 0} ∧
          ((univ.filter fun x => ∑ m, lam m • φ m x = 0 ∧ ∑ m, lam m • A m x ≠ 0).card : ℝ) ≤
            ε * Fintype.card (∀ i, G i) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set y : ℝ := r + Real.logb p ε⁻¹ with hy
  have hlog : 0 ≤ Real.logb p ε⁻¹ := Real.logb_nonneg hp1 (one_le_inv_iff₀.2 ⟨hε, hε1⟩)
  have hy0 : 0 ≤ y := by rw [hy]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  refine ⟨⌈y⌉₊, Nat.ceil_lt_add_one hy0, ?_⟩
  set s := ⌈y⌉₊ with hs
  let Φ : (∀ i, G i) × (Fin r → ZMod p) → H := fun z => ∑ m, z.2 m • A m z.1
  obtain ⟨L, hL⟩ := exists_functionals (p := p) Φ s
  refine ⟨fun m x j => L j (A m x), fun m => isMultiaffine_pi fun j => isMultiaffine_comp_functional (L j) (hA m), ?_⟩
  intro lam
  have hφ : ∀ x, (∑ m, lam m • (fun j => L j (A m x)) : Fin s → ZMod p) = fun j => L j (Φ (x, lam)) := by
    intro x
    funext j
    simp [Φ, Finset.sum_apply, map_sum]
  simp only [hφ]
  refine ⟨fun x hx => ?_, ?_⟩
  · funext j
    have : Φ (x, lam) = 0 := hx
    simp [this]
  · -- counting
    have hcard : (Fintype.card ((∀ i, G i) × (Fin r → ZMod p)) : ℝ) = Fintype.card (∀ i, G i) * (p : ℝ) ^ r := by
      simp [Fintype.card_prod, ZMod.card]
    have h1 : ((univ.filter fun x : (∀ i, G i) => (fun j => L j (Φ (x, lam))) = 0 ∧ Φ (x, lam) ≠ 0).card : ℝ) ≤
        ((univ.filter fun z : (∀ i, G i) × (Fin r → ZMod p) => (∀ i, L i (Φ z) = 0) ∧ Φ z ≠ 0).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x => (x, lam)) ?_ ?_)
      · intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        exact ⟨fun i => by simpa using congrFun hx.1 i, hx.2⟩
      · intro x _ x' _ h
        exact (Prod.mk.inj h).1
    have h2 : (p : ℝ) ^ r * ε⁻¹ ≤ (p : ℝ) ^ s := by
      have : (p : ℝ) ^ y ≤ (p : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le (Nat.le_ceil y)
      rw [Real.rpow_natCast] at this
      refine le_trans (le_of_eq ?_) this
      rw [hy, Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_logb hp0 hp1.ne' (inv_pos.2 hε)]
    have h3 : ((p : ℝ) ^ s)⁻¹ * ((Fintype.card (∀ i, G i) : ℝ) * (p : ℝ) ^ r) ≤ ε * Fintype.card (∀ i, G i) := by
      have hps : 0 < (p : ℝ) ^ s := by positivity
      have hpr : 0 < (p : ℝ) ^ r := by positivity
      have h4 : (p : ℝ) ^ r ≤ ε * (p : ℝ) ^ s := by
        have := mul_le_mul_of_nonneg_left h2 hε.le
        calc (p : ℝ) ^ r = ε * ((p : ℝ) ^ r * ε⁻¹) := by field_simp
          _ ≤ _ := this
      have hc : (0 : ℝ) ≤ Fintype.card (∀ i, G i) := Nat.cast_nonneg _
      rw [inv_mul_le_iff₀ hps]
      calc (Fintype.card (∀ i, G i) : ℝ) * (p : ℝ) ^ r ≤ Fintype.card (∀ i, G i) * (ε * (p : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left h4 hc
        _ = (p : ℝ) ^ s * (ε * Fintype.card (∀ i, G i)) := by ring
    calc _ ≤ _ := h1
      _ ≤ ((p : ℝ) ^ s)⁻¹ * Fintype.card ((∀ i, G i) × (Fin r → ZMod p)) := hL
      _ ≤ _ := by rw [hcard]; exact h3

end Approx

end RestrictedAPInverse.Rank
