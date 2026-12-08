module

public import RestrictedAPInverse.LowCodim.DenseColumns

/-!
# [LukaLowCodim] Theorem `weakinverse`: the base case
Base case of Theorem `weakinverse` (`arXiv:2512.14529v1/ml-vars.tex` L246): arity `1`. A variety in `G_1` is a
subspace `H` (the common kernel of its linear forms); if it has density `≥ c` it is the common kernel of
`R = dim G_1 - dim H ≤ log_p c⁻¹` linear forms. `weakinverse_base_case : WeakInv ι 1 1` (`K(1) = 1`; the printed "exactly
`log_p c⁻¹`" is `≤` here, since the density is only bounded below).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v

namespace RestrictedAPInverse.LowCodim

variable {ι : Type v} [DecidableEq ι] [Fintype ι]

open Classical in
/-- **Base case** ([LukaLowCodim] L246): Theorem `weakinverse` for arity `1` with `K(1) = 1`. -/
theorem weakinverse_base_case : WeakInv.{u, v} ι 1 1 := by
  intro p hp G hG1 hG2 hG3 S hS x₀ Ψ hΨ c hc hV
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hΨ' : ∀ f ∈ Ψ, ∃ I, IsFormOn p I f := fun f hf => (hΨ.2 f hf).imp fun I h => h.2
  -- the slab over the coordinate set `{i}` has `|G_i|` points
  have hΩ : (Rank.slab {i} x₀).card = Fintype.card (G i) := by
    have := Rank.card_slab_split (J := {i}) x₀ (j := i) (Finset.mem_singleton_self _)
    rw [Finset.erase_singleton] at this
    have h1 : (Rank.slab (∅ : Finset ι) x₀) = {x₀} := by
      ext y
      simp only [Rank.mem_slab, Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => by rw [h]⟩
    rw [h1] at this
    simpa using this
  have hΩpos : (0 : ℝ) < (Rank.slab {i} x₀).card := by
    exact_mod_cast Finset.card_pos.2 (Rank.slab_nonempty _ _)
  have hfpos : 0 < ((Rank.slab {i} x₀).filter (· ∈ zeroOf Ψ)).card := by
    have : (0 : ℝ) < (((Rank.slab {i} x₀).filter (· ∈ zeroOf Ψ)).card : ℝ) := lt_of_lt_of_le (by positivity) hV
    exact_mod_cast this
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hfpos
  rw [Finset.mem_filter] at hv
  obtain ⟨H, hHmem, -⟩ := exists_fibre_subgroup hΨ.1 hΨ' hv.2 i
  -- `V = {w : w_i ∈ H}`
  have hagree : ∀ f ∈ Ψ, ∀ w : ∀ i, G i, f w = f (Function.update v i (w i)) := by
    intro f hf w
    obtain ⟨I, hI, hfI⟩ := hΨ.2 f hf
    refine hfI.1 w _ fun j hj => ?_
    have : j = i := by simpa using hI hj
    subst this
    simp
  have hVeq : ∀ w : ∀ i, G i, w ∈ zeroOf Ψ ↔ w i ∈ H := by
    intro w
    rw [hHmem]
    constructor
    · intro hw f hf
      rw [← hagree f hf w]; exact hw f hf
    · intro hw f hf
      rw [hagree f hf w]; exact hw f hf
  -- counting: `c|G_i| ≤ |H|`
  have hHcard : c * Fintype.card (G i) ≤ (Nat.card H : ℝ) := by
    have h1 : ((Rank.slab {i} x₀).filter (· ∈ zeroOf Ψ)).card ≤ (Finset.univ.filter fun z => z ∈ H).card := by
      refine Finset.card_le_card_of_injOn (fun w => w i) ?_ ?_
      · intro w hw
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hw ⊢
        exact ⟨Finset.mem_univ _, (hVeq w).1 hw.2⟩
      · intro w hw w' hw' hww
        have h1 := Rank.mem_slab.1 (Finset.mem_filter.1 hw).1
        have h2 := Rank.mem_slab.1 (Finset.mem_filter.1 hw').1
        funext j
        by_cases hj : j = i
        · subst hj; exact hww
        · rw [h1 j (by simpa using hj), h2 j (by simpa using hj)]
    rw [card_filter_mem] at h1
    rw [hΩ] at hV
    exact hV.trans (by exact_mod_cast h1)
  -- the submodule and a linear map with kernel `H`
  let Hm : Submodule (ZMod p) (G i) :=
    { carrier := {z | z ∈ H}
      add_mem' := fun ha hb => H.add_mem ha hb
      zero_mem' := H.zero_mem
      smul_mem' := fun a z hz => by
        have : a • z = a.val • z := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p) a.val z, ZMod.natCast_zmod_val]
        show a • z ∈ H
        rw [this]
        exact H.nsmul_mem hz _ }
  haveI : Module.Finite (ZMod p) (G i) := Module.Finite.of_finite
  let R : ℕ := Module.finrank (ZMod p) (G i ⧸ Hm)
  let φ : G i →ₗ[ZMod p] (Fin R → ZMod p) :=
    ((Module.finBasis (ZMod p) (G i ⧸ Hm)).equivFun : (G i ⧸ Hm) →ₗ[ZMod p] (Fin R → ZMod p)).comp Hm.mkQ
  let form : Fin R → (∀ i, G i) → ZMod p := fun m w => φ (w i) m
  have hform : ∀ m, IsFormOn p {i} (form m) := by
    intro m
    refine ⟨fun x y h => ?_, fun j hj x a b => ?_⟩
    · simp only [form, h i (Finset.mem_singleton_self i)]
    · have : j = i := by simpa using hj
      subst this
      simp [form, map_add]
  refine ⟨Set.range form, ⟨Set.finite_range _, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨{i}, le_rfl, Finset.singleton_nonempty i, hform m⟩
  · -- codimension
    have hcard : (Set.range form).ncard ≤ R := by
      have := Set.ncard_image_le (s := (Set.univ : Set (Fin R))) (f := form) Set.finite_univ
      rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact this
    have hrk := Submodule.finrank_quotient_add_finrank Hm
    have hNG : Fintype.card (G i) = p ^ Module.finrank (ZMod p) (G i) := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have hNH : (Nat.card H) = p ^ Module.finrank (ZMod p) Hm := by
      have e : Nat.card H = Nat.card Hm := Nat.card_congr (Equiv.subtypeEquivRight fun z => Iff.rfl)
      rw [e, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have hpow : c * (p : ℝ) ^ (R + Module.finrank (ZMod p) Hm) ≤ (p : ℝ) ^ Module.finrank (ZMod p) Hm := by
      have := hHcard
      rw [hNG, hNH] at this
      push_cast at this
      have hrk' : R + Module.finrank (ZMod p) Hm = Module.finrank (ZMod p) (G i) := hrk
      rw [hrk']
      exact this
    have hpR : (p : ℝ) ^ R ≤ c⁻¹ := by
      rw [pow_add] at hpow
      have hpM : (0 : ℝ) < (p : ℝ) ^ Module.finrank (ZMod p) Hm := by positivity
      have : c * (p : ℝ) ^ R ≤ 1 := by
        have h2 : c * (p : ℝ) ^ R * (p : ℝ) ^ Module.finrank (ZMod p) Hm ≤ 1 * (p : ℝ) ^ Module.finrank (ZMod p) Hm := by
          nlinarith
        exact le_of_mul_le_mul_right h2 hpM
      calc (p : ℝ) ^ R = c⁻¹ * (c * (p : ℝ) ^ R) := by field_simp
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
        _ = c⁻¹ := mul_one _
    have hlogb : (R : ℝ) ≤ Real.logb p c⁻¹ := by
      have h1 := Real.logb_le_logb_of_le hp1 (by positivity) hpR
      rwa [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at h1
    calc ((Set.range form).ncard : ℝ) ≤ R := by exact_mod_cast hcard
      _ ≤ ((1 : ℕ) : ℝ) * (Real.logb p c⁻¹ + 1) := by push_cast; linarith
  · intro w hw
    rw [hVeq]
    have h0 : φ (w i) = 0 := funext fun m => hw (form m) ⟨m, rfl⟩
    have h1 : Hm.mkQ (w i) = 0 := by
      have : ((Module.finBasis (ZMod p) (G i ⧸ Hm)).equivFun : (G i ⧸ Hm) →ₗ[ZMod p] (Fin R → ZMod p))
          (Hm.mkQ (w i)) = 0 := h0
      exact (LinearEquiv.map_eq_zero_iff _).1 this
    have h2 : w i ∈ Hm := (Submodule.Quotient.mk_eq_zero Hm).1 h1
    exact h2

end RestrictedAPInverse.LowCodim
