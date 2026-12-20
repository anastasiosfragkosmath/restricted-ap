module

public import RestrictedKAP.PIT.ChenYeE1e

/-!
# Chen-Ye over an arbitrary finite field `E`: `prop_all` for `d = 3` (part f)

`E`-version of `ChenYeAllThree`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small RestrictedKAP.PIT.ChenYe.Fq
open RestrictedKAP.PIT.ChenYe.Partial (baseSet yIdx zIdx)
open scoped BigOperators
open Finset Classical

section Helpers

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

lemma eq_sliceLin {i : ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E {i} f) (x : ∀ j, G j) :
    f x = sliceLin hf (Finset.mem_singleton_self i) 0 (x i) := by
  refine hf.1 _ _ fun j hj => ?_
  rw [Finset.mem_singleton] at hj
  subst hj
  simp

end Helpers

section Main

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {G : Fin 3 → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

lemma density_fiberE (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T) (x : ∀ i, G i) :
    (𝔼 y : G 1, if (∀ w : G 2, T (Function.update (Function.update x 1 y) 2 w) = 0)
      then (1 : ℝ) else 0) = ((Fintype.card E : ℝ) ^ fiberRank E (by omega) T x)⁻¹ := by
  let φ : G 1 →ₗ[E] (G 2 → E) :=
    LinearMap.pi fun w => sliceLin hT (Finset.mem_univ 1) (Function.update x 2 w)
  have hφ : ∀ y w, φ y w = T (Function.update (Function.update x 1 y) 2 w) := by
    intro y w
    simp only [φ, LinearMap.pi_apply, sliceLin_apply]
    rw [Function.update_comm (by decide : (1 : Fin 3) ≠ 2)]
  have hrank : fiberRank E (by omega) T x = Module.finrank E (LinearMap.range φ) := by
    unfold fiberRank
    have : (Set.range fun y : G (yIdx (by omega : 2 ≤ 3)) => fun z : G (zIdx (by omega : 2 ≤ 3)) =>
        T (Function.update (Function.update x (yIdx (by omega : 2 ≤ 3)) y)
          (zIdx (by omega : 2 ≤ 3)) z))
        = (LinearMap.range φ : Set (G 2 → E)) := by
      ext f
      simp only [SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, funext fun w => hφ y w⟩
      · rintro ⟨y, rfl⟩; exact ⟨y, (funext fun w => (hφ y w).symm)⟩
    erw [this, Submodule.span_eq]
    rfl
  have hfilt : (Finset.univ.filter fun y : G 1 => ∀ w : G 2,
      T (Function.update (Function.update x 1 y) 2 w) = 0) =
        Finset.univ.filter fun y => y ∈ LinearMap.ker φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
    constructor
    · intro h; funext w; rw [hφ]; exact h w
    · intro h w; rw [← hφ, h]; rfl
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, hfilt]
  have h4 : (Finset.univ.filter fun a : G 1 => a ∈ LinearMap.ker φ).card =
      Nat.card (LinearMap.ker φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfin := LinearMap.finrank_range_add_finrank_ker φ
  have hc1 : Nat.card (LinearMap.ker φ) =
      Fintype.card E ^ Module.finrank E (LinearMap.ker φ) := by
    rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
  have hc2 : Nat.card (G 1) = Fintype.card E ^ Module.finrank E (G 1) := by
    rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
  have hp : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [h4, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1, hc2, ← hfin, hrank]
  push_cast
  rw [pow_add]
  field_simp

variable (p) in
theorem prop_all_threeE (G : Fin 3 → Type*) [∀ i, AddCommGroup (G i)]
    [∀ i, Module E (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → E)
    (hT : IsFormOnE E Finset.univ T) {s : ℕ} (Γ : MixedLinearMapE E G s) (hΓh : Γ.IsHomogeneous)
    (hΓ : ∀ j, Γ.supp j ⊆ baseSet 3) (t : ℝ)
    (ht : ∀ x ∈ Γ.zeroSet, (fiberRank E (by omega) T x : ℝ) ≤ t) :
    ∃ T' : (∀ i, G i) → E, IsFormOnE E Finset.univ T' ∧
      PRLE E (fun x => T x - T' x) s ∧ arankE p E T' ≤ t := by
  have hbase : baseSet 3 = {0} := by decide
  have hsupp : ∀ j, Γ.supp j = {0} := fun j =>
    ((hΓh j).subset_singleton_iff).1 (hbase ▸ hΓ j)
  have hF : ∀ j, IsFormOnE E {0} (Γ.comp j) := fun j => by
    have := Γ.isFormOn j
    rwa [hsupp j] at this
  let ℓ : Fin s → G 0 →ₗ[E] E := fun j =>
    sliceLin (hF j) (Finset.mem_singleton_self 0) 0
  have hcomp : ∀ j x, Γ.comp j x = ℓ j (x 0) := fun j x => eq_sliceLin (hF j) x
  let Λ : G 0 →ₗ[E] (Fin s → E) := LinearMap.pi ℓ
  have hmem : ∀ x, x ∈ Γ.zeroSet ↔ Λ (x 0) = 0 := by
    intro x
    simp only [MixedLinearMapE.zeroSet, Set.mem_setOf_eq, hcomp, funext_iff, Λ,
      LinearMap.pi_apply, Pi.zero_apply]
  let Λ' : G 0 →ₗ[E] LinearMap.range Λ := Λ.rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective Λ' (LinearMap.range_rangeRestrict Λ)
  have hσ' : ∀ r, Λ' (σ r) = r := fun r => by
    simpa using LinearMap.congr_fun hσ r
  let Pm : G 0 →ₗ[E] G 0 := LinearMap.id - σ ∘ₗ Λ'
  have hPm : ∀ a, Pm a = a - σ (Λ' a) := fun a => rfl
  have hP : ∀ a, Λ (Pm a) = 0 := by
    intro a
    have h1 : Λ (σ (Λ' a)) = Λ a := by
      have := congrArg Subtype.val (hσ' (Λ' a))
      simpa [Λ'] using this
    rw [hPm, map_sub, h1, sub_self]
  let T' : (∀ i, G i) → E := fun x => T (Function.update x 0 (Pm (x 0)))
  have hT'upd : ∀ i : Fin 3, i ≠ 0 → ∀ x v,
      T' (Function.update x i v) = T (Function.update (Function.update x 0 (Pm (x 0))) i v) := by
    intro i hi x v
    simp only [T']
    rw [Function.update_of_ne (Ne.symm hi), Function.update_comm (Ne.symm hi)]
  have hT'form : IsFormOnE E Finset.univ T' := by
    refine ⟨fun x y h => ?_, fun i _ x a b => ?_, fun i _ x c a => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      subst this; rfl
    · by_cases hi : i = 0
      · subst hi
        simp only [T', Function.update_self, Function.update_idem, map_add]
        exact hT.2.1 0 (Finset.mem_univ _) x (Pm a) (Pm b)
      · rw [hT'upd i hi, hT'upd i hi, hT'upd i hi]
        exact hT.2.1 i (Finset.mem_univ _) _ a b
    · by_cases hi : i = 0
      · subst hi
        simp only [T', Function.update_self, Function.update_idem, map_smul]
        exact hT.2.2 0 (Finset.mem_univ _) x c (Pm a)
      · rw [hT'upd i hi, hT'upd i hi]
        exact hT.2.2 i (Finset.mem_univ _) _ c a
  have hr : Module.finrank E (LinearMap.range Λ) ≤ s := by
    have := Submodule.finrank_le (LinearMap.range Λ)
    simpa using this
  let b := Module.finBasis E (LinearMap.range Λ)
  have hdec : ∀ a : G 0, σ (Λ' a) = ∑ k, b.coord k (Λ' a) • σ (b k) := by
    intro a
    have h := b.sum_repr (Λ' a)
    calc σ (Λ' a) = σ (∑ k, b.repr (Λ' a) k • b k) := by rw [h]
      _ = _ := by rw [map_sum]; simp
  refine ⟨T', hT'form, ?_, ?_⟩
  · refine ⟨Module.finrank E (LinearMap.range Λ), hr, fun _ => {0},
      fun k x => b.coord k (Λ' (x 0)), fun k x => T (Function.update x 0 (σ (b k))), ?_, ?_⟩
    · intro k
      have h01 : ∀ i : Fin 3, i ∈ ({0} : Finset (Fin 3))ᶜ ↔ i ≠ 0 := by
        intro i; simp
      refine ⟨Finset.singleton_nonempty _, ⟨1, (h01 1).2 (by decide)⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · intro x y h
        simp [h 0 (by simp)]
      · intro i hi x a c
        obtain rfl : i = 0 := by simpa using hi
        simp
      · intro i hi x c a
        obtain rfl : i = 0 := by simpa using hi
        simp
      · intro x y h
        refine hT.1 _ _ fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          exact h i ((h01 i).2 hi)
      · intro i hi x a c
        have hi' := (h01 i).1 hi
        have e : ∀ v, Function.update (Function.update x i v) 0 (σ (b k)) =
            Function.update (Function.update x 0 (σ (b k))) i v := fun v =>
          Function.update_comm hi' _ _ _
        simp only [e]
        exact hT.2.1 i (Finset.mem_univ _) _ a c
      · intro i hi x c a
        have hi' := (h01 i).1 hi
        have e : ∀ v, Function.update (Function.update x i v) 0 (σ (b k)) =
            Function.update (Function.update x 0 (σ (b k))) i v := fun v =>
          Function.update_comm hi' _ _ _
        simp only [e]
        exact hT.2.2 i (Finset.mem_univ _) _ c a
    · intro x
      have h1 := hT.2.1 0 (Finset.mem_univ 0) x (Pm (x 0)) (σ (Λ' (x 0)))
      rw [show Pm (x 0) + σ (Λ' (x 0)) = x 0 by simp [hPm], Function.update_eq_self] at h1
      have h2 : T x - T' x = sliceLin hT (Finset.mem_univ 0) x (σ (Λ' (x 0))) := by
        show T x - T (Function.update x 0 (Pm (x 0))) = T (Function.update x 0 (σ (Λ' (x 0))))
        rw [h1]; ring
      change T x - T' x = _
      rw [h2, hdec]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
  · -- analytic rank
    have hzero : ∀ x : ∀ i, G i, Function.update x 0 (Pm (x 0)) ∈ Γ.zeroSet := fun x =>
      (hmem _).2 (by simpa using hP (x 0))
    have hp1 : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
    have hp0 : (0 : ℝ) < Fintype.card E := by linarith
    let F : (∀ i, G i) → ℝ := fun x =>
      if (∀ w : G 2, T' (Function.update x 2 w) = 0) then (1 : ℝ) else 0
    have hinner : ∀ x : ∀ i, G i, (Fintype.card E : ℝ) ^ (-t) ≤
        𝔼 y : G 1, F (Function.update x 1 y) := by
      intro x
      have hx : ∀ y : G 1, F (Function.update x 1 y) =
          if (∀ w : G 2, T (Function.update (Function.update
            (Function.update x 0 (Pm (x 0))) 1 y) 2 w) = 0)
            then (1 : ℝ) else 0 := by
        intro y
        have e : ∀ w, T' (Function.update (Function.update x 1 y) 2 w) =
            T (Function.update (Function.update (Function.update x 0 (Pm (x 0))) 1 y) 2 w) := by
          intro w
          rw [hT'upd 2 (by decide), Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_comm (by decide : (0 : Fin 3) ≠ 1)]
        simp only [F, e]
      simp only [hx]
      rw [density_fiberE T hT]
      have hk := ht _ (hzero x)
      rw [← Real.rpow_natCast, ← Real.rpow_neg hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    have hb : (biasE p E T').re = 𝔼 x : ∀ i, G i, 𝔼 y : G 1, F (Function.update x 1 y) := by
      rw [RestrictedAPInverse.Mil26E.expect_expect_update (G := G) 1 F,
        biasE_eq_expect_ind hT'form (Finset.mem_univ 2), Complex.re_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      simp only [F]
      split_ifs <;> simp
    have hlow : (Fintype.card E : ℝ) ^ (-t) ≤ (biasE p E T').re := by
      rw [hb]
      calc (Fintype.card E : ℝ) ^ (-t) = 𝔼 x : ∀ i, G i, (Fintype.card E : ℝ) ^ (-t) := by
            rw [Finset.expect_const Finset.univ_nonempty]
        _ ≤ _ := Finset.expect_le_expect fun x _ => hinner x
    have hlog := Real.logb_le_logb_of_le hp1 (Real.rpow_pos_of_pos hp0 _) hlow
    rw [Real.logb_rpow hp0 hp1.ne'] at hlog
    unfold arankE
    linarith

end Main

end RestrictedKAP.PIT.ChenYe.E
