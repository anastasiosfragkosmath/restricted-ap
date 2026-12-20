module

public import RestrictedKAP.PIT.ChenYePartial

/-!
# `prop_all` for `d = 3` (Chen–Ye, arXiv 2611.30721, Prop `prop:all` (i))

Elementary linear algebra over `F_p`: the equations of `Γ` are linear forms on `V_1`, cutting out a
subspace `U` of codimension `≤ s`; with a projection `P` onto `U`, `T'(x) = T(P x_1, x_2, x_3)`.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.AllThree

open RestrictedAPInverse RestrictedKAP.PIT.ChenYe RestrictedKAP.PIT.ChenYe.Partial

section Helpers

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- The linear functional `a ↦ f (x with x_i := a)` of a form `f` in a coordinate `i ∈ I`. -/
def coordLin {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I)
    (x : ∀ j, G j) : G i →ₗ[ZMod p] ZMod p where
  toFun a := f (Function.update x i a)
  map_add' a b := hf.2 i hi x a b
  map_smul' c a := by simpa using hf.map_update_smul hi x c a

lemma eq_coordLin {i : ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p {i} f) (x : ∀ j, G j) :
    f x = coordLin hf (Finset.mem_singleton_self i) 0 (x i) := by
  refine hf.1 _ _ fun j hj => ?_
  rw [Finset.mem_singleton] at hj
  subst hj
  simp

end Helpers

section Main

open scoped BigOperators
open Finset

variable {p : ℕ} [Fact p.Prime] {G : Fin 3 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]


lemma density_fiber (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T) (x : ∀ i, G i) :
    (𝔼 y : G 1, if (∀ w : G 2, T (Function.update (Function.update x 1 y) 2 w) = 0)
      then (1 : ℝ) else 0) = ((p : ℝ) ^ fiberRank p (by omega) T x)⁻¹ := by
  classical
  let φ : G 1 →ₗ[ZMod p] (G 2 → ZMod p) :=
    LinearMap.pi fun w => coordLin hT (Finset.mem_univ 1) (Function.update x 2 w)
  have hφ : ∀ y w, φ y w = T (Function.update (Function.update x 1 y) 2 w) := by
    intro y w
    simp only [φ, LinearMap.pi_apply, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Function.update_comm (by decide : (1 : Fin 3) ≠ 2)]
  have hrank : fiberRank p (by omega) T x = Module.finrank (ZMod p) (LinearMap.range φ) := by
    unfold fiberRank
    have : (Set.range fun y : G (yIdx (by omega : 2 ≤ 3)) => fun z : G (zIdx (by omega : 2 ≤ 3)) =>
        T (Function.update (Function.update x (yIdx (by omega : 2 ≤ 3)) y) (zIdx (by omega : 2 ≤ 3)) z))
        = (LinearMap.range φ : Set (G 2 → ZMod p)) := by
      ext f
      simp only [SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, funext fun w => hφ y w⟩
      · rintro ⟨y, rfl⟩; exact ⟨y, (funext fun w => (hφ y w).symm)⟩
    erw [this, Submodule.span_eq]
    rfl
  have hfilt : (Finset.univ.filter fun y : G 1 => ∀ w : G 2,
      T (Function.update (Function.update x 1 y) 2 w) = 0) = Finset.univ.filter fun y => y ∈ LinearMap.ker φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
    constructor
    · intro h; funext w; rw [hφ]; exact h w
    · intro h w; rw [← hφ, h]; rfl
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, hfilt]
  have h4 : (Finset.univ.filter fun a : G 1 => a ∈ LinearMap.ker φ).card = Nat.card (LinearMap.ker φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfin := LinearMap.finrank_range_add_finrank_ker φ
  have hc1 : Nat.card (LinearMap.ker φ) = p ^ Module.finrank (ZMod p) (LinearMap.ker φ) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hc2 : Nat.card (G 1) = p ^ Module.finrank (ZMod p) (G 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [h4, Finset.card_univ, ← Nat.card_eq_fintype_card, hc1, hc2, ← hfin, hrank]
  push_cast
  rw [pow_add]
  field_simp


open RestrictedAPInverse.Mil26E in
theorem prop_all_three_proof (p : ℕ) [Fact p.Prime] (G : Fin 3 → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p)
    (hT : IsFormOn p Finset.univ T) {s : ℕ} (Γ : MixedLinearMap p G s) (hΓh : Γ.IsHomogeneous)
    (hΓ : ∀ j, Γ.supp j ⊆ baseSet 3) (t : ℝ)
    (ht : ∀ x ∈ Γ.zeroSet, (fiberRank p (by omega) T x : ℝ) ≤ t) :
    ∃ T' : (∀ i, G i) → ZMod p, IsFormOn p Finset.univ T' ∧
      PartitionRankLE p (fun x => T x - T' x) s ∧ arank p T' ≤ t := by
  classical
  have hbase : baseSet 3 = {0} := by decide
  have hsupp : ∀ j, Γ.supp j = {0} := fun j =>
    ((hΓh j).subset_singleton_iff).1 (hbase ▸ hΓ j)
  have hF : ∀ j, IsFormOn p {0} (Γ.comp j) := fun j => by
    have := Γ.isFormOn j
    rwa [hsupp j] at this
  let ℓ : Fin s → G 0 →ₗ[ZMod p] ZMod p := fun j =>
    coordLin (hF j) (Finset.mem_singleton_self 0) 0
  have hcomp : ∀ j x, Γ.comp j x = ℓ j (x 0) := fun j x => eq_coordLin (hF j) x
  let Λ : G 0 →ₗ[ZMod p] (Fin s → ZMod p) := LinearMap.pi ℓ
  have hmem : ∀ x, x ∈ Γ.zeroSet ↔ Λ (x 0) = 0 := by
    intro x
    simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq, hcomp, funext_iff, Λ, LinearMap.pi_apply,
      Pi.zero_apply]
  let Λ' : G 0 →ₗ[ZMod p] LinearMap.range Λ := Λ.rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective Λ' (LinearMap.range_rangeRestrict Λ)
  have hσ' : ∀ r, Λ' (σ r) = r := fun r => by
    simpa using LinearMap.congr_fun hσ r
  let Pm : G 0 →ₗ[ZMod p] G 0 := LinearMap.id - σ ∘ₗ Λ'
  have hPm : ∀ a, Pm a = a - σ (Λ' a) := fun a => rfl
  have hP : ∀ a, Λ (Pm a) = 0 := by
    intro a
    have h1 : Λ (σ (Λ' a)) = Λ a := by
      have := congrArg Subtype.val (hσ' (Λ' a))
      simpa [Λ'] using this
    rw [hPm, map_sub, h1, sub_self]
  let T' : (∀ i, G i) → ZMod p := fun x => T (Function.update x 0 (Pm (x 0)))
  have hT'upd : ∀ i : Fin 3, i ≠ 0 → ∀ x v,
      T' (Function.update x i v) = T (Function.update (Function.update x 0 (Pm (x 0))) i v) := by
    intro i hi x v
    simp only [T']
    rw [Function.update_of_ne (Ne.symm hi), Function.update_comm (Ne.symm hi)]
  have hT'form : IsFormOn p Finset.univ T' := by
    refine ⟨fun x y h => ?_, fun i _ x a b => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      subst this; rfl
    · by_cases hi : i = 0
      · subst hi
        simp only [T', Function.update_self, Function.update_idem, map_add]
        exact hT.2 0 (Finset.mem_univ _) x (Pm a) (Pm b)
      · rw [hT'upd i hi, hT'upd i hi, hT'upd i hi]
        exact hT.2 i (Finset.mem_univ _) _ a b
  have hr : Module.finrank (ZMod p) (LinearMap.range Λ) ≤ s := by
    have := Submodule.finrank_le (LinearMap.range Λ)
    simpa using this
  let b := Module.finBasis (ZMod p) (LinearMap.range Λ)
  have hdec : ∀ a : G 0, σ (Λ' a) = ∑ k, b.coord k (Λ' a) • σ (b k) := by
    intro a
    have h := b.sum_repr (Λ' a)
    calc σ (Λ' a) = σ (∑ k, b.repr (Λ' a) k • b k) := by rw [h]
      _ = _ := by rw [map_sum]; simp
  refine ⟨T', hT'form, ?_, ?_⟩
  · refine ⟨Module.finrank (ZMod p) (LinearMap.range Λ), hr, fun _ => {0},
      fun k x => b.coord k (Λ' (x 0)), fun k x => T (Function.update x 0 (σ (b k))), ?_, ?_⟩
    · intro k
      have h01 : ∀ i : Fin 3, i ∈ ({0} : Finset (Fin 3))ᶜ ↔ i ≠ 0 := by
        intro i; simp
      refine ⟨Finset.singleton_nonempty _, ⟨1, (h01 1).2 (by decide)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro x y h
        simp [h 0 (by simp)]
      · intro i hi x a c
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
        exact hT.2 i (Finset.mem_univ _) _ a c
    · intro x
      have h1 := hT.2 0 (Finset.mem_univ 0) x (Pm (x 0)) (σ (Λ' (x 0)))
      rw [show Pm (x 0) + σ (Λ' (x 0)) = x 0 by simp [hPm], Function.update_eq_self] at h1
      have h2 : T x - T' x = coordLin hT (Finset.mem_univ 0) x (σ (Λ' (x 0))) := by
        show T x - T (Function.update x 0 (Pm (x 0))) = T (Function.update x 0 (σ (Λ' (x 0))))
        rw [h1]; ring
      change T x - T' x = _
      rw [h2, hdec]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
  · -- analytic rank
    have hzero : ∀ x : ∀ i, G i, Function.update x 0 (Pm (x 0)) ∈ Γ.zeroSet := fun x =>
      (hmem _).2 (by simpa using hP (x 0))
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    let F : (∀ i, G i) → ℝ := fun x =>
      if (∀ w : G 2, T' (Function.update x 2 w) = 0) then (1 : ℝ) else 0
    have hinner : ∀ x : ∀ i, G i, (p : ℝ) ^ (-t) ≤ 𝔼 y : G 1, F (Function.update x 1 y) := by
      intro x
      have hx : ∀ y : G 1, F (Function.update x 1 y) =
          if (∀ w : G 2, T (Function.update (Function.update (Function.update x 0 (Pm (x 0))) 1 y) 2 w) = 0)
            then (1 : ℝ) else 0 := by
        intro y
        have e : ∀ w, T' (Function.update (Function.update x 1 y) 2 w) =
            T (Function.update (Function.update (Function.update x 0 (Pm (x 0))) 1 y) 2 w) := by
          intro w
          rw [hT'upd 2 (by decide), Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_comm (by decide : (0 : Fin 3) ≠ 1)]
        simp only [F, e]
      simp only [hx]
      rw [density_fiber T hT]
      have hk := ht _ (hzero x)
      rw [← Real.rpow_natCast, ← Real.rpow_neg hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    have hb : (bias p T').re = 𝔼 x : ∀ i, G i, 𝔼 y : G 1, F (Function.update x 1 y) := by
      rw [Mil26E.expect_expect_update (G := G) 1 F,
        bias_eq_expect_ind hT'form (Finset.mem_univ 2), Complex.re_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      simp only [F]
      split_ifs <;> simp
    have hlow : (p : ℝ) ^ (-t) ≤ (bias p T').re := by
      rw [hb]
      calc (p : ℝ) ^ (-t) = 𝔼 x : ∀ i, G i, (p : ℝ) ^ (-t) := by
            rw [Finset.expect_const Finset.univ_nonempty]
        _ ≤ _ := Finset.expect_le_expect fun x _ => hinner x
    have hlog := Real.logb_le_logb_of_le hp1 (Real.rpow_pos_of_pos hp0 _) hlow
    rw [Real.logb_rpow hp0 hp1.ne'] at hlog
    unfold arank
    linarith



end Main

end RestrictedKAP.PIT.ChenYe.AllThree
