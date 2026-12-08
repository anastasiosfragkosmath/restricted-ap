module

public import RestrictedAPInverse.Rank.ColumnsProfile
public import RestrictedAPInverse.Rank.Downset
public import RestrictedAPInverse.Rank.Bohr

/-!
# `Inner ⇒ Columns`: the decomposition `α_i(x', y) = α'_i(x') + A_i(x')·y` and the profile of a column
([LukaRank] L583-L595)

For a multiaffine `α : G_{[j+2]} → F_p^r` the source writes `α_i(x', y) = α'_i(x') + x_k · A_i(x')`. Here `H = G_last` is
an abstract `F_p`-space, so `A_i(x')` is the linear functional `y ↦ α_i(x', y) - α_i(x', 0)` (`lastAffine`), an element of the
dual space (no dot product is needed; `exists_eq_iff_dual` is `solCrit` for functionals).
For a column `x'` the *profile* is `(T(x'), α'(x'))`, with `T(x') = {μ | ∑ μ_i A_i(x') = 0}`
(`Tsub`); the number of `y` with `α(x', y) ∈ S` depends only on the profile (`card_filter_eq_of_profile`). The sets
`W_M = {x' | M ≤ T(x')}` of the source are the sets `{M ≤ T}`, and `{T = M} = W_M ∖ ⋃_{M' > M} W_{M'}` is `tsub_eq_iff`
(the display `eq.eqSubspaceCombs` in the form used: a column is in `X` iff `α'(x')` lies in a set determined by `T(x')`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Tsub

variable {p : ℕ} [Fact p.Prime] {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y] {r : ℕ}

/-- `T = {μ ∈ F^r | ∑ μ_m ℓ_m = 0}` for functionals `ℓ_1..ℓ_r`: the linear relations among the `A_i(x')` of the source. -/
def Tsub (ℓ : Fin r → Module.Dual (ZMod p) Y) : Submodule (ZMod p) (Fin r → ZMod p) where
  carrier := {μ | ∑ m, μ m • ℓ m = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ha, smul_zero]

lemma mem_Tsub (ℓ : Fin r → Module.Dual (ZMod p) Y) (μ : Fin r → ZMod p) :
    μ ∈ Tsub ℓ ↔ ∑ m, μ m • ℓ m = 0 := Iff.rfl

/-- `{T = M} = W_M ∖ ⋃_{M' > M} W_{M'}` with `W_M = {M ≤ T}`. -/
lemma tsub_eq_iff (T M : Submodule (ZMod p) (Fin r → ZMod p)) :
    T = M ↔ (M ≤ T ∧ ∀ M', M < M' → ¬ M' ≤ T) := by
  constructor
  · rintro rfl
    exact ⟨le_rfl, fun M' hM' h => absurd hM' (not_lt_of_ge h)⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact h2 T (lt_of_le_of_ne h1 (Ne.symm hne)) le_rfl

variable [Finite Y]

/-- Solvability of `ℓ_m y = w_m` in terms of `T`. -/
lemma exists_eq_iff_tsub (ℓ : Fin r → Module.Dual (ZMod p) Y) (w : Fin r → ZMod p) :
    (∃ y : Y, ∀ m, ℓ m y = w m) ↔ ∀ μ ∈ Tsub ℓ, ∑ m, μ m * w m = 0 :=
  exists_eq_iff_dual ℓ w

variable [Fintype Y]

/-- The number of `y` with `a + (ℓ_m y)_m ∈ S` depends on `(ℓ, a)` only through `(T, a)`. -/
theorem card_filter_eq_of_profile (ℓ ℓ' : Fin r → Module.Dual (ZMod p) Y) (a : Fin r → ZMod p)
    (S : Set (Fin r → ZMod p)) (hT : Tsub ℓ = Tsub ℓ') :
    (Finset.univ.filter fun y : Y => a + (fun m => ℓ m y) ∈ S).card =
      (Finset.univ.filter fun y : Y => a + (fun m => ℓ' m y) ∈ S).card := by
  let L : Y →+ (Fin r → ZMod p) := (LinearMap.pi ℓ).toAddMonoidHom
  let L' : Y →+ (Fin r → ZMod p) := (LinearMap.pi ℓ').toAddMonoidHom
  have hL : ∀ y, L y = fun m => ℓ m y := fun y => rfl
  have hL' : ∀ y, L' y = fun m => ℓ' m y := fun y => rfl
  have hR : Set.range L = Set.range L' := by
    ext w
    simp only [Set.mem_range, hL, hL']
    have e1 : (∃ y, (fun m => ℓ m y) = w) ↔ ∃ y : Y, ∀ m, ℓ m y = w m := by
      simp only [funext_iff]
    have e2 : (∃ y, (fun m => ℓ' m y) = w) ↔ ∃ y : Y, ∀ m, ℓ' m y = w m := by
      simp only [funext_iff]
    rw [e1, e2, exists_eq_iff_tsub, exists_eq_iff_tsub, hT]
  let R : Finset (Fin r → ZMod p) := Finset.univ.filter fun w => w ∈ Set.range L'
  have hR1 : ∀ w, w ∈ R ↔ w ∈ Set.range L := fun w => by simp [R, hR]
  have hR2 : ∀ w, w ∈ R ↔ w ∈ Set.range L' := fun w => by simp [R]
  have h1 := card_eq_mul_aux L R hR1
  have h2 := card_eq_mul_aux L' R hR2
  have c1 := card_preimage_aux L a S R hR1
  have c2 := card_preimage_aux L' a S R hR2
  have hpos : 0 < R.card := Finset.card_pos.2 ⟨0, (hR2 0).2 ⟨0, map_zero L'⟩⟩
  have hn : (Finset.univ.filter fun y => L y = 0).card = (Finset.univ.filter fun y => L' y = 0).card :=
    Nat.eq_of_mul_eq_mul_right hpos (by convert h1.symm.trans h2)
  simp only [hL, hL'] at c1 c2 hn
  rw [c1, c2, hn]

end Tsub

section LastAffine

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {G : Fin (j + 1 + 1) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ} (α : (∀ i, G i) → Fin r → ZMod p)

/-- `A_m(x') = (y ↦ α_m(x', y) - α_m(x', 0))`: the linear part of `α_m` in the last variable. -/
def lastAffine (hα : IsMultiaffine α) (x' : ∀ i : Fin (j + 1), G i.castSucc) (m : Fin r) :
    Module.Dual (ZMod p) (G (Fin.last (j + 1))) :=
  AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (fun y => α (Fin.snoc x' y) m - α (Fin.snoc x' 0) m) (by
    intro a b
    have h := congrFun (hα (Fin.last (j + 1)) (Fin.snoc x' 0) a b 0) m
    simp only [Fin.update_snoc_last, Pi.add_apply, Pi.sub_apply, sub_zero] at h
    linear_combination h))

lemma lastAffine_apply (hα : IsMultiaffine α) (x' : ∀ i : Fin (j + 1), G i.castSucc) (m : Fin r)
    (y : G (Fin.last (j + 1))) :
    lastAffine α hα x' m y = α (Fin.snoc x' y) m - α (Fin.snoc x' 0) m := rfl

lemma alpha_decomp (hα : IsMultiaffine α) (x' : ∀ i : Fin (j + 1), G i.castSucc) (y : G (Fin.last (j + 1))) :
    α (Fin.snoc x' y) = α (Fin.snoc x' 0) + fun m => lastAffine α hα x' m y := by
  funext m
  simp only [Pi.add_apply, lastAffine_apply]
  ring

lemma isMultiaffine_snoc_fixed (hα : IsMultiaffine α) (y : G (Fin.last (j + 1))) :
    IsMultiaffine (fun x' : (∀ i : Fin (j + 1), G i.castSucc) => α (Fin.snoc x' y)) := by
  intro d x a b c
  simp only [Fin.snoc_update]
  exact hα d.castSucc (Fin.snoc x y) a b c

lemma isMultiaffine_alpha0 (hα : IsMultiaffine α) :
    IsMultiaffine (fun x' : (∀ i : Fin (j + 1), G i.castSucc) => α (Fin.snoc x' 0)) :=
  isMultiaffine_snoc_fixed α hα 0

lemma isMultiaffine_lastAffine (hα : IsMultiaffine α) (m : Fin r) :
    IsMultiaffine (fun x' : (∀ i : Fin (j + 1), G i.castSucc) => lastAffine α hα x' m) := by
  intro d x a b c
  refine LinearMap.ext fun y => ?_
  have h1 := congrFun (isMultiaffine_snoc_fixed α hα y d x a b c) m
  have h0 := congrFun (isMultiaffine_snoc_fixed α hα 0 d x a b c) m
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h0
  simp only [LinearMap.sub_apply, LinearMap.add_apply, lastAffine_apply]
  linear_combination h1 - h0

end LastAffine

end RestrictedAPInverse.Rank
