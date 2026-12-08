module

public import RestrictedAPInverse.Mil26E.QuasiRest

/-!
# [Mil26] §4: quasirandomness for pairs of slices

Closes a gap in the source at the step `multilinearity-in-Ic-directions` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex
L880, L913-L920): the hypothesis of the proposition is quasirandomness of `α` with respect to the pair of slices
`(B_{z}, B_{z'})` averaged over all of `G_{[k]∖{d}}`, for all but `η|G_d|²` pairs `(z, z')`; the proof needs it on the slice at
a fixed `y`. `pair_slices_quasirandom`: apply `quasirandomrest` (to the `2s`-component map `pairMap B d a b`) to every
good pair and count: for all but `2 η^{1/4} p^{2s} |G|` points `y` (full-point form of the count over `y_J`), for all but
`η^{1/4}|G_d|²` pairs `(a, b)` the slice `α_y` is `η^{1/4}`-quasirandom with respect to the slice at `y` of the pair of
slices. `B` is meant to be `β.append γ` (so `s = 2r`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section PairSlices

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {s : ℕ}

/-- The pair of slices `(B_a, B_b)` of a mixed-linear map at the values `a, b` of the coordinate `d` (the slice at `{d}`
depends only on the `d`-coordinate of the base point). -/
def pairMap (B : MixedLinearMap p G s) (d : ι) (a b : G d) : MixedLinearMap p G (s + s) :=
  (B.slice {d} (Function.update 0 d a)).append (B.slice {d} (Function.update 0 d b))

open Classical in
/-- Quasirandomness for pairs of slices at a fixed `y_J` ([Mil26] L880 passed to the slice at `y`). -/
theorem pair_slices_quasirandom {I J : Finset ι} (hIJ : (I ∩ Jᶜ).Nonempty) {α : (∀ i, G i) → ZMod p}
    (hα : IsFormOn p I α) (B : MixedLinearMap p G s) (d : ι) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hbad : ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2) :
    ((univ.filter fun y : ∀ i, G i => η ^ (1 / 4 : ℝ) * (Fintype.card (G d) : ℝ) ^ 2 <
        ((univ.filter fun ab : G d × G d =>
          ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => α (J.piecewise y z))
            ((pairMap B d ab.1 ab.2).slice J y)).card : ℝ)).card : ℝ) ≤
      2 * η ^ (1 / 4 : ℝ) * (p : ℝ) ^ (s + s) * Fintype.card (∀ i, G i) := by
  set θ : ℝ := η ^ (1 / 4 : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hη0 _
  have hθ4 : θ ^ 4 = η := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  have hθ2 : θ ^ 2 = Real.sqrt η := by
    rw [hθ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le]; norm_num
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hη0.le hη1 (by norm_num)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (s + s) := one_le_pow₀ hp1
  set D : ℝ := (Fintype.card (G d) : ℝ) ^ 2 with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
    positivity
  set N : ℝ := ((Fintype.card (∀ i, G i) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (∀ i, G i))
  set Bad : G d × G d → (∀ i, G i) → Prop := fun ab y =>
    ¬ IsQuasirandomWrt p θ (fun z => α (J.piecewise y z)) ((pairMap B d ab.1 ab.2).slice J y) with hBad
  have hpair : ∀ ab : G d × G d, ((univ.filter fun y => Bad ab y).card : ℝ) ≤
      Real.sqrt η * (p : ℝ) ^ (s + s) * N +
        (if IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2) then 0 else N) := by
    intro ab
    by_cases h : IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2)
    · rw [if_pos h, add_zero]
      exact quasirandomrest hα _ h J hIJ
    · rw [if_neg h]
      have : ((univ.filter fun y => Bad ab y).card : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast Finset.card_filter_le _ _
      have h2 : 0 ≤ Real.sqrt η * (p : ℝ) ^ (s + s) * N := by positivity
      linarith
  have hsum : ∑ y : ∀ i, G i, ((univ.filter fun ab => Bad ab y).card : ℝ) =
      ∑ ab : G d × G d, ((univ.filter fun y => Bad ab y).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have hbound : ∑ ab : G d × G d, ((univ.filter fun y => Bad ab y).card : ℝ) ≤
      D * (η * N + Real.sqrt η * (p : ℝ) ^ (s + s) * N) := by
    refine (Finset.sum_le_sum fun ab _ => hpair ab).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    have h1 : ∑ ab : G d × G d, (if IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2) then (0 : ℝ) else N) =
        ((univ.filter fun ab : G d × G d => ¬ IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2)).card : ℝ) * N := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases h : IsQuasirandomWrt p η α (pairMap B d ab.1 ab.2) <;> simp [h]
    rw [h1]
    have : ((Fintype.card (G d) * Fintype.card (G d) : ℕ) : ℝ) = D := by rw [hD]; push_cast; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hbad hN0.le]
  set T := univ.filter fun y : ∀ i, G i => θ * D < ((univ.filter fun ab => Bad ab y).card : ℝ) with hT
  have hMark : (T.card : ℝ) * (θ * D) ≤ ∑ y : ∀ i, G i, ((univ.filter fun ab => Bad ab y).card : ℝ) := by
    calc (T.card : ℝ) * (θ * D) = ∑ _y ∈ T, θ * D := by simp [Finset.sum_const]
      _ ≤ ∑ y ∈ T, ((univ.filter fun ab => Bad ab y).card : ℝ) :=
          Finset.sum_le_sum fun y hy => (Finset.mem_filter.1 hy).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hk : (T.card : ℝ) * θ ≤ (η + Real.sqrt η * (p : ℝ) ^ (s + s)) * N := by
    have := hMark.trans (hsum ▸ hbound)
    have h3 : D * ((T.card : ℝ) * θ) ≤ D * ((η + Real.sqrt η * (p : ℝ) ^ (s + s)) * N) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 hD0
  have hk2 : (T.card : ℝ) * θ ≤ 2 * θ * θ * (p : ℝ) ^ (s + s) * N := by
    have h1 : η ≤ θ ^ 2 * (p : ℝ) ^ (s + s) := by
      rw [← hθ4]
      have : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ0.le hθ1 (by norm_num)
      nlinarith
    rw [← hθ2] at hk
    nlinarith [hN0]
  have h4 : (T.card : ℝ) * θ ≤ (2 * θ * (p : ℝ) ^ (s + s) * N) * θ := by nlinarith
  exact le_of_mul_le_mul_right h4 hθ0

end PairSlices

end RestrictedAPInverse.Mil26E
