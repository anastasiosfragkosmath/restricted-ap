module

public import RestrictedAPInverse.Mil26F.Phase3Pair

/-!
# [Mil26] The biased structure claim, the (ii) case: counting and slot normalization

* `MLBogData.Pkg`, `Pkg.F`, `Pkg.cnt`: the output of the claim: forms `T, T', T'' : G₀ × G_I → F_p` (forms on `I`,
  additive in the `G₀`-variable), `Γ : G_I → F_p` and `μ, μ', ν, ν' ∈ F_p^r`, and the number `Pkg.cnt` of triples
  `(a, x, y)` (with `x+a, x, y+a, y ∈ X`) with the `σ`-th coefficient vector outside `Λ` at the `σ`-th point of
  `(x+a, x, y+a, y)` and `thr ≤ ‖bias F‖`;
* `Pkg.flip`, `Pkg.swap`, `exists_slot_zero`: the slot relabelling `(x+a, x) → (x', x'-a)` of [Mil26] L1559 (this uses
  the additivity of `θ` in `x`, which makes `T ↦ T' + T'' - T`), and the swap of the two pairs; they reduce the slot `σ`
  carrying the coefficient outside `Λ` to the slot `0`;
* `exists_class`, `exists_pop`: the two pigeonhole steps (averaging over the classes of data and over `t_{[k]∖I}`).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E

section Generic

/-- Pigeonhole over classes: the classes `(π, c)` have average weight at most the maximum. -/
lemma exists_class {T Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq C] [DecidableEq Q] [Nonempty Q]
    [Nonempty C] (S : Finset T) (P : T → Finset Q) (cl : T → Q → C) :
    ∃ π c, (∑ τ ∈ S, ((P τ).card : ℝ)) / (Fintype.card Q * Fintype.card C) ≤
      ((S.filter fun τ => π ∈ P τ ∧ cl τ π = c).card : ℝ) := by
  classical
  by_contra h
  push Not at h
  have hid : ∑ π : Q, ∑ c : C, ((S.filter fun τ => π ∈ P τ ∧ cl τ π = c).card : ℝ) =
      ∑ τ ∈ S, ((P τ).card : ℝ) := by
    have key : ∀ τ, ∑ π : Q, ∑ c : C, (if π ∈ P τ ∧ cl τ π = c then (1 : ℝ) else 0) = ((P τ).card : ℝ) := by
      intro τ
      have : ∀ π : Q, ∑ c : C, (if π ∈ P τ ∧ cl τ π = c then (1 : ℝ) else 0) = if π ∈ P τ then 1 else 0 := by
        intro π
        by_cases h : π ∈ P τ <;> simp [h]
      simp only [this, Finset.sum_boole]
      simp
    calc _ = ∑ π : Q, ∑ c : C, ∑ τ ∈ S, (if π ∈ P τ ∧ cl τ π = c then (1 : ℝ) else 0) := by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ = ∑ τ ∈ S, ∑ π : Q, ∑ c : C, (if π ∈ P τ ∧ cl τ π = c then (1 : ℝ) else 0) := by
          rw [Finset.sum_congr rfl (fun π _ => Finset.sum_comm)]
          exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun τ _ => key τ
  have hlt : ∑ π : Q, ∑ c : C, ((S.filter fun τ => π ∈ P τ ∧ cl τ π = c).card : ℝ) <
      ∑ π : Q, ∑ c : C, (∑ τ ∈ S, ((P τ).card : ℝ)) / (Fintype.card Q * Fintype.card C) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun π _ =>
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => h π c
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  rw [hid] at hlt
  have hpos : (0 : ℝ) < Fintype.card Q * Fintype.card C := by positivity
  rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at hlt
  exact lt_irrefl _ hlt

/-- Pigeonhole over the frozen point: if `e ≤ 𝔼_u g_τ(u)` for all `τ ∈ S` with `0 ≤ g ≤ 1`, there is a `u` with
`g_τ(u) ≥ e/2` for at least `(e/2)|S|` of the `τ ∈ S`. -/
lemma exists_pop {T U : Type*} [Fintype U] [Nonempty U] (S : Finset T) (g : T → U → ℝ)
    (hg1 : ∀ τ u, g τ u ≤ 1) (e : ℝ) (he0 : 0 ≤ e) (he : ∀ τ ∈ S, e ≤ 𝔼 u, g τ u) :
    ∃ u, (e / 2) * S.card ≤ ((S.filter fun τ => e / 2 ≤ g τ u).card : ℝ) := by
  classical
  have h1 : e * S.card ≤ 𝔼 u, ∑ τ ∈ S, g τ u := by
    rw [Finset.expect_sum_comm]
    calc e * S.card = ∑ τ ∈ S, e := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum he
  obtain ⟨u, hu⟩ : ∃ u, e * S.card ≤ ∑ τ ∈ S, g τ u := by
    by_contra hcon
    push Not at hcon
    have : (𝔼 u, ∑ τ ∈ S, g τ u) < e * S.card := by
      have h3 : ∑ u : U, ∑ τ ∈ S, g τ u < ∑ u : U, e * S.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hcon u
      rw [Finset.expect_eq_sum_div_card, div_lt_iff₀ (by positivity)]
      simpa [Finset.sum_const, mul_comm] using h3
    linarith
  refine ⟨u, ?_⟩
  have h2 : ∑ τ ∈ S, g τ u ≤ ((S.filter fun τ => e / 2 ≤ g τ u).card : ℝ) + e / 2 * S.card := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun τ => e / 2 ≤ g τ u)]
    have a1 : ∑ τ ∈ S.filter (fun τ => e / 2 ≤ g τ u), g τ u ≤
        ((S.filter fun τ => e / 2 ≤ g τ u).card : ℝ) := by
      calc _ ≤ ∑ τ ∈ S.filter (fun τ => e / 2 ≤ g τ u), (1 : ℝ) := Finset.sum_le_sum fun τ _ => hg1 τ u
        _ = _ := by simp
    have a2 : ∑ τ ∈ S.filter (fun τ => ¬ e / 2 ≤ g τ u), g τ u ≤ e / 2 * S.card := by
      calc _ ≤ ∑ τ ∈ S.filter (fun τ => ¬ e / 2 ≤ g τ u), (e / 2) :=
            Finset.sum_le_sum fun τ hτ => le_of_lt (not_le.1 (Finset.mem_filter.1 hτ).2)
        _ = (S.filter (fun τ => ¬ e / 2 ≤ g τ u)).card * (e / 2) := by simp
        _ ≤ S.card * (e / 2) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by linarith)
        _ = _ := by ring
    linarith
  nlinarith

end Generic

namespace MLBogData

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [∀ i, AddCommGroup (G i)]

/-- The output forms of the biased structure claim (ii): `T, T', T'' : G₀ × G_I → F_p` (forms on `I`, additive in the
`G₀`-variable) and `Γ : G_I → F_p`, together with the coefficient vectors `μ, μ', ν, ν'`. -/
structure Pkg (d : MLBogData p k m r G₀ G) where
  μ : Fin r → ZMod p
  μ' : Fin r → ZMod p
  ν : Fin r → ZMod p
  ν' : Fin r → ZMod p
  T : G₀ → (∀ i, G i) → ZMod p
  T' : G₀ → (∀ i, G i) → ZMod p
  T'' : G₀ → (∀ i, G i) → ZMod p
  Γ : (∀ i, G i) → ZMod p
  T_form : ∀ a, IsFormOn p d.I (T a)
  T'_form : ∀ a, IsFormOn p d.I (T' a)
  T''_form : ∀ a, IsFormOn p d.I (T'' a)
  Γ_form : IsFormOn p d.I Γ
  T_add : ∀ a a' w, T (a + a') w = T a w + T a' w
  T'_add : ∀ a a' w, T' (a + a') w = T' a w + T' a' w
  T''_add : ∀ a a' w, T'' (a + a') w = T'' a w + T'' a' w

variable {d : MLBogData p k m r G₀ G}

/-- The form `μ·α_{x+a} + μ'·α_x + ν·α_{y+a} + ν'·α_y + T_a + T'_x + T''_y + Γ` ([Mil26] L1539-L1544). -/
def Pkg.F (P : Pkg d) (a x y : G₀) (w : ∀ i, G i) : ZMod p :=
  d.Mform P.μ P.μ' P.ν P.ν' a x y w + P.T a w + P.T' x w + P.T'' y w + P.Γ w

lemma Pkg.T_zero (P : Pkg d) (w : ∀ i, G i) : P.T 0 w = 0 := by
  have := P.T_add 0 0 w
  simpa using this

lemma Pkg.T_neg (P : Pkg d) (a : G₀) (w : ∀ i, G i) : P.T (-a) w = - P.T a w := by
  have := P.T_add a (-a) w
  rw [add_neg_cancel, P.T_zero] at this
  linear_combination -this

lemma Pkg.T'_zero (P : Pkg d) (w : ∀ i, G i) : P.T' 0 w = 0 := by
  have := P.T'_add 0 0 w
  simpa using this

lemma Pkg.T'_neg (P : Pkg d) (a : G₀) (w : ∀ i, G i) : P.T' (-a) w = - P.T' a w := by
  have := P.T'_add a (-a) w
  rw [add_neg_cancel, P.T'_zero] at this
  linear_combination -this

lemma Pkg.T''_zero (P : Pkg d) (w : ∀ i, G i) : P.T'' 0 w = 0 := by
  have := P.T''_add 0 0 w
  simpa using this

lemma Pkg.T''_neg (P : Pkg d) (a : G₀) (w : ∀ i, G i) : P.T'' (-a) w = - P.T'' a w := by
  have := P.T''_add a (-a) w
  rw [add_neg_cancel, P.T''_zero] at this
  linear_combination -this

/-- The relabelling `(x+a, x) → (x', x'-a)` applied to both pairs of the quadruple (`a' = -a`, `x' = x + a`,
`y' = y + a`): `μ ↔ μ'`, `ν ↔ ν'`, `T ↦ T' + T'' - T` (additivity of `θ` in `x`). -/
def Pkg.flip (P : Pkg d) : Pkg d where
  μ := P.μ'
  μ' := P.μ
  ν := P.ν'
  ν' := P.ν
  T := fun a w => P.T' a w + P.T'' a w - P.T a w
  T' := P.T'
  T'' := P.T''
  T_form := fun a => Rank.isFormOn_sub (Rank.isFormOn_add (P.T'_form a) (P.T''_form a)) (P.T_form a)
  T'_form := P.T'_form
  T''_form := P.T''_form
  Γ := P.Γ
  Γ_form := P.Γ_form
  T_add := fun a a' w => by simp only [P.T_add, P.T'_add, P.T''_add]; ring
  T'_add := P.T'_add
  T''_add := P.T''_add

/-- The relabelling swapping the two pairs `(x+a, x) ↔ (y+a, y)`. -/
def Pkg.swap (P : Pkg d) : Pkg d where
  μ := P.ν
  μ' := P.ν'
  ν := P.μ
  ν' := P.μ'
  T := P.T
  T' := P.T''
  T'' := P.T'
  T_form := P.T_form
  T'_form := P.T''_form
  T''_form := P.T'_form
  Γ := P.Γ
  Γ_form := P.Γ_form
  T_add := P.T_add
  T'_add := P.T''_add
  T''_add := P.T'_add

lemma Pkg.flip_F (P : Pkg d) (a x y : G₀) (w : ∀ i, G i) :
    P.flip.F (-a) (x + a) (y + a) w = P.F a x y w := by
  simp only [Pkg.F, Pkg.flip, Mform, add_neg_cancel_right, P.T'_add, P.T''_add, P.T'_neg, P.T''_neg, P.T_neg]
  ring

lemma Pkg.swap_F (P : Pkg d) (a x y : G₀) (w : ∀ i, G i) :
    P.swap.F a y x w = P.F a x y w := by
  simp only [Pkg.F, Pkg.swap, Mform]
  ring

section Count

lemma vec4_zero {α : Type*} (a b c e : α) : ![a, b, c, e] 0 = a := rfl
lemma vec4_one {α : Type*} (a b c e : α) : ![a, b, c, e] 1 = b := rfl
lemma vec4_two {α : Type*} (a b c e : α) : ![a, b, c, e] 2 = c := rfl
lemma vec4_three {α : Type*} (a b c e : α) : ![a, b, c, e] 3 = e := rfl

variable [Fintype G₀] [∀ i, Fintype (G i)]

open Classical in
/-- The number of triples `(a, x, y)` with `x + a, x, y + a, y ∈ X`, the `σ`-th coefficient vector (`σ = 0, 1, 2, 3` for
`μ, μ', ν, ν'`) outside `Λ` at the `σ`-th point of `(x+a, x, y+a, y)`, and `thr ≤ ‖bias F‖`. -/
def Pkg.cnt (P : Pkg d) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (σ : Fin 4)
    (thr : ℝ) : ℝ :=
  ((Finset.univ.filter fun τ : G₀ × G₀ × G₀ =>
    τ.2.1 + τ.1 ∈ X ∧ τ.2.1 ∈ X ∧ τ.2.2 + τ.1 ∈ X ∧ τ.2.2 ∈ X ∧
      ![P.μ, P.μ', P.ν, P.ν'] σ ∉ Λ (xs τ.1 τ.2.1 τ.2.2 σ) ∧ thr ≤ ‖bias p (P.F τ.1 τ.2.1 τ.2.2)‖).card : ℝ)

/-- The relabelling `(a, x, y) ↦ (-a, x + a, y + a)`. -/
def flipE (G₀ : Type) [AddCommGroup G₀] : G₀ × G₀ × G₀ ≃ G₀ × G₀ × G₀ where
  toFun τ := (-τ.1, τ.2.1 + τ.1, τ.2.2 + τ.1)
  invFun τ := (-τ.1, τ.2.1 + τ.1, τ.2.2 + τ.1)
  left_inv τ := by simp
  right_inv τ := by simp

/-- The relabelling `(a, x, y) ↦ (a, y, x)`. -/
def swapE (G₀ : Type) : G₀ × G₀ × G₀ ≃ G₀ × G₀ × G₀ where
  toFun τ := (τ.1, τ.2.2, τ.2.1)
  invFun τ := (τ.1, τ.2.2, τ.2.1)
  left_inv τ := by simp
  right_inv τ := by simp

lemma Pkg.cnt_flip (P : Pkg d) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (thr : ℝ) :
    P.cnt X Λ 1 thr = P.flip.cnt X Λ 0 thr := by
  unfold Pkg.cnt
  refine congrArg (Nat.cast : ℕ → ℝ) (Finset.card_equiv (flipE G₀) fun τ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨a, x, y⟩ := τ
  have hF : P.flip.F (-a) (x + a) (y + a) = P.F a x y := funext (P.flip_F a x y)
  simp only [flipE, Equiv.coe_fn_mk]
  rw [hF]
  simp only [Pkg.flip, xs, vec4_zero, vec4_one, add_neg_cancel_right]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> exact ⟨h2, h1, h4, h3, h5, h6⟩

lemma Pkg.cnt_swap2 (P : Pkg d) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (thr : ℝ) :
    P.cnt X Λ 2 thr = P.swap.cnt X Λ 0 thr := by
  unfold Pkg.cnt
  refine congrArg (Nat.cast : ℕ → ℝ) (Finset.card_equiv (swapE G₀) fun τ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨a, x, y⟩ := τ
  have hF : P.swap.F a y x = P.F a x y := funext (P.swap_F a x y)
  simp only [swapE, Equiv.coe_fn_mk]
  rw [hF]
  simp only [Pkg.swap, xs, vec4_zero, vec4_two]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> exact ⟨h3, h4, h1, h2, h5, h6⟩

lemma Pkg.cnt_swap3 (P : Pkg d) (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (thr : ℝ) :
    P.cnt X Λ 3 thr = P.swap.cnt X Λ 1 thr := by
  unfold Pkg.cnt
  refine congrArg (Nat.cast : ℕ → ℝ) (Finset.card_equiv (swapE G₀) fun τ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨a, x, y⟩ := τ
  have hF : P.swap.F a y x = P.F a x y := funext (P.swap_F a x y)
  simp only [swapE, Equiv.coe_fn_mk]
  rw [hF]
  simp only [Pkg.swap, xs, vec4_one, vec4_three]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> exact ⟨h3, h4, h1, h2, h5, h6⟩

/-- The slot normalization: if some slot `σ` carries the outside-`Λ` coefficient, there is a package with slot `0`
(the relabellings use additivity of `θ` in `x`). -/
lemma exists_slot_zero (X : Finset G₀) (Λ : G₀ → Submodule (ZMod p) (Fin r → ZMod p)) (c thr : ℝ) {σ : Fin 4}
    (P : Pkg d) (h : c ≤ P.cnt X Λ σ thr) : ∃ P' : Pkg d, c ≤ P'.cnt X Λ 0 thr := by
  fin_cases σ
  · exact ⟨P, h⟩
  · exact ⟨P.flip, by rwa [← Pkg.cnt_flip]⟩
  · exact ⟨P.swap, by rwa [← Pkg.cnt_swap2]⟩
  · exact ⟨P.swap.flip, by rw [← Pkg.cnt_flip, ← Pkg.cnt_swap3]; exact h⟩

end Count

end MLBogData

end RestrictedAPInverse.Mil26F
