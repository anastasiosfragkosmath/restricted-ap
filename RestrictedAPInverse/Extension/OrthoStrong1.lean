module

public import RestrictedAPInverse.Extension.Manip4

/-!
# [MultilinearExtensions] Proposition `orthoStrong`, part 1: the set of points with (i)-(iii) is large
(first half of the proof, L435-L449, repaired here)

Descriptors `Desc = κp × Finset ι × Option (Fin m)` index the forms of the printed proof: `(a, J, none)` is
`x ↦ ρ(x_J, pts_a)` for a proper non-empty `J`, and `(a, J, some j)` is `x ↦ β_j(x_J, pts_a)` for a proper non-empty
`J ⊆ I_j` (the points `pts` are the points `q^i`, `p^i` of the two good sequences). The full-support components
`β_j` (`I_j = [k]`) are the `λ`-forms of `nonzeroPtLemma`; this includes `J = I_j = [k]` in (iii).
`GoodPt` collects (i)-(iii). Its density is at least `p^{-k(N0+1)}` with the crude count `N0 = (2𝐬+3)(m+1)2^k` of forms
(the repaired argument needs `T ≥ k(N0 + 1) + k + a + m + 1`, `exponent_ineq`): `nonzeroPtLemma` is applied to `-ρ`, and
`varSize` to the multiaffine map `(forms, ρ + 1)`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {ρ : (∀ i, G i) → ZMod p} {m : ℕ} {β : MixedLinearMap p G m}

/-- Descriptors of the forms of `orthoStrong`. -/
abbrev Desc (ι κp : Type*) (m : ℕ) := κp × Finset ι × Option (Fin m)

/-- A descriptor `(a, J, o)` is valid if `J` is a proper non-empty set of coordinates and, for `o = some j`, `J ⊆ I_j`. -/
def descValid (β : MixedLinearMap p G m) {κp : Type*} (d : Desc ι κp m) : Prop :=
  d.2.1.Nonempty ∧ d.2.1 ≠ Finset.univ ∧ ∀ j, d.2.2 = some j → d.2.1 ⊆ β.supp j

/-- The form of a descriptor. -/
def descForm (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) {κp : Type*} (pts : κp → ∀ i, G i)
    (d : Desc ι κp m) : (∀ i, G i) → ZMod p :=
  fun x => match d.2.2 with
    | none => ρ (d.2.1.piecewise x (pts d.1))
    | some j => β.comp j (d.2.1.piecewise x (pts d.1))

lemma isFormOn_descForm (hρ : IsFormOn p Finset.univ ρ) {κp : Type*} (pts : κp → ∀ i, G i) {d : Desc ι κp m}
    (hd : descValid β d) : IsFormOn p d.2.1 (descForm ρ β pts d) := by
  obtain ⟨a, J, o⟩ := d
  cases o with
  | none =>
    have := isFormOn_piecewise_left hρ J (pts a)
    rw [Finset.univ_inter] at this
    exact this
  | some j =>
    have := isFormOn_piecewise_left (β.isFormOn j) J (pts a)
    rw [Finset.inter_eq_right.2 (hd.2.2 j rfl)] at this
    exact this

/-- The conditions (i)-(iii) of `orthoStrong`, in the form used by the proof. -/
def GoodPt (ρ : (∀ i, G i) → ZMod p) (β : MixedLinearMap p G m) {κp : Type*} (pts : κp → ∀ i, G i)
    (e : ∀ i, G i) : Prop :=
  ρ e = -1 ∧ (∀ j, β.supp j = Finset.univ → β.comp j e = 0) ∧
    ∀ d : Desc ι κp m, descValid β d → descForm ρ β pts d e = 0

lemma GoodPt.mix_rho {κp : Type*} {pts : κp → ∀ i, G i} {e : ∀ i, G i} (h : GoodPt ρ β pts e) (a : κp)
    {I : Finset ι} (h1 : I.Nonempty) (h2 : I ≠ Finset.univ) : ρ (I.piecewise e (pts a)) = 0 :=
  h.2.2 (a, I, none) ⟨h1, h2, fun j hj => by simp at hj⟩

lemma GoodPt.mix_beta {κp : Type*} {pts : κp → ∀ i, G i} {e : ∀ i, G i} (h : GoodPt ρ β pts e) (a : κp)
    (j : Fin m) {J : Finset ι} (h1 : J.Nonempty) (h2 : J ⊆ β.supp j) :
    β.comp j (J.piecewise e (pts a)) = 0 := by
  by_cases hJ : J = Finset.univ
  · subst hJ
    have hs : β.supp j = Finset.univ := Finset.eq_univ_of_forall fun i => h2 (Finset.mem_univ i)
    simpa [Finset.piecewise_univ] using h.2.1 j hs
  · exact h.2.2 (a, J, some j) ⟨h1, hJ, fun j' hj' => by
      have : j' = j := by simpa using hj'.symm
      subst this; exact h2⟩

/-- The sum form `ρ + ∑ μ_i β_i`, with `μ` supported on full-support components, is homogeneous of degree one in each
coordinate. -/
lemma sumForm_scale (hρ : IsFormOn p Finset.univ ρ) (μ : Fin m → ZMod p)
    (hμ : ∀ i, β.supp i ≠ Finset.univ → μ i = 0) (i₀ : ι) (c : ZMod p) (x : ∀ i, G i) :
    ρ (Function.update x i₀ (c • x i₀)) + ∑ i, μ i * β.comp i (Function.update x i₀ (c • x i₀)) =
      c * (ρ x + ∑ i, μ i * β.comp i x) := by
  have hterm : ∀ i, μ i * β.comp i (Function.update x i₀ (c • x i₀)) = c * (μ i * β.comp i x) := by
    intro i
    by_cases hs : β.supp i = Finset.univ
    · rw [(β.isFormOn i).map_update_smul (by rw [hs]; exact Finset.mem_univ _) x c (x i₀),
        Function.update_eq_self]
      ring
    · simp [hμ i hs]
  rw [hρ.map_update_smul (Finset.mem_univ i₀) x c (x i₀), Function.update_eq_self]
  simp only [hterm, mul_add, Finset.mul_sum]

/-- The bias of `-ρ + ∑ λ_j β'_j` (`β'_j = β_j` for full-support `j`, `0` otherwise) is bounded by the quasirandomness
condition (negation is the substitution `x_{i₀} ↦ -x_{i₀}`). -/
lemma bias_neg_lt [Nonempty ι] (hρ : IsFormOn p Finset.univ ρ) (hqr : QrCondition ρ β) (lam : Fin m → ZMod p) :
    ‖bias p (fun x => -ρ x + ∑ j, lam j * (if β.supp j = Finset.univ then β.comp j x else 0))‖ <
      1 / (2 * (Fintype.card ι : ℝ) ^ 2) *
        ((p : ℝ) ^ ((2 * Fintype.card ι ^ 2 + Fintype.card ι + 1) * (m + 1) * 2 ^ (2 * Fintype.card ι + 3)))⁻¹ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set μ : Fin m → ZMod p := fun j => if β.supp j = Finset.univ then -lam j else 0 with hμdef
  have hμ : ∀ i, β.supp i ≠ Finset.univ → μ i = 0 := fun i hi => by simp [hμdef, hi]
  have h := hqr μ hμ
  have e : (fun x => -ρ x + ∑ j, lam j * (if β.supp j = Finset.univ then β.comp j x else 0)) =
      fun x => (-1 : ZMod p) * (ρ x + ∑ i, μ i * β.comp i x) := by
    funext x
    have hs : ∑ j, lam j * (if β.supp j = Finset.univ then β.comp j x else 0) =
        -∑ i, μ i * β.comp i x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : β.supp j = Finset.univ <;> simp [hμdef, hj]
    rw [hs]; ring
  have hb := bias_const_mul (g := fun x => ρ x + ∑ i, μ i * β.comp i x) (c := -1) (by simp) i₀
    (fun x => sumForm_scale hρ μ hμ i₀ (-1) x)
  rw [e, hb]
  exact h

end RestrictedAPInverse.Extension
