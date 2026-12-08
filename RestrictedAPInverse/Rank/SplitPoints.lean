module

public import RestrictedAPInverse.Rank.StrongSplit

/-!
# Independent split of the forms and choice of points ([LukaRank] L403-L439)

Given the forms `β_u` (`u : κ`, supports `I_u`) with `{β = 0} ⊆ {A' = 0}`, and `S ≠ ∅`, split the forms with `I_u = S`
into `γ_l` (bias at least `η`) and `ρ_i` (quasirandom against the `γ`'s), discard the `ρ_i` that are not needed, and choose
the points `y_i ∈ G_S` with `ρ_j(y_i) = δ_{ij}`, `γ_l(y_i) = 0`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset Classical

namespace RestrictedAPInverse.Rank

section SplitPoints

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The form with coefficient vector `w`. -/
def combo {T : Type} [Fintype T] (f : T → (∀ i, G i) → ZMod p) (w : T → ZMod p) : (∀ i, G i) → ZMod p :=
  fun x => ∑ t, w t * f t x

lemma combo_lin {T κγ : Type} [Fintype T] [Fintype κγ] {d : ℕ} (f : T → (∀ i, G i) → ZMod p)
    (v : κγ → T → ZMod p) (v' : Fin d → T → ZMod p) (c : κγ → ZMod p) (e : Fin d → ZMod p) (x : ∀ i, G i) :
    combo f (∑ l, c l • v l + ∑ j, e j • v' j) x = ∑ l, c l * combo f (v l) x + ∑ j, e j * combo f (v' j) x := by
  simp only [combo, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring

lemma isFormOn_combo {S : Finset ι} {T : Type} [Fintype T] (f : T → (∀ i, G i) → ZMod p)
    (hf : ∀ t, IsFormOn p S (f t)) (w : T → ZMod p) : IsFormOn p S (combo f w) :=
  isFormOn_sum _ _ fun t _ => isFormOn_const_mul (hf t) (w t)

/-- A minimal subfamily with a monotone property. -/
lemma exists_min_good {d : ℕ} (P : Finset (Fin d) → Prop) (h : P Finset.univ) :
    ∃ Q, P Q ∧ ∀ j ∈ Q, ¬ P (Q.erase j) := by
  have : ∀ n : ℕ, ∀ Q : Finset (Fin d), Q.card = n → P Q → ∃ Q, P Q ∧ ∀ j ∈ Q, ¬ P (Q.erase j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q hQ hPQ
      by_cases hall : ∀ j ∈ Q, ¬ P (Q.erase j)
      · exact ⟨Q, hPQ, hall⟩
      · push Not at hall
        obtain ⟨j, hj, hPj⟩ := hall
        exact ih (Q.erase j).card (by rw [← hQ]; exact Finset.card_erase_lt_of_mem hj) (Q.erase j) rfl hPj
  exact this _ Finset.univ rfl h

/-- **Independent split and points** ([LukaRank] L403-L439). `S ≠ ∅`; the forms
`β_u` with `I_u = S` are split into `γ_l` (**(i)**: `η ≤ 𝔼 ep(γ_l)`) and `ρ_i` (**(ii)**: every combination with a
non-zero `ρ`-part has bias `< η`), property **(iii)** holds for the zero set of `γ, ρ` and the `β_u` with `I_u ≠ S`, and the
points `y_i ∈ G_S` satisfy `ρ_j(y_i) = δ_{ij}`, `γ_l(y_i) = 0` (and, additionally, `β_u(y_i) = 0` for `I_u ⊊ S`).

**Deviation from the printed discarding (L437-L438), recorded as an uncertainty.** The printed argument discards `ρ_i`
only when no `y` with the required values exists. It does not require the points to kill the lower forms `β_u`
with `I_u ⊊ S`: such a `β_u(y_{I_u})` is a constant that enters the variety `V` of L430 (it is not a condition on `z`), and if
it were non-zero `V` would be empty and the new family would need a non-zero constant form (a form with `I = ∅`, excluded
by the statement). Here the discarded family is chosen minimal for the property
`(γ = 0, ρ_Q = 0, β_u = 0 for I_u ≠ S) ⇒ A' = 0`, and the point for `ρ_i` is a (rescaled) witness of non-redundancy; it
also kills all `β_u` (`I_u ≠ S`), in particular the constants. -/
theorem split_and_points (S : Finset ι) (hS : S.Nonempty) (a : ∀ i, G i) {κ : Type} [Fintype κ]
    (I : κ → Finset ι) (β : κ → (∀ i, G i) → ZMod p) (hβ : ∀ u, IsFormOn p (I u) (β u))
    (A' : (∀ i, G i) → ZMod p) (H0 : ∀ x, (∀ u, β u x = 0) → A' x = 0) {η : ℝ} :
    ∃ (κγ : Type) (_ : Fintype κγ) (t : ℕ) (γ : κγ → (∀ i, G i) → ZMod p)
      (ρ : Fin t → (∀ i, G i) → ZMod p) (y : Fin t → ∀ i, G i),
      (∀ l, IsFormOn p S (γ l)) ∧ (∀ i, IsFormOn p S (ρ i)) ∧
      Fintype.card κγ + t ≤ Fintype.card {u : κ // I u = S} ∧
      (∀ l, η ≤ (sbias p S a (γ l)).re) ∧
      (∀ (ν : κγ → ZMod p) (τ : Fin t → ZMod p), τ ≠ 0 →
        (sbias p S a (fun x => ∑ l, ν l * γ l x + ∑ j, τ j * ρ j x)).re < η) ∧
      (∀ x, (∀ l, γ l x = 0) → (∀ i, ρ i x = 0) → (∀ u, I u ≠ S → β u x = 0) → A' x = 0) ∧
      (∀ i, y i ∈ slab S a) ∧ (∀ i j, ρ j (y i) = if j = i then 1 else 0) ∧ (∀ i l, γ l (y i) = 0) ∧
      (∀ i u, I u ⊆ S → I u ≠ S → β u (y i) = 0) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set T := {u : κ // I u = S} with hT
  have hfS : ∀ u : T, IsFormOn p S (β u.1) := fun u => by
    have := hβ u.1
    rwa [u.2] at this
  let f : T → (∀ i, G i) → ZMod p := fun u => β u.1
  let Good : Set (T → ZMod p) := {w | η ≤ (sbias p S a (combo f w)).re}
  obtain ⟨κγ, hκ, d, vγ, vρ, hvγ, hcard, hρ0, hspan⟩ := exists_split Good
  let γ : κγ → (∀ i, G i) → ZMod p := fun l => combo f (vγ l)
  let ρ0 : Fin d → (∀ i, G i) → ZMod p := fun j => combo f (vρ j)
  have hγS : ∀ l, IsFormOn p S (γ l) := fun l => isFormOn_combo f hfS _
  have hρ0S : ∀ j, IsFormOn p S (ρ0 j) := fun j => isFormOn_combo f hfS _
  -- the old forms are combinations
  have hcomb : ∀ u : T, ∃ (c : κγ → ZMod p) (e : Fin d → ZMod p), ∀ x,
      β u.1 x = ∑ l, c l * γ l x + ∑ j, e j * ρ0 j x := by
    intro u
    obtain ⟨c, e, hce⟩ := hspan (Pi.single u 1)
    refine ⟨c, e, fun x => ?_⟩
    have := combo_lin f vγ vρ c e x
    rw [← hce] at this
    simp only [combo, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    exact this
  -- property (iii) for the full family
  have hPuniv : ∀ x, (∀ l, γ l x = 0) → (∀ j ∈ (Finset.univ : Finset (Fin d)), ρ0 j x = 0) →
      (∀ u, I u ≠ S → β u x = 0) → A' x = 0 := by
    intro x hγx hρx hβx
    refine H0 x fun u => ?_
    by_cases hu : I u = S
    · obtain ⟨c, e, hce⟩ := hcomb ⟨u, hu⟩
      rw [show β u x = β (⟨u, hu⟩ : T).1 x from rfl, hce x]
      simp [hγx, hρx _ (Finset.mem_univ _)]
    · exact hβx u hu
  obtain ⟨Q, hPQ, hmin⟩ := exists_min_good (fun Q : Finset (Fin d) => ∀ x, (∀ l, γ l x = 0) →
    (∀ j ∈ Q, ρ0 j x = 0) → (∀ u, I u ≠ S → β u x = 0) → A' x = 0) hPuniv
  let e : Fin Q.card ≃ Q := Q.equivFin.symm
  let ρ : Fin Q.card → (∀ i, G i) → ZMod p := fun i => ρ0 (e i).1
  obtain ⟨c0, hc0⟩ := hS
  have hwit : ∀ i : Fin Q.card, ∃ y : (∀ i, G i), y ∈ slab S a ∧ (∀ j, ρ j y = if j = i then 1 else 0) ∧
      (∀ l, γ l y = 0) ∧ (∀ u, I u ⊆ S → I u ≠ S → β u y = 0) := by
    intro i
    have hj := (e i).2
    have hnP := hmin _ hj
    push Not at hnP
    obtain ⟨x, hγx, hρx, hβx, hAx⟩ := hnP
    have hrne : ρ0 (e i).1 x ≠ 0 := by
      intro h0
      apply hAx
      refine hPQ x hγx (fun j hj' => ?_) hβx
      by_cases hjj : j = (e i).1
      · rw [hjj]; exact h0
      · exact hρx j (Finset.mem_erase.2 ⟨hjj, hj'⟩)
    set r := ρ0 (e i).1 x with hr
    set y0 : (∀ i, G i) := S.piecewise x a with hy0
    have hy0s : y0 ∈ slab S a := mem_slab.2 fun t ht => by simp [hy0, Finset.piecewise_eq_of_notMem _ _ _ ht]
    set y : (∀ i, G i) := Function.update y0 c0 (r⁻¹ • y0 c0) with hy
    have hys : y ∈ slab S a := update_mem_slab hy0s hc0 _
    have hscale : ∀ g : (∀ i, G i) → ZMod p, IsFormOn p S g → g y = r⁻¹ * g x := by
      intro g hg
      have h1 : g y0 = g x := hg.1 _ _ fun t ht => by simp [hy0, Finset.piecewise_eq_of_mem _ _ _ ht]
      have := (LinIn.of_form hg hc0).2 y0 r⁻¹ (y0 c0)
      rw [Function.update_eq_self] at this
      rw [hy, this, h1]
    refine ⟨y, hys, fun j => ?_, fun l => ?_, fun u hu hus => ?_⟩
    · show ρ0 (e j).1 y = if j = i then 1 else 0
      rw [hscale _ (hρ0S _)]
      by_cases hji : j = i
      · rw [if_pos hji, hji]; exact inv_mul_cancel₀ hrne
      · have hne : (e j).1 ≠ (e i).1 := fun h => hji (e.injective (Subtype.ext h))
        have := hρx (e j).1 (Finset.mem_erase.2 ⟨hne, (e j).2⟩)
        simp [ρ, this, hji]
    · rw [hscale _ (hγS l), hγx l, mul_zero]
    · have h1 : β u y0 = β u x := (hβ u).1 _ _ fun t ht => by simp [hy0, Finset.piecewise_eq_of_mem _ _ _ (hu ht)]
      by_cases hcu : c0 ∈ I u
      · have := (LinIn.of_form (hβ u) hcu).2 y0 r⁻¹ (y0 c0)
        rw [Function.update_eq_self] at this
        rw [hy, this, h1, hβx u hus, mul_zero]
      · rw [hy, isFormOn_update_notMem (hβ u) hcu, h1, hβx u hus]
  choose y hy using hwit
  refine ⟨κγ, hκ, Q.card, γ, ρ, y, hγS, fun i => hρ0S _, ?_, fun l => hvγ l, ?_, ?_, fun i => (hy i).1,
    fun i => (hy i).2.1, fun i => (hy i).2.2.1, fun i => (hy i).2.2.2⟩
  · have : Q.card ≤ d := by simpa using Finset.card_le_univ Q
    exact le_of_le_of_eq (Nat.add_le_add_left this _) hcard
  · intro ν τ' hτ'
    by_contra hge
    push Not at hge
    let τ : Fin d → ZMod p := fun j => if h : j ∈ Q then τ' (e.symm ⟨j, h⟩) else 0
    have hsum : ∀ x, ∑ j, τ j * ρ0 j x = ∑ i, τ' i * ρ i x := by
      intro x
      have h1 : ∑ j, τ j * ρ0 j x = ∑ j ∈ Q, τ j * ρ0 j x :=
        (Finset.sum_subset (Finset.subset_univ Q) (fun j _ hj => by simp [τ, hj])).symm
      rw [h1, ← Finset.sum_coe_sort Q (fun j => τ j * ρ0 j x), ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : τ (e i).1 = τ' i := by simp [τ]
      simp [this, ρ]
    have hw : (∑ l, ν l • vγ l + ∑ j, τ j • vρ j) ∈ Good := by
      show η ≤ (sbias p S a (combo f (∑ l, ν l • vγ l + ∑ j, τ j • vρ j))).re
      have : combo f (∑ l, ν l • vγ l + ∑ j, τ j • vρ j) = fun x => ∑ l, ν l * γ l x + ∑ j, τ' j * ρ j x := by
        funext x
        rw [combo_lin, hsum]
      rw [this]; exact hge
    have h0 := hρ0 ν τ hw
    apply hτ'
    funext i
    have := congrFun h0 (e i).1
    simpa [τ] using this
  · intro x hγx hρx hβx
    refine hPQ x hγx (fun j hj => ?_) hβx
    have := hρx (e.symm ⟨j, hj⟩)
    simpa [ρ] using this

end SplitPoints

end RestrictedAPInverse.Rank
