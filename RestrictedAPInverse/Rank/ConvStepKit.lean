module

public import RestrictedAPInverse.Rank.ConvState

/-!
# Ingredients of the step `l-1 → l` of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L612-L648): the algebraic and counting lemmas that the step assembles.

* `colMap β d v x = (z ↦ β_v(x[d:=z]) - β_v(x[d:=0]))` (the source's `Ψ_v`, as a map into functions `G_d → F_p`), multiaffine and
  ignoring `d`; `linPart_eq_iff` relates `Γ_i = Γ_j` to `∑_v (μ_i - μ_j)_v Ψ_v = 0`;
* `indicator_eq_expect`: `1[∑_v λ_v τ_v = 0] = 𝔼_ν χ(∑_{v,a} λ_v ν_a τ_{v,a})` (orthogonality);
* `card_filter_exists_le` (union bound), `card_le_add_of_imp`, `card_cols_le` (Markov along the coordinate `d`, via
  `expect_update_eq`).
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Multiaffine

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

lemma isMultiaffine_update_zero {H : Type*} [AddCommGroup H] {Φ : (∀ i, G i) → H} (hΦ : IsMultiaffine Φ) (d : ι) :
    IsMultiaffine (fun x => Φ (Function.update x d 0)) := by
  intro i x a b c
  by_cases hi : i = d
  · subst hi
    simp only [Function.update_idem]
    abel
  · simp only [Function.update_comm hi]
    exact hΦ i _ a b c

lemma isMultiaffine_linComb {s : ℕ} {β : Fin s → (∀ i, G i) → ZMod p} (hβ : ∀ j, IsMultiaffine (β j))
    (lam : Fin s → ZMod p) : IsMultiaffine (fun x => ∑ v, lam v * β v x) := by
  intro d x a b c
  simp only [hβ _ d x a b c, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma isMultiaffine_sumElim {T₁ T₂ : Type*} {A : (∀ i, G i) → T₁ → ZMod p} {C : (∀ i, G i) → T₂ → ZMod p}
    (hA : IsMultiaffine A) (hC : IsMultiaffine C) :
    IsMultiaffine (fun x => (Sum.elim (A x) (C x) : T₁ ⊕ T₂ → ZMod p)) := by
  intro d x a b c
  funext z
  rcases z with z | z
  · exact congrFun (hA d x a b c) z
  · exact congrFun (hC d x a b c) z

end Multiaffine

section ColMap

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- `Ψ_v(x) = (z ↦ β_v(x[d := z]) - β_v(x[d := 0]))`: the linear part of `β_v` in direction `d`, as a function of `x`. -/
def colMap {s : ℕ} (β : Fin s → (∀ i, G i) → ZMod p) (d : ι) (v : Fin s) (x : ∀ i, G i) : G d → ZMod p :=
  fun z => β v (Function.update x d z) - β v (Function.update x d 0)

lemma isMultiaffine_colMap {s : ℕ} {β : Fin s → (∀ i, G i) → ZMod p} (hβ : ∀ j, IsMultiaffine (β j)) (d : ι)
    (v : Fin s) : IsMultiaffine (colMap β d v) := by
  intro i x a b c
  funext z
  simp only [colMap, Pi.add_apply, Pi.sub_apply]
  by_cases hi : i = d
  · subst hi
    simp only [Function.update_idem]
    ring
  · simp only [Function.update_comm hi]
    rw [hβ v i _ a b c, hβ v i (Function.update x d 0) a b c]
    ring

lemma agreeOn_colMap {s : ℕ} (β : Fin s → (∀ i, G i) → ZMod p) (d : ι) (v : Fin s) :
    AgreeOn (Finset.univ.erase d) (colMap β d v) := by
  intro x y hxy
  have : ∀ z : G d, Function.update x d z = Function.update y d z := by
    intro z
    funext i
    by_cases hi : i = d
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact hxy i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
  funext z
  simp only [colMap, this]

lemma sum_colMap_apply {s : ℕ} (β : Fin s → (∀ i, G i) → ZMod p) (d : ι) (lam : Fin s → ZMod p) (x : ∀ i, G i)
    (z : G d) : (∑ v, lam v • colMap β d v x) z =
      ∑ v, lam v * (β v (Function.update x d z) - β v (Function.update x d 0)) := by
  simp [Finset.sum_apply, colMap]

lemma linPart_eq_iff {s : ℕ} {β : Fin s → (∀ i, G i) → ZMod p} (hβ : ∀ j, IsMultiaffine (β j)) (d : ι)
    (μ₁ μ₂ : Fin s → ZMod p) (x : ∀ i, G i) :
    linPart (isMultiaffine_linComb hβ μ₁) d x = linPart (isMultiaffine_linComb hβ μ₂) d x ↔
      ∑ v, (μ₁ v - μ₂ v) • colMap β d v x = 0 := by
  rw [AddMonoidHom.ext_iff, funext_iff]
  refine forall_congr' fun z => ?_
  rw [sum_colMap_apply, linPart_apply, linPart_apply, Pi.zero_apply, ← sub_eq_zero]
  have : (∑ v, μ₁ v * β v (Function.update x d z) - ∑ v, μ₁ v * β v (Function.update x d 0)) -
      (∑ v, μ₂ v * β v (Function.update x d z) - ∑ v, μ₂ v * β v (Function.update x d 0)) =
      ∑ v, (μ₁ v - μ₂ v) * (β v (Function.update x d z) - β v (Function.update x d 0)) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [this]

end ColMap

section Orthogonality

variable {p : ℕ} [Fact p.Prime]

/-- `1[∑_v λ_v w_v = 0] = 𝔼_ν χ(∑_{v,a} λ_v ν_a w_{v,a})` ([LukaRank] L621-L622). -/
lemma indicator_eq_expect {s u : ℕ} (lam : Fin s → ZMod p) (w : Fin s → Fin u → ZMod p) :
    (if ∑ v, lam v • w v = 0 then (1 : ℂ) else 0) =
      𝔼 ν : Fin u → ZMod p, ep p (∑ va : Fin s × Fin u, (lam va.1 * ν va.2) * w va.1 va.2) := by
  rw [← expect_ep_dotProduct p (∑ v, lam v • w v)]
  refine Finset.expect_congr rfl fun ν _ => ?_
  congr 1
  rw [Fintype.sum_prod_type, dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Orthogonality

section Counting

lemma card_le_add_of_imp {Ω : Type*} [Fintype Ω] {P Q R : Ω → Prop} {iP : DecidablePred P} {iQ : DecidablePred Q}
    {iR : DecidablePred R} (h : ∀ x, P x → Q x ∨ R x) {a b : ℝ}
    (hQ : ((Finset.univ.filter Q).card : ℝ) ≤ a) (hR : ((Finset.univ.filter R).card : ℝ) ≤ b) :
    ((Finset.univ.filter P).card : ℝ) ≤ a + b := by
  have hsub : (Finset.univ.filter P) ⊆ (Finset.univ.filter Q) ∪ (Finset.univ.filter R) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h1 := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  push_cast at h1
  linarith

/-- Union bound: `|⋃_b {P b}| ≤ |β| δ` when each `{P b}` has at most `δ` points. -/
lemma card_filter_exists_le {α β : Type*} [Fintype α] [Fintype β] (P : β → α → Prop)
    {iP : ∀ b, DecidablePred (P b)} {iE : DecidablePred fun x => ∃ b, P b x} {δ : ℝ}
    (h : ∀ b, ((Finset.univ.filter (P b)).card : ℝ) ≤ δ) :
    ((Finset.univ.filter fun x => ∃ b, P b x).card : ℝ) ≤ Fintype.card β * δ := by
  have h1 : (Finset.univ.filter fun x => ∃ b, P b x) ⊆ Finset.univ.biUnion fun b => Finset.univ.filter (P b) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨b, hb⟩ := hx
    exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by simpa using hb⟩
  have h3 : ((Finset.univ.biUnion fun b => Finset.univ.filter (P b)).card : ℝ) ≤
      ∑ b : β, ((Finset.univ.filter (P b)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
  calc _ ≤ ((Finset.univ.biUnion fun b => Finset.univ.filter (P b)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card h1
    _ ≤ ∑ b : β, ((Finset.univ.filter (P b)).card : ℝ) := h3
    _ ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => h b
    _ = _ := by simp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- Markov along the coordinate `d` ([LukaRank] L639-L641): if `E` has density `≤ θ`, the columns in direction `d` meeting `E`
in density `≥ θ₃` have density `≤ θ / θ₃`. -/
lemma card_cols_le (d : ι) (E : (∀ i, G i) → Prop) [DecidablePred E] {θ θ₃ : ℝ} (hθ₃ : 0 < θ₃)
    (hE : ((Finset.univ.filter fun x : (∀ i, G i) => E x).card : ℝ) ≤ θ * Fintype.card (∀ i, G i)) :
    ((Finset.univ.filter fun x : (∀ i, G i) =>
      θ₃ * Fintype.card (G d) ≤ ((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ)).card : ℝ) ≤
      (θ / θ₃) * Fintype.card (∀ i, G i) := by
  have hGd : (0 : ℝ) < Fintype.card (G d) := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  set c : (∀ i, G i) → ℝ := fun x => ((Finset.univ.filter fun z : G d => E (Function.update x d z)).card : ℝ)
    with hc
  have hsum : ∑ x, c x = Fintype.card (G d) * ((Finset.univ.filter fun x : (∀ i, G i) => E x).card : ℝ) := by
    have h := expect_update_eq d (fun x : (∀ i, G i) => if E x then (1 : ℝ) else 0)
    simp only [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ] at h
    simp only [← Finset.sum_div] at h
    rw [div_eq_div_iff hΩ.ne' (by positivity), div_mul_eq_mul_div, mul_div_assoc] at h
    have h' : ∑ x, c x = ∑ i : (∀ i, G i), ((Finset.univ.filter fun z : G d => E (Function.update i d z)).card : ℝ) :=
      rfl
    rw [h']
    have h6 : (∑ i : (∀ i, G i), ((Finset.univ.filter fun z : G d => E (Function.update i d z)).card : ℝ)) *
        Fintype.card (∀ i, G i) = (Fintype.card (G d) * ((Finset.univ.filter fun x : (∀ i, G i) => E x).card : ℝ)) *
        Fintype.card (∀ i, G i) := by
      field_simp at h
      rw [← h]
      ring
    exact mul_right_cancel₀ hΩ.ne' h6
  set X := Finset.univ.filter fun x : (∀ i, G i) => θ₃ * Fintype.card (G d) ≤ c x with hX
  have h1 : (X.card : ℝ) * (θ₃ * Fintype.card (G d)) ≤ ∑ x, c x := by
    calc (X.card : ℝ) * (θ₃ * Fintype.card (G d)) = ∑ _x ∈ X, θ₃ * Fintype.card (G d) := by simp
      _ ≤ ∑ x ∈ X, c x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
      _ ≤ ∑ x, c x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
        simp [hc]
  rw [hsum] at h1
  have h2 : (X.card : ℝ) * θ₃ ≤ θ * Fintype.card (∀ i, G i) := by
    have : (X.card : ℝ) * θ₃ * Fintype.card (G d) ≤ (θ * Fintype.card (∀ i, G i)) * Fintype.card (G d) := by
      calc _ = (X.card : ℝ) * (θ₃ * Fintype.card (G d)) := by ring
        _ ≤ _ := h1
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hE hGd.le
          linarith
    exact le_of_mul_le_mul_right this hGd
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ₃]
  exact h2

end Counting

end RestrictedAPInverse.Rank
