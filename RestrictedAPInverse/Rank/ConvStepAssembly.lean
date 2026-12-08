module

public import RestrictedAPInverse.Rank.ConvStepParts

/-!
# The new data of the step of `Conv`

Step `l-1 → l` of `Conv` ([LukaRank] L632-L636, L645-L648): the new forms
`β' = (β_v, β_v(·[d := 0]), τ_{v,a})` with coefficients `μ'_{(i,j,ν)} = (μ_{iv}, -μ_{jv}, (μ_i - μ_j)_v ν_a)`,
constants `c'_{(i,j,ν)} = c_i conj c_j |F|^{-u}`, and the identity `conv_d S = ∑ c' χ(∑ μ' β')` at every point where the
approximation `{λ·τ = 0} ≈ {λ·Ψ = 0}` holds exactly.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Classical

namespace RestrictedAPInverse.Rank

section Assembly

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {G : Fin (j + 2) → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] {s u m : ℕ}

/-- The new forms `β' = (β_v, β_v(·[d:=0]), τ_{v,a})`, indexed by `Fin s ⊕ Fin s ⊕ (Fin s × Fin u)`. -/
def stepBeta (β : Fin s → (∀ i, G i) → ZMod p) (τ : Fin s → (∀ i, G i) → Fin u → ZMod p) (d : Fin (j + 2))
    (b : Fin s ⊕ (Fin s ⊕ (Fin s × Fin u))) (x : ∀ i, G i) : ZMod p :=
  Sum.elim (fun v => β v x) (Sum.elim (fun v => β v (Function.update x d 0)) (fun va => τ va.1 x va.2)) b

/-- The new coefficients `μ'_{(i,j,ν)} = (μ_{iv}, -μ_{jv}, (μ_i - μ_j)_v ν_a)`. -/
def stepMu (μ : Fin m → Fin s → ZMod p) (q : Fin m × Fin m × (Fin u → ZMod p))
    (b : Fin s ⊕ (Fin s ⊕ (Fin s × Fin u))) : ZMod p :=
  Sum.elim (μ q.1) (Sum.elim (fun v => - μ q.2.1 v) (fun va => (μ q.1 va.1 - μ q.2.1 va.1) * q.2.2 va.2)) b

/-- The new constants `c'_{(i,j,ν)} = c_i conj c_j |F|^{-u}`. -/
def stepC (c : Fin m → ℂ) (q : Fin m × Fin m × (Fin u → ZMod p)) : ℂ :=
  c q.1 * (starRingEnd ℂ) (c q.2.1) * ((Fintype.card (Fin u → ZMod p) : ℂ))⁻¹

lemma sum_stepBeta (β : Fin s → (∀ i, G i) → ZMod p) (τ : Fin s → (∀ i, G i) → Fin u → ZMod p) (d : Fin (j + 2))
    (μ : Fin m → Fin s → ZMod p) (q : Fin m × Fin m × (Fin u → ZMod p)) (x : ∀ i, G i) :
    ∑ b, stepMu μ q b * stepBeta β τ d b x =
      (∑ v, μ q.1 v * β v x - ∑ v, μ q.2.1 v * β v (Function.update x d 0)) +
        ∑ va : Fin s × Fin u, ((μ q.1 va.1 - μ q.2.1 va.1) * q.2.2 va.2) * τ va.1 x va.2 := by
  simp only [stepMu, stepBeta, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
  ring

/-- `conv_d` of the old sum equals the new sum when the Bohr approximation is exact at `x` ([LukaRank] L632-L636). -/
theorem dirConv_eq_stepSum {β : Fin s → (∀ i, G i) → ZMod p} (hβ : ∀ v, IsMultiaffine (β v))
    (τ : Fin s → (∀ i, G i) → Fin u → ZMod p) (c : Fin m → ℂ) (μ : Fin m → Fin s → ZMod p) (d : Fin (j + 2))
    (x : ∀ i, G i)
    (hx : ∀ lam : Fin s → ZMod p, ∑ v, lam v • colMap β d v x = 0 ↔ ∑ v, lam v • τ v x = 0) :
    dirConv d (fun y => ∑ i, c i * ep p (∑ v, μ i v * β v y)) x =
      ∑ q : Fin m × Fin m × (Fin u → ZMod p), stepC c q * ep p (∑ b, stepMu μ q b * stepBeta β τ d b x) := by
  rw [dirConv_expSum c (fun i y => ∑ v, μ i v * β v y) (fun i => isMultiaffine_linComb hβ (μ i)) d x]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have hite : (if linPart (isMultiaffine_linComb hβ (μ i)) d x = linPart (isMultiaffine_linComb hβ (μ i')) d x then
      (1 : ℂ) else 0) = if ∑ v, (μ i v - μ i' v) • τ v x = 0 then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    rw [linPart_eq_iff hβ d (μ i) (μ i') x]
    exact hx _
  rw [hite, indicator_eq_expect, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [sum_stepBeta, ep_add, sub_eq_add_neg]
  simp only [stepC]
  ring

end Assembly

end RestrictedAPInverse.Rank
