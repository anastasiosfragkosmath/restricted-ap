module

public import RestrictedAP.Partition.Degree
public import RestrictedAP.Frozen.AffineCombMap
public import Mathlib.Data.ZMod.Basic

/-!
# Restriction of a polynomial to an affine combinatorial map
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP.Partition

variable {p n h : ℕ} [Fact p.Prime]

/-- The linear forms `i ↦ ∑ j, v j i * t_j`. -/
noncomputable def linForms (v : Fin h → Fin n → ZMod p) (i : Fin n) : MvPolynomial (Fin h) (ZMod p) :=
  ∑ j, C (v j i) * X j

/-- The restriction `t ↦ P (a + ∑ t_j v_j)` as a formal polynomial in `t`. -/
noncomputable def restrictPoly (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (P : MvPolynomial (Fin n) (ZMod p)) : MvPolynomial (Fin h) (ZMod p) :=
  bind₁ (fun i => C (a i) + linForms v i) P

theorem totalDegree_linForms (v : Fin h → Fin n → ZMod p) (i : Fin n) :
    (linForms v i).totalDegree ≤ 1 := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  exact le_of_eq (totalDegree_X _)

omit [Fact p.Prime] in
theorem eval_restrictPoly (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p)
    (P : MvPolynomial (Fin n) (ZMod p)) (t : Fin h → ZMod p) :
    eval t (restrictPoly a v P) = eval (affineCombMap a v t) P := by
  have := aeval_bind₁ (R := ZMod p) t (fun i => C (a i) + linForms v i) P
  have e1 : eval t (restrictPoly a v P) = aeval t (restrictPoly a v P) := by
    rw [← coe_aeval_eq_eval]; rfl
  have e2 : eval (affineCombMap a v t) P = aeval (affineCombMap a v t) P := by
    rw [← coe_aeval_eq_eval]; rfl
  rw [e1, e2, restrictPoly, this]
  have : (fun i => (aeval t) (C (a i) + linForms v i)) = affineCombMap a v t := by
    funext i
    simp [affineCombMap, linForms, Finset.sum_apply, mul_comm]
  rw [this]

/-- Degree descent: if the top component is annihilated, the restriction has degree `≤ e`. -/
theorem totalDegree_restrictPoly_le (a : Fin n → ZMod p) (v : Fin h → Fin n → ZMod p) (e : ℕ)
    (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ e + 1)
    (h0 : bind₁ (linForms v) (homogeneousComponent (e + 1) P) = 0) :
    (restrictPoly a v P).totalDegree ≤ e :=
  totalDegree_bind₁_le_of_top_zero a (linForms v) (totalDegree_linForms v) e P hP h0

end RestrictedAP.Partition
