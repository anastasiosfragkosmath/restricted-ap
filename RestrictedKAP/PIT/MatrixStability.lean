module

public import RestrictedKAP.PIT.External
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.RatFunc.Basic
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.Ring.Associator

/-!
# Matrix stability: Appendices A and B of [PIT26]

Formal statements of the lemmas of [PIT26, Appendix A "An additive approximation in mean matrix
rank" (`pit26.txt` lines 1400-1571) and Appendix B "Linear side variables" (lines 1572-1810)], and a
derivation of `RestrictedKAP.PIT.matrix_stability` (stated in `External.lean`) from them.

## Dependency structure of the paper

* `appA_2` (Lemma A.2, intersection of independent subspaces) feeds `appA_3` (Lemma A.3,
  contraction for odd symmetric matrices), which is iterated to prove `appA_1` (Lemma A.1,
  additive approximation of an arbitrary matrix family; this is `matrix_stability` for `l = 0`).
* `appB_2` (B.2, numerical vs. rational rank of a pencil), `appB_3` (B.3, contraction with
  degree = "height" bookkeeping), `appB_4` (B.4, constant coefficient), `appB_5` (B.5, random
  specialisation to a pencil over `F_p`) combine to prove `appB_1` (B.1, additive approximation
  of a family of linear pencils).  `appB_1_numeric` (the "mean rank at `X ∈ F_pⁿ`" clause of B.1)
  is *derived* here from `appB_1` and `appB_2`.
* `appB_6` (Corollary B.6, `d` blocks of multilinear side variables, rational and numerical
  versions) and its table form `appB_6_tables` give `matrix_stability_of_appendix`.

## Interpretive choices (see also the report accompanying this file)

1. **Random subspaces** (A.2, A.3) are modelled by finite probability weights (the lemma assumes
   "finite sampling support"); independence is the product weight.
2. **Typo in A.3.**  The printed statement `E_h rank(P_h - P*_h) ≤ C λ r` cannot be right (for
   `λ → 0` it would force `P` to be almost additive).  The proof ends with
   `E_h rank(P_h - F_h) ≪ λ⁻³ r`, and B.3 has `F(λ) ≪ λ⁻³`.  We state `≤ C λ⁻³ r`.
3. **Quantifier order.**  "Absolute constant" is `∃ C, ∀ p ≥ 5, ∀ k, …`; `C` is independent of
   `p`, of `k` and of all dimensions.  For B.6 `C` depends on `d` only.
4. **Height `H`** (B.3, B.5) is the greatest total degree of a primitive polynomial vector
   proportional to the list of all minors of the matrix (empty minor `1` included).  The paper
   defines `H(M) = H(graph M)` via Plücker coordinates of the graph and remarks that this list is,
   up to signs and zeros, the list of all minors of `M`; we take that remark as the definition
   (`height`).  A primitive list is unique up to a nonzero constant, so `height` is well-defined
   (`sSup` of a singleton; nonemptiness is not proved but is clear by clearing denominators).
5. **Linear pencil** = matrix over `F_p[X]` with all entries homogeneous of degree `1`
   (`IsPencil`); `r(M)` = rank over `F_p(X)` (`ratRank`).
6. **B.4**: the Laurent expansion at `t = 0` is avoided (`LaurentSeries` is not available in this
   Mathlib build).  "Pole order of `f` at most `L`" is `RegularAtZero (f * X^L)`; the constant
   Laurent coefficient is described by the relation `ConstLaurentCoeff f c` (the Taylor
   coefficient of order `e` of `f * X^e`, for any `e` making `f * X^e` regular).  The statement
   quantifies over all matrices `C₀` related entrywise to `B`.
7. **B.5**: stated for square `n × n` matrices (the transposition clause only makes sense there,
   and square symmetric matrices are all that B.1 uses).  A "random linear operation" is a family
   `Φ_ω` indexed by a finite probability space.
8. **B.6** is stated twice: for polynomial matrices multilinear in `d` blocks (rational and
   numerical mean rank, `appB_6`), and in the table form actually used (`appB_6_tables`, the
   numerical clause for `MultilinearMap`s).  The passage between the two (choose bases of the
   `U i`; a multilinear polynomial matrix is the same thing as a multilinear map) is routine but
   is *not* formalized here: it is the one gap between the appendices and `matrix_stability`.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT

/-- The additive defect `δP(a, b) = P a + P b - P (a + b)` ([PIT26, Lemma A.1]). -/
def addDefect {G R : Type*} [AddCommGroup G] [AddCommGroup R] (P : G → R) (a b : G) : R :=
  P a + P b - P (a + b)

/-! ## Appendix A -/

section AppendixA

-- `appA_1` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

section A2AuxSection

open Module

namespace A2Aux


variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem finrank_map_mkQ_add (E Y : Submodule k V) (h : E ≤ Y) :
    finrank k (Y.map E.mkQ) + finrank k E = finrank k Y := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.mkQ.domRestrict Y)
  rw [LinearMap.range_domRestrict] at h1
  have h2 : LinearMap.ker (E.mkQ.domRestrict Y) = E.comap Y.subtype := by
    ext y; simp [LinearMap.ker_domRestrict]
  rw [h2] at h1
  have h3 := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  rw [h3] at h1
  exact h1


/-- dimension of `(X + D)/D` as a real number -/
noncomputable def qd (X D : Submodule k V) : ℝ := (finrank k (X ⊔ D : Submodule k V) : ℝ) - finrank k D

theorem qd_nonneg (X D : Submodule k V) : 0 ≤ qd X D := by
  have : finrank k D ≤ finrank k (X ⊔ D : Submodule k V) := Submodule.finrank_mono le_sup_right
  have : (finrank k D : ℝ) ≤ finrank k (X ⊔ D : Submodule k V) := by exact_mod_cast this
  unfold qd; linarith

theorem finrank_sup_le' (X Y : Submodule k V) :
    finrank k (X ⊔ Y : Submodule k V) ≤ finrank k X + finrank k Y := by
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

theorem qd_bot (X : Submodule k V) : qd X ⊥ = finrank k X := by
  have : X ⊔ ⊥ = X := sup_bot_eq X
  unfold qd
  rw [this]; simp

theorem finrank_map_mkQ_eq (X D : Submodule k V) :
    (finrank k (X.map D.mkQ) : ℝ) = qd X D := by
  have h : X.map D.mkQ = (X ⊔ D).map D.mkQ := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  have := finrank_map_mkQ_add D (X ⊔ D) le_sup_right
  rw [h]
  unfold qd
  have h2 : (finrank k ((X ⊔ D).map D.mkQ) : ℝ) + finrank k D = finrank k (X ⊔ D : Submodule k V) := by
    exact_mod_cast this
  linarith

theorem qd_anti (X : Submodule k V) {D D' : Submodule k V} (h : D ≤ D') : qd X D' ≤ qd X D := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊔ D) D'
  have h2 : (X ⊔ D) ⊔ D' = X ⊔ D' := by
    rw [sup_assoc, sup_eq_right.2 h]
  have h3 : D ≤ (X ⊔ D) ⊓ D' := le_inf le_sup_right h
  have h4 : finrank k D ≤ finrank k ((X ⊔ D) ⊓ D' : Submodule k V) := Submodule.finrank_mono h3
  rw [h2] at h1
  unfold qd
  have : (finrank k (X ⊔ D' : Submodule k V) : ℝ) + finrank k ((X ⊔ D) ⊓ D' : Submodule k V) =
    finrank k (X ⊔ D : Submodule k V) + finrank k D' := by exact_mod_cast h1
  have h5 : (finrank k D : ℝ) ≤ finrank k ((X ⊔ D) ⊓ D' : Submodule k V) := by exact_mod_cast h4
  linarith

theorem finrank_inf_map_mkQ (X Y D : Submodule k V) :
    (finrank k (X.map D.mkQ ⊓ Y.map D.mkQ : Submodule k (V ⧸ D)) : ℝ) = qd X D - qd X (D ⊔ Y) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.map D.mkQ) (Y.map D.mkQ)
  rw [← Submodule.map_sup] at h1
  have h1' : (finrank k ((X ⊔ Y).map D.mkQ) : ℝ) +
      (finrank k (X.map D.mkQ ⊓ Y.map D.mkQ : Submodule k (V ⧸ D)) : ℝ) =
      (finrank k (X.map D.mkQ) : ℝ) + (finrank k (Y.map D.mkQ) : ℝ) := by exact_mod_cast h1
  rw [finrank_map_mkQ_eq, finrank_map_mkQ_eq, finrank_map_mkQ_eq] at h1'
  have s1 : X ⊔ (D ⊔ Y) = X ⊔ Y ⊔ D := by rw [sup_comm D Y, ← sup_assoc]
  have s2 : D ⊔ Y = Y ⊔ D := sup_comm _ _
  have e : qd X (D ⊔ Y) = (finrank k (X ⊔ Y ⊔ D : Submodule k V) : ℝ) - finrank k (Y ⊔ D : Submodule k V) := by
    unfold qd; rw [s1, s2]
  rw [e]
  unfold qd at h1' ⊢
  linarith


section Prob

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (S : ι → Submodule k V)

/-- the sum of the first `t` sampled subspaces -/
noncomputable def Dt {t : ℕ} (s : Fin t → ι) : Submodule k V := Finset.univ.sup fun l => S (s l)

theorem Dt_zero (s : Fin 0 → ι) : Dt (k := k) (V := V) S s = ⊥ := by simp [Dt]

theorem Dt_cons {t : ℕ} (y : ι) (s : Fin t → ι) :
    Dt (k := k) (V := V) S (Fin.cons y s : Fin (t + 1) → ι) = S y ⊔ Dt S s := by
  simp [Dt, Fin.univ_succ, Function.comp_def]

/-- expectation of a function of the sum of `t` i.i.d. sampled subspaces -/
noncomputable def EE (t : ℕ) (F : Submodule k V → ℝ) : ℝ :=
  ∑ s : Fin t → ι, (∏ l, w (s l)) * F (Dt S s)

theorem EE_succ (t : ℕ) (F : Submodule k V → ℝ) :
    EE w S (t + 1) F = ∑ y : ι, w y * EE w S t (fun D => F (S y ⊔ D)) := by
  unfold EE
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => ι)) (fun p => (∏ l, w ((Fin.cons p.1 p.2 : Fin (t+1) → ι) l)) * F (Dt S (Fin.cons p.1 p.2 : Fin (t+1) → ι))) _ (fun p => by simp [Fin.consEquiv])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_succ, Dt_cons]
  simp
  ring

theorem EE_mono (hw : ∀ y, 0 ≤ w y) (t : ℕ) {F G : Submodule k V → ℝ} (h : ∀ D, F D ≤ G D) :
    EE w S t F ≤ EE w S t G := by
  unfold EE
  refine Finset.sum_le_sum fun s _ => ?_
  exact mul_le_mul_of_nonneg_left (h _) (Finset.prod_nonneg fun l _ => hw _)

theorem EE_one (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) (t : ℕ) :
    EE w S t (fun _ => (1 : ℝ)) = 1 := by
  induction t with
  | zero => simp [EE]
  | succ t ih =>
    rw [EE_succ]
    simp only [ih, mul_one, hw1]

theorem EE_const (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) (t : ℕ) (c : ℝ) :
    EE w S t (fun _ => c) = c := by
  have := EE_one w S hw hw1 t
  unfold EE at *
  simp only [← Finset.sum_mul]
  have h2 : ∑ s : Fin t → ι, (∏ l, w (s l)) = 1 := by simpa using this
  rw [h2, one_mul]

theorem EE_add (t : ℕ) (F G : Submodule k V → ℝ) :
    EE w S t (fun D => F D + G D) = EE w S t F + EE w S t G := by
  unfold EE; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_; ring

theorem EE_sub (t : ℕ) (F G : Submodule k V → ℝ) :
    EE w S t (fun D => F D - G D) = EE w S t F - EE w S t G := by
  unfold EE; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => ?_; ring

theorem EE_smul (t : ℕ) (c : ℝ) (F : Submodule k V → ℝ) :
    EE w S t (fun D => c * F D) = c * EE w S t F := by
  unfold EE; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; ring

theorem EE_sum (t : ℕ) (c : ι → ℝ) (G : ι → Submodule k V → ℝ) :
    EE w S t (fun D => ∑ y, c y * G y D) = ∑ y, c y * EE w S t (G y) := by
  unfold EE
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end Prob


section Pairs

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] (wA : ιA → ℝ) (wB : ιB → ℝ)
  (A : ιA → Submodule k V) (B : ιB → Submodule k V)

/-- `E_A dim (A + D)/D` -/
noncomputable def Phi (D : Submodule k V) : ℝ := ∑ i, wA i * qd (A i) D

/-- `E_{A,B} dim ((A+D)/D ∩ (B+D)/D)` -/
noncomputable def Psi (D : Submodule k V) : ℝ :=
  ∑ i, ∑ j, wA i * wB j *
    (finrank k (((A i).map D.mkQ ⊓ (B j).map D.mkQ : Submodule k (V ⧸ D))) : ℝ)

theorem Psi_eq (D : Submodule k V) :
    Psi wA wB A B D = ∑ i, ∑ j, wA i * wB j * (qd (A i) D - qd (A i) (D ⊔ B j)) := by
  unfold Psi
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_inf_map_mkQ]

theorem Psi_nonneg (hA : ∀ i, 0 ≤ wA i) (hB : ∀ j, 0 ≤ wB j) (D : Submodule k V) :
    0 ≤ Psi wA wB A B D := by
  unfold Psi
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hA i) (hB j)) (by positivity)

theorem Phi_nonneg (hA : ∀ i, 0 ≤ wA i) (D : Submodule k V) : 0 ≤ Phi wA A D :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (qd_nonneg _ _)

theorem key_step (hA : ∀ i, 0 ≤ wA i) (hA1 : ∑ i, wA i = 1) (hB : ∀ j, 0 ≤ wB j)
    (hB1 : ∑ j, wB j = 1) (D : Submodule k V) :
    ∑ y : ιA × ιB, (wA y.1 * wB y.2) * Phi wA A (A y.1 ⊔ B y.2 ⊔ D) ≤
      Phi wA A D - Psi wA wB A B D := by
  have h1 : ∀ y : ιA × ιB, Phi wA A (A y.1 ⊔ B y.2 ⊔ D) ≤ Phi wA A (D ⊔ B y.2) := by
    intro y
    have hle : D ⊔ B y.2 ≤ A y.1 ⊔ B y.2 ⊔ D :=
      sup_le le_sup_right ((le_sup_right : B y.2 ≤ A y.1 ⊔ B y.2).trans le_sup_left)
    unfold Phi
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (qd_anti _ hle) (hA i)
  calc ∑ y : ιA × ιB, (wA y.1 * wB y.2) * Phi wA A (A y.1 ⊔ B y.2 ⊔ D)
      ≤ ∑ y : ιA × ιB, (wA y.1 * wB y.2) * Phi wA A (D ⊔ B y.2) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h1 y) (mul_nonneg (hA _) (hB _))
    _ = ∑ j, wB j * Phi wA A (D ⊔ B j) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [← Finset.sum_mul, ← Finset.sum_mul, hA1]
        ring
    _ = Phi wA A D - Psi wA wB A B D := by
        rw [Psi_eq]
        unfold Phi
        have e1 : ∑ i, wA i * qd (A i) D = ∑ i, ∑ j, wA i * wB j * qd (A i) D := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hB1]; ring
        rw [e1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (f := fun j i => wB j * (wA i * qd (A i) (D ⊔ B j)))]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring



theorem EE_nonneg' {ι : Type*} [Fintype ι] (w : ι → ℝ) (S : ι → Submodule k V) (hw : ∀ y, 0 ≤ w y)
    (t : ℕ) {F : Submodule k V → ℝ} (hF : ∀ D, 0 ≤ F D) : 0 ≤ EE w S t F :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun l _ => hw _) (hF _)

theorem EE_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) (S : ι → Submodule k V)
    (F : Submodule k V → ℝ) : EE w S 0 F = F ⊥ := by
  simp [EE, Dt_zero]

theorem exists_le_EE {ι : Type*} [Fintype ι] (w : ι → ℝ) (S : ι → Submodule k V)
    (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) (t : ℕ) (Z : Submodule k V → ℝ) :
    ∃ s : Fin t → ι, Z (Dt S s) ≤ EE w S t Z := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have h1 := EE_one w S hw hw1 t
  unfold EE at h1 hcon
  have hW1 : ∑ s : Fin t → ι, ∏ l, w (s l) = 1 := by simpa using h1
  obtain ⟨s0, -, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun s : Fin t → ι => ∏ l, w (s l)) (by rw [hW1]; exact one_ne_zero)
  have hs0' : 0 < ∏ l, w (s0 l) :=
    lt_of_le_of_ne (Finset.prod_nonneg fun l _ => hw _) (Ne.symm hs0)
  have : ∑ s : Fin t → ι, (∏ l, w (s l)) * (∑ s' : Fin t → ι, (∏ l, w (s' l)) * Z (Dt S s')) <
      ∑ s : Fin t → ι, (∏ l, w (s l)) * Z (Dt S s) := by
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hcon s).le (Finset.prod_nonneg fun l _ => hw _)
    · exact mul_lt_mul_of_pos_left (hcon s0) hs0'
  rw [← Finset.sum_mul, hW1, one_mul] at this
  exact lt_irrefl _ this

variable (hA : ∀ i, 0 ≤ wA i) (hA1 : ∑ i, wA i = 1) (hB : ∀ j, 0 ≤ wB j) (hB1 : ∑ j, wB j = 1)

include hA hA1 hB hB1

theorem pair_w_nonneg : ∀ y : ιA × ιB, 0 ≤ wA y.1 * wB y.2 := fun y => mul_nonneg (hA _) (hB _)

theorem pair_w_sum : ∑ y : ιA × ιB, wA y.1 * wB y.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hB1, mul_one, hA1]

theorem tele (t : ℕ) :
    EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) (t + 1) (Phi wA A) ≤
      EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t (Phi wA A) -
      EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t (Psi wA wB A B) := by
  rw [EE_succ, ← EE_sub, ← EE_sum]
  exact EE_mono _ _ (pair_w_nonneg wA wB hA hA1 hB hB1) t fun D =>
    key_step wA wB A B hA hA1 hB hB1 D


theorem sum_Psi (n : ℕ) :
    ∑ t ∈ Finset.range n,
      EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t (Psi wA wB A B) ≤
    EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) 0 (Phi wA A) -
    EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) n (Phi wA A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := tele wA wB A B hA hA1 hB hB1 n
    linarith

theorem dim_bound (t : ℕ) :
    EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
        (fun D => (finrank k D : ℝ)) ≤
      t * ((∑ i, wA i * (finrank k (A i) : ℝ)) + ∑ j, wB j * (finrank k (B j) : ℝ)) := by
  set a := ∑ i, wA i * (finrank k (A i) : ℝ)
  set b := ∑ j, wB j * (finrank k (B j) : ℝ)
  have hw := pair_w_nonneg wA wB hA hA1 hB hB1
  have hw1 := pair_w_sum wA wB hA hA1 hB hB1
  induction t with
  | zero => rw [EE_zero (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V))]; simp
  | succ t ih =>
    rw [EE_succ]
    have h1 : ∀ y : ιA × ιB, EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
        (fun D => (finrank k (A y.1 ⊔ B y.2 ⊔ D : Submodule k V) : ℝ)) ≤
        (finrank k (A y.1) : ℝ) + finrank k (B y.2) +
        EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
          (fun D => (finrank k D : ℝ)) := by
      intro y
      have : EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
          (fun D => ((finrank k (A y.1) : ℝ) + finrank k (B y.2)) + (finrank k D : ℝ)) =
          (finrank k (A y.1) : ℝ) + finrank k (B y.2) +
          EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
            (fun D => (finrank k D : ℝ)) := by
        rw [EE_add, EE_const _ _ hw hw1]
      rw [← this]
      refine EE_mono _ _ hw t fun D => ?_
      have h2 := finrank_sup_le' (A y.1 ⊔ B y.2) D
      have h3 := finrank_sup_le' (A y.1) (B y.2)
      have : (finrank k (A y.1 ⊔ B y.2 ⊔ D : Submodule k V) : ℝ) ≤
          finrank k (A y.1) + finrank k (B y.2) + finrank k D := by exact_mod_cast (by omega)
      exact this
    calc ∑ y : ιA × ιB, (wA y.1 * wB y.2) * EE (fun y : ιA × ιB => wA y.1 * wB y.2)
          (fun y => A y.1 ⊔ B y.2) t (fun D => (finrank k (A y.1 ⊔ B y.2 ⊔ D : Submodule k V) : ℝ))
        ≤ ∑ y : ιA × ιB, (wA y.1 * wB y.2) * ((finrank k (A y.1) : ℝ) + finrank k (B y.2) +
            EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
              (fun D => (finrank k D : ℝ))) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hw y)
      _ = (a + b) + EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
              (fun D => (finrank k D : ℝ)) := by
          rw [Fintype.sum_prod_type]
          dsimp only
          generalize EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y => A y.1 ⊔ B y.2) t
              (fun D => (finrank k D : ℝ)) = E
          have e1 : ∑ i, ∑ j, wA i * wB j * (finrank k (A i) : ℝ) = a := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hB1, mul_one]
          have e2 : ∑ i, ∑ j, wA i * wB j * (finrank k (B j) : ℝ) = b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : ∀ i, wA i * wB j * (finrank k (B j) : ℝ) = wA i * (wB j * (finrank k (B j) : ℝ)) :=
              fun i => by ring
            simp_rw [this, ← Finset.sum_mul, hA1, one_mul]
          have e3 : ∑ i, ∑ j, wA i * wB j * E = E := by
            have : ∀ i, ∑ j, wA i * wB j * E = wA i * E := fun i => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, hB1, mul_one]
            simp_rw [this, ← Finset.sum_mul, hA1, one_mul]
          calc _ = (∑ i, ∑ j, wA i * wB j * (finrank k (A i) : ℝ)) +
                (∑ i, ∑ j, wA i * wB j * (finrank k (B j) : ℝ)) + ∑ i, ∑ j, wA i * wB j * E := by
                simp only [mul_add, Finset.sum_add_distrib]
            _ = _ := by rw [e1, e2, e3]
      _ ≤ ((t + 1 : ℕ) : ℝ) * (a + b) := by push_cast; nlinarith


theorem per_c (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ D : Submodule k V, lam * (finrank k D : ℝ) + lam⁻¹ * Psi wA wB A B D ≤
      2 * ((∑ i, wA i * (finrank k (A i) : ℝ)) + ∑ j, wB j * (finrank k (B j) : ℝ)) := by
  set a := ∑ i, wA i * (finrank k (A i) : ℝ) with ha
  set b := ∑ j, wB j * (finrank k (B j) : ℝ) with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (hA i) (by positivity)
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (by positivity)
  have hw := pair_w_nonneg wA wB hA hA1 hB hB1
  have hw1 := pair_w_sum wA wB hA hA1 hB hB1
  set T := ⌈1 / lam⌉₊ with hT
  have hT1 : 1 / lam ≤ (T : ℝ) := Nat.le_ceil _
  have hT2 : (T : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 < 1 / lam := by rw [lt_div_iff₀ hl0]; linarith
  have hTpos : (0 : ℝ) < T := by linarith
  have hTn : 0 < T := by exact_mod_cast hTpos
  -- pigeonhole over t
  have hsum := sum_Psi wA wB A B hA hA1 hB hB1 T
  have hEE0 : EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) 0 (Phi wA A) = a := by
    rw [EE_zero]; unfold Phi; simp [qd_bot, ha]
  have hEET : 0 ≤ EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) T (Phi wA A) :=
    EE_nonneg' _ _ hw T (Phi_nonneg wA A hA)
  have hsum' : ∑ t ∈ Finset.range T, EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t (Psi wA wB A B) ≤ ∑ t ∈ Finset.range T, a / T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (T : ℝ) * (a / T) = a := by field_simp
    rw [this]; linarith
  obtain ⟨t, ht, htle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hTn.ne') hsum'
  have htT : (t : ℝ) + 1 ≤ T := by exact_mod_cast Finset.mem_range.1 ht
  -- the averaged bound
  set Z : Submodule k V → ℝ := fun D => lam * (finrank k D : ℝ) + lam⁻¹ * Psi wA wB A B D with hZ
  have hEZ : EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t Z ≤ 2 * (a + b) := by
    rw [hZ, EE_add, EE_smul, EE_smul]
    have hd := dim_bound wA wB A B hA hA1 hB hB1 t
    have h1 : lam * EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t (fun D => (finrank k D : ℝ)) ≤ a + b := by
      have : lam * (t : ℝ) ≤ 1 := by
        have : (t : ℝ) < 1 / lam := by linarith
        rw [lt_div_iff₀ hl0] at this; nlinarith
      calc _ ≤ lam * ((t : ℝ) * (a + b)) := mul_le_mul_of_nonneg_left hd hl0.le
        _ = (lam * t) * (a + b) := by ring
        _ ≤ 1 * (a + b) := mul_le_mul_of_nonneg_right this (by linarith)
        _ = a + b := one_mul _
    have h2 : lam⁻¹ * EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) t (Psi wA wB A B) ≤ a := by
      calc _ ≤ lam⁻¹ * (a / T) := mul_le_mul_of_nonneg_left htle (by positivity)
        _ = a * (1 / (lam * T)) := by field_simp
        _ ≤ a * 1 := by
            apply mul_le_mul_of_nonneg_left _ ha0
            rw [div_le_one (by positivity)]
            have : 1 ≤ lam * T := by
              have := mul_le_mul_of_nonneg_left hT1 hl0.le
              rwa [mul_one_div_cancel hl0.ne'] at this
            exact this
        _ = a := mul_one a
    linarith
  obtain ⟨s, hs⟩ := exists_le_EE (fun y : ιA × ιB => wA y.1 * wB y.2) (fun y : ιA × ιB => (A y.1 ⊔ B y.2 : Submodule k V)) hw hw1 t Z
  exact ⟨Dt _ s, hs.trans hEZ⟩

end Pairs


theorem appA_2_cond_aux :
      ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (γ ιA ιB : Type) [Fintype γ] [Fintype ιA] [Fintype ιB]
        (wC : γ → ℝ) (wA : γ → ιA → ℝ) (wB : γ → ιB → ℝ),
        (∀ c, 0 ≤ wC c) → ∑ c, wC c = 1 →
        (∀ c i, 0 ≤ wA c i) → (∀ c, ∑ i, wA c i = 1) →
        (∀ c j, 0 ≤ wB c j) → (∀ c, ∑ j, wB c j = 1) →
        ∀ (A : γ → ιA → Submodule k V) (B : γ → ιB → Submodule k V) (lam : ℝ),
          0 < lam → lam < 1 →
          ∃ D : γ → Submodule k V,
            (∑ c, wC c * (Module.finrank k (D c) : ℝ)) ≤
              2 * lam⁻¹ * ∑ c, wC c * ((∑ i, wA c i * (Module.finrank k (A c i) : ℝ)) +
                ∑ j, wB c j * (Module.finrank k (B c j) : ℝ)) ∧
            (∑ c, wC c * ∑ i, ∑ j, wA c i * wB c j *
                (Module.finrank k
                  (((A c i).map (D c).mkQ ⊓ (B c j).map (D c).mkQ : Submodule k (V ⧸ D c))) : ℝ)) ≤
              2 * lam * ∑ c, wC c * ((∑ i, wA c i * (Module.finrank k (A c i) : ℝ)) +
                ∑ j, wB c j * (Module.finrank k (B c j) : ℝ)) ∧
            (∑ c, wC c * ∑ i, ∑ j, wA c i * wB c j *
                (Module.finrank k (((A c i ⊓ B c j).map (D c).mkQ : Submodule k (V ⧸ D c))) : ℝ)) ≤
              2 * lam * ∑ c, wC c * ((∑ i, wA c i * (Module.finrank k (A c i) : ℝ)) +
                ∑ j, wB c j * (Module.finrank k (B c j) : ℝ)) := by
  intro k _ V _ _ _ γ ιA ιB _ _ _ wC wA wB hC0 hC1 hA0 hA1 hB0 hB1 A B lam hl0 hl1
  have hD : ∀ c, ∃ D : Submodule k V, lam * (finrank k D : ℝ) + lam⁻¹ * Psi (wA c) (wB c) (A c) (B c) D ≤
      2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)) :=
    fun c => per_c (wA c) (wB c) (A c) (B c) (hA0 c) (hA1 c) (hB0 c) (hB1 c) lam hl0 hl1
  choose D hD using hD
  have hPsi : ∀ c, 0 ≤ Psi (wA c) (wB c) (A c) (B c) (D c) :=
    fun c => Psi_nonneg _ _ _ _ (hA0 c) (hB0 c) _
  have hdim1 : ∀ c, (finrank k (D c) : ℝ) ≤ lam⁻¹ * (2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ))) := by
    intro c
    have h1 := hD c
    have h2 : 0 ≤ lam⁻¹ * Psi (wA c) (wB c) (A c) (B c) (D c) := mul_nonneg (inv_nonneg.2 hl0.le) (hPsi c)
    rw [← mul_le_mul_iff_of_pos_left hl0, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
    linarith
  have hPsi1 : ∀ c, Psi (wA c) (wB c) (A c) (B c) (D c) ≤ lam * (2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ))) := by
    intro c
    have h1 := hD c
    have h2 : 0 ≤ lam * (finrank k (D c) : ℝ) := by positivity
    have : lam⁻¹ * Psi (wA c) (wB c) (A c) (B c) (D c) ≤ 2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)) := by linarith
    calc Psi (wA c) (wB c) (A c) (B c) (D c) = lam * (lam⁻¹ * Psi (wA c) (wB c) (A c) (B c) (D c)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hl0.le
  refine ⟨D, ?_, ?_, ?_⟩
  · calc ∑ c, wC c * (finrank k (D c) : ℝ)
        ≤ ∑ c, wC c * (lam⁻¹ * (2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)))) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hdim1 c) (hC0 c)
      _ = 2 * lam⁻¹ * ∑ c, wC c * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring
  · calc _ ≤ ∑ c, wC c * (lam * (2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)))) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hPsi1 c) (hC0 c)
      _ = 2 * lam * ∑ c, wC c * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring
  · calc _ ≤ ∑ c, wC c * (lam * (2 * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)))) := by
          refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (le_trans ?_ (hPsi1 c)) (hC0 c)
          unfold Psi
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA0 c i) (hB0 c j))
          exact_mod_cast Submodule.finrank_mono (Submodule.map_inf_le _)
      _ = 2 * lam * ∑ c, wC c * ((∑ i, wA c i * (finrank k (A c i) : ℝ)) + ∑ j, wB c j * (finrank k (B c j) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring


end A2Aux

end A2AuxSection

/-- **Lemma A.2, conditional form** (pit26.txt lines 1413-1442; the last paragraph of the lemma
and of its proof, lines 1431-1432 and 1438-1441).  Finite sampling data: a finite set `γ` of values
of the conditioning variable `c` with probability weights `wC`; given `c`, independent random
subspaces `A c i` (weight `wA c i`) and `B c j` (weight `wB c j`) of a finite-dimensional `k`-space
`V`.  With `R = E dim A + E dim B` and `0 < λ < 1` there are deterministic subspaces `D c` with
`E_c dim D c ≤ C λ⁻¹ R` and `E dim ((A + D)/D ∩ (B + D)/D) ≤ C λ R`; moreover the image of
`A ∩ B` modulo `D` has mean dimension `≤ C λ R` (lines 1440-1441; this survives enlarging `D`
because the quotient by a larger space is a quotient of the image). -/
theorem appA_2_conditional :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (γ ιA ιB : Type) [Fintype γ] [Fintype ιA] [Fintype ιB]
        (wC : γ → ℝ) (wA : γ → ιA → ℝ) (wB : γ → ιB → ℝ),
        (∀ c, 0 ≤ wC c) → ∑ c, wC c = 1 →
        (∀ c i, 0 ≤ wA c i) → (∀ c, ∑ i, wA c i = 1) →
        (∀ c j, 0 ≤ wB c j) → (∀ c, ∑ j, wB c j = 1) →
        ∀ (A : γ → ιA → Submodule k V) (B : γ → ιB → Submodule k V) (lam : ℝ),
          0 < lam → lam < 1 →
          ∃ D : γ → Submodule k V,
            (∑ c, wC c * (Module.finrank k (D c) : ℝ)) ≤
              C * lam⁻¹ * ∑ c, wC c * ((∑ i, wA c i * (Module.finrank k (A c i) : ℝ)) +
                ∑ j, wB c j * (Module.finrank k (B c j) : ℝ)) ∧
            (∑ c, wC c * ∑ i, ∑ j, wA c i * wB c j *
                (Module.finrank k
                  (((A c i).map (D c).mkQ ⊓ (B c j).map (D c).mkQ : Submodule k (V ⧸ D c))) : ℝ)) ≤
              C * lam * ∑ c, wC c * ((∑ i, wA c i * (Module.finrank k (A c i) : ℝ)) +
                ∑ j, wB c j * (Module.finrank k (B c j) : ℝ)) ∧
            (∑ c, wC c * ∑ i, ∑ j, wA c i * wB c j *
                (Module.finrank k (((A c i ⊓ B c j).map (D c).mkQ : Submodule k (V ⧸ D c))) : ℝ)) ≤
              C * lam * ∑ c, wC c * ((∑ i, wA c i * (Module.finrank k (A c i) : ℝ)) +
                ∑ j, wB c j * (Module.finrank k (B c j) : ℝ)) := by
  exact ⟨2, by norm_num, A2Aux.appA_2_cond_aux⟩

/-- **Lemma A.2** (pit26.txt lines 1413-1432), unconditional form: independent random subspaces
`A`, `B` (finite sampling support, product weights), `R = E dim A + E dim B`, `0 < λ < 1`; a
deterministic `D` with `dim D ≤ C λ⁻¹ R` and `E dim((A+D)/D ∩ (B+D)/D) ≤ C λ R`.  Derived from
`appA_2_conditional` with a one-point conditioning space. -/
theorem appA_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ιA ιB : Type) [Fintype ιA] [Fintype ιB] (wA : ιA → ℝ) (wB : ιB → ℝ),
        (∀ i, 0 ≤ wA i) → ∑ i, wA i = 1 → (∀ j, 0 ≤ wB j) → ∑ j, wB j = 1 →
        ∀ (A : ιA → Submodule k V) (B : ιB → Submodule k V) (lam : ℝ), 0 < lam → lam < 1 →
          ∃ D : Submodule k V,
            (Module.finrank k D : ℝ) ≤
              C * lam⁻¹ * ((∑ i, wA i * (Module.finrank k (A i) : ℝ)) +
                ∑ j, wB j * (Module.finrank k (B j) : ℝ)) ∧
            (∑ i, ∑ j, wA i * wB j *
                (Module.finrank k
                  (((A i).map D.mkQ ⊓ (B j).map D.mkQ : Submodule k (V ⧸ D))) : ℝ)) ≤
              C * lam * ((∑ i, wA i * (Module.finrank k (A i) : ℝ)) +
                ∑ j, wB j * (Module.finrank k (B j) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := appA_2_conditional
  refine ⟨C, hC, ?_⟩
  intro k _ V _ _ _ ιA ιB _ _ wA wB hA0 hA1 hB0 hB1 A B lam hl0 hl1
  obtain ⟨D, h1, h2, -⟩ := h k V Unit ιA ιB (fun _ => 1) (fun _ => wA) (fun _ => wB)
    (fun _ => zero_le_one) (by simp) (fun _ => hA0) (fun _ => hA1) (fun _ => hB0) (fun _ => hB1)
    (fun _ => A) (fun _ => B) lam hl0 hl1
  exact ⟨D (), by simpa using h1, by simpa using h2⟩

-- `appA_3` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

end AppendixA

/-! ## Appendix B: vocabulary -/

section AppendixBDefs

/-- Polynomial ring `F_p[X]` in the variables indexed by `σ`. -/
abbrev PolyRing (σ : Type) (p : ℕ) := MvPolynomial σ (ZMod p)

/-- The field of rational functions `F_p(X)` (the field `k` of [PIT26, Appendix B]). -/
abbrev RatFn (σ : Type) (p : ℕ) := FractionRing (PolyRing σ p)

/-- A matrix over `F_p[X]` viewed over `F_p(X)`. -/
def ratMat {σ : Type} {p : ℕ} [Fact p.Prime] {m n : ℕ} (M : Matrix (Fin m) (Fin n) (PolyRing σ p)) :
    Matrix (Fin m) (Fin n) (RatFn σ p) :=
  M.map (algebraMap (PolyRing σ p) (RatFn σ p))

/-- `r(M)`: the rank of a polynomial matrix over the field `F_p(X)` ([PIT26, Appendix B]). -/
def ratRank {σ : Type} {p : ℕ} [Fact p.Prime] {m n : ℕ} (M : Matrix (Fin m) (Fin n) (PolyRing σ p)) :
    ℕ :=
  (ratMat M).rank

/-- A *linear pencil*: all entries homogeneous linear polynomials in `X` over `F_p`
(pit26.txt lines 1573-1575). -/
def IsPencil {σ : Type} {p : ℕ} {m n : ℕ} (M : Matrix (Fin m) (Fin n) (PolyRing σ p)) : Prop :=
  ∀ i j, (M i j).IsHomogeneous 1

/-- The matrix `M(x)` obtained by evaluating the variables at `x ∈ F_p^σ`. -/
def evalMat {σ : Type} {p : ℕ} {m n : ℕ} (x : σ → ZMod p)
    (M : Matrix (Fin m) (Fin n) (PolyRing σ p)) : Matrix (Fin m) (Fin n) (ZMod p) :=
  M.map (MvPolynomial.eval x)

/-- Indices of all minors of an `r × c` matrix: the size `k ≤ r + c` and an injective choice of
`k` rows and `k` columns (the empty minor, `k = 0`, is included). -/
abbrev MinorIdx (r c : ℕ) := Σ k : Fin (r + c + 1), (Fin (k : ℕ) ↪ Fin r) × (Fin (k : ℕ) ↪ Fin c)

/-- The list of all minors of a matrix over `F_p(X)`. -/
def minorsList {σ : Type} {p : ℕ} [Fact p.Prime] {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    MinorIdx r c → RatFn σ p :=
  fun i => (M.submatrix i.2.1 i.2.2).det

/-- `w` is a *primitive polynomial vector* for the minors of `M`: proportional (by a nonzero scalar
of `F_p(X)`) to the list of all minors, with no common nonunit factor.  (These are the
"primitive Plücker coordinates" of `graph M`, pit26.txt lines 1608-1616.) -/
def IsPrimitiveMinorList {σ : Type} {p : ℕ} [Fact p.Prime] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (RatFn σ p)) (w : MinorIdx r c → PolyRing σ p) : Prop :=
  (∃ s : RatFn σ p, s ≠ 0 ∧ ∀ i, algebraMap (PolyRing σ p) (RatFn σ p) (w i) = s * minorsList M i) ∧
  (∀ q : PolyRing σ p, (∀ i, q ∣ w i) → IsUnit q)

/-- The *height* `H(M) = H(graph M)` (pit26.txt lines 1608-1616): the greatest total degree of a
primitive polynomial vector of minors of `M`.  (See header, choice 4.) -/
def height {σ : Type} {p : ℕ} [Fact p.Prime] {r c : ℕ} (M : Matrix (Fin r) (Fin c) (RatFn σ p)) :
    ℕ :=
  sSup {h : ℕ | ∃ w : MinorIdx r c → PolyRing σ p, IsPrimitiveMinorList M w ∧
    h = Finset.univ.sup (fun i => (w i).totalDegree)}

end AppendixBDefs

/-! ## Appendix B: lemmas -/

section AppendixB

-- `appB_1` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

section MSAuxSection

open MvPolynomial

namespace MSAux


variable {F : Type*} [Field F]

/-- `g(Y + x)`. -/
noncomputable def shiftPoly {σ : Type*} (x : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (x i))

/-- all monomials have degree at least `k` -/
def MinDeg {σ : Type*} (k : ℕ) (f : MvPolynomial σ F) : Prop :=
  ∀ α ∈ f.support, k ≤ α.degree

variable {σ : Type*}

theorem MinDeg.mono {k k' : ℕ} {f : MvPolynomial σ F} (h : MinDeg k f) (hk : k' ≤ k) :
    MinDeg k' f := fun α hα => hk.trans (h α hα)

theorem MinDeg.zero (f : MvPolynomial σ F) : MinDeg 0 f := fun _ _ => Nat.zero_le _

theorem MinDeg.add {k : ℕ} {f g : MvPolynomial σ F} (hf : MinDeg k f) (hg : MinDeg k g) :
    MinDeg k (f + g) := by
  classical
  intro α hα
  have := MvPolynomial.support_add hα
  rcases Finset.mem_union.1 this with h | h
  · exact hf α h
  · exact hg α h

theorem MinDeg.zero' (k : ℕ) : MinDeg k (0 : MvPolynomial σ F) := by
  intro α hα; simp at hα

theorem MinDeg.sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → MvPolynomial σ F}
    (h : ∀ i ∈ s, MinDeg k (f i)) : MinDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MinDeg.zero' k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem MinDeg.mul {a b : ℕ} {f g : MvPolynomial σ F} (hf : MinDeg a f) (hg : MinDeg b g) :
    MinDeg (a + b) (f * g) := by
  classical
  intro α hα
  have := MvPolynomial.support_mul f g hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 this
  rw [map_add]
  exact Nat.add_le_add (hf β hβ) (hg γ hγ)

theorem MinDeg.one : MinDeg 0 (1 : MvPolynomial σ F) := MinDeg.zero _

theorem MinDeg.prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ F} {k : ι → ℕ}
    (h : ∀ i ∈ s, MinDeg (k i) (f i)) : MinDeg (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MinDeg.one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))


theorem shiftPoly_X (x : σ → F) (i : σ) : shiftPoly x (X i) = X i + C (x i) := by
  simp [shiftPoly]

theorem shiftPoly_neg_shiftPoly (x : σ → F) (g : MvPolynomial σ F) :
    shiftPoly (-x) (shiftPoly x g) = g := by
  have : (shiftPoly (-x)).comp (shiftPoly x) = AlgHom.id F (MvPolynomial σ F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftPoly_X]
  exact DFunLike.congr_fun this g

theorem shiftPoly_injective (x : σ → F) : Function.Injective (shiftPoly x) :=
  Function.LeftInverse.injective (shiftPoly_neg_shiftPoly x)

/-- the order of a polynomial at the origin -/
noncomputable def ordMin (h : MvPolynomial σ F) : ℕ :=
  sInf ((fun α : σ →₀ ℕ => α.degree) '' (h.support : Set (σ →₀ ℕ)))

theorem minDeg_ordMin (h : MvPolynomial σ F) : MinDeg (ordMin h) h :=
  fun α hα => Nat.sInf_le ⟨α, hα, rfl⟩

theorem exists_ordMin (h : MvPolynomial σ F) (hh : h ≠ 0) :
    ∃ α ∈ h.support, α.degree = ordMin h := by
  have hne : ((fun α : σ →₀ ℕ => α.degree) '' (h.support : Set (σ →₀ ℕ))).Nonempty := by
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hh
    exact ⟨_, α, hα, rfl⟩
  obtain ⟨α, hα, e⟩ := Nat.sInf_mem hne
  exact ⟨α, hα, e⟩

theorem finSucc_shift (n : ℕ) (t : F) (x' : Fin n → F) (g : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.finSuccEquiv F n (shiftPoly (Fin.cons t x' : Fin (n + 1) → F) g) =
      (Polynomial.taylor (C t : MvPolynomial (Fin n) F) (MvPolynomial.finSuccEquiv F n g)).map
        (shiftPoly x').toRingHom := by
  have key : ((MvPolynomial.finSuccEquiv F n : MvPolynomial (Fin (n + 1)) F ≃ₐ[F] _).toRingHom).comp
        (shiftPoly (Fin.cons t x' : Fin (n + 1) → F)).toRingHom =
      ((Polynomial.mapRingHom (shiftPoly x').toRingHom).comp
        (Polynomial.compRingHom (Polynomial.X + Polynomial.C (C t)))).comp
        (MvPolynomial.finSuccEquiv F n : MvPolynomial (Fin (n + 1)) F ≃ₐ[F] _).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.finSuccEquiv_apply, Polynomial.map_C]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [shiftPoly_X, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_apply]
      · simp [shiftPoly_X, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_apply]
  have := DFunLike.congr_fun key g
  simpa [Polynomial.taylor_apply] using this


/-- the scalar polynomial obtained from `G` by applying a functional to each coefficient -/
noncomputable def mapCoeffLin {A : Type*} [CommRing A] [Algebra F A] (φ : A →ₗ[F] F)
    (G : Polynomial A) : Polynomial F :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.monomial j (φ (G.coeff j))

theorem mapCoeffLin_coeff {A : Type*} [CommRing A] [Algebra F A] (φ : A →ₗ[F] F)
    (G : Polynomial A) (k : ℕ) : (mapCoeffLin φ G).coeff k = φ (G.coeff k) := by
  classical
  simp only [mapCoeffLin, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ≤ G.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exfalso; exact h (by simpa [Nat.lt_succ_iff] using hk)
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · intro b hb
      have : b ≠ k := by
        intro h; subst h; simp [Nat.lt_succ_iff] at hb; omega
      simp [this]

theorem natDegree_mapCoeffLin_le {A : Type*} [CommRing A] [Algebra F A] (φ : A →ₗ[F] F)
    (G : Polynomial A) : (mapCoeffLin φ G).natDegree ≤ G.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [mapCoeffLin_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

theorem mapCoeffLin_taylor {A : Type*} [CommRing A] [Algebra F A] (φ : A →ₗ[F] F)
    (G : Polynomial A) (t : F) (e : ℕ) :
    φ ((Polynomial.taylor (algebraMap F A t) G).coeff e) =
      (Polynomial.taylor t (mapCoeffLin φ G)).coeff e := by
  rw [Polynomial.taylor_coeff, Polynomial.taylor_coeff]
  have h1 : (Polynomial.hasseDeriv e G).natDegree < G.natDegree + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_hasseDeriv_le G e).trans (Nat.sub_le _ _))
  have h2 : (Polynomial.hasseDeriv e (mapCoeffLin φ G)).natDegree < G.natDegree + 1 :=
    Nat.lt_succ_of_le (((Polynomial.natDegree_hasseDeriv_le _ e).trans (Nat.sub_le _ _)).trans
      (natDegree_mapCoeffLin_le φ G))
  rw [Polynomial.eval_eq_sum_range' h1, Polynomial.eval_eq_sum_range' h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, mapCoeffLin_coeff]
  have : ((i + e).choose e : A) * G.coeff (i + e) * algebraMap F A t ^ i =
      (((i + e).choose e : F) * t ^ i) • G.coeff (i + e) := by
    rw [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring
  rw [this, map_smul, smul_eq_mul]
  push_cast
  ring


theorem degree_cons_eq {n : ℕ} (e : ℕ) (α : Fin n →₀ ℕ) : (Finsupp.cons e α).degree = e + α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

theorem sum_rootMultiplicity_le [Fintype F] [DecidableEq F] (P : Polynomial F) (hP : P ≠ 0) :
    ∑ t : F, P.rootMultiplicity t ≤ P.natDegree := by
  calc ∑ t : F, P.rootMultiplicity t = ∑ t : F, P.roots.count t := by
        simp [Polynomial.count_roots]
    _ = Multiset.card P.roots := Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)
    _ ≤ P.natDegree := Polynomial.card_roots' P

theorem sz_mult [Fintype F] [DecidableEq F] :
    ∀ (n : ℕ) (g : MvPolynomial (Fin n) F), g ≠ 0 →
      ∀ m : (Fin n → F) → ℕ, (∀ x, MinDeg (m x) (shiftPoly x g)) →
        Fintype.card F * ∑ x, m x ≤ g.totalDegree * (Fintype.card F) ^ n
  | 0, g, hg, m, hm => by
    have h0 : ∀ x : Fin 0 → F, m x = 0 := by
      intro x
      have hne : shiftPoly x g ≠ 0 := fun h => hg (shiftPoly_injective x (by simpa using h))
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hne
      have := hm x α hα
      have hα0 : α.degree = 0 := by simp [Finsupp.degree_eq_sum]
      omega
    simp [h0]
  | n + 1, g, hg, m, hm => by
    classical
    set q := Fintype.card F with hq
    set G := MvPolynomial.finSuccEquiv F n g with hG
    have hG0 : G ≠ 0 := by
      intro h; apply hg
      exact (map_eq_zero_iff _ (MvPolynomial.finSuccEquiv F n).injective).1 h
    set J := G.natDegree with hJ
    set gJ := G.leadingCoeff with hgJdef
    have hgJ : gJ ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hG0
    have hdeg : gJ.totalDegree + J ≤ g.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g J (show G.coeff J ≠ 0 from hgJ)
    let m' : (Fin n → F) → ℕ := fun x' => ordMin (shiftPoly x' gJ)
    have IH := sz_mult n gJ hgJ m' (fun x' => minDeg_ordMin _)
    have key : ∀ x' : Fin n → F, ∑ t : F, m (Fin.cons t x') ≤ q * m' x' + J := by
      intro x'
      have hL : shiftPoly x' gJ ≠ 0 := fun h => hgJ (shiftPoly_injective x' (by simpa using h))
      obtain ⟨α0, hα0, hdeg0⟩ := exists_ordMin _ hL
      let φ : MvPolynomial (Fin n) F →ₗ[F] F :=
        (MvPolynomial.lcoeff F α0).comp (shiftPoly x').toLinearMap
      let P := mapCoeffLin φ G
      have hPJ : P.coeff J ≠ 0 := by
        rw [mapCoeffLin_coeff]
        have : G.coeff J = gJ := rfl
        simpa [φ, this] using (MvPolynomial.mem_support_iff.1 hα0)
      have hP0 : P ≠ 0 := fun h => hPJ (by simp [h])
      have hPdeg : P.natDegree ≤ J := natDegree_mapCoeffLin_le φ G
      have hbound : ∀ t : F, m (Fin.cons t x') ≤ m' x' + P.rootMultiplicity t := by
        intro t
        set Q := Polynomial.taylor t P with hQ
        have hQ0 : Q ≠ 0 := fun h => hP0 ((Polynomial.taylor_eq_zero t P).1 h)
        set e0 := Q.natTrailingDegree with he0
        have hroot : P.rootMultiplicity t = e0 := by
          rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
          show _ = Q.natTrailingDegree
          rw [hQ, Polynomial.taylor_apply]
        have hcoef : Q.coeff e0 ≠ 0 := by
          have := Polynomial.trailingCoeff_eq_zero.not.2 hQ0
          exact this
        have hc : (shiftPoly (Fin.cons t x' : Fin (n + 1) → F) g).coeff (Finsupp.cons e0 α0) =
            Q.coeff e0 := by
          rw [← MvPolynomial.finSuccEquiv_coeff_coeff, finSucc_shift, Polynomial.coeff_map]
          have := mapCoeffLin_taylor φ G t e0
          rw [MvPolynomial.algebraMap_eq] at this
          simpa [φ, MvPolynomial.coeff_C] using this.trans (by rfl)
        have hmem : Finsupp.cons e0 α0 ∈ (shiftPoly (Fin.cons t x' : Fin (n + 1) → F) g).support := by
          rw [MvPolynomial.mem_support_iff, hc]; exact hcoef
        have := hm (Fin.cons t x') _ hmem
        rw [degree_cons_eq, hdeg0] at this
        change m (Fin.cons t x') ≤ ordMin (shiftPoly x' gJ) + P.rootMultiplicity t
        rw [hroot]; omega
      calc ∑ t : F, m (Fin.cons t x') ≤ ∑ t : F, (m' x' + P.rootMultiplicity t) :=
            Finset.sum_le_sum fun t _ => hbound t
        _ = q * m' x' + ∑ t : F, P.rootMultiplicity t := by
            rw [Finset.sum_add_distrib]; simp [hq]
        _ ≤ q * m' x' + J := by
            have := sum_rootMultiplicity_le P hP0
            omega
    have hsum : ∑ x : Fin (n + 1) → F, m x = ∑ x' : Fin n → F, ∑ t : F, m (Fin.cons t x') := by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => F)) (fun p => m (Fin.cons p.1 p.2)) m
        (fun p => by simp [Fin.consEquiv])]
      rw [Fintype.sum_prod_type_right]
    have hcard : Fintype.card (Fin n → F) = q ^ n := by simp [hq]
    calc q * ∑ x : Fin (n + 1) → F, m x
        = q * ∑ x' : Fin n → F, ∑ t : F, m (Fin.cons t x') := by rw [hsum]
      _ ≤ q * ∑ x' : Fin n → F, (q * m' x' + J) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x' _ => key x')
      _ = q * (q * ∑ x', m' x') + q * (J * q ^ n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [hcard]; ring
      _ ≤ q * (gJ.totalDegree * q ^ n) + q * (J * q ^ n) := by
          have := IH
          gcongr
      _ = (gJ.totalDegree + J) * q ^ (n + 1) := by ring
      _ ≤ g.totalDegree * q ^ (n + 1) := Nat.mul_le_mul_right _ hdeg


section Pencil

variable [Fintype σ] [DecidableEq σ]

theorem support_degree_of_homog1 {ℓ : MvPolynomial σ F} (hℓ : ℓ.IsHomogeneous 1)
    {α : σ →₀ ℕ} (hα : α ∈ ℓ.support) : α.degree = 1 := by
  by_contra h
  exact (MvPolynomial.mem_support_iff.1 hα) (hℓ.coeff_eq_zero h)

theorem exists_single_of_degree_one {α : σ →₀ ℕ} (h : α.degree = 1) :
    ∃ i, α = Finsupp.single i 1 := by
  rw [Finsupp.degree_eq_sum] at h
  have : ∃ i, α i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    simp [hne] at h
  obtain ⟨i, hi⟩ := this
  have hle : α i ≤ 1 := by
    rw [← h]; exact Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hi1 : α i = 1 := by omega
  refine ⟨i, ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [hi1]
  · have h2 : ∑ k ∈ Finset.univ.erase i, α k = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun k => α k) (Finset.mem_univ i)
      omega
    have := (Finset.sum_eq_zero_iff.1 h2) k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    simp [this, Finsupp.single_apply, Ne.symm hk]

theorem shiftPoly_of_homog1 (x : σ → F) {ℓ : MvPolynomial σ F} (hℓ : ℓ.IsHomogeneous 1) :
    shiftPoly x ℓ = ℓ + C (MvPolynomial.eval x ℓ) := by
  have hterm : ∀ α ∈ ℓ.support, shiftPoly x (monomial α (ℓ.coeff α)) =
      monomial α (ℓ.coeff α) + C (MvPolynomial.eval x (monomial α (ℓ.coeff α))) := by
    intro α hα
    obtain ⟨i, rfl⟩ := exists_single_of_degree_one (support_degree_of_homog1 hℓ hα)
    rw [← C_mul_X_eq_monomial]
    simp [shiftPoly_X]
    ring
  have hs := MvPolynomial.as_sum ℓ
  calc shiftPoly x ℓ
      = shiftPoly x (∑ α ∈ ℓ.support, monomial α (ℓ.coeff α)) := congrArg _ hs
    _ = ∑ α ∈ ℓ.support, (monomial α (ℓ.coeff α) +
          C (MvPolynomial.eval x (monomial α (ℓ.coeff α)))) := by
        rw [map_sum]; exact Finset.sum_congr rfl hterm
    _ = (∑ α ∈ ℓ.support, monomial α (ℓ.coeff α)) +
          C (MvPolynomial.eval x (∑ α ∈ ℓ.support, monomial α (ℓ.coeff α))) := by
        rw [Finset.sum_add_distrib, map_sum, map_sum]
    _ = ℓ + C (MvPolynomial.eval x ℓ) := by rw [← hs]

/-- If all entries of the columns in `T` have minimal degree at least `1`, then the determinant
has minimal degree at least `|T|`. -/
theorem minDeg_det_cols {s : ℕ} (B : Matrix (Fin s) (Fin s) (MvPolynomial σ F)) (T : Finset (Fin s))
    (hB : ∀ j ∈ T, ∀ i, MinDeg 1 (B i j)) : MinDeg T.card B.det := by
  rw [Matrix.det_apply']
  refine MinDeg.sum _ fun σ' _ => ?_
  have h1 : MinDeg (∑ i : Fin s, if i ∈ T then 1 else 0) (∏ i : Fin s, B (σ' i) i) := by
    refine MinDeg.prod _ fun i _ => ?_
    by_cases hi : i ∈ T
    · simpa [hi] using hB i hi (σ' i)
    · simpa [hi] using MinDeg.zero _
  have h2 : (∑ i : Fin s, if i ∈ T then 1 else 0) = T.card := by simp
  rw [h2] at h1
  have h3 : MinDeg 0 (((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : MvPolynomial σ F) := MinDeg.zero _
  simpa using h3.mul h1

theorem minDeg_det_pencil {s : ℕ} (N : Matrix (Fin s) (Fin s) (MvPolynomial σ F))
    (hN : ∀ i j, (N i j).IsHomogeneous 1) (x : σ → F) :
    MinDeg (s - (N.map (MvPolynomial.eval x)).rank) (shiftPoly x N.det) := by
  classical
  set A : Matrix (Fin s) (Fin s) F := N.map (MvPolynomial.eval x) with hA
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A
  have h1 : shiftPoly x N.det = (A.map C + N).det := by
    have := RingHom.map_det (shiftPoly x).toRingHom N
    rw [show (shiftPoly x).toRingHom N.det = shiftPoly x N.det from rfl] at this
    rw [this]
    congr 1
    ext i j
    simp [hA, shiftPoly_of_homog1 x (hN i j), add_comm]
  set B := A.map C + N with hBdef
  set VC : Matrix (Fin s) (Fin s) (MvPolynomial σ F) := V.map C with hVC
  set UC : Matrix (Fin s) (Fin s) (MvPolynomial σ F) := U.map C with hUC
  set D : Matrix (Fin s) (Fin s) F :=
    (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) F) 0 0
      (0 : Matrix (Fin (Fintype.card (Fin s) - A.rank)) (Fin (Fintype.card (Fin s) - A.rank)) F)).submatrix e e
    with hD
  set N' := VC * N * UC with hN'
  have hBN : VC * B * UC = D.map C + N' := by
    have hmap : (V * A * U).map C = VC * A.map C * UC := by
      simp [hVC, hUC, Matrix.map_mul]
    rw [hBdef, mul_add, add_mul, ← hmap, hVU]
  have hdetV : (V.det) ≠ 0 := (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det V).1 hV))
  have hdetU : (U.det) ≠ 0 := (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det U).1 hU))
  have hdet : C V.det * C U.det * B.det = (D.map C + N').det := by
    rw [← hBN, Matrix.det_mul, Matrix.det_mul]
    have hv : VC.det = C V.det := by rw [hVC]; exact (RingHom.map_det C V).symm
    have hu : UC.det = C U.det := by rw [hUC]; exact (RingHom.map_det C U).symm
    rw [hv, hu]; ring
  -- entries of N' have minimal degree 1
  have hN1 : ∀ i j, MinDeg 1 (N i j) := fun i j α hα =>
    (support_degree_of_homog1 (hN i j) hα).symm.le
  have hN'1 : ∀ i j, MinDeg 1 (N' i j) := by
    have h1 : ∀ i j, MinDeg 1 ((VC * N) i j) := by
      intro i j
      simp only [Matrix.mul_apply]
      refine MinDeg.sum _ fun a _ => ?_
      simpa using (MinDeg.zero (VC i a)).mul (hN1 a j)
    intro i j
    rw [hN', Matrix.mul_apply]
    refine MinDeg.sum _ fun a _ => ?_
    simpa using (h1 i a).mul (MinDeg.zero (UC a j))
  -- the determinant of `D + N'`
  set T : Finset (Fin s) := Finset.univ.image (fun b => e.symm (Sum.inr b)) with hT
  have hTcard : T.card = s - A.rank := by
    rw [hT, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have hmain : MinDeg (s - A.rank) (D.map C + N').det := by
    rw [← hTcard]
    refine minDeg_det_cols _ T fun j hj i => ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    have : ((D.map C + N' : Matrix (Fin s) (Fin s) (MvPolynomial σ F)) i (e.symm (Sum.inr b))) = N' i (e.symm (Sum.inr b)) := by
      simp only [hD, Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
      generalize e i = z
      cases z <;> simp [Matrix.fromBlocks]
    rw [this]; exact hN'1 _ _
  have hdetB : B.det = C ((V.det * U.det)⁻¹) * (D.map C + N').det := by
    rw [← hdet, ← mul_assoc, ← C_mul, ← C_mul, inv_mul_cancel₀ (mul_ne_zero hdetV hdetU),
      C_1, one_mul]
  rw [h1, hdetB]
  simpa using (MinDeg.zero (C ((V.det * U.det)⁻¹) : MvPolynomial σ F)).mul hmain

end Pencil


section LinAlg

variable {K : Type*} [Field K]

theorem exists_indep_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (t : ℕ) (ht : A.rank = t) :
    ∃ γ : Fin t ↪ Fin n, LinearIndependent K (fun j => A.col (γ j)) := by
  subst ht
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = A.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan]
    exact A.finrank_span_range_col
  let eq : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ eq, ha.comp eq.injective⟩, ?_⟩
  exact hli.comp eq eq.injective

theorem exists_minor_ne_zero_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (s : ℕ)
    (hs : A.rank = s) :
    ∃ (ρ : Fin s ↪ Fin m) (γ : Fin s ↪ Fin n), (A.submatrix ρ γ).det ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_indep_cols A s hs
  have hBrank : (A.submatrix id γ).rank = s := by
    have hcol : (A.submatrix id γ).col = fun j => A.col (γ j) := by
      funext j i; simp [Matrix.col]
    have : LinearIndependent K (A.submatrix id γ).col := by rw [hcol]; exact hγ
    rw [← Matrix.finrank_span_range_col, finrank_span_eq_card this]
    simp
  have hBT : (A.submatrix id γ).transpose.rank = s := by rw [Matrix.rank_transpose, hBrank]
  obtain ⟨ρ, hρ⟩ := exists_indep_cols (A.submatrix id γ).transpose s hBT
  refine ⟨ρ, γ, ?_⟩
  have hE : LinearIndependent K (A.submatrix ρ γ).row := by
    convert hρ using 1
    funext j k
    simp [Matrix.row, Matrix.col]
  have := (Matrix.linearIndependent_row_iff_isUnit.1 hE)
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 this)

theorem exists_minor_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ∃ (ρ : Fin A.rank ↪ Fin m) (γ : Fin A.rank ↪ Fin n), (A.submatrix ρ γ).det ≠ 0 :=
  exists_minor_ne_zero_aux A A.rank rfl

theorem le_rank_of_minor_ne_zero {m n k : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (ρ : Fin k ↪ Fin m) (γ : Fin k ↪ Fin n) (h : (A.submatrix ρ γ).det ≠ 0) : k ≤ A.rank := by
  have h1 := Matrix.rank_of_det_ne_zero h
  have h2 := Matrix.rank_submatrix_le A ρ γ
  simp at h1
  omega

end LinAlg


end MSAux

end MSAuxSection


section MSAuxB2

open MvPolynomial

theorem MSAux.det_isHomogeneous {F : Type*} [Field F] {σ : Type*} {s : ℕ}
    (N : Matrix (Fin s) (Fin s) (MvPolynomial σ F)) (hN : ∀ i j, (N i j).IsHomogeneous 1) :
    N.det.IsHomogeneous s := by
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ' _ => ?_
  have h1 : (∏ i : Fin s, N (σ' i) i).IsHomogeneous s := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => N (σ' i) i) (fun _ => 1)
      (fun i _ => hN _ _)
    simpa using this
  have h0 : ((((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : MvPolynomial σ F)).IsHomogeneous 0 := by
    have : ((((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : MvPolynomial σ F)) =
        (C : F →+* MvPolynomial σ F) ((((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : F)) := by simp
    rw [this]; exact isHomogeneous_C σ _
  simpa using h0.mul h1

/-- rank at a point is at most the generic rank -/
theorem evalMat_rank_le {p : ℕ} [Fact p.Prime] {σ : Type} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (PolyRing σ p)) (x : σ → ZMod p) :
    (evalMat x M).rank ≤ ratRank M := by
  obtain ⟨ρ, γ, hdet⟩ := MSAux.exists_minor_ne_zero (evalMat x M)
  have h1 : (evalMat x M).submatrix ρ γ = (M.submatrix ρ γ).map (MvPolynomial.eval x) := rfl
  have h2 : (M.submatrix ρ γ).det ≠ 0 := by
    intro h
    apply hdet
    have := RingHom.map_det (MvPolynomial.eval x) (M.submatrix ρ γ)
    rw [h, map_zero] at this
    rw [h1]
    exact this.symm
  have h3 : ((ratMat M).submatrix ρ γ).det ≠ 0 := by
    have : (ratMat M).submatrix ρ γ =
        (M.submatrix ρ γ).map (algebraMap (PolyRing σ p) (RatFn σ p)) := rfl
    have h4 := RingHom.map_det (algebraMap (PolyRing σ p) (RatFn σ p)) (M.submatrix ρ γ)
    rw [this]
    intro h5
    apply h2
    apply IsFractionRing.injective (PolyRing σ p) (RatFn σ p)
    rw [h4]
    exact h5.trans (map_zero _).symm
  exact MSAux.le_rank_of_minor_ne_zero _ ρ γ h3

end MSAuxB2

/-- **Lemma B.2** (pit26.txt lines 1590-1604).  For a linear pencil `M`,
`(1 - 1/p) r(M) ≤ E_x rank M(x) ≤ r(M)`, `x` uniform in `F_pⁿ`. -/
theorem appB_2 (p : ℕ) [Fact p.Prime] (n r c : ℕ)
    (M : Matrix (Fin r) (Fin c) (PolyRing (Fin n) p)) (hM : IsPencil M) :
    (1 - 1 / (p : ℝ)) * (ratRank M : ℝ) ≤ (𝔼 x : Fin n → ZMod p, ((evalMat x M).rank : ℝ)) ∧
      (𝔼 x : Fin n → ZMod p, ((evalMat x M).rank : ℝ)) ≤ (ratRank M : ℝ) := by
  classical
  have hupper : ∀ x : Fin n → ZMod p, ((evalMat x M).rank : ℝ) ≤ (ratRank M : ℝ) :=
    fun x => by exact_mod_cast evalMat_rank_le M x
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hsdef⟩ : ∃ s, ratRank M = s := ⟨_, rfl⟩
    obtain ⟨ρ, γ, hdet⟩ := MSAux.exists_minor_ne_zero_aux (ratMat M) s hsdef
    set N : Matrix (Fin s) (Fin s) (PolyRing (Fin n) p) := M.submatrix ρ γ with hN
    have hg : N.det ≠ 0 := by
      intro h0
      apply hdet
      have h4 := RingHom.map_det (algebraMap (PolyRing (Fin n) p) (RatFn (Fin n) p)) N
      have : (ratMat M).submatrix ρ γ =
          N.map (algebraMap (PolyRing (Fin n) p) (RatFn (Fin n) p)) := rfl
      rw [this]
      rw [h0, map_zero] at h4
      exact h4.symm
    have hNh : ∀ i j, (N i j).IsHomogeneous 1 := fun i j => hM (ρ i) (γ j)
    let mx : (Fin n → ZMod p) → ℕ := fun x => s - (N.map (MvPolynomial.eval x)).rank
    have hsz := MSAux.sz_mult n N.det hg mx
      (fun x => MSAux.minDeg_det_pencil N hNh x)
    have hdeg : N.det.totalDegree ≤ s := (MSAux.det_isHomogeneous N hNh).totalDegree_le
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    rw [hcard] at hsz
    have hsz' : p * ∑ x, mx x ≤ s * p ^ n :=
      hsz.trans (Nat.mul_le_mul_right _ hdeg)
    have hrk : ∀ x : Fin n → ZMod p, (N.map (MvPolynomial.eval x)).rank ≤ (evalMat x M).rank :=
      fun x => Matrix.rank_submatrix_le (evalMat x M) ρ γ
    have hrks : ∀ x : Fin n → ZMod p, (N.map (MvPolynomial.eval x)).rank ≤ s := fun x => by
      have := Matrix.rank_le_card_height (N.map (MvPolynomial.eval x))
      simpa using this
    have hpt : ∀ x : Fin n → ZMod p, (s : ℝ) - (mx x : ℝ) ≤ ((evalMat x M).rank : ℝ) := by
      intro x
      have h1 : (mx x : ℝ) = (s : ℝ) - ((N.map (MvPolynomial.eval x)).rank : ℝ) := by
        simp only [mx]
        rw [Nat.cast_sub (hrks x)]
      have h2 : ((N.map (MvPolynomial.eval x)).rank : ℝ) ≤ ((evalMat x M).rank : ℝ) := by
        exact_mod_cast hrk x
      linarith
    have hE : (𝔼 x : Fin n → ZMod p, ((s : ℝ) - (mx x : ℝ))) ≤
        𝔼 x : Fin n → ZMod p, ((evalMat x M).rank : ℝ) :=
      Finset.expect_le_expect fun x _ => hpt x
    rw [Finset.expect_sub_distrib] at hE
    have hmx : (𝔼 x : Fin n → ZMod p, (mx x : ℝ)) ≤ (s : ℝ) / p := by
      rw [Fintype.expect_eq_sum_div_card]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have hcn : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by simp [hcard]
      rw [hcn, div_le_div_iff₀ (by positivity) hp0]
      have : ((p * ∑ x, mx x : ℕ) : ℝ) ≤ ((s * p ^ n : ℕ) : ℝ) := by exact_mod_cast hsz'
      push_cast at this
      linarith
    have hconst : (𝔼 x : Fin n → ZMod p, (s : ℝ)) = s := by simp
    rw [hconst] at hE
    have : (1 - 1 / (p : ℝ)) * (ratRank M : ℝ) = (s : ℝ) - (s : ℝ) / p := by
      rw [hsdef]; ring
    rw [this]
    linarith
  · calc (𝔼 x : Fin n → ZMod p, ((evalMat x M).rank : ℝ))
        ≤ 𝔼 x : Fin n → ZMod p, (ratRank M : ℝ) := Finset.expect_le_expect fun x _ => hupper x
      _ = (ratRank M : ℝ) := by simp

/-- `IsPencil` is closed under subtraction and addition (so the defect of a family of pencils is a
pencil). -/
theorem IsPencil.sub {σ : Type} {p m n : ℕ} {M N : Matrix (Fin m) (Fin n) (PolyRing σ p)}
    (hM : IsPencil M) (hN : IsPencil N) : IsPencil (M - N) :=
  fun i j => (hM i j).sub (hN i j)

theorem IsPencil.add {σ : Type} {p m n : ℕ} {M N : Matrix (Fin m) (Fin n) (PolyRing σ p)}
    (hM : IsPencil M) (hN : IsPencil N) : IsPencil (M + N) :=
  fun i j => (hM i j).add (hN i j)

theorem evalMat_sub {σ : Type} {p m n : ℕ} (x : σ → ZMod p)
    (M N : Matrix (Fin m) (Fin n) (PolyRing σ p)) :
    evalMat x (M - N) = evalMat x M - evalMat x N := by
  ext i j; simp [evalMat]

theorem evalMat_add {σ : Type} {p m n : ℕ} (x : σ → ZMod p)
    (M N : Matrix (Fin m) (Fin n) (PolyRing σ p)) :
    evalMat x (M + N) = evalMat x M + evalMat x N := by
  ext i j; simp [evalMat]

-- `appB_1_numeric` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

-- `appB_3` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

/-- `f : K(t)` is regular at `t = 0`: `f = N / D` with `D(0) ≠ 0`. -/
def RegularAtZero {K : Type} [Field K] (f : RatFunc K) : Prop :=
  ∃ N D : Polynomial K, D.coeff 0 ≠ 0 ∧
    f = algebraMap (Polynomial K) (RatFunc K) N / algebraMap (Polynomial K) (RatFunc K) D

/-- `c` is the constant Laurent coefficient `[t⁰] f` of `f ∈ K(t)`: for `e` with `t^e f` regular at
`0`, `t^e f = N / D` with `D(0) ≠ 0`, the Taylor coefficient of order `e` of `N / D` is `c`, i.e.
there is a polynomial `T` with `T.coeff e = c` and `t^(e+1) ∣ N - D * T` (the Taylor expansion
of `N / D` modulo `t^(e+1)` is `T`). -/
def ConstLaurentCoeff {K : Type} [Field K] (f : RatFunc K) (c : K) : Prop :=
  ∃ (e : ℕ) (N D T : Polynomial K), D.coeff 0 ≠ 0 ∧
    f * (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) ^ e =
      algebraMap (Polynomial K) (RatFunc K) N / algebraMap (Polynomial K) (RatFunc K) D ∧
    T.coeff e = c ∧ (Polynomial.X : Polynomial K) ^ (e + 1) ∣ N - D * T

namespace B4Aux

section Reg

variable {K : Type} [Field K]

abbrev ι' (T : Polynomial K) : RatFunc K := algebraMap (Polynomial K) (RatFunc K) T

abbrev tt : RatFunc K := algebraMap (Polynomial K) (RatFunc K) Polynomial.X

theorem ι'_ne_zero {T : Polynomial K} (h : T ≠ 0) : ι' T ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 h

/-- The subring of rational functions regular at `0`. -/
def regSub : Subring (RatFunc K) where
  carrier := {f | RegularAtZero f}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨N1, D1, h1, rfl⟩ ⟨N2, D2, h2, rfl⟩
    have d1 : ι' D1 ≠ 0 := ι'_ne_zero (fun h => by simp [h] at h1)
    have d2 : ι' D2 ≠ 0 := ι'_ne_zero (fun h => by simp [h] at h2)
    refine ⟨N1 * D2 + N2 * D1, D1 * D2, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero h1 h2, ?_⟩
    simp only [map_add, map_mul]
    field_simp
  mul_mem' := by
    rintro f g ⟨N1, D1, h1, rfl⟩ ⟨N2, D2, h2, rfl⟩
    refine ⟨N1 * N2, D1 * D2, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero h1 h2, ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]
  neg_mem' := by
    rintro f ⟨N1, D1, h1, rfl⟩
    refine ⟨-N1, D1, h1, ?_⟩
    simp [neg_div]

theorem mem_regSub {f : RatFunc K} : f ∈ (regSub : Subring (RatFunc K)) ↔ RegularAtZero f := Iff.rfl

end Reg


section Cong

variable {K : Type} [Field K]

theorem ι'_mem (T : Polynomial K) : ι' T ∈ (regSub : Subring (RatFunc K)) :=
  ⟨T, 1, by simp, by simp⟩

theorem tt_mem : (tt : RatFunc K) ∈ (regSub : Subring (RatFunc K)) := ι'_mem _

theorem tt_ne_zero : (tt : RatFunc K) ≠ 0 := ι'_ne_zero Polynomial.X_ne_zero

/-- `g ≡ T (mod t^(e+1))` in the ring of regular functions. -/
def Cong (e : ℕ) (g : RatFunc K) (T : Polynomial K) : Prop :=
  ∃ h ∈ (regSub : Subring (RatFunc K)), g = ι' T + tt ^ (e + 1) * h

theorem Cong.add {e : ℕ} {g1 g2 : RatFunc K} {T1 T2 : Polynomial K} (h1 : Cong e g1 T1)
    (h2 : Cong e g2 T2) : Cong e (g1 + g2) (T1 + T2) := by
  obtain ⟨a, ha, rfl⟩ := h1
  obtain ⟨b, hb, rfl⟩ := h2
  exact ⟨a + b, add_mem ha hb, by simp only [map_add]; ring⟩

theorem Cong.neg {e : ℕ} {g : RatFunc K} {T : Polynomial K} (h1 : Cong e g T) :
    Cong e (-g) (-T) := by
  obtain ⟨a, ha, rfl⟩ := h1
  exact ⟨-a, neg_mem ha, by simp only [map_neg]; ring⟩

theorem Cong.sub {e : ℕ} {g1 g2 : RatFunc K} {T1 T2 : Polynomial K} (h1 : Cong e g1 T1)
    (h2 : Cong e g2 T2) : Cong e (g1 - g2) (T1 - T2) := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

theorem Cong.mul {e : ℕ} {g1 g2 : RatFunc K} {T1 T2 : Polynomial K} (h1 : Cong e g1 T1)
    (h2 : Cong e g2 T2) : Cong e (g1 * g2) (T1 * T2) := by
  obtain ⟨a, ha, rfl⟩ := h1
  obtain ⟨b, hb, rfl⟩ := h2
  refine ⟨ι' T1 * b + a * ι' T2 + tt ^ (e + 1) * (a * b), ?_, by simp only [map_mul]; ring⟩
  have := ι'_mem T1
  have := ι'_mem T2
  have := (regSub : Subring (RatFunc K)).pow_mem (tt_mem (K := K)) (e + 1)
  exact add_mem (add_mem (mul_mem (ι'_mem _) hb) (mul_mem ha (ι'_mem _)))
    (mul_mem this (mul_mem ha hb))

theorem Cong.zero (e : ℕ) : Cong e (0 : RatFunc K) 0 := ⟨0, zero_mem _, by simp⟩

theorem Cong.one (e : ℕ) : Cong e (1 : RatFunc K) 1 := ⟨0, zero_mem _, by simp⟩

theorem Cong.sum {ι : Type*} (s : Finset ι) {e : ℕ} {g : ι → RatFunc K} {T : ι → Polynomial K}
    (h : ∀ i ∈ s, Cong e (g i) (T i)) : Cong e (∑ i ∈ s, g i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cong.zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Cong.prod {ι : Type*} (s : Finset ι) {e : ℕ} {g : ι → RatFunc K} {T : ι → Polynomial K}
    (h : ∀ i ∈ s, Cong e (g i) (T i)) : Cong e (∏ i ∈ s, g i) (∏ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cong.one e
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem Cong.shift {e : ℕ} {g : RatFunc K} {T : Polynomial K} (h : Cong e g T) :
    Cong (e + 1) (tt * g) (Polynomial.X * T) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, by simp only [map_mul]; ring⟩

/-- uniqueness of Taylor polynomials -/
theorem coeff_eq_zero_of_eq_pow_mul {P : Polynomial K} {e : ℕ} {h : RatFunc K}
    (hh : h ∈ (regSub : Subring (RatFunc K))) (hP : ι' P = tt ^ (e + 1) * h) :
    ∀ d ≤ e, P.coeff d = 0 := by
  obtain ⟨N, D, hD, rfl⟩ := hh
  have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
  have hDne : ι' D ≠ 0 := ι'_ne_zero hD0
  have h1 : ι' (P * D) = ι' (Polynomial.X ^ (e + 1) * N) := by
    simp only [ι', tt, map_mul, map_pow] at hP ⊢
    rw [hP]; field_simp
  have h2 : P * D = Polynomial.X ^ (e + 1) * N := (RatFunc.algebraMap_injective K) h1
  have hcop : IsCoprime (Polynomial.X ^ (e + 1) : Polynomial K) D := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd Polynomial.irreducible_X, Polynomial.X_dvd_iff]
    exact hD
  have hdvd : (Polynomial.X ^ (e + 1) : Polynomial K) ∣ P := by
    have : (Polynomial.X ^ (e + 1) : Polynomial K) ∣ P * D := ⟨N, h2⟩
    exact hcop.dvd_of_dvd_mul_right this
  intro d hd
  exact Polynomial.X_pow_dvd_iff.1 hdvd d (Nat.lt_succ_of_le hd)

theorem Cong.coeff_unique {e : ℕ} {g : RatFunc K} {T T' : Polynomial K} (h : Cong e g T)
    (h' : Cong e g T') : ∀ d ≤ e, T.coeff d = T'.coeff d := by
  obtain ⟨a, ha, h1⟩ := h
  obtain ⟨b, hb, h2⟩ := h'
  have : ι' (T - T') = tt ^ (e + 1) * (b - a) := by
    simp only [map_sub]
    linear_combination h2 - h1
  intro d hd
  have := coeff_eq_zero_of_eq_pow_mul (sub_mem hb ha) this d hd
  simpa [sub_eq_zero] using this

end Cong


section CLC

variable {K : Type} [Field K]

theorem exists_cong {g : RatFunc K} (hg : g ∈ (regSub : Subring (RatFunc K))) (e : ℕ) :
    ∃ T, Cong e g T := by
  obtain ⟨N, D, hD, rfl⟩ := hg
  have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
  have hDne : ι' D ≠ 0 := ι'_ne_zero hD0
  have hcop : IsCoprime D (Polynomial.X ^ (e + 1) : Polynomial K) := by
    apply IsCoprime.pow_right
    rw [isCoprime_comm, Irreducible.coprime_iff_not_dvd Polynomial.irreducible_X,
      Polynomial.X_dvd_iff]
    exact hD
  obtain ⟨u, v, huv⟩ := hcop
  have e1 : ι' u * ι' D + ι' v * tt ^ (e + 1) = 1 := by
    have := congrArg (algebraMap (Polynomial K) (RatFunc K)) huv
    simpa [map_add, map_mul, map_pow] using this
  refine ⟨N * u, ι' (N * v) / ι' D, ⟨N * v, D, hD, rfl⟩, ?_⟩
  simp only [map_mul]
  field_simp
  linear_combination (-(ι' N)) * e1

/-- witness at level `e` for the constant Laurent coefficient -/
def CLCw (e : ℕ) (f : RatFunc K) (c : K) : Prop :=
  ∃ T, Cong e (f * tt ^ e) T ∧ T.coeff e = c

theorem CLC_iff {f : RatFunc K} {c : K} :
    ConstLaurentCoeff f c ↔ ∃ e, CLCw e f c := by
  constructor
  · rintro ⟨e, N, D, T, hD, hf, hc, hdvd⟩
    obtain ⟨S, hS⟩ := hdvd
    have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
    have hDne : ι' D ≠ 0 := ι'_ne_zero hD0
    refine ⟨e, T, ⟨ι' S / ι' D, ⟨S, D, hD, rfl⟩, ?_⟩, hc⟩
    have hN : N = D * T + Polynomial.X ^ (e + 1) * S := by rw [← hS]; ring
    have : ι' N = ι' D * ι' T + tt ^ (e + 1) * ι' S := by
      rw [hN]; simp only [map_add, map_mul, map_pow]
    simp only [ι', tt] at hf this ⊢
    rw [hf, this]
    field_simp
  · rintro ⟨e, T, ⟨h, ⟨N, D, hD, rfl⟩, hh⟩, hc⟩
    have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
    have hDne : ι' D ≠ 0 := ι'_ne_zero hD0
    refine ⟨e, T * D + Polynomial.X ^ (e + 1) * N, D, T, hD, ?_, hc, ⟨N, by ring⟩⟩
    simp only [ι', tt, map_add, map_mul, map_pow] at hh ⊢
    rw [hh]
    field_simp

theorem CLCw.succ {e : ℕ} {f : RatFunc K} {c : K} (h : CLCw e f c) : CLCw (e + 1) f c := by
  obtain ⟨T, hT, hc⟩ := h
  refine ⟨Polynomial.X * T, ?_, by rw [Polynomial.coeff_X_mul, hc]⟩
  have := hT.shift
  rwa [show f * tt ^ (e + 1) = tt * (f * tt ^ e) by ring]

theorem CLCw.le {e e' : ℕ} (hle : e ≤ e') {f : RatFunc K} {c : K} (h : CLCw e f c) :
    CLCw e' f c := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem CLCw.add {e : ℕ} {f g : RatFunc K} {c d : K} (h1 : CLCw e f c) (h2 : CLCw e g d) :
    CLCw e (f + g) (c + d) := by
  obtain ⟨T1, hT1, hc1⟩ := h1
  obtain ⟨T2, hT2, hc2⟩ := h2
  refine ⟨T1 + T2, ?_, by rw [Polynomial.coeff_add, hc1, hc2]⟩
  rw [add_mul]; exact hT1.add hT2

theorem CLCw.neg {e : ℕ} {f : RatFunc K} {c : K} (h1 : CLCw e f c) : CLCw e (-f) (-c) := by
  obtain ⟨T1, hT1, hc1⟩ := h1
  refine ⟨-T1, ?_, by rw [Polynomial.coeff_neg, hc1]⟩
  rw [neg_mul]; exact hT1.neg

theorem CLC.sub {f g : RatFunc K} {c d : K} (h1 : ConstLaurentCoeff f c)
    (h2 : ConstLaurentCoeff g d) : ConstLaurentCoeff (f - g) (c - d) := by
  rw [CLC_iff] at *
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  refine ⟨max e1 e2, ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (h1.le (le_max_left _ _)).add (h2.le (le_max_right _ _)).neg

theorem CLC.add {f g : RatFunc K} {c d : K} (h1 : ConstLaurentCoeff f c)
    (h2 : ConstLaurentCoeff g d) : ConstLaurentCoeff (f + g) (c + d) := by
  rw [CLC_iff] at *
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  exact ⟨max e1 e2, (h1.le (le_max_left _ _)).add (h2.le (le_max_right _ _))⟩

theorem CLCw.unique {e : ℕ} {f : RatFunc K} {c d : K} (h1 : CLCw e f c) (h2 : CLCw e f d) :
    c = d := by
  obtain ⟨T1, hT1, hc1⟩ := h1
  obtain ⟨T2, hT2, hc2⟩ := h2
  rw [← hc1, ← hc2]
  exact hT1.coeff_unique hT2 e le_rfl

end CLC


section Pole

variable {K : Type} [Field K]

/-- pole order at most `e` -/
def PoleLE (e : ℕ) (f : RatFunc K) : Prop := f * tt ^ e ∈ (regSub : Subring (RatFunc K))

theorem PoleLE.mono {e e' : ℕ} (h : e ≤ e') {f : RatFunc K} (hf : PoleLE e f) : PoleLE e' f := by
  have : f * tt ^ e' = f * tt ^ e * tt ^ (e' - e) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  unfold PoleLE
  rw [this]
  exact mul_mem hf ((regSub : Subring (RatFunc K)).pow_mem tt_mem _)

theorem exists_poleLE (f : RatFunc K) : ∃ e, PoleLE e f := by
  have hden : f.denom ≠ 0 := f.denom_ne_zero
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.denom hden 0
  simp only [map_zero, sub_zero] at hq hnd
  set s := f.denom.rootMultiplicity 0
  have hq0 : q.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.2 h)
  have hq' : q ≠ 0 := fun h0 => by simp [h0] at hq0
  refine ⟨s, f.num, q, hq0, ?_⟩
  have e1 : ι' f.denom = tt ^ s * ι' q := by
    conv_lhs => rw [hq]
    simp [ι', tt]
  have hs : (tt : RatFunc K) ^ s ≠ 0 := pow_ne_zero _ tt_ne_zero
  have hden' : ι' f.denom ≠ 0 := ι'_ne_zero hden
  show f * tt ^ s = ι' f.num / ι' q
  conv_lhs => rw [← RatFunc.num_div_denom f]
  simp only [ι', tt] at e1 hs hden' ⊢
  rw [e1]
  field_simp

open Classical in
/-- the pole order -/
def ordPole (f : RatFunc K) : ℕ := Nat.find (exists_poleLE f)

theorem poleLE_iff {e : ℕ} {f : RatFunc K} : PoleLE e f ↔ ordPole f ≤ e := by
  classical
  constructor
  · intro h; exact Nat.find_min' _ h
  · intro h; exact (Nat.find_spec (exists_poleLE f)).mono h

theorem poleLE_ordPole (f : RatFunc K) : PoleLE (ordPole f) f := poleLE_iff.2 le_rfl

theorem ordPole_eq_zero_iff {f : RatFunc K} : ordPole f = 0 ↔ f ∈ (regSub : Subring (RatFunc K)) := by
  constructor
  · intro h
    have := poleLE_ordPole f
    rw [h] at this
    simpa [PoleLE] using this
  · intro h
    have : PoleLE 0 f := by simpa [PoleLE] using h
    exact Nat.le_zero.1 (poleLE_iff.1 this)

theorem unit_of_ordPole {a : RatFunc K} {q : ℕ} (hq : 1 ≤ q) (ha : ordPole a = q) :
    a ≠ 0 ∧ (a * tt ^ q)⁻¹ ∈ (regSub : Subring (RatFunc K)) := by
  have ha0 : a ≠ 0 := by
    intro h0
    have : ordPole a = 0 := ordPole_eq_zero_iff.2 (by rw [h0]; exact zero_mem _)
    omega
  refine ⟨ha0, ?_⟩
  obtain ⟨N, D, hD, hND⟩ := poleLE_ordPole a
  rw [ha] at hND
  have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
  have hDne : ι' D ≠ 0 := ι'_ne_zero hD0
  have hN0 : N.coeff 0 ≠ 0 := by
    intro hN
    obtain ⟨N1, rfl⟩ := Polynomial.X_dvd_iff.2 hN
    have : PoleLE (q - 1) a := by
      refine ⟨N1, D, hD, ?_⟩
      have h1 : a * tt ^ q = ι' (Polynomial.X * N1) / ι' D := hND
      have h2 : a * tt ^ q = a * tt ^ (q - 1) * tt := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hq]
      have h3 : a * tt ^ (q - 1) * tt = (ι' N1 / ι' D) * tt := by
        rw [← h2, h1]
        simp only [ι', tt, map_mul]
        field_simp
      exact mul_right_cancel₀ tt_ne_zero h3
    have := poleLE_iff.1 this
    omega
  have hNne : ι' N ≠ 0 := ι'_ne_zero (fun h0 => by simp [h0] at hN0)
  refine ⟨D, N, hN0, ?_⟩
  rw [hND]
  simp

theorem div_mem_of_ordPole {a c : RatFunc K} {q : ℕ} (hq : 1 ≤ q) (ha : ordPole a = q)
    (hc : ordPole c ≤ q) : c / a ∈ (regSub : Subring (RatFunc K)) := by
  obtain ⟨ha0, hinv⟩ := unit_of_ordPole hq ha
  have hc' : c * tt ^ q ∈ (regSub : Subring (RatFunc K)) := poleLE_iff.2 hc
  have : c / a = (c * tt ^ q) * (a * tt ^ q)⁻¹ := by
    have := pow_ne_zero q (tt_ne_zero (K := K))
    field_simp
  rw [this]
  exact mul_mem hc' hinv

end Pole


section SchurDet

variable {F : Type*} [Field F]

theorem det_schur (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (ha : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin k => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0).det := by
  set a := M 0 0 with hadef
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
    Matrix.of fun i j => if j = 0 then (if i = 0 then 0 else -(M i 0 / a)) else 0
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) F := 1 + C
  have hL : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · have : ∀ i, L i i = 1 := by
        intro i
        by_cases hi : i = 0
        · subst hi; simp [L, C]
        · simp [L, C, hi]
      simp [this]
    · intro i j hij
      have : i < j := hij
      have hj : j ≠ 0 := by
        intro h; subst h; exact absurd this (not_lt.2 (Fin.zero_le _))
      simp [L, C, this.ne, hj, Matrix.one_apply]
  have hCM : ∀ i j, (C * M) i j = C i 0 * M 0 j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 1))]
    · intro x _ hx; simp [C, hx]
    · simp
  have hLM : ∀ i j, (L * M) i j = M i j + C i 0 * M 0 j := by
    intro i j
    have : L * M = M + C * M := by simp only [L, add_mul, one_mul]
    rw [this, Matrix.add_apply, hCM]
  have h1 : (L * M).det = M.det := by rw [Matrix.det_mul, hL, one_mul]
  rw [← h1, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have h00 : (L * M) 0 0 = a := by rw [hLM]; simp [C, hadef]
    rw [h00]
    congr 1
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hLM]
    simp [C, Fin.succ_ne_zero, hadef]
    ring
  · intro i _ hi
    have : (L * M) i 0 = 0 := by
      rw [hLM i 0]
      have ha' : M 0 0 ≠ 0 := ha
      simp [C, hi, hadef]
      rw [div_mul_cancel₀ _ ha']
      simp
    simp [this]
  · simp

end SchurDet


section RankLem

variable {K : Type*} [Field K]

theorem rank_add_le' {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin A,
    ← Matrix.finrank_range_mulVecLin B]
  have h : (A + B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le' {m n : ℕ} {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin m) (Fin n) K)
    (r : ι → ℕ) (h : ∀ i ∈ s, (M i).rank ≤ r i) : (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, r i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem rank_schur_lt {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) (i0 : Fin m) (j0 : Fin n)
    (ha : B i0 j0 ≠ 0) :
    (Matrix.of fun i j => B i j - B i j0 * B i0 j / B i0 j0).rank + 1 ≤ B.rank := by
  set B' : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => B i j - B i j0 * B i0 j / B i0 j0 with hB'
  set W := Submodule.span K (Set.range B'.col) with hW
  set X := Submodule.span K (Set.range B.col) with hX
  set v : Fin m → K := B.col j0 with hv
  have hWX : W ≤ X := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have : B'.col j = B.col j - (B i0 j / B i0 j0) • B.col j0 := by
      funext i
      simp [hB', Matrix.col]
      ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j0, rfl⟩))
  have hvX : v ∈ X := Submodule.subset_span ⟨j0, rfl⟩
  have hWp : ∀ x ∈ W, x i0 = 0 := by
    intro x hx
    have : W ≤ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin m => K) i0) := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show B i0 j - B i0 j0 * B i0 j / B i0 j0 = 0
      rw [mul_div_cancel_left₀ _ ha, sub_self]
    simpa using this hx
  have hv0 : v i0 = B i0 j0 := rfl
  have hvW : ∀ c : K, c ≠ 0 → c • v ∉ W := by
    intro c hc h
    have := hWp _ h
    simp [hv0, hc, ha] at this
  have hvne : v ≠ 0 := fun h => ha (by rw [← hv0, h]; rfl)
  have hinf : W ⊓ Submodule.span K {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW, hxS⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxS
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd hxW (hvW c hc)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {v})
  rw [hinf, finrank_bot, finrank_span_singleton hvne] at h1
  have h2 : W ⊔ Submodule.span K {v} ≤ X :=
    sup_le hWX ((Submodule.span_singleton_le_iff_mem _ _).2 hvX)
  have h3 := Submodule.finrank_mono h2
  have e1 : Module.finrank K W = B'.rank := Matrix.finrank_span_range_col B'
  have e2 : Module.finrank K X = B.rank := Matrix.finrank_span_range_col B
  omega

end RankLem


section BaseCase

variable {K : Type} [Field K]

theorem cong0_of_CLC {f : RatFunc K} (hf : f ∈ (regSub : Subring (RatFunc K))) {c : K}
    (h : ConstLaurentCoeff f c) : Cong 0 f (Polynomial.C c) := by
  obtain ⟨e, T, hT, hc⟩ := (CLC_iff.1 h)
  obtain ⟨T0, hT0⟩ := exists_cong hf 0
  have h1 : Cong e (f * tt ^ e) (T0 * Polynomial.X ^ e) := by
    obtain ⟨a, ha, rfl⟩ := hT0
    refine ⟨a, ha, ?_⟩
    simp only [map_mul, map_pow]
    ring
  have h2 := hT.coeff_unique h1 e le_rfl
  have h3 : (T0 * Polynomial.X ^ e).coeff e = T0.coeff 0 := by
    simpa using Polynomial.coeff_mul_X_pow T0 e 0
  rw [h3, hc] at h2
  obtain ⟨a, ha, rfl⟩ := hT0
  obtain ⟨S, hS⟩ := (Polynomial.X_dvd_sub_C (p := T0))
  refine ⟨ι' S + a, add_mem (ι'_mem S) ha, ?_⟩
  have h4 := congrArg ι' hS
  simp only [ι', tt, map_sub, map_mul] at h4 ⊢
  rw [h2]
  linear_combination h4

theorem det_cong0 {s : ℕ} (M : Matrix (Fin s) (Fin s) (RatFunc K)) (M0 : Matrix (Fin s) (Fin s) K)
    (h : ∀ i j, Cong 0 (M i j) (Polynomial.C (M0 i j))) :
    Cong 0 M.det (Polynomial.C M0.det) := by
  have e1 : Polynomial.C M0.det = (M0.map Polynomial.C).det := by
    rw [RingHom.map_det]; rfl
  rw [e1, Matrix.det_apply', Matrix.det_apply']
  refine Cong.sum _ fun σ _ => ?_
  refine Cong.mul ⟨0, zero_mem _, by simp⟩ ?_
  exact Cong.prod _ fun i _ => h _ _

theorem base_case {m n : ℕ} (B : Matrix (Fin m) (Fin n) (RatFunc K))
    (hreg : ∀ i j, B i j ∈ (regSub : Subring (RatFunc K))) (B₀ : Matrix (Fin m) (Fin n) K)
    (hB₀ : ∀ i j, ConstLaurentCoeff (B i j) (B₀ i j)) : B₀.rank ≤ B.rank := by
  obtain ⟨ρ, γ, hdet⟩ := MSAux.exists_minor_ne_zero B₀
  have hc := det_cong0 (B.submatrix ρ γ) (B₀.submatrix ρ γ)
    (fun i j => cong0_of_CLC (hreg _ _) (hB₀ _ _))
  have : (B.submatrix ρ γ).det ≠ 0 := by
    intro h0
    rw [h0] at hc
    have := hc.coeff_unique (Cong.zero 0) 0 le_rfl
    simp at this
    exact hdet this
  exact MSAux.le_rank_of_minor_ne_zero B ρ γ this |> fun h => by
    exact le_trans (le_refl _) h

end BaseCase


section Main

variable {K : Type} [Field K]

theorem CLC_exists (f : RatFunc K) : ∃ c, ConstLaurentCoeff f c := by
  obtain ⟨e, he⟩ := exists_poleLE f
  obtain ⟨T, hT⟩ := exists_cong he e
  exact ⟨T.coeff e, CLC_iff.2 ⟨e, T, hT, rfl⟩⟩

theorem CLC_unique {f : RatFunc K} {c d : K} (h1 : ConstLaurentCoeff f c)
    (h2 : ConstLaurentCoeff f d) : c = d := by
  obtain ⟨e1, h1⟩ := CLC_iff.1 h1
  obtain ⟨e2, h2⟩ := CLC_iff.1 h2
  exact (h1.le (le_max_left e1 e2)).unique (h2.le (le_max_right e1 e2))

theorem rank_one_corr {m n : ℕ} (u : Fin m → RatFunc K) (w : Fin n → RatFunc K) (k : ℕ)
    (hu : ∀ i, u i ∈ (regSub : Subring (RatFunc K))) (hw : ∀ j, w j ∈ (regSub : Subring (RatFunc K)))
    (R : Matrix (Fin m) (Fin n) (RatFunc K)) (hR : ∀ i j, R i j * tt ^ k = u i * w j) :
    ∃ R₀ : Matrix (Fin m) (Fin n) K, R₀.rank ≤ k + 1 ∧ ∀ i j, ConstLaurentCoeff (R i j) (R₀ i j) := by
  choose Tu hTu using fun i => exists_cong (hu i) k
  choose Tw hTw using fun j => exists_cong (hw j) k
  refine ⟨Matrix.of fun i j => ∑ x ∈ Finset.antidiagonal k, (Tu i).coeff x.1 * (Tw j).coeff x.2,
    ?_, ?_⟩
  · have : (Matrix.of fun i j => ∑ x ∈ Finset.antidiagonal k, (Tu i).coeff x.1 * (Tw j).coeff x.2)
        = ∑ x ∈ Finset.antidiagonal k, Matrix.vecMulVec (fun i => (Tu i).coeff x.1)
            (fun j => (Tw j).coeff x.2) := by
      ext i j
      simp [Matrix.vecMulVec, Matrix.sum_apply]
    rw [this]
    have := rank_sum_le' (Finset.antidiagonal k)
      (fun x => Matrix.vecMulVec (fun i => (Tu i).coeff x.1) (fun j => (Tw j).coeff x.2))
      (fun _ => 1) (fun x _ => Matrix.rank_vecMulVec_le _ _)
    simpa using this
  · intro i j
    refine CLC_iff.2 ⟨k, Tu i * Tw j, ?_, ?_⟩
    · rw [hR]; exact (hTu i).mul (hTw j)
    · simp [Polynomial.coeff_mul]

theorem main_ind (r : ℕ) : ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) (RatFunc K)) (L : ℕ),
    B.rank = r →
    (∀ (k : ℕ) (ρ : Fin k ↪ Fin m) (γ : Fin k ↪ Fin n), PoleLE L (B.submatrix ρ γ).det) →
    ∀ B₀ : Matrix (Fin m) (Fin n) K, (∀ i j, ConstLaurentCoeff (B i j) (B₀ i j)) →
      B₀.rank ≤ r + L := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m n B L hr hL B₀ hB₀
  by_cases hall : ∀ i j, ordPole (B i j) = 0
  · have := base_case B (fun i j => ordPole_eq_zero_iff.1 (hall i j)) B₀ hB₀
    omega
  · push_neg at hall
    obtain ⟨i1, j1, h1⟩ := hall
    obtain ⟨⟨i0, j0⟩, -, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin m × Fin n)) (fun x => ordPole (B x.1 x.2))
      ⟨(i1, j1), Finset.mem_univ _⟩
    have hmax' : ∀ i j, ordPole (B i j) ≤ ordPole (B i0 j0) := fun i j =>
      hmax (i, j) (Finset.mem_univ _)
    set k := ordPole (B i0 j0) with hk
    have hk1 : 1 ≤ k := by have := hmax' i1 j1; omega
    obtain ⟨ha0, hinv⟩ := unit_of_ordPole (a := B i0 j0) hk1 rfl
    have hkL : k ≤ L := by
      have := hL 1 ⟨fun _ => i0, fun _ _ _ => Subsingleton.elim _ _⟩
        ⟨fun _ => j0, fun _ _ _ => Subsingleton.elim _ _⟩
      have h2 : PoleLE L (B i0 j0) := by rw [Matrix.det_unique] at this; exact this
      exact poleLE_iff.1 h2
    let B' : Matrix (Fin m) (Fin n) (RatFunc K) :=
      Matrix.of fun i j => B i j - B i j0 * B i0 j / B i0 j0
    have hrk : B'.rank + 1 ≤ B.rank := rank_schur_lt B i0 j0 ha0
    have hrow : ∀ j, B' i0 j = 0 := fun j => by
      simp only [B', Matrix.of_apply]
      rw [mul_div_cancel_left₀ _ ha0, sub_self]
    have hcol : ∀ i, B' i j0 = 0 := fun i => by
      simp only [B', Matrix.of_apply]
      rw [mul_div_assoc, div_self ha0, mul_one, sub_self]
    have hminor : ∀ (k' : ℕ) (ρ : Fin k' ↪ Fin m) (γ : Fin k' ↪ Fin n),
        PoleLE (L - k) (B'.submatrix ρ γ).det := by
      intro k' ρ γ
      by_cases hρ : i0 ∈ Set.range ρ
      · obtain ⟨x, hx⟩ := hρ
        have : (B'.submatrix ρ γ).det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero x (fun j => by simp [hx, hrow])
        rw [this]; simp [PoleLE, zero_mem]
      by_cases hγ : j0 ∈ Set.range γ
      · obtain ⟨x, hx⟩ := hγ
        have : (B'.submatrix ρ γ).det = 0 :=
          Matrix.det_eq_zero_of_column_eq_zero x (fun i => by simp [hx, hcol])
        rw [this]; simp [PoleLE, zero_mem]
      · have hρ' : Function.Injective (Fin.cons i0 ρ : Fin (k' + 1) → Fin m) :=
          Fin.cons_injective_iff.2 ⟨hρ, ρ.injective⟩
        have hγ' : Function.Injective (Fin.cons j0 γ : Fin (k' + 1) → Fin n) :=
          Fin.cons_injective_iff.2 ⟨hγ, γ.injective⟩
        have hM := hL (k' + 1) ⟨_, hρ'⟩ ⟨_, hγ'⟩
        have hs := det_schur k' (B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
          (Fin.cons j0 γ : Fin (k' + 1) → Fin n)) (by simpa using ha0)
        have hmat : (Matrix.of fun i j : Fin k' =>
            (B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
              (Fin.cons j0 γ : Fin (k' + 1) → Fin n)) i.succ j.succ -
            (B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
              (Fin.cons j0 γ : Fin (k' + 1) → Fin n)) i.succ 0 *
            (B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
              (Fin.cons j0 γ : Fin (k' + 1) → Fin n)) 0 j.succ /
            (B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
              (Fin.cons j0 γ : Fin (k' + 1) → Fin n)) 0 0) = B'.submatrix ρ γ := by
          ext i j
          simp [B']
        rw [hmat] at hs
        simp only [Matrix.submatrix_apply, Fin.cons_zero] at hs
        have hM' : (B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
            (Fin.cons j0 γ : Fin (k' + 1) → Fin n)).det * tt ^ L ∈
              (regSub : Subring (RatFunc K)) := hM
        have e : (tt : RatFunc K) ^ L = tt ^ (L - k) * tt ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkL]
        have htk : (tt : RatFunc K) ^ k ≠ 0 := pow_ne_zero _ tt_ne_zero
        have key : (B'.submatrix ρ γ).det * tt ^ (L - k) =
            ((B.submatrix (Fin.cons i0 ρ : Fin (k' + 1) → Fin m)
              (Fin.cons j0 γ : Fin (k' + 1) → Fin n)).det * tt ^ L) * (B i0 j0 * tt ^ k)⁻¹ := by
          rw [hs, e]
          field_simp
        show _ ∈ (regSub : Subring (RatFunc K))
        rw [key]
        exact mul_mem hM' hinv
    obtain ⟨B'₀, hB'₀⟩ : ∃ B'₀ : Matrix (Fin m) (Fin n) K, ∀ i j, ConstLaurentCoeff (B' i j) (B'₀ i j) := by
      choose f hf using fun i j => CLC_exists (B' i j)
      exact ⟨Matrix.of f, hf⟩
    have hIH := ih B'.rank (by omega) B' (L - k) rfl hminor B'₀ hB'₀
    -- rank one correction
    obtain ⟨R₀, hR₀rk, hR₀⟩ := rank_one_corr (fun i => B i j0 / B i0 j0)
      (fun j => B i0 j * tt ^ k) k
      (fun i => div_mem_of_ordPole hk1 rfl (hmax' i j0))
      (fun j => poleLE_iff.2 (hmax' i0 j))
      (Matrix.of fun i j => B i j0 * B i0 j / B i0 j0)
      (fun i j => by simp only [Matrix.of_apply]; ring)
    have hB₀eq : B₀ = B'₀ + R₀ := by
      ext i j
      refine CLC_unique (hB₀ i j) ?_
      have := CLC.add (hB'₀ i j) (hR₀ i j)
      have e : B' i j + (Matrix.of fun i j => B i j0 * B i0 j / B i0 j0) i j = B i j := by
        simp [B']
      rw [e] at this
      simpa using this
    rw [hB₀eq]
    have := rank_add_le' B'₀ R₀
    omega

theorem appB_4' {m n : ℕ} (B : Matrix (Fin m) (Fin n) (RatFunc K)) (L : ℕ)
    (hL : ∀ (k : ℕ) (ρ : Fin k ↪ Fin m) (γ : Fin k ↪ Fin n),
      RegularAtZero ((B.submatrix ρ γ).det *
        (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) ^ L))
    (B₀ : Matrix (Fin m) (Fin n) K) (hB₀ : ∀ i j, ConstLaurentCoeff (B i j) (B₀ i j)) :
    B₀.rank ≤ B.rank + L := by
  have := main_ind B.rank B L rfl hL B₀ hB₀
  exact this

end Main


end B4Aux

/-- **Lemma B.4** (rank of a constant coefficient; pit26.txt lines 1676-1699).  `B(t)` a
rectangular matrix over `K(t)` of rank `r` over `K(t)`; if every minor of `B` (the empty minor
included) has pole order at most `L` at `t = 0` (i.e. `t^L * minor` is regular at `0`; `L` is the
largest pole order in the paper), then any matrix `B₀` over `K` whose entries are the constant
Laurent coefficients `[t⁰]` of the entries of `B` has `rank_K B₀ ≤ r + L`. -/
theorem appB_4 {K : Type} [Field K] {m n : ℕ} (B : Matrix (Fin m) (Fin n) (RatFunc K)) (L : ℕ)
    (hL : ∀ (k : ℕ) (ρ : Fin k ↪ Fin m) (γ : Fin k ↪ Fin n),
      RegularAtZero ((B.submatrix ρ γ).det *
        (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) ^ L))
    (B₀ : Matrix (Fin m) (Fin n) K) (hB₀ : ∀ i j, ConstLaurentCoeff (B i j) (B₀ i j)) :
    B₀.rank ≤ B.rank + L :=
  B4Aux.main_ind B.rank B L rfl hL B₀ hB₀

-- `appB_5` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

/-! ### Corollary B.6 -/

/-- Polynomial ring in the variables of `d` blocks of side variables, block `i` having `nn i`
variables. -/
abbrev BlockVars {d : ℕ} (nn : Fin d → ℕ) := Σ i : Fin d, Fin (nn i)

/-- A polynomial is *multilinear in the `d` blocks*: every monomial has degree exactly `1` in the
variables of each block. -/
def IsBlockMultilinear {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} (f : PolyRing (BlockVars nn) p) : Prop :=
  ∀ mono ∈ f.support, ∀ i : Fin d, ∑ j : Fin (nn i), mono ⟨i, j⟩ = 1

-- `appB_6` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

/-! ### The dictionary between multilinear maps and block-multilinear polynomial matrices -/

section Dictionary

variable {p : ℕ} [Fact p.Prime] {l : ℕ} {nn : Fin l → ℕ}

/-- The exponent vector selecting the variable `r i` in each block `i`. -/
def selMono (r : ∀ i, Fin (nn i)) : BlockVars nn →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => if s.2 = r s.1 then 1 else 0)

theorem selMono_apply (r : ∀ i, Fin (nn i)) (s : BlockVars nn) :
    selMono r s = if s.2 = r s.1 then 1 else 0 := rfl

theorem eval_monomial_selMono (x : BlockVars nn → ZMod p) (r : ∀ i, Fin (nn i)) (c : ZMod p) :
    MvPolynomial.eval x (MvPolynomial.monomial (selMono r) c) = c * ∏ i, x ⟨i, r i⟩ := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [selMono_apply]

/-- The polynomial matrix attached to a multilinear map and bases of the `U i`. -/
def tabPoly {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) {r c : ℕ}
    (M : MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p))) :
    Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p) :=
  Matrix.of fun a b => ∑ s : ∀ i, Fin (nn i),
    MvPolynomial.monomial (selMono s) (M (fun i => bas i (s i)) a b)

theorem tabPoly_isBlockMultilinear {U : Fin l → Type} [∀ i, AddCommGroup (U i)]
    [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) {r c : ℕ}
    (M : MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p))) (a b) :
    IsBlockMultilinear (tabPoly bas M a b) := by
  classical
  intro mono hmono i
  rw [MvPolynomial.mem_support_iff] at hmono
  simp only [tabPoly, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hmono
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmono
  have : selMono s = mono := by
    by_contra h; exact hs (by simp [h])
  subst this
  simp [selMono_apply]

/-- coordinates of a point of `∏ U i` -/
def xOf {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (u : ∀ i, U i) :
    BlockVars nn → ZMod p := fun s => (bas s.1).repr (u s.1) s.2

/-- point of `∏ U i` with given coordinates -/
def uOf {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (x : BlockVars nn → ZMod p) :
    ∀ i, U i := fun i => ∑ j, x ⟨i, j⟩ • bas i j

theorem xOf_uOf {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (x : BlockVars nn → ZMod p) :
    xOf bas (uOf bas x) = x := by
  funext ⟨i, j⟩
  show (bas i).repr (∑ j, x ⟨i, j⟩ • bas i j) j = _
  rw [Module.Basis.repr_sum_self]

theorem uOf_xOf {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (u : ∀ i, U i) :
    uOf bas (xOf bas u) = u := by
  funext i
  simp [xOf, uOf, Module.Basis.sum_repr]

theorem evalMat_tabPoly {U : Fin l → Type} [∀ i, AddCommGroup (U i)]
    [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) {r c : ℕ}
    (M : MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)))
    (x : BlockVars nn → ZMod p) :
    evalMat x (tabPoly bas M) = M (uOf bas x) := by
  classical
  have h := M.map_sum (fun i (j : Fin (nn i)) => x ⟨i, j⟩ • bas i j)
  have h2 : M (uOf bas x) = ∑ s : ∀ i, Fin (nn i), (∏ i, x ⟨i, s i⟩) • M (fun i => bas i (s i)) := by
    show M (fun i => ∑ j, x ⟨i, j⟩ • bas i j) = _
    rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := M.map_smul_univ (fun i => x ⟨i, s i⟩) (fun i => bas i (s i))
    simpa using this
  rw [h2]
  ext a b
  simp [evalMat, tabPoly, eval_monomial_selMono, Matrix.sum_apply, mul_comm]

theorem prod_pow_eq_sum_of_sum_eq_one {n : ℕ} (m : Fin n → ℕ) (hm : ∑ j, m j = 1)
    (y : Fin n → ZMod p) : ∏ j, y j ^ m j = ∑ j, (m j : ZMod p) * y j := by
  classical
  obtain ⟨j0, -, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := m)
    (by rw [hm]; exact one_ne_zero)
  have h1 : m j0 ≤ 1 := hm ▸ Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j0)
  have h1' : m j0 = 1 := by omega
  have hz : ∀ j, j ≠ j0 → m j = 0 := by
    intro j hj
    have : ∑ j, m j ≥ m j0 + m j := by
      have := Finset.sum_le_sum_of_subset (f := m) (s := {j0, j}) (t := Finset.univ)
        (Finset.subset_univ _)
      rwa [Finset.sum_pair (Ne.symm hj)] at this
    omega
  have hm' : m = Pi.single j0 1 := by
    funext j
    by_cases h : j = j0
    · subst h; simp [h1']
    · simp [h, hz j h]
  subst hm'
  simp [Pi.single_apply]

/-- the multilinear function of a monomial of block degree one -/
def termML {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (m : BlockVars nn →₀ ℕ) :
    MultilinearMap (RingHom.id (ZMod p)) U (ZMod p) :=
  (MultilinearMap.mkPiAlgebra (ZMod p) (Fin l) (ZMod p)).compLinearMap
    (fun i => ∑ j, (m ⟨i, j⟩ : ZMod p) • (bas i).coord j)

/-- the multilinear function of a block multilinear polynomial -/
def evalML {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (f : PolyRing (BlockVars nn) p) :
    MultilinearMap (RingHom.id (ZMod p)) U (ZMod p) :=
  ∑ m ∈ f.support, f.coeff m • termML bas m

theorem evalML_apply {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) (f : PolyRing (BlockVars nn) p)
    (hf : IsBlockMultilinear f) (u : ∀ i, U i) :
    evalML bas f u = MvPolynomial.eval (xOf bas u) f := by
  rw [MvPolynomial.eval_eq', evalML, sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [smul_apply, smul_eq_mul]
  congr 1
  rw [Fintype.prod_sigma]
  simp only [termML, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_pow_eq_sum_of_sum_eq_one _ (hf m hm i)]
  simp [xOf, LinearMap.sum_apply, Module.Basis.coord_apply]

/-- The multilinear map attached to a block multilinear polynomial matrix. -/
def mlOfPoly {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) {r c : ℕ}
    (T : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p))
    (hT : ∀ a b, IsBlockMultilinear (T a b)) :
    MultilinearMap (RingHom.id (ZMod p)) U (Matrix (Fin r) (Fin c) (ZMod p)) where
  toFun u := evalMat (xOf bas u) T
  map_update_add' u i y z := by
    classical
    ext a b
    have := fun w => evalML_apply bas (T a b) (hT a b) w
    simp only [evalMat, Matrix.map_apply, Matrix.add_apply]
    rw [← this, ← this, ← this]
    exact (evalML bas (T a b)).map_update_add u i y z
  map_update_smul' u i s y := by
    classical
    ext a b
    have := fun w => evalML_apply bas (T a b) (hT a b) w
    simp only [evalMat, Matrix.map_apply, Matrix.smul_apply]
    rw [← this, ← this]
    exact (evalML bas (T a b)).map_update_smul u i s y

theorem mlOfPoly_apply {U : Fin l → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    (bas : ∀ i, Module.Basis (Fin (nn i)) (ZMod p) (U i)) {r c : ℕ}
    (T : Matrix (Fin r) (Fin c) (PolyRing (BlockVars nn) p))
    (hT : ∀ a b, IsBlockMultilinear (T a b)) (u : ∀ i, U i) :
    mlOfPoly bas T hT u = evalMat (xOf bas u) T := rfl

end Dictionary

-- `appB_6_tables` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

end AppendixB

-- `matrix_stability_of_appendix` moved to `RestrictedKAP.PIT.MatrixStabilityProved`.

end RestrictedKAP.PIT
