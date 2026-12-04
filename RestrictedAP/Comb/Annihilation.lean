module

public import RestrictedAP.Comb.Boolean
public import RestrictedAP.Frozen.IsCombDirections
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Annihilating homogeneous forms on a binary span (Lemma 4.4, `lem:top-degree-annihilation`)

Given homogeneous degree-`d` polynomials `H_1,…,H_R` in `n` variables over `𝔽_p` and
`n ≥ (p-1) R [C(h+d,d) - 1] + h`, we construct `h` combinatorial directions `v_1,…,v_h`
(`RestrictedAP.IsCombDirections`) such that every `H_ℓ(∑ t_j v_j)` is the zero polynomial in
`t_1,…,t_h`.

The directions are built one at a time, each on a fresh coordinate block. For the new direction
`z·y` (`z = t_0`, `y` a vector of block variables) the coefficients of `z^j t^β` in
`H_ℓ(∑ t_i v_i + z y)` are polynomials in `y` of degree at most `j`
(`degLE`); they are killed simultaneously by `exists_boolean_common_zero`.
-/

@[expose] public section

open MvPolynomial

namespace RestrictedAP

variable {p : ℕ}

/-- Hockey-stick variant: `∑_{r ≤ M} C(q+r-1, r) = C(q+M, M)`. -/
theorem sum_choose_aux (q M : ℕ) :
    ∑ r ∈ Finset.range (M + 1), (q + r - 1).choose r = (q + M).choose M := by
  cases q with
  | zero =>
    rw [Finset.sum_range_succ']
    simp only [zero_add]
    rw [Finset.sum_eq_zero, Nat.choose_self]
    · simp
    · intro r _
      exact Nat.choose_eq_zero_of_lt (by omega)
  | succ q =>
    have := hockey_stick q M
    rw [show q + 1 + M = q + M + 1 by omega, ← this]
    exact Finset.sum_congr rfl fun r _ => by rw [show q + 1 + r - 1 = q + r by omega]

/-- The degree count `∑_{r ≤ d} (d+1-r) C(q+r-1, r) = C(q+d+1, d)` of Lemma 4.4. -/
theorem sum_sub_mul_choose (q d : ℕ) :
    ∑ r ∈ Finset.range (d + 1), (d + 1 - r) * (q + r - 1).choose r =
      (q + d + 1).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : ∑ r ∈ Finset.range (d + 1 + 1), (d + 1 + 1 - r) * (q + r - 1).choose r =
        ∑ r ∈ Finset.range (d + 1 + 1), (d + 1 - r) * (q + r - 1).choose r +
          ∑ r ∈ Finset.range (d + 1 + 1), (q + r - 1).choose r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have := Finset.mem_range.mp hr
      rw [show d + 1 + 1 - r = (d + 1 - r) + 1 by omega, add_mul, one_mul]
    rw [h1, Finset.sum_range_succ _ (d + 1), Nat.sub_self, zero_mul, add_zero, ih,
      sum_choose_aux, show q + (d + 1) + 1 = (q + d + 1) + 1 by omega,
      Nat.choose_succ_succ']
    congr 2


/-- The index set of the coefficient equations `(j, β)`: `1 ≤ j ≤ d`, `|β| = d - j`. -/
def eqIndex (q d : ℕ) : Finset (Σ _ : ℕ, Fin q →₀ ℕ) :=
  (Finset.Icc 1 d).sigma fun j => (Finset.univ : Finset (Fin q)).finsuppAntidiag (d - j)

/-- Total degree bound of the coefficient equations: `∑ j = C(q+d, d-1)` for `d = e+1`. -/
theorem sum_eqIndex_fst (q e : ℕ) :
    ∑ x ∈ eqIndex q (e + 1), x.1 = (q + e + 1).choose e := by
  rw [eqIndex, Finset.sum_sigma]
  have h1 : ∀ j ∈ Finset.Icc 1 (e + 1),
      ∑ _β ∈ (Finset.univ : Finset (Fin q)).finsuppAntidiag (e + 1 - j), j =
        j * (q + (e + 1 - j) - 1).choose (e + 1 - j) := by
    intro j _
    rw [Finset.sum_const, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, ← sum_sub_mul_choose q e]
  rw [show Finset.Icc 1 (e + 1) = Finset.Ico 1 (e + 2) by ext; simp; omega,
    Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
  refine Finset.sum_congr (by simp) fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [show (e + 2 - 1) = e + 1 by omega]
  have h2 : 1 + (e + 1 - 1 - k) = e + 1 - k := by omega
  rw [h2, show e + 1 - (e + 1 - k) = k by omega]


/-- Lemma 4.3 with an arbitrary finite index type. -/
theorem exists_boolean_common_zero_fintype [Fact p.Prime] {ι : Type*} [Fintype ι] {b : ℕ}
    (F : ι → MvPolynomial (Fin b) (ZMod p)) (d : ι → ℕ)
    (hF0 : ∀ j, eval 0 (F j) = 0) (hd : ∀ j, (F j).totalDegree ≤ d j)
    (hb : (p - 1) * ∑ j, d j < b) :
    ∃ x : Fin b → ZMod p, (∀ i, x i = 0 ∨ x i = 1) ∧ x ≠ 0 ∧ ∀ j, eval x (F j) = 0 := by
  let e := Fintype.equivFin ι
  obtain ⟨x, h1, h2, h3⟩ := exists_boolean_common_zero (p := p)
    (fun k : Fin (Fintype.card ι) => F (e.symm k)) (fun k => d (e.symm k))
    (fun k => hF0 _) (fun k => hd _) (by rwa [Equiv.sum_comp e.symm d])
  exact ⟨x, h1, h2, fun j => by simpa using h3 (e j)⟩

section Degree

variable (p q b : ℕ)

/-- Polynomials in `t_0, …, t_q` over `𝔽_p[y_1..y_b]` whose coefficient at `m` has total degree at
most `m 0` (the exponent of the distinguished variable `t_0 = z`). -/
def degLE : Subalgebra (ZMod p) (MvPolynomial (Fin (q + 1)) (MvPolynomial (Fin b) (ZMod p))) where
  carrier := {f | ∀ m, (f.coeff m).totalDegree ≤ m 0}
  mul_mem' := by
    intro f g hf hg m
    rw [coeff_mul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := Finset.mem_antidiagonal.mp hx
    calc _ ≤ x.1 0 + x.2 0 := add_le_add (hf _) (hg _)
      _ = m 0 := by rw [← this]; rfl
  add_mem' := by
    intro f g hf hg m
    change (f.coeff m + g.coeff m).totalDegree ≤ _
    exact (totalDegree_add _ _).trans (max_le (hf m) (hg m))
  algebraMap_mem' := by
    intro c m
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  one_mem' := by
    intro m
    rw [coeff_one]
    split_ifs <;> simp
  zero_mem' := by
    intro m
    simp

end Degree


section Generic

variable {q b n : ℕ}

/-- The substitution `r ↦ ∑_j v_j(r) t_j` giving the restriction of a polynomial to the span of
directions `v`. -/
noncomputable def restrSub {m : ℕ} (v : Fin m → Fin n → ZMod p) (r : Fin n) : MvPolynomial (Fin m) (ZMod p) :=
  ∑ j, C (v j r) * X j

/-- The substitution for the new step: previous directions `v` and `z · y` on the fresh block `e`,
with `z = t_0`. -/
noncomputable def genPoly (v : Fin q → Fin n → ZMod p) (e : Fin b → Fin n) (r : Fin n) :
    MvPolynomial (Fin (q + 1)) (MvPolynomial (Fin b) (ZMod p)) :=
  (∑ i : Fin q, C (C (v i r)) * X i.succ) + X 0 * C (∑ k : Fin b, if e k = r then X k else 0)

/-- Variables lie in `degLE`. -/
theorem X_mem_degLE (i : Fin (q + 1)) :
    (X i : MvPolynomial (Fin (q + 1)) (MvPolynomial (Fin b) (ZMod p))) ∈ degLE p q b := by
  intro m
  rw [coeff_X]
  split_ifs <;> simp

/-- The generators of the substitution lie in `degLE`. -/
theorem genPoly_mem [Fact p.Prime] (v : Fin q → Fin n → ZMod p) (e : Fin b → Fin n) (r : Fin n) :
    genPoly v e r ∈ degLE p q b := by
  refine (degLE p q b).add_mem ((degLE p q b).sum_mem fun i _ => ?_) ?_
  · have : (C (C (v i r)) : MvPolynomial (Fin (q + 1)) (MvPolynomial (Fin b) (ZMod p))) =
        algebraMap (ZMod p) _ (v i r) := by
      rw [MvPolynomial.algebraMap_apply]; rfl
    rw [this]
    exact (degLE p q b).mul_mem ((degLE p q b).algebraMap_mem _) (X_mem_degLE _)
  · intro m
    rw [coeff_X_mul']
    split_ifs with h
    · rw [coeff_C]
      split_ifs
      · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
        have : 0 ∈ m.support := h
        have h1 : 0 < m 0 := Finsupp.mem_support_iff.mp this |> Nat.pos_of_ne_zero
        split_ifs
        · exact (totalDegree_X _).le.trans h1
        · simp
      · simp
    · simp

/-- The substituted polynomial lies in `degLE`: its `z^j`-coefficients have degree `≤ j`. -/
theorem aeval_genPoly_mem [Fact p.Prime] (v : Fin q → Fin n → ZMod p) (e : Fin b → Fin n)
    (φ : MvPolynomial (Fin n) (ZMod p)) : aeval (genPoly v e) φ ∈ degLE p q b := by
  induction φ using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact (degLE p q b).algebraMap_mem _
  | add f g hf hg => rw [map_add]; exact (degLE p q b).add_mem hf hg
  | mul_X f i hf => rw [map_mul, aeval_X]; exact (degLE p q b).mul_mem hf (genPoly_mem _ _ _)


/-- Prepend a direction to a family of directions. -/
def consDir (u : Fin n → ZMod p) (v : Fin q → Fin n → ZMod p) : Fin (q + 1) → Fin n → ZMod p :=
  Fin.cons (α := fun _ => Fin n → ZMod p) u v

/-- The vector supported on the block `e` with block entries `x`. -/
def blockVec (e : Fin b → Fin n) (x : Fin b → ZMod p) (r : Fin n) : ZMod p :=
  ∑ k, if e k = r then x k else 0

/-- Specialising the block variables `y ↦ x` in a generator gives the restriction substitution. -/
theorem map_eval_genPoly (v : Fin q → Fin n → ZMod p) (e : Fin b → Fin n) (x : Fin b → ZMod p)
    (r : Fin n) :
    MvPolynomial.map (eval x) (genPoly v e r) = restrSub (consDir (blockVec e x) v) r := by
  simp [genPoly, restrSub, consDir, blockVec, Fin.sum_univ_succ, map_sum, apply_ite]
  ring

/-- Specialising `y ↦ x` commutes with the substitution. -/
theorem map_eval_aeval_genPoly (v : Fin q → Fin n → ZMod p) (e : Fin b → Fin n)
    (x : Fin b → ZMod p) (φ : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial.map (eval x) (aeval (genPoly v e) φ) =
      bind₁ (restrSub (consDir (blockVec e x) v)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, bind₁_X_right, map_eval_genPoly]

/-- Prepending the zero direction is renaming the variables. -/
theorem bind₁_restrSub_consDir_zero (v : Fin q → Fin n → ZMod p)
    (φ : MvPolynomial (Fin n) (ZMod p)) :
    bind₁ (restrSub (consDir 0 v)) φ = rename Fin.succ (bind₁ (restrSub v) φ) := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, bind₁_X_right, bind₁_X_right]
    congr 1
    simp [restrSub, consDir, Fin.sum_univ_succ, map_sum]


/-- Restriction of a homogeneous polynomial to a span is homogeneous of the same degree. -/
theorem isHomogeneous_bind₁_restrSub {m : ℕ} (v : Fin m → Fin n → ZMod p)
    {φ : MvPolynomial (Fin n) (ZMod p)} {d : ℕ} (hφ : φ.IsHomogeneous d) :
    (bind₁ (restrSub v) φ).IsHomogeneous d := by
  have h := hφ.aeval (restrSub v) (n := 1) fun r =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  rwa [one_mul] at h

/-- A block vector takes the block values on the block. -/
theorem blockVec_apply (e : Fin b → Fin n) (he : Function.Injective e) (y : Fin b → ZMod p)
    (k : Fin b) : blockVec e y (e k) = y k := by
  simp [blockVec, he.eq_iff]

/-- A block vector vanishes off the block. -/
theorem blockVec_of_notMem (e : Fin b → Fin n) (y : Fin b → ZMod p) (r : Fin n)
    (hr : r ∉ Set.range e) : blockVec e y r = 0 := by
  unfold blockVec
  refine Finset.sum_eq_zero fun k _ => ?_
  exact ite_eq_right_iff.mpr fun h => absurd ⟨k, h⟩ hr

/-- One step of the construction (the body of the proof of Lemma 4.4): given directions `v` whose
restriction kills every `H ℓ`, a fresh block `e` and enough room, find the next direction. -/
theorem exists_next_direction [Fact p.Prime] {R d : ℕ} (hd : 1 ≤ d)
    (H : Fin R → MvPolynomial (Fin n) (ZMod p)) (hH : ∀ ℓ, (H ℓ).IsHomogeneous d)
    (v : Fin q → Fin n → ZMod p) (hv : ∀ ℓ, bind₁ (restrSub v) (H ℓ) = 0)
    (e : Fin b → Fin n) (he : Function.Injective e)
    (hb : (p - 1) * (R * (q + d).choose (d - 1)) < b) :
    ∃ u : Fin n → ZMod p, (∀ r, u r = 0 ∨ u r = 1) ∧ u ≠ 0 ∧ (∀ r, r ∉ Set.range e → u r = 0) ∧
      ∀ ℓ, bind₁ (restrSub (consDir u v)) (H ℓ) = 0 := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let G : Fin R → MvPolynomial (Fin (q + 1)) (MvPolynomial (Fin b) (ZMod p)) :=
    fun ℓ => aeval (genPoly v e) (H ℓ)
  have hGmem : ∀ ℓ, G ℓ ∈ degLE p q b := fun ℓ => aeval_genPoly_mem v e _
  have hG0 : ∀ ℓ m, eval 0 ((G ℓ).coeff m) = 0 := by
    intro ℓ m
    have h1 : MvPolynomial.map (eval (0 : Fin b → ZMod p)) (G ℓ) = 0 := by
      show MvPolynomial.map (eval (0 : Fin b → ZMod p)) (aeval (genPoly v e) (H ℓ)) = 0
      rw [map_eval_aeval_genPoly]
      have : blockVec e (0 : Fin b → ZMod p) = 0 := by ext r; simp [blockVec]
      rw [this, bind₁_restrSub_consDir_zero, hv, map_zero]
    have := congrArg (fun f => f.coeff m) h1
    simpa [coeff_map] using this
  let F : Fin R × eqIndex q (d' + 1) → MvPolynomial (Fin b) (ZMod p) :=
    fun i => (G i.1).coeff (Finsupp.cons i.2.1.1 i.2.1.2)
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_boolean_common_zero_fintype F (fun i : Fin R × eqIndex q (d' + 1) => i.2.1.1)
    (fun i => hG0 _ _)
    (fun i => by simpa [Finsupp.cons_zero] using hGmem i.1 (Finsupp.cons i.2.1.1 i.2.1.2))
    (by
      have hsum : ∑ i : Fin R × eqIndex q (d' + 1), i.2.1.1 = R * (q + d' + 1).choose d' := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [Finset.sum_coe_sort (eqIndex q (d' + 1)) (fun x => x.1), sum_eqIndex_fst]
      rw [hsum]
      simp only [Nat.add_sub_cancel, ← add_assoc] at hb
      exact hb)
  refine ⟨blockVec e y, ?_, ?_, ?_, ?_⟩
  · intro r
    by_cases hr : r ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hr
      rw [blockVec_apply e he]
      exact hy1 k
    · left; exact blockVec_of_notMem e y r hr
  · intro h
    apply hy2
    ext k
    have := congrFun h (e k)
    rwa [blockVec_apply e he] at this
  · exact fun r hr => blockVec_of_notMem e y r hr
  · intro ℓ
    have hK : bind₁ (restrSub (consDir (blockVec e y) v)) (H ℓ) =
        MvPolynomial.map (eval y) (G ℓ) := (map_eval_aeval_genPoly v e y (H ℓ)).symm
    ext m
    by_cases hdm : m.degree = d' + 1
    swap
    · rw [(isHomogeneous_bind₁_restrSub _ (hH ℓ)).coeff_eq_zero hdm]
      rfl
    rw [hK, coeff_map]
    change _ = (0 : ZMod p)
    by_cases h0 : m 0 = 0
    · have hdeg : ((G ℓ).coeff m).totalDegree = 0 :=
        Nat.le_zero.mp ((hGmem ℓ m).trans h0.le)
      have hc := totalDegree_eq_zero_iff_eq_C.mp hdeg
      have := hG0 ℓ m
      rw [hc, eval_C] at this
      rw [hc, eval_C, this]
    · have hmem : (⟨m 0, Finsupp.tail m⟩ : Σ _ : ℕ, Fin q →₀ ℕ) ∈ eqIndex q (d' + 1) := by
        have hs : m 0 + ∑ i : Fin q, m i.succ = d' + 1 := by
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hdm
          exact hdm
        simp only [eqIndex, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_finsuppAntidiag,
          Finset.subset_univ, and_true]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have ht : ∑ i ∈ (Finset.univ : Finset (Fin q)), (Finsupp.tail m) i = ∑ i : Fin q, m i.succ :=
          Finset.sum_congr rfl fun i _ => Finsupp.tail_apply i m
        simp only [ht]
        omega
      have := hy3 (ℓ, ⟨_, hmem⟩)
      simpa [F, Finsupp.cons_tail] using this

end Generic


section Induction

variable {n : ℕ}

/-- The number of coordinates reserved after `q` steps:
`(p-1) R [C(q+d,d) - 1] + q`. -/
def reserved (p R d q : ℕ) : ℕ := (p - 1) * R * ((q + d).choose d - 1) + q

/-- Budget recursion: the fresh block at step `q` has `(p-1) R C(q+d, d-1) + 1` coordinates. -/
theorem reserved_succ (p R d q : ℕ) (hd : 1 ≤ d) :
    reserved p R d (q + 1) = reserved p R d q + ((p - 1) * (R * (q + d).choose (d - 1)) + 1) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, (q + (d' + 1)).choose (d' + 1) = c + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.choose_pos (by omega))).symm⟩
  have h1 : (q + 1 + (d' + 1)).choose (d' + 1) =
      (q + (d' + 1)).choose d' + (q + (d' + 1)).choose (d' + 1) := by
    rw [show q + 1 + (d' + 1) = (q + (d' + 1)) + 1 by omega, Nat.choose_succ_succ']
  unfold reserved
  rw [h1, hc]
  simp only [Nat.add_sub_cancel]
  generalize (q + (d' + 1)).choose d' = c2
  rw [show c2 + (c + 1) - 1 = c2 + c by omega]
  ring

/-- The inductive statement: after `q` steps, directions supported in the first `reserved q`
coordinates whose restrictions kill every `H ℓ`. -/
theorem exists_directions_aux [Fact p.Prime] {R d : ℕ} (hd : 1 ≤ d)
    (H : Fin R → MvPolynomial (Fin n) (ZMod p)) (hH : ∀ ℓ, (H ℓ).IsHomogeneous d) :
    ∀ q, reserved p R d q ≤ n → ∃ v : Fin q → Fin n → ZMod p, IsCombDirections v ∧
      (∀ j (r : Fin n), reserved p R d q ≤ r → v j r = 0) ∧
      ∀ ℓ, bind₁ (restrSub v) (H ℓ) = 0 := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩,
      fun j => j.elim0, fun ℓ => ?_⟩
    ext m
    have hm : m.degree ≠ d := by
      rw [Finsupp.degree_eq_sum]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      omega
    rw [(isHomogeneous_bind₁_restrSub _ (hH ℓ)).coeff_eq_zero hm]
    rfl
  | succ q ih =>
    intro hq
    have hsucc := reserved_succ p R d q hd
    obtain ⟨v, hv, hsupp, hres⟩ := ih (by omega)
    set b := (p - 1) * (R * (q + d).choose (d - 1)) + 1 with hb
    let e : Fin b → Fin n := fun k => ⟨reserved p R d q + k, by omega⟩
    have he : Function.Injective e := fun k k' h => by
      have := congrArg Fin.val h
      exact Fin.ext (by simpa [e] using this)
    obtain ⟨u, hu1, hu0, hu2, hu3⟩ := exists_next_direction hd H hH v hres e he (by omega)
    have hdisj : ∀ j i, u i = 0 ∨ v j i = 0 := by
      intro j i
      by_cases hi : i ∈ Set.range e
      · right
        obtain ⟨k, rfl⟩ := hi
        exact hsupp j _ (by simp [e])
      · left; exact hu2 i hi
    refine ⟨consDir u v, ⟨?_, ?_, ?_⟩, ?_, hu3⟩
    · intro j i
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hu1 i
      · exact hv.1 j i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hu0
      · exact hv.2.1 j
    · intro j j' hjj' i
      induction j using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => exact absurd rfl hjj'
        | succ j' => simpa [consDir] using hdisj j' i
      | succ j =>
        induction j' using Fin.cases with
        | zero => simpa [consDir] using (hdisj j i).symm
        | succ j' => simpa [consDir] using hv.2.2 j j' (fun h => hjj' (by rw [h])) i
    · intro j r hr
      induction j using Fin.cases with
      | zero =>
        refine hu2 r fun ⟨k, hk⟩ => ?_
        have h1 := congrArg Fin.val hk
        have h2 := k.2
        simp only [e] at h1
        omega
      | succ j => simpa [consDir] using hsupp j r (by omega)

end Induction

/-- Lemma 4.4 (`lem:top-degree-annihilation`): homogeneous degree-`d` polynomials
`H_1,…,H_R` in `n ≥ (p-1) R [C(h+d,d) - 1] + h` variables are simultaneously annihilated on the
span of `h` combinatorial directions: `H_ℓ(∑_j t_j v_j) = 0` as a formal polynomial in `t`. -/
theorem exists_comb_directions_annihilating {p : ℕ} [Fact p.Prime] {R d n h : ℕ}
    (_hR : 1 ≤ R) (hd : 1 ≤ d) (_hh : 1 ≤ h)
    (H : Fin R → MvPolynomial (Fin n) (ZMod p)) (hH : ∀ ℓ, (H ℓ).IsHomogeneous d)
    (hn : (p - 1) * R * ((h + d).choose d - 1) + h ≤ n) :
    ∃ v : Fin h → Fin n → ZMod p, RestrictedAP.IsCombDirections v ∧
      ∀ ℓ, MvPolynomial.bind₁ (fun i => ∑ j, MvPolynomial.C (v j i) * MvPolynomial.X j) (H ℓ) =
        0 := by
  obtain ⟨v, hv, -, hres⟩ := exists_directions_aux hd H hH h hn
  exact ⟨v, hv, hres⟩

end RestrictedAP
