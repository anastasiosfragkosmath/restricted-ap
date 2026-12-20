module

public import RestrictedKAP.PIT.InterpDefs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Data.Nat.Prime.Factorial
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Algebra.Order.Ring.Finset

/-!
# Step 2 of Proposition 5.1: jets through retained anchors (`InterpSteps.jet_existence`)

[PIT26, §5], `docs/pit26.txt` L1066-1131.  Everything in this file is proved (no `sorry`).

## What is proved

`jet_existence_of_idealCapture`: for `2 ≤ l ≤ d < p`, the conclusion of
`InterpSteps.jet_existence` follows from `IdealCaptureStmt p q` for `2 ≤ q ≤ l` (an `rfl`
`example` at the end of the file checks the conclusion against `InterpSteps.jet_existence`).
The chain of reductions is

* `jet_existence_of_chain` (**Step 2b**, L1121-1131): `ChainStmt p d l →` conclusion.  Polynomials
  on `V = ∏ Vᵢ` are `MvPolynomial (Fin n) (ZMod p)` in the coordinates of a basis `b`; the
  square-free jet `y = a + ∑ t_J v_J` is the point `jetPt u` of `MvPolynomial (Fin d) (ZMod p)`
  and `[t_J] Q(y)` is the coefficient `jc u J Q` at the square-free monomial `sq J` (no quotient
  by `t_j²` is needed: `coeff_sq_mul`).  `jc_formPoly` identifies the jet coefficients of the
  polynomial `formPoly` of an equation with the allocation sums of `JetEq`; `jc_update` is the
  first order expansion in `v_J`; `jc_eq_zero_of_mem_mul` is the vanishing of the discrepancy of
  a critical polynomial; `exists_jet_coeffs` is the inductive solution (linear sections
  `exists_section`, duality `mem_range_of_dual`, multilinearity `jc_isFormOn`).
* `chain_of_innerStep` (outer construction `S₀ ⊆ … ⊆ S_{d-1}` and inner descent `B_l, …, B_1`,
  pure bookkeeping): `(∀ q, 2 ≤ q ≤ l → InnerStep p q) → ChainStmt p d l`.
* `innerStep_of_capture` (L1108-1117: linear section of the multiplication map, retained values
  `d_j = D_j(a)`, `B_{q-1} = ⟨D_j⟩ + {R_Q}`, the elementary identity): `CaptureStmt p q →
  InnerStep p q`.
* `capture_of_idealCapture` (L1108-1110: diagonalization of the proper factors and division by
  `q!`, `multipliers_of_inIdeal`, using the polar form `polar`, `polar_diag`):
  `IdealCaptureStmt p q → CaptureStmt p q` for `1 ≤ q < p`.

## What remains

`∀ q, 2 ≤ q → q < p → RAssertion p q → IdealCaptureStmt p q` (L1073-1108): discard the anchors at
which some `Q ∈ B_q` with `μ_Q = Pr_a[dQ_a = 0] < ρ/(2 p^{dim B_q})` is critical; the inequality
`μ_Q^{2^{q-1}} ≤ bias (polar univ Q)` (iterated Cauchy-Schwarz) and Chen-Ye bound the partition
rank of `polar univ Q` for the remaining critical `Q`; apply `R_q` to the law of
`K_q(a) = {Q ∈ B_q : dQ_a = 0}` (`a` uniform on the retained anchors), with the linear map
`polarL univ` (`polar_isFormOn`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.InterpSteps.Jet

open RestrictedKAP.PIT RestrictedAPInverse MvPolynomial

/-! ## Square-free coefficients -/

section SqCoeff

variable {R : Type*} [CommRing R] {τ : Type*} [DecidableEq τ]

/-- The exponent vector of the square-free monomial `t_J`. -/
def sq (J : Finset τ) : τ →₀ ℕ := Finsupp.indicator J (fun _ _ => 1)

lemma sq_apply (J : Finset τ) (j : τ) : sq J j = if j ∈ J then 1 else 0 := by
  simp [sq, Finsupp.indicator_apply]

@[simp] lemma sq_empty : sq (∅ : Finset τ) = 0 := by
  ext j; simp [sq_apply]

lemma sq_injective : Function.Injective (sq : Finset τ → τ →₀ ℕ) := by
  intro J J' h
  ext j
  have := DFunLike.congr_fun h j
  simp only [sq_apply] at this
  by_cases h1 : j ∈ J <;> by_cases h2 : j ∈ J' <;> simp_all

lemma sq_add_sdiff {J' J : Finset τ} (h : J' ⊆ J) : sq J' + sq (J \ J') = sq J := by
  ext j
  simp only [Finsupp.add_apply, sq_apply, Finset.mem_sdiff]
  by_cases h1 : j ∈ J' <;> by_cases h2 : j ∈ J <;> simp_all
  exact absurd (h h1) h2

lemma eq_sq_of_add {J : Finset τ} {m n : τ →₀ ℕ} (h : m + n = sq J) :
    m.support ⊆ J ∧ m = sq m.support ∧ n = sq (J \ m.support) := by
  have hj : ∀ j, m j + n j = if j ∈ J then 1 else 0 := fun j => by
    rw [← Finsupp.add_apply, h, sq_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro j hjm
    by_contra hJ
    have := hj j
    simp only [hJ, ite_false] at this
    exact (Finsupp.mem_support_iff.mp hjm) (by omega)
  · ext j
    have := hj j
    rw [sq_apply]
    by_cases hm : j ∈ m.support
    · simp only [hm, ite_true]
      have h0 := Finsupp.mem_support_iff.mp hm
      split_ifs at this <;> omega
    · simp only [hm, ite_false]
      simpa using hm
  · ext j
    have := hj j
    have h0 : j ∈ m.support ↔ m j ≠ 0 := Finsupp.mem_support_iff
    simp only [sq_apply, Finset.mem_sdiff]
    by_cases hm : m j = 0 <;> by_cases hJ : j ∈ J <;> simp only [hJ, ite_true, ite_false] at this <;>
      simp [h0, hm, hJ] <;> omega

/-- The square-free coefficient of a product. -/
lemma coeff_sq_mul (J : Finset τ) (f g : MvPolynomial τ R) :
    (f * g).coeff (sq J) = ∑ J' ∈ J.powerset, f.coeff (sq J') * g.coeff (sq (J \ J')) := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_nbij' (fun mn => mn.1.support) (fun J' => (sq J', sq (J \ J'))) ?_ ?_ ?_ ?_ ?_
  · intro mn hmn
    exact Finset.mem_powerset.mpr (eq_sq_of_add (Finset.mem_antidiagonal.mp hmn)).1
  · intro J' hJ'
    exact Finset.mem_antidiagonal.mpr (sq_add_sdiff (Finset.mem_powerset.mp hJ'))
  · intro mn hmn
    obtain ⟨-, h2, h3⟩ := eq_sq_of_add (Finset.mem_antidiagonal.mp hmn)
    exact Prod.ext h2.symm h3.symm
  · intro J' hJ'
    ext j
    simp [sq_apply]
  · intro mn hmn
    obtain ⟨-, h2, h3⟩ := eq_sq_of_add (Finset.mem_antidiagonal.mp hmn)
    rw [← h2, ← h3]

end SqCoeff

/-! ## Forms: closure properties -/

section Forms

variable {p : ℕ} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]

lemma isFormOn_const (c : ZMod p) : IsFormOn p (∅ : Finset ι) (fun _ : (∀ i, G i) => c) :=
  ⟨fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩

lemma isFormOn_zero (I : Finset ι) : IsFormOn p I (fun _ : (∀ i, G i) => (0 : ZMod p)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

lemma isFormOn_add {I : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hg : IsFormOn p I g) : IsFormOn p I (fun x => f x + g x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h, hg.1 x y h],
    fun i hi x a b => by beta_reduce; rw [hf.2 i hi, hg.2 i hi]; ring⟩

lemma isFormOn_const_mul {I : Finset ι} {f : (∀ i, G i) → ZMod p} (c : ZMod p)
    (hf : IsFormOn p I f) : IsFormOn p I (fun x => c * f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by beta_reduce; rw [hf.2 i hi]; ring⟩

lemma isFormOn_neg {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) : IsFormOn p I (fun x => - f x) :=
  ⟨fun x y h => by beta_reduce; rw [hf.1 x y h], fun i hi x a b => by beta_reduce; rw [hf.2 i hi]; ring⟩

lemma isFormOn_sum {α : Type*} (s : Finset α) {I : Finset ι} {f : α → (∀ i, G i) → ZMod p}
    (hf : ∀ k ∈ s, IsFormOn p I (f k)) : IsFormOn p I (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFormOn_zero I
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact isFormOn_add (hf k (Finset.mem_insert_self k s))
      (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

lemma isFormOn_mul {A B : Finset ι} (hAB : Disjoint A B) {f g : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p A f) (hg : IsFormOn p B g) : IsFormOn p (A ∪ B) (fun x => f x * g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · beta_reduce
    rw [hf.1 x y fun i hi => h i (Finset.mem_union_left _ hi),
      hg.1 x y fun i hi => h i (Finset.mem_union_right _ hi)]
  · rcases Finset.mem_union.mp hi with hi | hi
    · have hB : i ∉ B := Finset.disjoint_left.mp hAB hi
      have e : ∀ c : G i, g (Function.update x i c) = g x := fun c =>
        hg.1 _ _ fun j hj => Function.update_of_ne (fun h : j = i => hB (by rw [← h]; exact hj)) _ _
      beta_reduce
      rw [hf.2 i hi, e, e, e]; ring
    · have hA : i ∉ A := Finset.disjoint_right.mp hAB hi
      have e : ∀ c : G i, f (Function.update x i c) = f x := fun c =>
        hf.1 _ _ fun j hj => Function.update_of_ne (fun h : j = i => hA (by rw [← h]; exact hj)) _ _
      beta_reduce
      rw [hg.2 i hi, e, e, e]; ring

lemma isFormOn_congr {I J : Finset ι} {f g : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f)
    (hIJ : I = J) (hfg : ∀ x, f x = g x) : IsFormOn p J g := by
  subst hIJ
  have : f = g := funext hfg
  rwa [← this]

end Forms

/-! ## Jets -/

section JetPt

variable {R : Type*} [CommRing R] {τ : Type*} [DecidableEq τ] [Fintype τ] {ν : Type*}

/-- The jet point with coefficient vectors `u J` (in coordinates): `y_μ = ∑_J t_J u_{J,μ}`. -/
def jetPt (u : Finset τ → ν → R) : ν → MvPolynomial τ R :=
  fun μ => ∑ J, MvPolynomial.monomial (sq J) (u J μ)

/-- The jet coefficient `[t_J] Q(y)`. -/
def jc (u : Finset τ → ν → R) (J : Finset τ) (Q : MvPolynomial ν R) : R :=
  (MvPolynomial.aeval (jetPt u) Q).coeff (sq J)

lemma coeff_jetPt (u : Finset τ → ν → R) (μ : ν) (J : Finset τ) :
    (jetPt u μ).coeff (sq J) = u J μ := by
  classical
  simp only [jetPt, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single J]
  · simp
  · intro J' _ hJ'
    simp [sq_injective.ne hJ']
  · simp

lemma jc_C (u : Finset τ → ν → R) (J : Finset τ) (c : R) :
    jc u J (MvPolynomial.C c) = if J = ∅ then c else 0 := by
  classical
  simp only [jc, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
  by_cases h : J = ∅
  · subst h; simp
  · have : (0 : τ →₀ ℕ) ≠ sq J := fun h0 => h (sq_injective (by rw [← h0, sq_empty]))
    simp [this, h]

lemma jc_X (u : Finset τ → ν → R) (J : Finset τ) (μ : ν) :
    jc u J (MvPolynomial.X μ) = u J μ := by
  simp [jc, coeff_jetPt]

lemma jc_add (u : Finset τ → ν → R) (J : Finset τ) (P Q : MvPolynomial ν R) :
    jc u J (P + Q) = jc u J P + jc u J Q := by
  simp [jc]

lemma jc_mul (u : Finset τ → ν → R) (J : Finset τ) (P Q : MvPolynomial ν R) :
    jc u J (P * Q) = ∑ J' ∈ J.powerset, jc u J' P * jc u (J \ J') Q := by
  simp only [jc, map_mul, coeff_sq_mul]

/-- `jc u J` as a linear map. -/
def jcL (u : Finset τ → ν → R) (J : Finset τ) : MvPolynomial ν R →ₗ[R] R :=
  (MvPolynomial.lcoeff R (sq J)).comp (MvPolynomial.aeval (jetPt u)).toLinearMap

lemma jcL_apply (u : Finset τ → ν → R) (J : Finset τ) (Q : MvPolynomial ν R) :
    jcL u J Q = jc u J Q := rfl

lemma constantCoeff_aeval {κ : Type*} (y : ν → MvPolynomial κ R)
    (Q : MvPolynomial ν R) :
    MvPolynomial.constantCoeff (MvPolynomial.aeval y Q) =
      MvPolynomial.eval (fun μ => MvPolynomial.constantCoeff (y μ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P μ hP => simp [hP]

lemma jc_empty (u : Finset τ → ν → R) (Q : MvPolynomial ν R) :
    jc u ∅ Q = MvPolynomial.eval (u ∅) Q := by
  have h := constantCoeff_aeval (jetPt u) Q
  rw [MvPolynomial.constantCoeff_eq] at h
  have e : (fun μ => MvPolynomial.constantCoeff (jetPt u μ)) = u ∅ := by
    funext μ
    rw [MvPolynomial.constantCoeff_eq, ← sq_empty, coeff_jetPt]
  rw [jc, sq_empty, h, e]

/-- Locality: `[t_J] Q(y)` only depends on the `v_{J'}`, `J' ⊆ J`. -/
lemma jc_congr {u u' : Finset τ → ν → R} (Q : MvPolynomial ν R) :
    ∀ J : Finset τ, (∀ J' ⊆ J, u J' = u' J') → jc u J Q = jc u' J Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => intro J _; simp [jc_C]
  | add P Q hP hQ => intro J h; rw [jc_add, jc_add, hP J h, hQ J h]
  | mul_X P μ hP =>
    intro J h
    rw [jc_mul, jc_mul]
    refine Finset.sum_congr rfl fun J' hJ' => ?_
    have hJ' := Finset.mem_powerset.mp hJ'
    rw [hP J' fun J'' h'' => h J'' (h''.trans hJ'), jc_X, jc_X, h _ Finset.sdiff_subset]

lemma coeff_add' {κ : Type*} (f g : MvPolynomial κ R) (m : κ →₀ ℕ) :
    (f + g).coeff m = f.coeff m + g.coeff m := by simp

/-- The differential of `Q` at `a` in the direction `w` (in coordinates). -/
def dirD [Fintype ν] (a w : ν → R) (Q : MvPolynomial ν R) : R :=
  ∑ μ, w μ * MvPolynomial.eval a (MvPolynomial.pderiv μ Q)

lemma sum_pderiv_mul_X {A : Type*} [CommRing A] [Algebra R A] [Fintype ν] [DecidableEq ν]
    (y z : ν → A) (P : MvPolynomial ν R) (μ0 : ν) :
    ∑ μ, z μ * MvPolynomial.aeval y (MvPolynomial.pderiv μ (P * MvPolynomial.X μ0)) =
      (∑ μ, z μ * MvPolynomial.aeval y (MvPolynomial.pderiv μ P)) * y μ0 +
        MvPolynomial.aeval y P * z μ0 := by
  have h : ∀ μ, MvPolynomial.aeval y (MvPolynomial.pderiv μ (P * MvPolynomial.X μ0)) =
      MvPolynomial.aeval y (MvPolynomial.pderiv μ P) * y μ0 +
        MvPolynomial.aeval y P * (if μ = μ0 then 1 else 0) := by
    intro μ
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases hμ : μ = μ0
    · subst hμ; simp
    · simp [hμ, Ne.symm hμ]
  simp_rw [h, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun μ _ => by ring
  · simp [mul_comm]

/-- First order Taylor expansion with remainder. -/
lemma aeval_add_mul {A : Type*} [CommRing A] [Algebra R A] [Fintype ν]
    (y z : ν → A) (ε : A) (Q : MvPolynomial ν R) :
    ∃ G : A, MvPolynomial.aeval (fun μ => y μ + ε * z μ) Q =
      MvPolynomial.aeval y Q +
        ε * (∑ μ, z μ * MvPolynomial.aeval y (MvPolynomial.pderiv μ Q)) + ε ^ 2 * G := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨G1, h1⟩ := hP
    obtain ⟨G2, h2⟩ := hQ
    refine ⟨G1 + G2, ?_⟩
    rw [map_add, h1, h2]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X P μ0 hP =>
    obtain ⟨G, h⟩ := hP
    refine ⟨G * (y μ0 + ε * z μ0) +
      (∑ μ, z μ * MvPolynomial.aeval y (MvPolynomial.pderiv μ P)) * z μ0, ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, h, sum_pderiv_mul_X, map_mul, MvPolynomial.aeval_X]
    ring

/-- First order dependence of `[t_J] Q(y)` on `v_J`. -/
lemma jc_update [Fintype ν] (u : Finset τ → ν → R) (J : Finset τ) (hJ : J.Nonempty)
    (w : ν → R) (Q : MvPolynomial ν R) :
    jc (Function.update u J (u J + w)) J Q = jc u J Q + dirD (u ∅) w Q := by
  classical
  have hpt : jetPt (Function.update u J (u J + w)) =
      fun μ => jetPt u μ + MvPolynomial.monomial (sq J) (1 : R) * MvPolynomial.C (w μ) := by
    funext μ
    have h1 : ∀ J', MvPolynomial.monomial (sq J') (Function.update u J (u J + w) J' μ) =
        MvPolynomial.monomial (sq J') (u J' μ) +
          (if J' = J then MvPolynomial.monomial (sq J) (w μ) else 0) := by
      intro J'
      by_cases h : J' = J
      · subst h; simp
      · simp [h]
    simp only [jetPt, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  obtain ⟨G, hG⟩ := aeval_add_mul (jetPt u) (fun μ => MvPolynomial.C (w μ))
    (MvPolynomial.monomial (sq J) (1 : R)) Q
  have hne : ¬ (2 • sq J ≤ sq J) := by
    obtain ⟨j, hj⟩ := hJ
    intro hle
    have := hle j
    simp [sq_apply, hj] at this
  rw [jc, hpt, hG, coeff_add', coeff_add', MvPolynomial.monomial_pow,
    MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul', ite_eq_right hne, ite_eq_left le_rfl,
    add_zero, one_mul, tsub_self]
  congr 1
  rw [← MvPolynomial.constantCoeff_eq, map_sum, dirD]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_eq, ← sq_empty]
  congr 1
  exact jc_empty u _

end JetPt

/-- `[t_J] Q(y)` is a form on `J` in the raw variables if every `v_{J'}`, `J' ⊆ J`, is a form
on `J'`. -/
lemma jc_isFormOn {p : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] {ν : Type*} (u : (∀ i, G i) → Finset ι → ν → ZMod p)
    (Q : MvPolynomial ν (ZMod p)) :
    ∀ J : Finset ι, (∀ J' ⊆ J, ∀ μ, IsFormOn p J' (fun x => u x J' μ)) →
      IsFormOn p J (fun x => jc (u x) J Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    intro J _
    simp only [jc_C]
    by_cases h : J = ∅
    · subst h; simpa using isFormOn_const (ι := ι) (G := G) a
    · simpa [h] using isFormOn_zero (p := p) (G := G) J
  | add P Q hP hQ =>
    intro J h
    simp only [jc_add]
    exact isFormOn_add (hP J h) (hQ J h)
  | mul_X P μ hP =>
    intro J h
    simp only [jc_mul, jc_X]
    refine isFormOn_sum _ fun J' hJ' => ?_
    have hJ' := Finset.mem_powerset.mp hJ'
    refine isFormOn_congr (isFormOn_mul (Finset.disjoint_sdiff)
      (hP J' fun J'' h'' => h J'' (h''.trans hJ')) (h (J \ J') Finset.sdiff_subset μ))
      (Finset.union_sdiff_of_subset hJ') fun x => rfl


/-! ## The polynomial of a multilinear equation -/

section Bridge

lemma sum_sq_eq_iff {τ α : Type*} [DecidableEq τ] [Fintype α] [DecidableEq α]
    (γ : α → Finset τ) (J : Finset τ) :
    ∑ i, sq (γ i) = sq J ↔
      (∀ i i', i ≠ i' → Disjoint (γ i) (γ i')) ∧ Finset.univ.biUnion γ = J := by
  have key : ∀ j, (∑ i, sq (γ i)) j = (Finset.univ.filter fun i => j ∈ γ i).card := by
    intro j
    simp [Finsupp.finsetSum_apply, sq_apply]
  constructor
  · intro h
    have key2 : ∀ j, (Finset.univ.filter fun i => j ∈ γ i).card = if j ∈ J then 1 else 0 :=
      fun j => by rw [← key, h, sq_apply]
    refine ⟨fun i i' hne => Finset.disjoint_left.mpr fun j hj hj' => ?_, ?_⟩
    · have h1 : 1 < (Finset.univ.filter fun i => j ∈ γ i).card :=
        Finset.one_lt_card.mpr ⟨i, by simp [hj], i', by simp [hj'], hne⟩
      have := key2 j
      split_ifs at this <;> omega
    · ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        by_contra hJ
        have h2 := key2 j
        simp only [hJ, ite_false, Finset.card_eq_zero] at h2
        have : i ∈ Finset.univ.filter fun i => j ∈ γ i := by simp [hi]
        rw [h2] at this
        exact absurd this (Finset.notMem_empty i)
      · intro hJ
        have h2 := key2 j
        simp only [hJ, ite_true] at h2
        have hpos : 0 < (Finset.univ.filter fun i => j ∈ γ i).card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hd, hU⟩
    ext j
    rw [key, sq_apply]
    by_cases hJ : j ∈ J
    · simp only [hJ, ite_true]
      have hJ' := hJ
      rw [← hU] at hJ'
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hJ'
      rw [Finset.card_eq_one]
      refine ⟨i, ?_⟩
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi'
        by_contra hne
        exact Finset.disjoint_left.mp (hd i' i hne) hi' hi
      · rintro rfl; exact hi
    · simp only [hJ, ite_false, Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hJ (hU ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod p) (V i)] {ν : Type*} [Fintype ν]

/-- The polynomial (in the coordinates of the basis `b` of `V = ∏ Vᵢ`) of a form on `I`. -/
def formPoly (b : Module.Basis ν (ZMod p) (∀ i, V i)) {I : Finset (Fin d)}
    {E : (∀ i, V i) → ZMod p} (hE : IsFormOn p I E) : MvPolynomial ν (ZMod p) :=
  ∑ e : I → ν, MvPolynomial.C (hE.toMultilinearMap fun i => b (e i) i) *
    ∏ i : I, MvPolynomial.X (e i)

lemma form_expand (b : Module.Basis ν (ZMod p) (∀ i, V i)) {I : Finset (Fin d)}
    {E : (∀ i, V i) → ZMod p} (hE : IsFormOn p I E) (w : I → ∀ i, V i) :
    hE.toMultilinearMap (fun i => w i i) =
      ∑ e : I → ν, (∏ i, b.repr (w i) (e i)) * hE.toMultilinearMap (fun i => b (e i) i) := by
  classical
  have h : (fun i : I => w i i) = fun i : I => ∑ μ, b.repr (w i) μ • (b μ) i := by
    funext i
    conv_lhs => rw [← b.sum_repr (w i)]
    simp [Finset.sum_apply]
  rw [h, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MultilinearMap.map_smul_univ]
  simp

/-- **The jet coefficients of an equation are the allocation sums of `JetEq`.** -/
lemma jc_formPoly (b : Module.Basis ν (ZMod p) (∀ i, V i)) {I : Finset (Fin d)}
    {E : (∀ i, V i) → ZMod p} (hE : IsFormOn p I E) (v : Finset (Fin d) → ∀ i, V i)
    (J : Finset (Fin d)) :
    jc (fun J' => ⇑(b.repr (v J'))) J (formPoly b hE) =
      ∑ β ∈ Alloc d I J, E (fun i => v (β i) i) := by
  classical
  set u : Finset (Fin d) → ν → ZMod p := fun J' => ⇑(b.repr (v J')) with hu
  -- step A
  have hA : jc u J (formPoly b hE) = ∑ e : I → ν, ∑ γ : I → Finset (Fin d),
      if ∑ i, sq (γ i) = sq J then
        (∏ i, u (γ i) (e i)) * hE.toMultilinearMap (fun i => b (e i) i) else 0 := by
    unfold jc formPoly
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
      map_prod]
    simp only [MvPolynomial.aeval_X, jetPt]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, MvPolynomial.coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← MvPolynomial.monomial_sum_prod, MvPolynomial.coeff_monomial]
    split_ifs <;> ring
  rw [hA, Finset.sum_comm]
  have hB : ∀ γ : I → Finset (Fin d), (∑ e : I → ν,
      if ∑ i, sq (γ i) = sq J then
        (∏ i, u (γ i) (e i)) * hE.toMultilinearMap (fun i => b (e i) i) else 0) =
      if ∑ i, sq (γ i) = sq J then hE.toMultilinearMap (fun i => v (γ i) i) else 0 := by
    intro γ
    split_ifs
    · rw [form_expand b hE (fun i => v (γ i))]
    · simp
  simp only [hB]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun β => fun i : I => β i)
    (fun γ => fun i => if h : i ∈ I then γ ⟨i, h⟩ else ∅) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    obtain ⟨h0, hd, hU⟩ := (Finset.mem_filter.mp hβ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sum_sq_eq_iff _ _).mpr ⟨?_, ?_⟩⟩
    · intro i i' hne
      exact hd i i' fun h => hne (Subtype.ext h)
    · rw [← hU]
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        by_cases hI : i ∈ I
        · exact ⟨⟨i, hI⟩, hi⟩
        · rw [h0 i hI] at hi; exact absurd hi (Finset.notMem_empty j)
  · intro γ hγ
    obtain ⟨hd, hU⟩ := (sum_sq_eq_iff _ _).mp (Finset.mem_filter.mp hγ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro i hi; simp [hi]
    · intro i i' hne
      by_cases hi : i ∈ I
      · by_cases hi' : i' ∈ I
        · simp only [hi, hi', dite_true]
          exact hd _ _ fun h => hne (congrArg Subtype.val h)
        · simp [hi']
      · simp [hi]
    · rw [← hU]
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hI : i ∈ I
        · simp only [hI, dite_true] at hi; exact ⟨_, hi⟩
        · simp [hI] at hi
      · rintro ⟨i, hi⟩
        exact ⟨i.1, by simpa [i.2] using hi⟩
  · intro β hβ
    obtain ⟨h0, -, -⟩ := (Finset.mem_filter.mp hβ).2
    funext i
    by_cases hI : i ∈ I
    · simp [hI]
    · simp [hI, h0 i hI]
  · intro γ _
    funext i
    simp
  · intro β _
    rw [← hE.toMultilinearMap_restrict]
    rfl

end Bridge

/-! ## Linear algebra: sections and duality -/

section LinAlg

variable {K : Type*} [Field K] {W X : Type*} [AddCommGroup W] [Module K W] [AddCommGroup X]
  [Module K X]

/-- A linear section of `δ` on its range with values in the span of a list that spans a
complement of `ker δ`. -/
lemma exists_section {M : ℕ} (δ : W →ₗ[K] X) (lam : Fin M → W)
    (h : Submodule.span K (Set.range lam) ⊔ LinearMap.ker δ = ⊤) :
    ∃ τ : X →ₗ[K] (Fin M → K), ∀ w ∈ LinearMap.range δ, δ (∑ s, τ w s • lam s) = w := by
  set Λ : (Fin M → K) →ₗ[K] X := δ ∘ₗ Fintype.linearCombination K lam with hΛ
  have hr : LinearMap.range δ ≤ LinearMap.range Λ := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Submodule.span K (Set.range lam) ⊔ LinearMap.ker δ := h ▸ Submodule.mem_top
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    rw [← Fintype.range_linearCombination] at hl
    obtain ⟨c, rfl⟩ := hl
    exact ⟨c, by simp [hΛ, LinearMap.mem_ker.mp hk]⟩
  obtain ⟨g₀, hg₀⟩ := Λ.rangeRestrict.exists_rightInverse_of_surjective Λ.range_rangeRestrict
  obtain ⟨τ, hτ⟩ := LinearMap.exists_extend g₀
  refine ⟨τ, fun w hw => ?_⟩
  have hw' : w ∈ LinearMap.range Λ := hr hw
  have h1 : τ w = g₀ ⟨w, hw'⟩ := by rw [← hτ]; rfl
  have h2 : Λ (g₀ ⟨w, hw'⟩) = w := congrArg Subtype.val (LinearMap.congr_fun hg₀ ⟨w, hw'⟩)
  rw [h1]
  simpa [hΛ, Fintype.linearCombination_apply] using h2

lemma mem_range_of_dual {S' : Type*} [AddCommGroup S'] [Module K S'] [FiniteDimensional K S']
    (δ : W →ₗ[K] Module.Dual K S') (w : Module.Dual K S')
    (h : ∀ Q : S', (∀ v, δ v Q = 0) → w Q = 0) : w ∈ LinearMap.range δ := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := LinearMap.range δ),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  obtain ⟨Q, rfl⟩ := (Module.evalEquiv K S').surjective φ
  rw [Submodule.mem_dualAnnihilator] at hφ
  exact h Q fun v => hφ (δ v) ⟨v, rfl⟩

lemma finrank_quot_ker_le {S' : Type*} [AddCommGroup S'] [Module K S'] [FiniteDimensional K S']
    (δ : W →ₗ[K] Module.Dual K S') :
    Module.finrank K (W ⧸ LinearMap.ker δ) ≤ Module.finrank K S' :=
  (δ.quotKerEquivRange.finrank_eq).trans_le
    ((Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq)

end LinAlg

/-! ## Vanishing of jet coefficients of critical polynomials -/

section Critical

variable {R : Type*} [CommRing R] {τ : Type*} [DecidableEq τ] [Fintype τ] {ν : Type*}

lemma jc_sub (u : Finset τ → ν → R) (J : Finset τ) (P Q : MvPolynomial ν R) :
    jc u J (P - Q) = jc u J P - jc u J Q := map_sub (jcL u J) P Q

lemma jc_const (a : ν → R) (J : Finset τ) (hJ : J.Nonempty) (Q : MvPolynomial ν R) :
    jc (fun J' : Finset τ => if J' = ∅ then a else 0) J Q = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [jc_C, hJ.ne_empty]
  | add P Q hP hQ => rw [jc_add, hP, hQ, add_zero]
  | mul_X P μ hP =>
    rw [jc_mul]
    refine Finset.sum_eq_zero fun J' hJ' => ?_
    have hJ' := Finset.mem_powerset.mp hJ'
    rw [jc_X]
    by_cases h : J \ J' = ∅
    · have : J' = J := Finset.Subset.antisymm hJ' (Finset.sdiff_eq_empty_iff_subset.mp h)
      rw [this, hP, zero_mul]
    · simp [h]

/-- At order one the jet coefficient is the differential. -/
lemma jc_card_one [Fintype ν] (u : Finset τ → ν → R) (J : Finset τ) (hJ : J.card = 1)
    (Q : MvPolynomial ν R) : jc u J Q = dirD (u ∅) (u J) Q := by
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ
  set u₁ : Finset τ → ν → R := fun J' => if J' = ∅ then u ∅ else 0 with hu₁
  have hne : ({j} : Finset τ) ≠ ∅ := (Finset.singleton_nonempty j).ne_empty
  have h1 : jc u {j} Q = jc (Function.update u₁ {j} (u₁ {j} + u {j})) {j} Q := by
    refine jc_congr Q _ fun J' hJ' => ?_
    rcases Finset.subset_singleton_iff.mp hJ' with rfl | rfl
    · rw [Function.update_of_ne (Ne.symm hne)]; simp [hu₁]
    · simp [hu₁, hne]
  rw [h1, jc_update _ _ (Finset.singleton_nonempty j), jc_const _ _ (Finset.singleton_nonempty j)]
  simp [hu₁]

/-- If `[t_{J'}] D(y) = 0` for all `D ∈ T` and all nonempty `J' ⊊ J`, then `[t_J] P(y) = 0` for
all `P` in the product of the ideal generated by the `D - D(a)` and the ideal of `a`. -/
lemma jc_eq_zero_of_mem_mul (u : Finset τ → ν → R) (J : Finset τ)
    (T : Set (MvPolynomial ν R))
    (hT : ∀ D ∈ T, ∀ J' ⊂ J, J'.Nonempty → jc u J' D = 0) (P : MvPolynomial ν R)
    (hP : P ∈ Ideal.span ((fun D => D - MvPolynomial.C (MvPolynomial.eval (u ∅) D)) '' T) *
      RingHom.ker (MvPolynomial.eval (u ∅))) : jc u J P = 0 := by
  have step1 : ∀ f ∈ Ideal.span ((fun D => D - MvPolynomial.C (MvPolynomial.eval (u ∅) D)) '' T),
      ∀ J' ⊂ J, jc u J' f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨D, hD, rfl⟩ := hf
      intro J' hJ'
      rw [jc_sub, jc_C]
      by_cases h : J' = ∅
      · subst h; simp [jc_empty]
      · simp [h, hT D hD J' hJ' (Finset.ne_empty_iff_nonempty.mp h)]
    | zero => intro J' _; exact map_zero (jcL u J')
    | add f g _ _ hf hg => intro J' hJ'; rw [jc_add, hf J' hJ', hg J' hJ', add_zero]
    | smul h f _ hf =>
      intro J' hJ'
      rw [smul_eq_mul, jc_mul]
      refine Finset.sum_eq_zero fun J'' _ => ?_
      rw [hf _ (lt_of_le_of_lt Finset.sdiff_subset hJ'), mul_zero]
  refine Submodule.mul_induction_on hP (fun f hf g hg => ?_) (fun x y hx hy => ?_)
  · rw [jc_mul]
    refine Finset.sum_eq_zero fun J' hJ' => ?_
    have hJ' := Finset.mem_powerset.mp hJ'
    by_cases h : J' = J
    · subst h
      have : jc u ∅ g = 0 := by rw [jc_empty]; exact hg
      rw [Finset.sdiff_self, this, mul_zero]
    · rw [step1 f hf J' (lt_of_le_of_ne hJ' h), zero_mul]
  · rw [jc_add, hx, hy, add_zero]

end Critical

/-! ## From the polynomial chain to jets (Step 2b) -/

section Reduction

variable {p : ℕ} [Fact p.Prime] {ν : Type*} [Fintype ν]

/-- `dirD` as a bilinear map. -/
def dirL (a : ν → ZMod p) :
    (ν → ZMod p) →ₗ[ZMod p] MvPolynomial ν (ZMod p) →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (fun w Q => dirD a w Q)
    (fun w w' Q => by simp [dirD, add_mul, Finset.sum_add_distrib])
    (fun c w Q => by simp [dirD, Finset.mul_sum, mul_assoc])
    (fun w Q Q' => by simp [dirD, mul_add, Finset.sum_add_distrib])
    (fun c w Q => by simp [dirD, Finset.mul_sum, mul_left_comm])

lemma dirL_apply (a w : ν → ZMod p) (Q : MvPolynomial ν (ZMod p)) : dirL a w Q = dirD a w Q := rfl

/-- The differential at `a` of a space `S` of polynomials: `w ↦ (Q ↦ dQ_a(w))`. -/
def diffMap (S : Submodule (ZMod p) (MvPolynomial ν (ZMod p))) (a : ν → ZMod p) :
    (ν → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) S :=
  (LinearMap.lcomp (ZMod p) (ZMod p) S.subtype).comp (dirL a)

lemma diffMap_apply (S : Submodule (ZMod p) (MvPolynomial ν (ZMod p))) (a w : ν → ZMod p)
    (Q : S) : diffMap S a w Q = dirD a w (Q : MvPolynomial ν (ZMod p)) := rfl

/-- The ideal generated by the `D - D(a)`, `D ∈ S`. -/
def anchorIdeal (S : Submodule (ZMod p) (MvPolynomial ν (ZMod p))) (a : ν → ZMod p) :
    Ideal (MvPolynomial ν (ZMod p)) :=
  Ideal.span ((fun D => D - MvPolynomial.C (MvPolynomial.eval a D)) ''
    (S : Set (MvPolynomial ν (ZMod p))))

lemma crit_of_diffMap (S : Submodule (ZMod p) (MvPolynomial ν (ZMod p))) (a : ν → ZMod p)
    (Q : S) (h : ∀ w, diffMap S a w Q = 0) (μ : ν) :
    MvPolynomial.eval a (MvPolynomial.pderiv μ (Q : MvPolynomial ν (ZMod p))) = 0 := by
  classical
  have := h (Pi.single μ 1)
  simpa [diffMap_apply, dirD, Pi.single_apply] using this

variable {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]

/-- The coordinates of the jet vectors with correction coefficients `c`. -/
def uc (b : Module.Basis ν (ZMod p) (∀ i, V i)) (a : ∀ i, V i) {M : ℕ}
    (lam : Finset (Fin d) → Fin M → ∀ i, V i)
    (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p) (x : ∀ i, V i) :
    Finset (Fin d) → ν → ZMod p :=
  fun J => b.equivFun (jetVec a lam (fun J' s => c J' s x) J x)

variable (b : Module.Basis ν (ZMod p) (∀ i, V i)) (a : ∀ i, V i) {M : ℕ}
  (lam : Finset (Fin d) → Fin M → ∀ i, V i)

lemma uc_empty (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p) (x : ∀ i, V i) :
    uc b a lam c x ∅ = b.equivFun a := by
  simp [uc, jetVec]

lemma uc_congr {c c' : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p} {x : ∀ i, V i}
    {J : Finset (Fin d)} (h : ∀ s, c J s x = c' J s x) : uc b a lam c x J = uc b a lam c' x J := by
  unfold uc jetVec
  simp only [h]

lemma uc_add {c c0 : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p} {x : ∀ i, V i}
    {J : Finset (Fin d)} (hJ : J.Nonempty) (h0 : ∀ s, c0 J s x = 0) :
    uc b a lam c x J = uc b a lam c0 x J + b.equivFun (∑ s, c J s x • lam J s) := by
  unfold uc jetVec
  simp only [hJ.ne_empty, ite_false, h0, zero_smul, Finset.sum_const_zero, add_zero, map_add]

lemma isFormOn_single_lin (j : Fin d) (φ : (∀ i, V i) →ₗ[ZMod p] ZMod p) :
    IsFormOn p {j} (fun x => φ (Pi.single j (x j))) := by
  refine ⟨fun x y h => ?_, fun i hi x u v => ?_⟩
  · beta_reduce; rw [h j (Finset.mem_singleton_self j)]
  · obtain rfl := Finset.mem_singleton.mp hi
    simp [Pi.single_add]

lemma uc_isFormOn (c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p) (J : Finset (Fin d))
    (hc : J.Nonempty → ∀ s, IsFormOn p J (c J s)) (μ : ν) :
    IsFormOn p J (fun x => uc b a lam c x J μ) := by
  classical
  by_cases hJ : J = ∅
  · subst hJ
    have : (fun x => uc b a lam c x ∅ μ) = fun _ => b.equivFun a μ := by
      funext x; rw [uc_empty]
    rw [this]; exact isFormOn_const _
  · have hJ' := Finset.ne_empty_iff_nonempty.mp hJ
    have e : (fun x => uc b a lam c x J μ) = fun x =>
        (if J.card = 1 then b.equivFun (∑ j ∈ J, Pi.single j (x j)) μ else 0) +
          ∑ s, c J s x * b.equivFun (lam J s) μ := by
      funext x
      unfold uc jetVec
      simp only [hJ, ite_false, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      congr 1
      split_ifs <;> simp
    rw [e]
    refine isFormOn_add ?_ (isFormOn_sum _ fun s _ => ?_)
    · by_cases h1 : J.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
        simp only [Finset.card_singleton, ite_true, Finset.sum_singleton]
        exact isFormOn_single_lin j ((LinearMap.proj μ).comp b.equivFun.toLinearMap)
      · simp only [h1, ite_false]; exact isFormOn_zero J
    · exact isFormOn_congr (isFormOn_const_mul (b.equivFun (lam J s) μ) (hc hJ' s)) rfl
        fun x => mul_comm _ _

/-- **Inductive solution of the jet equations** (L1121-1131). -/
theorem exists_jet_coeffs (S : ℕ → Submodule (ZMod p) (MvPolynomial ν (ZMod p)))
    [∀ i, Module.Finite (ZMod p) (S i)] (hmono : Monotone S)
    (hcrit : ∀ i, i + 1 < d → ∀ Q ∈ S i,
      (∀ μ, MvPolynomial.eval (b.equivFun a) (MvPolynomial.pderiv μ Q) = 0) →
      Q - MvPolynomial.C (MvPolynomial.eval (b.equivFun a) Q) ∈
        anchorIdeal (S (i + 1)) (b.equivFun a) * RingHom.ker (MvPolynomial.eval (b.equivFun a)))
    (hspan : ∀ J : Finset (Fin d), J.Nonempty →
      Submodule.span (ZMod p) (Set.range (lam J)) ⊔
        LinearMap.ker ((diffMap (S (d - J.card)) (b.equivFun a)).comp
          b.equivFun.toLinearMap) = ⊤) (k : ℕ) :
    ∃ c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p,
      (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧
      ∀ J : Finset (Fin d), J.Nonempty → J.card ≤ k → ∀ Q ∈ S (d - J.card), ∀ x,
        jc (uc b a lam c x) J Q = 0 := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ _ _ => 0, fun J _ s => isFormOn_zero J, fun J hJ hk => ?_⟩
    exact absurd (Finset.card_pos.mpr hJ) (by omega)
  | succ k ih =>
    obtain ⟨c, hc, hk⟩ := ih
    let δ : ∀ J : Finset (Fin d),
        (∀ i, V i) →ₗ[ZMod p] Module.Dual (ZMod p) (S (d - J.card)) :=
      fun J => (diffMap (S (d - J.card)) (b.equivFun a)).comp b.equivFun.toLinearMap
    have hτ : ∀ J : Finset (Fin d),
        ∃ τ : Module.Dual (ZMod p) (S (d - J.card)) →ₗ[ZMod p] (Fin M → ZMod p),
          J.Nonempty → ∀ w ∈ LinearMap.range (δ J), δ J (∑ s, τ w s • lam J s) = w := by
      intro J
      by_cases hJ : J.Nonempty
      · obtain ⟨τ, h⟩ := exists_section (δ J) (lam J) (hspan J hJ)
        exact ⟨τ, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hJ⟩
    choose τ hτ using hτ
    let c0 : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p :=
      fun J s x => if J.card = k + 1 then 0 else c J s x
    let wJ : ∀ J : Finset (Fin d), (∀ i, V i) → Module.Dual (ZMod p) (S (d - J.card)) :=
      fun J x => (jcL (uc b a lam c0 x) J).comp (S (d - J.card)).subtype
    let c' : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p :=
      fun J s x => if J.card = k + 1 then -(τ J (wJ J x) s) else c J s x
    have hc0 : ∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c0 J s) := by
      intro J hJ s
      by_cases h : J.card = k + 1
      · have : c0 J s = fun _ => 0 := by funext x; simp [c0, h]
        rw [this]; exact isFormOn_zero J
      · have : c0 J s = c J s := by funext x; simp [c0, h]
        rw [this]; exact hc J hJ s
    have hF3 : ∀ (J : Finset (Fin d)) (Q : MvPolynomial ν (ZMod p)),
        IsFormOn p J (fun x => jc (uc b a lam c0 x) J Q) := fun J Q =>
      jc_isFormOn _ Q J fun J' _ μ => uc_isFormOn b a lam c0 J' (hc0 J') μ
    refine ⟨c', ?_, ?_⟩
    · intro J hJ s
      by_cases h : J.card = k + 1
      · obtain ⟨Q, hQ⟩ := (Module.evalEquiv (ZMod p) (S (d - J.card))).surjective
          ((LinearMap.proj s).comp (τ J))
        have : c' J s = fun x => - jc (uc b a lam c0 x) J (Q : MvPolynomial ν (ZMod p)) := by
          funext x
          have h1 := LinearMap.congr_fun hQ (wJ J x)
          have h2 : τ J (wJ J x) s = jc (uc b a lam c0 x) J (Q : MvPolynomial ν (ZMod p)) :=
            h1.symm
          simp only [c', h, ite_true, h2]
        rw [this]; exact isFormOn_neg (hF3 J Q)
      · have : c' J s = c J s := by funext x; simp [c', h]
        rw [this]; exact hc J hJ s
    · intro J hJ hcard Q hQ x
      by_cases h : J.card = k + 1
      · have hw : wJ J x ∈ LinearMap.range (δ J) := by
          apply mem_range_of_dual
          intro Q' hQ'
          have hcr : ∀ μ, MvPolynomial.eval (b.equivFun a)
              (MvPolynomial.pderiv μ (Q' : MvPolynomial ν (ZMod p))) = 0 :=
            crit_of_diffMap _ _ Q' fun w => by
              have h0 := hQ' (b.equivFun.symm w)
              have e : δ J (b.equivFun.symm w) = diffMap (S (d - J.card)) (b.equivFun a) w := by
                simp only [δ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                  LinearEquiv.apply_symm_apply]
              rw [e] at h0
              exact h0
          show jc (uc b a lam c0 x) J (Q' : MvPolynomial ν (ZMod p)) = 0
          by_cases h1 : J.card = 1
          · rw [jc_card_one _ _ h1, uc_empty]
            exact Finset.sum_eq_zero fun μ _ => by rw [hcr μ, mul_zero]
          · have hJd : J.card ≤ d := by simpa using J.card_le_univ
            have hJpos := Finset.card_pos.mpr hJ
            have hi : d - J.card + 1 < d := by omega
            have hmem := hcrit _ hi Q'.1 Q'.2 hcr
            have e : (Q' : MvPolynomial ν (ZMod p)) =
                (Q'.1 - MvPolynomial.C (MvPolynomial.eval (b.equivFun a) Q'.1)) +
                  MvPolynomial.C (MvPolynomial.eval (b.equivFun a) Q'.1) := by ring
            rw [e, jc_add, jc_C, ite_eq_right hJ.ne_empty, add_zero]
            refine jc_eq_zero_of_mem_mul _ J (S (d - J.card + 1) : Set _) ?_ _
              (by rw [uc_empty]; exact hmem)
            intro D hD J' hJ' hJ'ne
            have hlt : J'.card < J.card := Finset.card_lt_card hJ'
            have hcg : jc (uc b a lam c0 x) J' D = jc (uc b a lam c x) J' D := by
              refine jc_congr D J' fun J'' hJ'' => ?_
              have : J''.card ≤ J'.card := Finset.card_le_card hJ''
              exact uc_congr b a lam fun s => by
                have : J''.card ≠ k + 1 := by omega
                simp [c0, this]
            rw [hcg]
            exact hk J' hJ'ne (by omega) D (hmono (by omega) hD) x
        have hsplit : uc b a lam c' x J =
            uc b a lam c0 x J + b.equivFun (∑ s, c' J s x • lam J s) :=
          uc_add b a lam hJ fun s => by simp [c0, h]
        have h1 : jc (uc b a lam c' x) J Q = jc (Function.update (uc b a lam c0 x) J
            (uc b a lam c0 x J + b.equivFun (∑ s, c' J s x • lam J s))) J Q := by
          refine jc_congr Q J fun J' hJ' => ?_
          by_cases e : J' = J
          · subst e; rw [Function.update_self, hsplit]
          · rw [Function.update_of_ne e]
            have hlt : J'.card < J.card := Finset.card_lt_card (lt_of_le_of_ne hJ' e)
            exact uc_congr b a lam fun s => by
              have : J'.card ≠ k + 1 := by omega
              simp [c', c0, this]
        rw [h1, jc_update _ _ hJ, uc_empty]
        have h2 := hτ J hJ (wJ J x) hw
        have h3 : dirD (b.equivFun a) (b.equivFun (∑ s, τ J (wJ J x) s • lam J s)) Q =
            jc (uc b a lam c0 x) J Q := LinearMap.congr_fun h2 ⟨Q, hQ⟩
        have h4 : ∑ s, c' J s x • lam J s = -(∑ s, τ J (wJ J x) s • lam J s) := by
          simp [c', h]
        have h5 : dirD (b.equivFun a) (b.equivFun (-(∑ s, τ J (wJ J x) s • lam J s))) Q =
            - dirD (b.equivFun a) (b.equivFun (∑ s, τ J (wJ J x) s • lam J s)) Q := by
          rw [map_neg, ← dirL_apply, map_neg]; rfl
        rw [h4, h5, h3]; ring
      · have hle : J.card ≤ k := by omega
        have hcg : jc (uc b a lam c' x) J Q = jc (uc b a lam c x) J Q := by
          refine jc_congr Q J fun J' hJ' => ?_
          have : J'.card ≤ J.card := Finset.card_le_card hJ'
          exact uc_congr b a lam fun s => by
            have : J'.card ≠ k + 1 := by omega
            simp [c', this]
        rw [hcg]
        exact hk J hJ hle Q hQ x

end Reduction

/-! ## The interface between Step 2a and Step 2b -/

section Main

/-- **Step 2a (the chain `S₀ ⊆ S₁ ⊆ … ` and the retained anchors), polynomial-level
conclusion** (L1066-1121).  There is `CA = CA(p,d,l)` such that for every list `L` of at most
`r` forms on supports of size `≤ l` whose zero set has density `≥ p^{-r}`, there are coordinates
`b` on `V = ∏ Vᵢ`, a set `A` of anchors inside the zero set of density `≥ p^{-CA(1+r)}` and an
increasing chain `S 0 ⊆ S 1 ⊆ …` of spaces of polynomials on `V` of dimension `≤ CA(1+r)`,
`S 0` containing the equations, such that for `i + 1 < d`, every anchor `a ∈ A` and every
`Q ∈ S i` critical at `a` (`dQ_a = 0`), the polynomial `Q - Q(a)` lies in the product of the ideal
generated by the `D - D(a)`, `D ∈ S (i+1)`, and the maximal ideal of `a`. -/
def ChainStmt (p : ℕ) [Fact p.Prime] (d l : ℕ) : Prop :=
  ∃ CA : ℕ, ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    [∀ i, Fintype (V i)] (L : FormList p V) (r : ℕ), L.m ≤ r → (∀ k, (L.supp k).card ≤ l) →
    ((p : ℝ) ^ r)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) →
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (ZMod p) (∀ i, V i)) (A : Finset (∀ i, V i))
      (S : ℕ → Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p))),
      ((p : ℝ) ^ (CA * (1 + r)))⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
      A ⊆ zeroSet L ∧
      (∀ i, Module.Finite (ZMod p) (S i)) ∧
      (∀ i, Module.finrank (ZMod p) (S i) ≤ CA * (1 + r)) ∧
      Monotone S ∧
      (∀ k, formPoly b (L.isForm k) ∈ S 0) ∧
      ∀ i, i + 1 < d → ∀ a ∈ A, ∀ Q ∈ S i,
        (∀ μ, MvPolynomial.eval (b.equivFun a) (MvPolynomial.pderiv μ Q) = 0) →
        Q - MvPolynomial.C (MvPolynomial.eval (b.equivFun a) Q) ∈
          anchorIdeal (S (i + 1)) (b.equivFun a) *
            RingHom.ker (MvPolynomial.eval (b.equivFun a))

/-- **Step 2b: jets from the polynomial chain.**  The conclusion of `jet_existence` follows from
`ChainStmt`. -/
theorem jet_existence_of_chain (p : ℕ) [Fact p.Prime] (d l : ℕ) (h : ChainStmt p d l) :
    ∃ CA : ℕ, ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (L : FormList p V) (r : ℕ), L.m ≤ r → (∀ k, (L.supp k).card ≤ l) →
      ((p : ℝ) ^ r)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) →
      ∃ (A : Finset (∀ i, V i))
        (K : (∀ i, V i) → Finset (Fin d) → Submodule (ZMod p) (∀ i, V i)),
        ((p : ℝ) ^ (CA * (1 + r)))⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
        (∀ a ∈ A, ∀ J, Module.finrank (ZMod p) ((∀ i, V i) ⧸ K a J) ≤ CA * (1 + r)) ∧
        ∀ a ∈ A, ∀ (M : ℕ) (lam : Finset (Fin d) → Fin M → ∀ i, V i),
          (∀ J : Finset (Fin d), J.Nonempty →
            Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K a J = ⊤) →
          ∃ c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p,
            (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧ JetEq L a lam c := by
  classical
  obtain ⟨CA, hCA⟩ := h
  refine ⟨CA, ?_⟩
  intro V _ _ _ L r hm hl hdens
  obtain ⟨n, b, A, S, hA, hAz, hfin, hrank, hmono, hS0, hcrit⟩ := hCA V L r hm hl hdens
  have := hfin
  refine ⟨A, fun a J => LinearMap.ker ((diffMap (S (d - J.card)) (b.equivFun a)).comp
    b.equivFun.toLinearMap), hA, ?_, ?_⟩
  · intro a _ J
    exact (finrank_quot_ker_le _).trans (hrank _)
  · intro a ha M lam hspan
    obtain ⟨c, hc, hjc⟩ := exists_jet_coeffs b a lam S hmono
      (fun i hi Q hQ hcr => hcrit i hi a ha Q hQ hcr) hspan d
    refine ⟨c, hc, ?_⟩
    intro k J x
    by_cases hJ : J = ∅
    · subst hJ
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hβ' : ∀ i, β i = ∅ := by
        obtain ⟨-, -, hU⟩ := (Finset.mem_filter.mp hβ).2
        intro i
        refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
        have : j ∈ Finset.univ.biUnion β := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
        rw [hU] at this
        exact absurd this (Finset.notMem_empty _)
      have : (fun i => jetVec a lam (fun J' s => c J' s x) (β i) x i) = a := by
        funext i; rw [hβ' i]; simp [jetVec]
      rw [this]
      exact (Finset.mem_filter.mp (hAz ha)).2 k
    · have hJ' := Finset.ne_empty_iff_nonempty.mp hJ
      rw [← jc_formPoly b (L.isForm k) (fun J' => jetVec a lam (fun J'' s => c J'' s x) J' x) J]
      exact hjc J hJ' (by simpa using J.card_le_univ) _ (hmono (Nat.zero_le _) (hS0 k)) x

end Main

/-! ## Step 2a reduced to a single inner step -/

section Chain

variable {p : ℕ} [Fact p.Prime]

/-- `Q` is critical at `a`: `dQ_a = 0`. -/
def Crit {ν : Type*} (a : ν → ZMod p) (Q : MvPolynomial ν (ZMod p)) : Prop :=
  ∀ μ, MvPolynomial.eval a (MvPolynomial.pderiv μ Q) = 0

/-- **One step of the inner descent** (L1073-1117), in coordinates.  Given a space `B` of
polynomials of degree `≤ q` and dimension `≤ m` and a set `A` of anchors of density `≥ p^{-m}`,
there are a space `B'` of polynomials of degree `≤ q - 1` and dimension `≤ C(1+m)` and anchors
`A' ⊆ A` of density `≥ p^{-C(1+m)}` such that every `Q ∈ B` critical at `a ∈ A'` has a companion
`R ∈ B'` (the paper's `A_Q`), critical at `a`, with `Q - Q(a) - (R - R(a))` in the product of the
ideal generated by the `D - D(a)`, `D ∈ B'`, and the maximal ideal of `a`. -/
def InnerStep (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)))
    (A : Finset (Fin n → ZMod p)) (m : ℕ),
    (∀ Q ∈ B, Q.totalDegree ≤ q) → Module.Finite (ZMod p) B → Module.finrank (ZMod p) B ≤ m →
    ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n ≤ (A.card : ℝ) →
    ∃ (B' : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p))) (A' : Finset (Fin n → ZMod p)),
      A' ⊆ A ∧ (∀ Q ∈ B', Q.totalDegree ≤ q - 1) ∧ Module.Finite (ZMod p) B' ∧
      Module.finrank (ZMod p) B' ≤ C * (1 + m) ∧
      ((p : ℝ) ^ (C * (1 + m)))⁻¹ * (p : ℝ) ^ n ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ Q ∈ B, Crit a Q → ∃ R ∈ B', Crit a R ∧
        Q - MvPolynomial.C (MvPolynomial.eval a Q) - (R - MvPolynomial.C (MvPolynomial.eval a R)) ∈
          anchorIdeal B' a * RingHom.ker (MvPolynomial.eval a)

/-- The whole inner descent from degree `q` to degree `1`. -/
def DescStmt (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)))
    (A : Finset (Fin n → ZMod p)) (m : ℕ),
    (∀ Q ∈ B, Q.totalDegree ≤ q) → Module.Finite (ZMod p) B → Module.finrank (ZMod p) B ≤ m →
    ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n ≤ (A.card : ℝ) →
    ∃ (S' : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p))) (A' : Finset (Fin n → ZMod p)),
      B ≤ S' ∧ A' ⊆ A ∧ (∀ Q ∈ S', Q.totalDegree ≤ q) ∧ Module.Finite (ZMod p) S' ∧
      Module.finrank (ZMod p) S' ≤ C * (1 + m) ∧
      ((p : ℝ) ^ (C * (1 + m)))⁻¹ * (p : ℝ) ^ n ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ Q ∈ B, Crit a Q →
        Q - MvPolynomial.C (MvPolynomial.eval a Q) ∈
          anchorIdeal S' a * RingHom.ker (MvPolynomial.eval a)

lemma anchorIdeal_mono {ν : Type*} {S S' : Submodule (ZMod p) (MvPolynomial ν (ZMod p))}
    (h : S ≤ S') (a : ν → ZMod p) : anchorIdeal S a ≤ anchorIdeal S' a :=
  Ideal.span_mono (Set.image_mono h)

lemma dens_mono {x y : ℕ} (h : x ≤ y) {N : ℝ} (hN : 0 ≤ N) :
    ((p : ℝ) ^ y)⁻¹ * N ≤ ((p : ℝ) ^ x)⁻¹ * N := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ hp1 h)) hN

lemma deg_ge_two {ν : Type*} (m : ν →₀ ℕ) (μ : ν) (hm : m ≠ 0) :
    2 ≤ ∑ i ∈ (m + Finsupp.single μ 1).support, (m + Finsupp.single μ 1 : ν →₀ ℕ) i := by
  classical
  obtain ⟨μ', hμ'⟩ : ∃ μ', m μ' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm (Finsupp.ext hcon)
  by_cases e : μ' = μ
  · subst e
    have hmem : μ' ∈ (m + Finsupp.single μ' 1).support := by simp
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have hmem : ({μ', μ} : Finset ν) ⊆ (m + Finsupp.single μ 1).support := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [Finsupp.single_apply, hμ']
      · rw [Finset.mem_singleton.mp hi]; simp
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hmem)
    rw [Finset.sum_pair e]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega

/-- A critical polynomial of degree `≤ 1` is constant. -/
lemma crit_deg_one {ν : Type*} (a : ν → ZMod p) (Q : MvPolynomial ν (ZMod p))
    (hdeg : Q.totalDegree ≤ 1) (hcr : Crit a Q) :
    Q - MvPolynomial.C (MvPolynomial.eval a Q) = 0 := by
  classical
  have hbig : ∀ (m : ν →₀ ℕ) (μ : ν), m ≠ 0 → Q.coeff (m + Finsupp.single μ 1) = 0 :=
    fun m μ hm => MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (lt_of_le_of_lt hdeg (deg_ge_two m μ hm))
  have hlin : ∀ μ : ν, Q.coeff (Finsupp.single μ 1) = 0 := by
    intro μ
    have hc : MvPolynomial.pderiv μ Q =
        MvPolynomial.C ((MvPolynomial.pderiv μ Q).coeff 0) := by
      ext m
      rw [MvPolynomial.coeff_C]
      split_ifs with h0
      · rw [h0]
      · rw [MvPolynomial.coeff_pderiv, hbig m μ (Ne.symm h0), zero_mul]
    have h1 := hcr μ
    rw [hc, MvPolynomial.eval_C, MvPolynomial.coeff_pderiv] at h1
    simpa using h1
  have hQ : Q = MvPolynomial.C (Q.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with h0
    · rw [h0]
    · obtain ⟨μ, hμ⟩ : ∃ μ, m μ ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h0 (Finsupp.ext hcon).symm
      have hm : m = (m - Finsupp.single μ 1) + Finsupp.single μ 1 := by
        ext i
        by_cases hi : i = μ
        · subst hi; simp; omega
        · simp [Ne.symm hi]
      by_cases hz : m - Finsupp.single μ 1 = 0
      · rw [hm, hz, zero_add]; exact hlin μ
      · rw [hm]; exact hbig _ μ hz
  rw [hQ]
  simp

lemma desc_one : DescStmt p 1 := by
  refine ⟨1, ?_⟩
  intro n B A m hdeg hfin hrank hdens
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  refine ⟨B, A, le_rfl, subset_rfl, hdeg, hfin, by omega,
    le_trans (dens_mono (by omega) hpos) hdens, ?_⟩
  intro a _ Q hQ hcr
  rw [crit_deg_one a Q (hdeg Q hQ) hcr]
  exact Submodule.zero_mem _

lemma desc_succ (q : ℕ) (hI : InnerStep p (q + 1)) (hD : DescStmt p q) : DescStmt p (q + 1) := by
  obtain ⟨C1, h1⟩ := hI
  obtain ⟨C2, h2⟩ := hD
  refine ⟨1 + C2 * (1 + C1), ?_⟩
  intro n B A m hdeg hfin hrank hdens
  obtain ⟨B', A1, hA1, hdeg', hfin', hrank', hdens', hstep⟩ := h1 n B A m hdeg hfin hrank hdens
  obtain ⟨S'', A2, hBS, hA2, hdeg'', hfin'', hrank'', hdens'', hmem⟩ :=
    h2 n B' A1 (C1 * (1 + m)) hdeg' hfin' hrank' hdens'
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hexp : C2 * (1 + C1 * (1 + m)) ≤ (1 + C2 * (1 + C1)) * (1 + m) := by nlinarith
  refine ⟨B ⊔ S'', A2, le_sup_left, hA2.trans hA1, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hQ
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hdeg x hx) ((hdeg'' y hy).trans (Nat.le_succ q)))
  · have := hfin; have := hfin''; infer_instance
  · have := hfin; have := hfin''
    refine (Submodule.finrank_add_le_finrank_add_finrank B S'').trans ?_
    nlinarith
  · exact le_trans (dens_mono hexp hpos) hdens''
  · intro a ha Q hQ hcr
    obtain ⟨R, hR, hRc, hRm⟩ := hstep a (hA2 ha) Q hQ hcr
    have e : Q - MvPolynomial.C (MvPolynomial.eval a Q) =
        (Q - MvPolynomial.C (MvPolynomial.eval a Q) -
          (R - MvPolynomial.C (MvPolynomial.eval a R))) +
        (R - MvPolynomial.C (MvPolynomial.eval a R)) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mono_left (anchorIdeal_mono (hBS.trans le_sup_right) a) hRm)
      (Ideal.mul_mono_left (anchorIdeal_mono le_sup_right a) (hmem a ha R hR hRc))

lemma desc_all (l : ℕ) (h : ∀ q, 2 ≤ q → q ≤ l → InnerStep p q) :
    ∀ q, 1 ≤ q → q ≤ l → DescStmt p q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro _; exact desc_one
  | succ q hq ih =>
    intro hl
    exact desc_succ q (h (q + 1) (by omega) hl) (ih (by omega))

/-- The outer construction after `i` steps. -/
def OutStmt (p : ℕ) [Fact p.Prime] (d l i : ℕ) : Prop :=
  ∃ CA : ℕ, ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    [∀ i, Fintype (V i)] (L : FormList p V) (r : ℕ), L.m ≤ r → (∀ k, (L.supp k).card ≤ l) →
    ((p : ℝ) ^ r)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) →
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (ZMod p) (∀ i, V i)) (A : Finset (∀ i, V i))
      (S : ℕ → Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p))),
      ((p : ℝ) ^ (CA * (1 + r)))⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
      A ⊆ zeroSet L ∧
      (∀ j, Module.Finite (ZMod p) (S j)) ∧
      (∀ j, Module.finrank (ZMod p) (S j) ≤ CA * (1 + r)) ∧
      Monotone S ∧
      (∀ k, formPoly b (L.isForm k) ∈ S 0) ∧
      (∀ j, ∀ Q ∈ S j, Q.totalDegree ≤ l) ∧
      ∀ j, j < i → ∀ a ∈ A, ∀ Q ∈ S j, Crit (b.equivFun a) Q →
        Q - MvPolynomial.C (MvPolynomial.eval (b.equivFun a) Q) ∈
          anchorIdeal (S (j + 1)) (b.equivFun a) *
            RingHom.ker (MvPolynomial.eval (b.equivFun a))

lemma totalDegree_formPoly {d : ℕ} {V : Fin d → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) (∀ i, V i))
    {I : Finset (Fin d)} {E : (∀ i, V i) → ZMod p} (hE : IsFormOn p I E) :
    (formPoly b hE).totalDegree ≤ I.card := by
  unfold formPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_X (e i)).le).trans ?_
  simp

lemma card_eq_pow {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Fintype W] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod p) W) : (Fintype.card W : ℝ) = (p : ℝ) ^ n := by
  rw [Fintype.card_congr b.equivFun.toEquiv]
  simp [ZMod.card]

lemma out_zero (d l : ℕ) : OutStmt p d l 0 := by
  classical
  refine ⟨1, ?_⟩
  intro V _ _ _ L r hm hl hdens
  set b := Module.finBasis (ZMod p) (∀ i, V i) with hb
  have hN : (0 : ℝ) ≤ (Fintype.card (∀ i, V i) : ℝ) := by positivity
  refine ⟨_, b, zeroSet L,
    fun _ => Submodule.span (ZMod p) (Set.range fun k => formPoly b (L.isForm k)),
    le_trans (dens_mono (by omega) hN) hdens, subset_rfl,
    fun _ => Module.Finite.span_of_finite _ (Set.finite_range _), fun _ => ?_,
    fun _ _ _ => le_rfl, fun k => Submodule.subset_span ⟨k, rfl⟩, fun _ Q hQ => ?_,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · have h1 := finrank_range_le_card (R := ZMod p) fun k => formPoly b (L.isForm k)
    rw [Fintype.card_fin] at h1
    have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p)
        (Set.range fun k => formPoly b (L.isForm k))) ≤ L.m := h1
    exact le_trans h2 (by omega)
  · induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨k, rfl⟩ := hQ
      exact (totalDegree_formPoly b (L.isForm k)).trans (hl k)
    | zero => simp
    | add x y _ _ hx hy => exact (MvPolynomial.totalDegree_add _ _).trans (max_le hx hy)
    | smul c x _ hx => exact (MvPolynomial.totalDegree_smul_le c x).trans hx

lemma out_succ (d l i : ℕ) (hD : DescStmt p l) (hO : OutStmt p d l i) :
    OutStmt p d l (i + 1) := by
  classical
  obtain ⟨C2, h2⟩ := hD
  obtain ⟨C, hC⟩ := hO
  refine ⟨C + C2 * (1 + C), ?_⟩
  intro V _ _ _ L r hm hl hdens
  obtain ⟨n, b, A, S, hA, hAz, hfin, hrank, hmono, hS0, hdeg, hcrit⟩ := hC V L r hm hl hdens
  have hcard := card_eq_pow (p := p) b
  have hinj : Function.Injective b.equivFun := b.equivFun.injective
  have hdens1 : ((p : ℝ) ^ (C * (1 + r)))⁻¹ * (p : ℝ) ^ n ≤ ((A.image b.equivFun).card : ℝ) := by
    rw [Finset.card_image_of_injective _ hinj, ← hcard]; exact hA
  obtain ⟨S', A', hBS, hA', hdeg', hfin', hrank', hdens', hmem⟩ :=
    h2 n (S i) (A.image b.equivFun) (C * (1 + r)) (hdeg i) (hfin i) (hrank i) hdens1
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hexp : C2 * (1 + C * (1 + r)) ≤ (C + C2 * (1 + C)) * (1 + r) := by nlinarith
  have hAnew : ∀ a ∈ A'.image b.equivFun.symm, b.equivFun a ∈ A' ∧ a ∈ A := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    refine ⟨by rw [LinearEquiv.apply_symm_apply]; exact ha', ?_⟩
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp (hA' ha')
    rw [LinearEquiv.symm_apply_apply]; exact ha0
  obtain ⟨Snew, hSnew⟩ : ∃ Snew : ℕ → Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)),
      ∀ j, Snew j = if j ≤ i then S j else S' := ⟨_, fun _ => rfl⟩
  have e1 : ∀ j, j ≤ i → Snew j = S j := fun j hj => by rw [hSnew, ite_eq_left hj]
  have e2 : ∀ j, ¬ j ≤ i → Snew j = S' := fun j hj => by rw [hSnew, ite_eq_right hj]
  refine ⟨n, b, A'.image b.equivFun.symm, Snew, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ b.equivFun.symm.injective, hcard]
    exact le_trans (dens_mono hexp hpos) hdens'
  · intro a ha; exact hAz (hAnew a ha).2
  · intro j; by_cases hj : j ≤ i
    · rw [e1 j hj]; exact hfin j
    · rw [e2 j hj]; exact hfin'
  · intro j; by_cases hj : j ≤ i
    · rw [e1 j hj]
      exact (hrank j).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · rw [e2 j hj]; exact hrank'.trans hexp
  · intro j j' hjj'
    by_cases hj : j ≤ i <;> by_cases hj' : j' ≤ i
    · rw [e1 j hj, e1 j' hj']; exact hmono hjj'
    · rw [e1 j hj, e2 j' hj']; exact (hmono hj).trans hBS
    · omega
    · rw [e2 j hj, e2 j' hj']
  · intro k; rw [e1 0 (Nat.zero_le _)]; exact hS0 k
  · intro j Q hQ; by_cases hj : j ≤ i
    · rw [e1 j hj] at hQ; exact hdeg j Q hQ
    · rw [e2 j hj] at hQ; exact hdeg' Q hQ
  · intro j hj a ha Q hQ hcr
    have hji : j ≤ i := by omega
    rw [e1 j hji] at hQ
    by_cases hj' : j < i
    · rw [e1 (j + 1) hj']
      exact hcrit j hj' a (hAnew a ha).2 Q hQ hcr
    · have hje : j = i := by omega
      subst hje
      rw [e2 (j + 1) (by omega)]
      exact hmem _ (hAnew a ha).1 Q hQ hcr

/-- **Step 2a from the inner steps**: the chain statement follows from `InnerStep p q`,
`2 ≤ q ≤ l`. -/
theorem chain_of_innerStep (d l : ℕ) (hl : 1 ≤ l)
    (h : ∀ q, 2 ≤ q → q ≤ l → InnerStep p q) : ChainStmt p d l := by
  have hD : DescStmt p l := desc_all l h l hl le_rfl
  have hO : ∀ i, OutStmt p d l i := by
    intro i
    induction i with
    | zero => exact out_zero d l
    | succ i ih => exact out_succ d l i hD ih
  obtain ⟨C, hC⟩ := hO d
  refine ⟨C, ?_⟩
  intro V _ _ _ L r hm hl' hdens
  obtain ⟨n, b, A, S, hA, hAz, hfin, hrank, hmono, hS0, -, hcrit⟩ := hC V L r hm hl' hdens
  exact ⟨n, b, A, S, hA, hAz, hfin, hrank, hmono, hS0,
    fun i hi a ha Q hQ hcr => hcrit i (by omega) a ha Q hQ hcr⟩

end Chain

/-! ## The inner step from the capture of top-degree parts -/

section Capture

variable {p : ℕ} [Fact p.Prime]

/-- **Capture of the top-degree parts** (L1073-1108: Cauchy-Schwarz, Chen-Ye, `R_q`,
diagonalization, division by `q!`), in coordinates.  Given a space `B` of polynomials of degree
`≤ q` and dimension `≤ m` and anchors `A` of density `≥ p^{-m}`, there are at most `C(1+m)`
polynomials `D_j` of degree `≤ q - 1` and anchors `A' ⊆ A` of density `≥ p^{-C(1+m)}` such that
every `Q ∈ B` critical at some `a ∈ A'` is, up to degree `≤ q - 1`, a combination
`∑ D_j M_j` with multipliers `M_j` of degree `≤ q - 1`. -/
def CaptureStmt (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)))
    (A : Finset (Fin n → ZMod p)) (m : ℕ),
    (∀ Q ∈ B, Q.totalDegree ≤ q) → Module.Finite (ZMod p) B → Module.finrank (ZMod p) B ≤ m →
    ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n ≤ (A.card : ℝ) →
    ∃ (m' : ℕ) (D : Fin m' → MvPolynomial (Fin n) (ZMod p)) (A' : Finset (Fin n → ZMod p)),
      A' ⊆ A ∧ m' ≤ C * (1 + m) ∧ (∀ j, (D j).totalDegree ≤ q - 1) ∧
      ((p : ℝ) ^ (C * (1 + m)))⁻¹ * (p : ℝ) ^ n ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ Q ∈ B, Crit a Q → ∃ M : Fin m' → MvPolynomial (Fin n) (ZMod p),
        (∀ j, (M j).totalDegree ≤ q - 1) ∧ (Q - ∑ j, D j * M j).totalDegree ≤ q - 1

/-- The graph of admissible multipliers. -/
def multGraph {n : ℕ} (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p))) {m' : ℕ}
    (D : Fin m' → MvPolynomial (Fin n) (ZMod p)) (k : ℕ) :
    Submodule (ZMod p)
      (MvPolynomial (Fin n) (ZMod p) × (Fin m' → MvPolynomial (Fin n) (ZMod p))) where
  carrier := {x | x.1 ∈ B ∧ (∀ j, (x.2 j).totalDegree ≤ k) ∧
    (x.1 - ∑ j, D j * x.2 j).totalDegree ≤ k}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨B.add_mem hx1 hy1, fun j => (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hx2 j) (hy2 j)), ?_⟩
    have e : (x + y).1 - ∑ j, D j * (x + y).2 j =
        (x.1 - ∑ j, D j * x.2 j) + (y.1 - ∑ j, D j * y.2 j) := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [e]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hx3 hy3)
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨B.smul_mem c hx1, fun j => (MvPolynomial.totalDegree_smul_le c _).trans (hx2 j), ?_⟩
    have e : (c • x).1 - ∑ j, D j * (c • x).2 j = c • (x.1 - ∑ j, D j * x.2 j) := by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm, smul_sub,
        Finset.smul_sum]
    rw [e]
    exact (MvPolynomial.totalDegree_smul_le c _).trans hx3

lemma totalDegree_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) (ZMod p)) (k : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ k) :
    (∑ i ∈ s, f i).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le h)

lemma totalDegree_C_mul_le {n : ℕ} (c : ZMod p) (f : MvPolynomial (Fin n) (ZMod p)) :
    (MvPolynomial.C c * f).totalDegree ≤ f.totalDegree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- **The inner step from the capture statement** (L1108-1117: linear section of the
multiplication map, retaining the values `d_j = D_j(a)`, the spaces `B_{q-1}` and the elementary
identity). -/
theorem innerStep_of_capture (q : ℕ) (h : CaptureStmt p q) : InnerStep p q := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * C + 1, ?_⟩
  intro n B A m hdeg hfin hrank hdens
  obtain ⟨m', D, A', hA', hm', hdegD, hdens', hcap⟩ := hC n B A m hdeg hfin hrank hdens
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- the popular vector of values
  let val : (Fin n → ZMod p) → (Fin m' → ZMod p) := fun a j => MvPolynomial.eval a (D j)
  obtain ⟨dv, -, hdv⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m' → ZMod p))
    (fun dv => (A'.filter fun a => val a = dv).card) Finset.univ_nonempty
  set A3 := A'.filter fun a => val a = dv with hA3
  have hcardA3 : (A'.card : ℝ) ≤ (p : ℝ) ^ m' * (A3.card : ℝ) := by
    have h1 : A'.card = ∑ dv' : Fin m' → ZMod p, (A'.filter fun a => val a = dv').card :=
      Finset.card_eq_sum_card_fiberwise (f := val) (t := Finset.univ) fun a _ => Finset.mem_univ _
    have h2 : A'.card ≤ ∑ _dv' : Fin m' → ZMod p, A3.card := by
      rw [h1]; exact Finset.sum_le_sum fun dv' _ => hdv dv' (Finset.mem_univ _)
    have h3 : A'.card ≤ p ^ m' * A3.card := by
      simpa [ZMod.card] using h2
    exact_mod_cast h3
  -- the linear choice of multipliers
  set 𝒢 := multGraph B D (q - 1) with h𝒢
  let π : 𝒢 →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    (LinearMap.fst (ZMod p) _ _).comp 𝒢.subtype
  have hπB : LinearMap.range π ≤ B := by
    rintro _ ⟨x, rfl⟩
    exact x.2.1
  obtain ⟨g, hg⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  have hg1 : ∀ Q : LinearMap.range π, (g Q).1.1 = (Q : MvPolynomial (Fin n) (ZMod p)) :=
    fun Q => congrArg Subtype.val (LinearMap.congr_fun hg Q)
  let Rlin : LinearMap.range π →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    { toFun := fun Q => (Q : MvPolynomial (Fin n) (ZMod p)) -
        ∑ j, (D j - MvPolynomial.C (dv j)) * (g Q).1.2 j
      map_add' := fun x y => by
        simp only [map_add, Submodule.coe_add, Prod.snd_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        simp only [map_smul, Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply, mul_smul_comm,
          RingHom.id_apply, smul_sub, Finset.smul_sum] }
  have hRlin : ∀ Q : LinearMap.range π, Rlin Q = (Q : MvPolynomial (Fin n) (ZMod p)) -
      ∑ j, (D j - MvPolynomial.C (dv j)) * (g Q).1.2 j := fun _ => rfl
  have hfinB : Module.Finite (ZMod p) B := hfin
  have hfinK : Module.Finite (ZMod p) (LinearMap.range π) :=
    Submodule.finiteDimensional_of_le hπB
  set B' : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)) :=
    Submodule.span (ZMod p) (Set.range D) ⊔ LinearMap.range Rlin with hB'
  have hfin1 : Module.Finite (ZMod p) (Submodule.span (ZMod p) (Set.range D)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have hfin2 : Module.Finite (ZMod p) (LinearMap.range Rlin) := inferInstance
  have hDmem : ∀ j, D j ∈ B' := fun j =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
  have hRdeg : ∀ Q : LinearMap.range π, (Rlin Q).totalDegree ≤ q - 1 := by
    intro Q
    obtain ⟨-, h2, h3⟩ := (g Q).2
    have e : Rlin Q = ((g Q).1.1 - ∑ j, D j * (g Q).1.2 j) +
        ∑ j, MvPolynomial.C (dv j) * (g Q).1.2 j := by
      rw [hRlin, hg1]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h3
      (totalDegree_sum_le _ _ _ fun j _ => (totalDegree_C_mul_le _ _).trans (h2 j)))
  have hspandeg : ∀ x ∈ Submodule.span (ZMod p) (Set.range D), x.totalDegree ≤ q - 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem Q hQ => obtain ⟨j, rfl⟩ := hQ; exact hdegD j
    | zero => simp
    | add x y _ _ hx hy => exact (MvPolynomial.totalDegree_add _ _).trans (max_le hx hy)
    | smul c x _ hx => exact (MvPolynomial.totalDegree_smul_le c x).trans hx
  refine ⟨B', A3, (Finset.filter_subset _ _).trans hA', ?_, inferInstance, ?_, ?_, ?_⟩
  · -- degrees
    intro Q hQ
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hQ
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hspandeg x hx)
      (by obtain ⟨Q, rfl⟩ := hy; exact hRdeg Q))
  · -- dimension
    have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range D)) ≤ m' := by
      have := finrank_range_le_card (R := ZMod p) D
      rwa [Fintype.card_fin] at this
    have h2 : Module.finrank (ZMod p) (LinearMap.range Rlin) ≤ m :=
      (LinearMap.finrank_range_le Rlin).trans ((Submodule.finrank_mono hπB).trans hrank)
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    nlinarith
  · -- density
    have hpm : (0 : ℝ) < (p : ℝ) ^ m' := pow_pos hpR _
    have h1 : ((p : ℝ) ^ m')⁻¹ * (A'.card : ℝ) ≤ (A3.card : ℝ) := by
      rw [inv_mul_le_iff₀ hpm]; exact hcardA3
    have h2 : ((p : ℝ) ^ (m' + C * (1 + m)))⁻¹ * (p : ℝ) ^ n ≤ (A3.card : ℝ) := by
      refine le_trans ?_ h1
      rw [pow_add, mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdens' (inv_nonneg.mpr hpm.le)
    refine le_trans (dens_mono ?_ (by positivity)) h2
    nlinarith
  · -- the elementary identity
    intro a ha Q hQ hcr
    obtain ⟨haA', hval⟩ := Finset.mem_filter.mp ha
    have hd : ∀ j, MvPolynomial.eval a (D j) = dv j := fun j => congrFun hval j
    obtain ⟨M, hM1, hM2⟩ := hcap a haA' Q hQ hcr
    have hQK : Q ∈ LinearMap.range π := ⟨⟨(Q, M), hQ, hM1, hM2⟩, rfl⟩
    set Qs : LinearMap.range π := ⟨Q, hQK⟩ with hQs
    set M0 : Fin m' → MvPolynomial (Fin n) (ZMod p) := (g Qs).1.2 with hM0
    set R : MvPolynomial (Fin n) (ZMod p) :=
      Rlin Qs + ∑ j, MvPolynomial.C (MvPolynomial.eval a (M0 j)) * D j with hR
    have hRmem : R ∈ B' := by
      refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨Qs, rfl⟩)
        (Submodule.sum_mem _ fun j _ => ?_)
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hDmem j)
    have hRQ : Rlin Qs = Q - ∑ j, (D j - MvPolynomial.C (dv j)) * M0 j := hRlin Qs
    have hRa : MvPolynomial.eval a R =
        MvPolynomial.eval a Q + ∑ j, MvPolynomial.eval a (M0 j) * dv j := by
      rw [hR, hRQ]
      simp [hd]
    have hterm : ∑ j, (D j - MvPolynomial.C (MvPolynomial.eval a (D j))) *
          (M0 j - MvPolynomial.C (MvPolynomial.eval a (M0 j))) =
        ∑ j, (D j - MvPolynomial.C (dv j)) * M0 j -
          ∑ j, MvPolynomial.C (MvPolynomial.eval a (M0 j)) * D j +
          MvPolynomial.C (∑ j, MvPolynomial.eval a (M0 j) * dv j) := by
      simp only [map_sum, map_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd j]; ring
    have key : Q - MvPolynomial.C (MvPolynomial.eval a Q) -
        (R - MvPolynomial.C (MvPolynomial.eval a R)) =
        ∑ j, (D j - MvPolynomial.C (MvPolynomial.eval a (D j))) *
          (M0 j - MvPolynomial.C (MvPolynomial.eval a (M0 j))) := by
      rw [hterm, hRa, map_add, hR, hRQ]
      ring
    refine ⟨R, hRmem, ?_, ?_⟩
    · -- critical
      intro μ
      have eR : R = Q - (MvPolynomial.C (MvPolynomial.eval a Q) -
          MvPolynomial.C (MvPolynomial.eval a R)) -
          ∑ j, (D j - MvPolynomial.C (MvPolynomial.eval a (D j))) *
            (M0 j - MvPolynomial.C (MvPolynomial.eval a (M0 j))) := by
        rw [← key]; ring
      rw [eR]
      simp only [map_sub, map_sum, MvPolynomial.pderiv_C, Derivation.leibniz, smul_eq_mul,
        map_add, map_mul, MvPolynomial.eval_C, sub_self, zero_mul, add_zero,
        Finset.sum_const_zero, sub_zero]
      exact hcr μ
    · rw [key]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul
        (Ideal.subset_span ⟨D j, hDmem j, rfl⟩) ?_
      rw [RingHom.mem_ker]
      simp

end Capture

/-! ## The top polar form (towards `CaptureStmt`) -/

section Polar

variable {R : Type*} [CommRing R] {τ : Type*} [DecidableEq τ] [Fintype τ] {ν : Type*}

lemma sq_singleton (i : τ) : sq ({i} : Finset τ) = Finsupp.single i 1 := by
  ext j
  simp [sq_apply, Finsupp.single_apply, eq_comm]

lemma sum_powerset_card_one (J : Finset τ) (f g : Finset τ → R)
    (hg : ∀ K, K.card ≠ 1 → g K = 0) :
    ∑ J' ∈ J.powerset, f J' * g (J \ J') = ∑ i ∈ J, f (J.erase i) * g {i} := by
  have hinj : Set.InjOn (fun i => J.erase i) (J : Set τ) := by
    intro i hi i' hi' h
    by_contra hne
    have : i ∈ J.erase i' := Finset.mem_erase.mpr ⟨hne, hi⟩
    have h' : J.erase i = J.erase i' := h
    rw [← h'] at this
    exact Finset.notMem_erase i J this
  have himg : ∑ i ∈ J, f (J.erase i) * g {i} =
      ∑ J' ∈ J.image (fun i => J.erase i), f J' * g (J \ J') := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sdiff_erase_self hi]
  rw [himg]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro J' hJ'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hJ'
    exact Finset.mem_powerset.mpr (Finset.erase_subset _ _)
  · intro J' hJ' hnot
    have hJ' := Finset.mem_powerset.mp hJ'
    rw [hg, mul_zero]
    intro hc
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    apply hnot
    have hiJ : i ∈ J := (Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)).1
    refine Finset.mem_image.mpr ⟨i, hiJ, ?_⟩
    ext j
    have hj : j ∈ J \ J' ↔ j = i := by rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_erase, Finset.mem_sdiff] at hj ⊢
    constructor
    · rintro ⟨hne, hjJ⟩
      by_contra hjJ'
      exact hne (hj.mp ⟨hjJ, hjJ'⟩)
    · intro hjJ'
      exact ⟨fun hji => (hj.mpr hji).2 hjJ', hJ' hjJ'⟩

/-- The linear jet `y = ∑ᵢ tᵢ hᵢ`. -/
def linJet (h : τ → ν → R) : Finset τ → ν → R :=
  fun J => if J.card = 1 then ∑ i ∈ J, h i else 0

/-- The polar form of `Q` in the slots `K`: `[t_K] Q(∑ᵢ tᵢ hᵢ)`. -/
def polar (K : Finset τ) (Q : MvPolynomial ν R) (h : τ → ν → R) : R := jc (linJet h) K Q

lemma jetPt_linJet (h : τ → ν → R) (μ : ν) :
    jetPt (linJet h) μ = ∑ i, MvPolynomial.X i * MvPolynomial.C (h i μ) := by
  unfold jetPt
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map ⟨fun i => ({i} : Finset τ), Finset.singleton_injective⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.Embedding.coeFn_mk, linJet, Finset.card_singleton, ite_true,
      Finset.sum_singleton, sq_singleton]
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial]
  · intro J _ hJ
    have : J.card ≠ 1 := by
      intro hc
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      exact hJ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [linJet, this]

lemma coeff_sum_X (K : Finset τ) :
    (∑ i, (MvPolynomial.X i : MvPolynomial τ R)).coeff (sq K) = if K.card = 1 then 1 else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_X, ← sq_singleton]
  by_cases hK : K.card = 1
  · obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp hK
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hi
      have : sq ({i} : Finset τ) ≠ sq {i0} := fun h => hi (Finset.singleton_injective (sq_injective h))
      simp [this]
    · simp
  · rw [ite_eq_right hK]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : sq ({i} : Finset τ) ≠ sq K := fun h => hK (by rw [← sq_injective h]; simp)
    simp [this]

lemma coeff_sq_sum_pow (k : ℕ) : ∀ J : Finset τ,
    ((∑ i, (MvPolynomial.X i : MvPolynomial τ R)) ^ k).coeff (sq J) =
      if J.card = k then (k.factorial : R) else 0 := by
  induction k with
  | zero =>
    intro J
    rw [pow_zero, MvPolynomial.coeff_one]
    by_cases hJ : J = ∅
    · subst hJ; simp
    · have h1 : (0 : τ →₀ ℕ) ≠ sq J := fun h0 => hJ (sq_injective (by rw [← h0, sq_empty]))
      have h2 : J.card ≠ 0 := fun h => hJ (Finset.card_eq_zero.mp h)
      simp [h1, h2]
  | succ k ih =>
    intro J
    rw [pow_succ, coeff_sq_mul]
    refine (sum_powerset_card_one J
      (fun J' => ((∑ i, (MvPolynomial.X i : MvPolynomial τ R)) ^ k).coeff (sq J'))
      (fun K => (∑ i, (MvPolynomial.X i : MvPolynomial τ R)).coeff (sq K))
      (fun K hK => by rw [coeff_sum_X, ite_eq_right hK])).trans ?_
    simp only [ih, coeff_sum_X, Finset.card_singleton, ite_true, mul_one]
    by_cases hJ : J.card = k + 1
    · rw [ite_eq_left hJ]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (by rw [Finset.card_erase_of_mem hi, hJ]; rfl)]]
      rw [Finset.sum_const, hJ, Nat.factorial_succ]
      simp
    · rw [ite_eq_right hJ]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right]
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega

/-- **The diagonal of the polar form** is `q!` times the top homogeneous component. -/
lemma polar_diag [Fintype ν] (Q : MvPolynomial ν R) (v : ν → R) :
    polar Finset.univ Q (fun _ : τ => v) =
      ((Fintype.card τ).factorial : R) *
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent (Fintype.card τ) Q) := by
  classical
  have hy : jetPt (linJet fun _ : τ => v) =
      fun μ => (∑ i, (MvPolynomial.X i : MvPolynomial τ R)) * MvPolynomial.C (v μ) := by
    funext μ
    rw [jetPt_linJet, Finset.sum_mul]
  have hprod : ∀ d : ν →₀ ℕ,
      ∏ μ, ((∑ i, (MvPolynomial.X i : MvPolynomial τ R)) * MvPolynomial.C (v μ)) ^ d μ =
        MvPolynomial.C (∏ μ, v μ ^ d μ) *
          (∑ i, (MvPolynomial.X i : MvPolynomial τ R)) ^ (∑ μ, d μ) := by
    intro d
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod, map_pow]
    ring
  unfold polar jc
  rw [hy, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum]
  simp only [hprod, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
    MvPolynomial.coeff_C_mul, coeff_sq_sum_pow, Finset.card_univ]
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finsupp.degree_eq_sum, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  by_cases hd : ∑ μ, d μ = Fintype.card τ
  · simp [hd]; ring
  · simp [hd, Ne.symm hd]

end Polar

/-! ## From ideal membership of the polar form to multipliers -/

section Diagonal

variable {p : ℕ} [Fact p.Prime]

/-- The diagonal `v ↦ ψ(v, …, v)` of a form on `I` is a polynomial of degree `≤ |I|`. -/
lemma exists_diagPoly {q n : ℕ} (I : Finset (Fin q))
    (ψ : (Fin q → Fin n → ZMod p) → ZMod p) (hψ : IsFormOn p I ψ) :
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ I.card ∧
      ∀ v, MvPolynomial.eval v P = ψ (fun _ => v) := by
  classical
  refine ⟨∑ e : I → Fin n, MvPolynomial.C (hψ.toMultilinearMap fun i => Pi.single (e i) 1) *
    ∏ i : I, MvPolynomial.X (e i), ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_X (e i)).le).trans ?_
    simp
  · intro v
    rw [← hψ.toMultilinearMap_restrict]
    have hv : (I.restrict fun _ : Fin q => v) =
        fun _ : I => ∑ μ, v μ • (Pi.single μ (1 : ZMod p) : Fin n → ZMod p) := by
      funext i
      ext k
      simp [Finset.restrict, Finset.sum_apply, Pi.single_apply]
    rw [hv, MultilinearMap.map_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp [mul_comm]

lemma factorial_ne_zero_zmod {q : ℕ} (hq : q < p) : ((q.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial (Fact.out : p.Prime)]
  omega

lemma totalDegree_sub_homogeneousComponent {n q : ℕ} (hq : 1 ≤ q)
    (Q : MvPolynomial (Fin n) (ZMod p)) (hQ : Q.totalDegree ≤ q) :
    (Q - MvPolynomial.homogeneousComponent q Q).totalDegree ≤ q - 1 := by
  classical
  refine Finset.sup_le fun d hd => ?_
  have hc : (Q - MvPolynomial.homogeneousComponent q Q).coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  have e : (Q - MvPolynomial.homogeneousComponent q Q).coeff d =
      Q.coeff d - (MvPolynomial.homogeneousComponent q Q).coeff d := by simp
  rw [e, MvPolynomial.coeff_homogeneousComponent] at hc
  have hdq : d.degree ≠ q := by
    intro h; rw [ite_eq_left h, sub_self] at hc; exact hc rfl
  rw [ite_eq_right hdq, sub_zero] at hc
  have hle : d.degree ≤ q := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)).trans hQ
  have : d.degree ≤ q - 1 := by omega
  exact this

/-- **Diagonalization** (L1108-1110).  For a list `φ_j` of forms on proper nonempty subsets of
`[q]` there are polynomials `D_j` of degree `≤ q - 1` such that every `Q` of degree `≤ q` whose
polar form lies in the ideal of the list is `∑ D_j M_j` up to degree `≤ q - 1`, with multipliers
`M_j` of degree `≤ q - 1`.  (Division by `q!` uses `q < p`.) -/
theorem multipliers_of_inIdeal {q n : ℕ} (hq1 : 1 ≤ q) (hqp : q < p) {m' : ℕ}
    (J : Fin m' → Finset (Fin q)) (φ : Fin m' → (Fin q → Fin n → ZMod p) → ZMod p)
    (hφ : ∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ IsFormOn p (J j) (φ j)) :
    ∃ D : Fin m' → MvPolynomial (Fin n) (ZMod p), (∀ j, (D j).totalDegree ≤ q - 1) ∧
      ∀ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ q →
        InIdealOf p J φ (polar (Finset.univ : Finset (Fin q)) Q) →
        ∃ M : Fin m' → MvPolynomial (Fin n) (ZMod p),
          (∀ j, (M j).totalDegree ≤ q - 1) ∧ (Q - ∑ j, D j * M j).totalDegree ≤ q - 1 := by
  classical
  have hcard : ∀ j, (J j).card + (J j)ᶜ.card = q := fun j => by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hDex := fun j => exists_diagPoly (J j) (φ j) (hφ j).2.2
  choose D hDdeg hDev using hDex
  have hDq : ∀ j, (D j).totalDegree ≤ q - 1 := fun j => by
    have := Finset.card_pos.mpr (hφ j).2.1
    have := hDdeg j; have := hcard j; omega
  refine ⟨D, hDq, ?_⟩
  intro Q hQ ⟨ψ, hψ, hid⟩
  have hNex := fun j => exists_diagPoly (J j)ᶜ (ψ j) (hψ j)
  choose N hNdeg hNev using hNex
  have hf := factorial_ne_zero_zmod hqp
  set c : ZMod p := ((q.factorial : ℕ) : ZMod p)⁻¹ with hc
  refine ⟨fun j => MvPolynomial.C c * N j, fun j => ?_, ?_⟩
  · have := Finset.card_pos.mpr (hφ j).1
    have := hNdeg j; have := hcard j
    exact (totalDegree_C_mul_le _ _).trans (by omega)
  · -- the polynomial identity
    have hP : MvPolynomial.homogeneousComponent q Q - ∑ j, D j * (MvPolynomial.C c * N j) = 0 := by
      have hdegP : (MvPolynomial.homogeneousComponent q Q -
          ∑ j, D j * (MvPolynomial.C c * N j)).totalDegree ≤ q := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine Finset.sup_le fun d hd => ?_
          have hc0 := MvPolynomial.mem_support_iff.mp hd
          rw [MvPolynomial.coeff_homogeneousComponent] at hc0
          by_cases hdq : d.degree = q
          · exact hdq.le
          · rw [ite_eq_right hdq] at hc0; exact absurd rfl hc0
        · refine totalDegree_sum_le _ _ _ fun j _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have := hDdeg j; have := hNdeg j; have := hcard j
          have := totalDegree_C_mul_le c (N j)
          omega
      refine MvPolynomial.eq_zero_of_eval_eq_zero (σ := Fin n) (K := ZMod p) _ ?_ ?_
      swap
      · rw [MvPolynomial.mem_restrictDegree]
        intro d hd i
        rw [ZMod.card]
        have h1 : d.degree ≤ q := (MvPolynomial.le_totalDegree hd).trans hdegP
        have h2 : d i ≤ d.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro v
        have h1 := polar_diag (τ := Fin q) Q v
        rw [hid, Fintype.card_fin] at h1
        simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_C, hDev, hNev]
        have h2 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent q Q) =
            c * ∑ j, φ j (fun _ => v) * ψ j (fun _ => v) := by
          rw [h1, hc, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
        rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun j _ => by ring
    have e : Q - ∑ j, D j * (MvPolynomial.C c * N j) =
        Q - MvPolynomial.homogeneousComponent q Q := by
      rw [← sub_eq_zero]
      have := hP
      rw [sub_eq_zero] at this
      rw [this]; ring
    rw [e]
    exact totalDegree_sub_homogeneousComponent hq1 Q hQ

end Diagonal

/-! ## The remaining analytic statement and the summary theorems -/

section Summary

variable {p : ℕ} [Fact p.Prime]

/-- The polar form is multilinear in its slots. -/
lemma polar_isFormOn {τ : Type*} [DecidableEq τ] [Fintype τ] {ν : Type*} (K : Finset τ)
    (Q : MvPolynomial ν (ZMod p)) :
    IsFormOn p K (fun h : τ → ν → ZMod p => polar K Q h) := by
  refine jc_isFormOn (fun h : τ → ν → ZMod p => linJet h) Q K fun J' _ μ => ?_
  by_cases hJ : J'.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hJ
    have e : (fun h : τ → ν → ZMod p => linJet h {i} μ) = fun h => h i μ := by
      funext h; simp [linJet]
    rw [e]
    refine ⟨fun x y hxy => ?_, fun j hj x u v => ?_⟩
    · beta_reduce; rw [hxy i (Finset.mem_singleton_self i)]
    · obtain rfl := Finset.mem_singleton.mp hj
      simp
  · have e : (fun h : τ → ν → ZMod p => linJet h J' μ) = fun _ => 0 := by
      funext h; simp [linJet, hJ]
    rw [e]; exact isFormOn_zero J'

/-- The polar form is linear in the polynomial. -/
def polarL {τ : Type*} [DecidableEq τ] [Fintype τ] {ν : Type*} (K : Finset τ) :
    MvPolynomial ν (ZMod p) →ₗ[ZMod p] ((τ → ν → ZMod p) → ZMod p) where
  toFun Q := polar K Q
  map_add' P Q := by funext h; exact jc_add _ _ P Q
  map_smul' c Q := by funext h; exact map_smul (jcL (linJet h) K) c Q

/-- **The remaining analytic statement** (L1073-1108: Cauchy-Schwarz `μ_Q^{2^{q-1}} ≤ b(T_Q)`,
Chen-Ye, and `R_q` applied to the conditional law of `K_q(a)`), in coordinates.  Given a space
`B` of polynomials of degree `≤ q` and dimension `≤ m` and anchors `A` of density `≥ p^{-m}`,
there are a list of at most `C(1+m)` forms `φ_j` on proper nonempty subsets `J_j ⊂ [q]` (slots
`𝔽_pⁿ`) and anchors `A' ⊆ A` of density `≥ p^{-C(1+m)}` such that the polar form
`T_Q = polar univ Q` of every `Q ∈ B` critical at some `a ∈ A'` lies in the ideal of the list. -/
def IdealCaptureStmt (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)))
    (A : Finset (Fin n → ZMod p)) (m : ℕ),
    (∀ Q ∈ B, Q.totalDegree ≤ q) → Module.Finite (ZMod p) B → Module.finrank (ZMod p) B ≤ m →
    ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n ≤ (A.card : ℝ) →
    ∃ (m' : ℕ) (J : Fin m' → Finset (Fin q))
      (φ : Fin m' → (Fin q → Fin n → ZMod p) → ZMod p) (A' : Finset (Fin n → ZMod p)),
      A' ⊆ A ∧ m' ≤ C * (1 + m) ∧
      (∀ j, (J j).Nonempty ∧ (J j)ᶜ.Nonempty ∧ IsFormOn p (J j) (φ j)) ∧
      ((p : ℝ) ^ (C * (1 + m)))⁻¹ * (p : ℝ) ^ n ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ Q ∈ B, Crit a Q →
        InIdealOf p J φ (polar (Finset.univ : Finset (Fin q)) Q)

/-- Diagonalization: `IdealCaptureStmt → CaptureStmt` (`1 ≤ q < p`). -/
theorem capture_of_idealCapture (q : ℕ) (hq1 : 1 ≤ q) (hqp : q < p)
    (h : IdealCaptureStmt p q) : CaptureStmt p q := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro n B A m hdeg hfin hrank hdens
  obtain ⟨m', J, φ, A', hA', hm', hφ, hdens', hcap⟩ := hC n B A m hdeg hfin hrank hdens
  obtain ⟨D, hD, hmult⟩ := multipliers_of_inIdeal hq1 hqp J φ hφ
  exact ⟨m', D, A', hA', hm', hD, hdens',
    fun a ha Q hQ hcr => hmult Q (hdeg Q hQ) (hcap a ha Q hQ hcr)⟩

/-- **`jet_existence` from the inner steps.**  The conclusion of `InterpSteps.jet_existence`
holds as soon as `InnerStep p q` holds for `2 ≤ q ≤ l`. -/
theorem jet_existence_of_innerStep (p : ℕ) [Fact p.Prime] (d l : ℕ) (hl : 1 ≤ l)
    (h : ∀ q, 2 ≤ q → q ≤ l → InnerStep p q) :
    ∃ CA : ℕ, ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (L : FormList p V) (r : ℕ), L.m ≤ r → (∀ k, (L.supp k).card ≤ l) →
      ((p : ℝ) ^ r)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) →
      ∃ (A : Finset (∀ i, V i))
        (K : (∀ i, V i) → Finset (Fin d) → Submodule (ZMod p) (∀ i, V i)),
        ((p : ℝ) ^ (CA * (1 + r)))⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
        (∀ a ∈ A, ∀ J, Module.finrank (ZMod p) ((∀ i, V i) ⧸ K a J) ≤ CA * (1 + r)) ∧
        ∀ a ∈ A, ∀ (M : ℕ) (lam : Finset (Fin d) → Fin M → ∀ i, V i),
          (∀ J : Finset (Fin d), J.Nonempty →
            Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K a J = ⊤) →
          ∃ c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p,
            (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧ JetEq L a lam c :=
  jet_existence_of_chain p d l (chain_of_innerStep d l hl h)

/-- **`jet_existence` from the remaining analytic statement.**  With the hypotheses
`2 ≤ l ≤ d < p` of `InterpSteps.jet_existence`, its conclusion follows from
`IdealCaptureStmt p q`, `2 ≤ q ≤ l`.  (So `jet_existence` is reduced to: for `2 ≤ q < p`,
`RAssertion p q → IdealCaptureStmt p q`.) -/
theorem jet_existence_of_idealCapture (p : ℕ) [Fact p.Prime] (d l : ℕ) (hl : 2 ≤ l)
    (hld : l ≤ d) (hdp : d < p) (h : ∀ q, 2 ≤ q → q ≤ l → IdealCaptureStmt p q) :
    ∃ CA : ℕ, ∀ (V : Fin d → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (L : FormList p V) (r : ℕ), L.m ≤ r → (∀ k, (L.supp k).card ≤ l) →
      ((p : ℝ) ^ r)⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ ((zeroSet L).card : ℝ) →
      ∃ (A : Finset (∀ i, V i))
        (K : (∀ i, V i) → Finset (Fin d) → Submodule (ZMod p) (∀ i, V i)),
        ((p : ℝ) ^ (CA * (1 + r)))⁻¹ * (Fintype.card (∀ i, V i) : ℝ) ≤ (A.card : ℝ) ∧
        (∀ a ∈ A, ∀ J, Module.finrank (ZMod p) ((∀ i, V i) ⧸ K a J) ≤ CA * (1 + r)) ∧
        ∀ a ∈ A, ∀ (M : ℕ) (lam : Finset (Fin d) → Fin M → ∀ i, V i),
          (∀ J : Finset (Fin d), J.Nonempty →
            Submodule.span (ZMod p) (Set.range (lam J)) ⊔ K a J = ⊤) →
          ∃ c : Finset (Fin d) → Fin M → (∀ i, V i) → ZMod p,
            (∀ J : Finset (Fin d), J.Nonempty → ∀ s, IsFormOn p J (c J s)) ∧ JetEq L a lam c :=
  jet_existence_of_innerStep p d l (by omega) fun q hq hql =>
    innerStep_of_capture q (capture_of_idealCapture q (by omega) (by omega) (h q hq hql))

end Summary




end RestrictedKAP.PIT.InterpSteps.Jet
