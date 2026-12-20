module

public import RestrictedKAP.PIT.InterpJet
public import RestrictedKAP.PIT.External
public import RestrictedKAP.PIT.ChenYeFinal
public import RestrictedKAP.PIT.CommonFactorsProofs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import RestrictedAPInverse.GM.Polarization
public import RestrictedAPInverse.GM.Basic
public import RestrictedAPInverse.GM.PassClaim
public import RestrictedAPInverse.GM.SymmArgument
public import RestrictedAPInverse.Fourier.Basic
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import Mathlib.Control.Lawful

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate ENNReal

namespace RestrictedKAP.PIT.InterpSteps.Capture

open RestrictedKAP.PIT RestrictedAPInverse MvPolynomial RestrictedKAP.PIT.InterpSteps.Jet

section Deg

variable {R : Type*} [CommRing R] {ν : Type*}

lemma sum_id_eq_degree (s : ν →₀ ℕ) : (s.sum fun _ e => e) = s.degree := rfl

lemma sum_id_eq_degree' (s : ν →₀ ℕ) : (s.sum fun _ => id) = s.degree := rfl

lemma totalDegree_pderiv_le (μ : ν) (Q : MvPolynomial ν R) :
    (pderiv μ Q).totalDegree ≤ Q.totalDegree - 1 := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h : s μ = 0
  · simp [h]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 := le_totalDegree hs
    have h2 : Finsupp.single μ 1 ≤ s := by
      rw [Finsupp.single_le_iff]; omega
    have h3 : s = (s - Finsupp.single μ 1) + Finsupp.single μ 1 := (tsub_add_cancel_of_le h2).symm
    rw [sum_id_eq_degree'] 
    rw [sum_id_eq_degree] at h1
    have h4 : s.degree = (s - Finsupp.single μ 1).degree + 1 := by
      conv_lhs => rw [h3]
      rw [map_add, Finsupp.degree_single]
    omega

/-- The derivation `Q ↦ ∑ μ, w μ ∂_μ Q`. -/
def dder [Fintype ν] (w : ν → R) (Q : MvPolynomial ν R) : MvPolynomial ν R :=
  ∑ μ, C (w μ) * pderiv μ Q

lemma dder_add [Fintype ν] (w : ν → R) (P Q : MvPolynomial ν R) :
    dder w (P + Q) = dder w P + dder w Q := by
  simp [dder, mul_add, Finset.sum_add_distrib]

lemma totalDegree_dder_le [Fintype ν] (w : ν → R) (Q : MvPolynomial ν R) :
    (dder w Q).totalDegree ≤ Q.totalDegree - 1 := by
  refine totalDegree_finsetSum_le fun μ _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_pderiv_le μ Q

lemma totalDegree_aeval_le {κ : Type*} (y : ν → MvPolynomial κ R) (hy : ∀ μ, (y μ).totalDegree ≤ 1)
    (Q : MvPolynomial ν R) : (aeval y Q).totalDegree ≤ Q.totalDegree := by
  classical
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 := le_totalDegree hd
  rw [sum_id_eq_degree] at h1
  refine le_trans ?_ h1
  rw [Finsupp.degree]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  have := hy i
  nlinarith

end Deg

section LemmaT

variable {R : Type*} [CommRing R] {τ : Type*} [DecidableEq τ]

lemma alt_sum_filter (D K : Finset τ) (h : D ⊆ K) :
    ∑ S ∈ K.powerset.filter (fun S => D ⊆ S), ((-1 : ℤ) ^ (K.card + S.card)) =
      if D = K then 1 else 0 := by
  have e1 : K.powerset.filter (fun S => D ⊆ S) = (K \ D).powerset.image (D ∪ ·) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨S \ D, fun x hx => ?_, Finset.union_sdiff_of_subset h2⟩
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨h1 hx.1, hx.2⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.union_subset h (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [e1, Finset.sum_image]
  · have : ∀ T ∈ (K \ D).powerset, ((-1 : ℤ) ^ (K.card + (D ∪ T).card)) =
        (-1) ^ (K.card + D.card) * (-1) ^ T.card := by
      intro T hT
      have hT' : Disjoint D T := by
        rw [Finset.mem_powerset] at hT
        exact Finset.disjoint_left.mpr fun x hx hxT => (Finset.mem_sdiff.mp (hT hxT)).2 hx
      rw [Finset.card_union_of_disjoint hT', ← add_assoc, pow_add, pow_add]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
    by_cases hDK : D = K
    · subst hDK
      simp
    · have : K \ D ≠ ∅ := by
        intro h0
        rw [Finset.sdiff_eq_empty_iff_subset] at h0
        exact hDK (Finset.Subset.antisymm h h0)
      simp [this, hDK]
  · intro T1 hT1 T2 hT2 hT
    simp only [Finset.mem_coe, Finset.mem_powerset] at hT1 hT2
    have d1 : Disjoint D T1 := Finset.disjoint_left.mpr fun x hx hxT => (Finset.mem_sdiff.mp (hT1 hxT)).2 hx
    have d2 : Disjoint D T2 := Finset.disjoint_left.mpr fun x hx hxT => (Finset.mem_sdiff.mp (hT2 hxT)).2 hx
    have := congrArg (fun U => U \ D) hT
    simpa [Finset.union_sdiff_cancel_left d1, Finset.union_sdiff_cancel_left d2] using this

lemma eval_indicator (Φ : MvPolynomial τ R) (S : Finset τ) :
    MvPolynomial.eval (fun i => if i ∈ S then (1 : R) else 0) Φ =
      ∑ d ∈ Φ.support, Φ.coeff d * (if d.support ⊆ S then 1 else 0) := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  by_cases hS : d.support ⊆ S
  · rw [if_pos hS]
    apply Finset.prod_eq_one
    intro i hi
    simp [hS hi]
  · rw [if_neg hS]
    obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp hS
    apply Finset.prod_eq_zero hi
    have : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp [hiS, this]

lemma lemmaT (K : Finset τ) (Φ : MvPolynomial τ R) (hΦ : Φ.totalDegree ≤ K.card) :
    ∑ S ∈ K.powerset, ((-1 : ℤ) ^ (K.card + S.card)) •
        MvPolynomial.eval (fun i => if i ∈ S then (1 : R) else 0) Φ = Φ.coeff (Jet.sq K) := by
  have step : ∑ S ∈ K.powerset, ((-1 : ℤ) ^ (K.card + S.card)) •
        MvPolynomial.eval (fun i => if i ∈ S then (1 : R) else 0) Φ =
      ∑ d ∈ Φ.support, Φ.coeff d *
        (((∑ S ∈ K.powerset.filter (fun S => d.support ⊆ S), ((-1 : ℤ) ^ (K.card + S.card)) : ℤ)) : R) := by
    simp_rw [eval_indicator, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [step]
  have step2 : ∀ d ∈ Φ.support, Φ.coeff d *
        (((∑ S ∈ K.powerset.filter (fun S => d.support ⊆ S), ((-1 : ℤ) ^ (K.card + S.card)) : ℤ)) : R) =
      if d = Jet.sq K then Φ.coeff d else 0 := by
    intro d hd
    by_cases hdK : d.support ⊆ K
    · rw [alt_sum_filter _ _ hdK]
      have hdeg : d.degree ≤ K.card := (le_totalDegree hd).trans hΦ |> fun h => by
        rw [sum_id_eq_degree] at h; exact h
      by_cases hsup : d.support = K
      · have : d = Jet.sq K := by
          ext i
          rw [Jet.sq_apply]
          by_cases hi : i ∈ K
          · simp only [hi, ite_true]
            have h1 : ∀ j ∈ K, 1 ≤ d j := fun j hj => by
              have : j ∈ d.support := hsup ▸ hj
              exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp this)
            have h2 : K.card = ∑ j ∈ K, 1 := by simp
            have h3 : ∑ j ∈ K, d j = d.degree := by
              rw [← hsup]; rfl
            by_contra hne
            have : 2 ≤ d i := by have := h1 i hi; omega
            have h4 : ∑ j ∈ K, 1 < ∑ j ∈ K, d j :=
              Finset.sum_lt_sum h1 ⟨i, hi, by omega⟩
            omega
          · simp only [hi, ite_false]
            by_contra hne
            exact hi (hsup ▸ Finsupp.mem_support_iff.mpr hne)
        rw [if_pos hsup, if_pos this]; simp
      · have : d ≠ Jet.sq K := by
          intro h
          apply hsup
          rw [h]
          ext i
          simp [Jet.sq, Finsupp.indicator_apply]
        rw [if_neg hsup, if_neg this]; simp
    · have : K.powerset.filter (fun S => d.support ⊆ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
        intro hS hdS
        exact hdK (hdS.trans hS)
      have hne : d ≠ Jet.sq K := by
        intro h
        apply hdK
        rw [h]
        intro i hi
        simpa [Jet.sq, Finsupp.indicator_apply] using hi
      simp [this, hne]
  rw [Finset.sum_congr rfl step2, Finset.sum_ite_eq']
  by_cases h : Jet.sq K ∈ Φ.support
  · simp [h]
  · simp only [h, ite_false]
    exact (Finsupp.notMem_support_iff.mp h).symm

end LemmaT
section Peel

variable {R : Type*} [CommRing R] {τ : Type*} [DecidableEq τ] [Fintype τ] {ν : Type*}

lemma dder_C [Fintype ν] (w : ν → R) (c : R) : dder w (C c : MvPolynomial ν R) = 0 := by
  simp [dder]

lemma dder_mul_X [Fintype ν] [DecidableEq ν] (w : ν → R) (P : MvPolynomial ν R) (μ : ν) :
    dder w (P * X μ) = dder w P * X μ + C (w μ) * P := by
  have h : ∀ μ', pderiv μ' (P * X μ) = pderiv μ' P * X μ + P * (if μ' = μ then 1 else 0) := by
    intro μ'
    rw [Derivation.leibniz, pderiv_X]
    by_cases h : μ' = μ
    · subst h; simp; ring
    · simp [Pi.single_apply, h, Ne.symm h]; ring
  simp only [dder, h, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun μ' _ => by ring
  · simp [mul_comm]

/-- Multiplication by a variable, for linear jets. -/
lemma jc_mul_X_linear (u : Finset τ → ν → R) (hu : ∀ J : Finset τ, 2 ≤ J.card → u J = 0)
    (J : Finset τ) (P : MvPolynomial ν R) (μ : ν) :
    jc u J (P * X μ) = jc u J P * u ∅ μ + ∑ i ∈ J, jc u (J.erase i) P * u {i} μ := by
  classical
  rw [jc_mul]
  simp only [jc_X]
  set F : Finset τ → R := fun J' => jc u J' P * u (J \ J') μ with hF
  have hS : insert J (J.image J.erase) ⊆ J.powerset := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rw [Finset.mem_powerset]
    rcases hx with rfl | ⟨i, _, rfl⟩
    · exact subset_rfl
    · exact Finset.erase_subset _ _
  rw [← Finset.sum_subset hS, Finset.sum_insert, Finset.sum_image]
  · simp only [Finset.sdiff_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sdiff_erase_self hi]
  · intro i hi j hj hij
    simp only [Finset.mem_coe] at hi hj
    by_contra hne
    have hj' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩
    rw [hij] at hj'
    exact (Finset.notMem_erase j J) hj'
  · intro h
    obtain ⟨i, hi, hiJ⟩ := Finset.mem_image.mp h
    have : i ∈ J.erase i := by rw [hiJ]; exact hi
    exact Finset.notMem_erase i J this
  · intro J' hJ' hnot
    have hsub : J' ⊆ J := Finset.mem_powerset.mp hJ'
    by_cases h2 : 2 ≤ (J \ J').card
    · rw [hu _ h2]; simp
    · exfalso
      apply hnot
      have : (J \ J').card = 0 ∨ (J \ J').card = 1 := by omega
      rcases this with h0 | h1
      · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        rw [Finset.mem_insert]
        left
        exact Finset.Subset.antisymm hsub h0
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        have hiJ : i ∈ J \ J' := by rw [hi]; exact Finset.mem_singleton_self i
        rw [Finset.mem_sdiff] at hiJ
        rw [Finset.mem_insert]
        right
        rw [Finset.mem_image]
        refine ⟨i, hiJ.1, ?_⟩
        ext x
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hxi, hxJ⟩
          by_contra hxJ'
          have : x ∈ J \ J' := Finset.mem_sdiff.mpr ⟨hxJ, hxJ'⟩
          rw [hi, Finset.mem_singleton] at this
          exact hxi this
        · intro hx
          refine ⟨?_, hsub hx⟩
          rintro rfl
          exact hiJ.2 hx

lemma jc_zero' (u : Finset τ → ν → R) (K : Finset τ) : jc u K (0 : MvPolynomial ν R) = 0 := by
  simp [jc]

lemma jc_C_mul (u : Finset τ → ν → R) (K : Finset τ) (c : R) (P : MvPolynomial ν R) :
    jc u K (C c * P) = c * jc u K P := by
  rw [← smul_eq_C_mul, ← jcL_apply, map_smul, jcL_apply, smul_eq_mul]

/-- Peeling a slot off a linear jet: the coefficient on `insert a K` is the coefficient on `K`
of the derivative in the direction `u {a}`. -/
lemma jc_peel [Fintype ν] [DecidableEq ν] (u : Finset τ → ν → R)
    (hu : ∀ J : Finset τ, 2 ≤ J.card → u J = 0) (a : τ) (Q : MvPolynomial ν R) :
    ∀ K : Finset τ, a ∉ K → jc u (insert a K) Q = jc u K (dder (u {a}) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    intro K hK
    rw [dder_C, jc_zero', jc_C]
    simp
  | add P Q hP hQ =>
    intro K hK
    rw [jc_add, dder_add, jc_add, hP K hK, hQ K hK]
  | mul_X P μ hP =>
    intro K hK
    rw [jc_mul_X_linear u hu, dder_mul_X, jc_add, jc_mul_X_linear u hu, jc_C_mul,
      Finset.sum_insert hK, Finset.erase_insert hK, hP K hK]
    have h2 : ∑ i ∈ K, jc u ((insert a K).erase i) P * u {i} μ =
        ∑ i ∈ K, jc u (K.erase i) (dder (u {a}) P) * u {i} μ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => hK (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia, hP (K.erase i) (fun h => hK (Finset.mem_of_mem_erase h))]
    rw [h2]
    ring

/-- The shifted linear jet: `∅ ↦ x`, singletons `{i} ↦ g i`. -/
def ux (g : τ → ν → R) (x : ν → R) : Finset τ → ν → R :=
  fun J => if J = ∅ then x else linJet g J

lemma ux_linear (g : τ → ν → R) (x : ν → R) (J : Finset τ) (hJ : 2 ≤ J.card) : ux g x J = 0 := by
  have h1 : J ≠ ∅ := by rintro rfl; simp at hJ
  have h2 : J.card ≠ 1 := by omega
  simp [ux, h1, linJet, h2]

lemma linJet_linear (g : τ → ν → R) (J : Finset τ) (hJ : 2 ≤ J.card) : linJet g J = 0 := by
  have h2 : J.card ≠ 1 := by omega
  simp [linJet, h2]

lemma ux_empty (g : τ → ν → R) (x : ν → R) : ux g x ∅ = x := by simp [ux]

lemma ux_single (g : τ → ν → R) (x : ν → R) (a : τ) : ux g x {a} = g a := by
  simp [ux, linJet]

lemma ux_zero (g : τ → ν → R) : ux g 0 = linJet g := by
  funext J
  by_cases hJ : J = ∅
  · subst hJ; simp [ux, linJet]
  · simp [ux, hJ]

lemma jetPt_ux (g : τ → ν → R) (x : ν → R) (μ : ν) :
    jetPt (ux g x) μ = C (x μ) + ∑ i, X i * C (g i μ) := by
  rw [← jetPt_linJet]
  unfold jetPt
  have : ∀ J : Finset τ, MvPolynomial.monomial (Jet.sq J) (ux g x J μ) =
      MvPolynomial.monomial (Jet.sq J) (linJet g J μ) + (if J = ∅ then MvPolynomial.monomial (Jet.sq (∅ : Finset τ)) (x μ) else 0) := by
    intro J
    by_cases hJ : J = ∅
    · subst hJ; simp [ux, linJet]
    · simp [ux, hJ]
  rw [Finset.sum_congr rfl fun J _ => this J, Finset.sum_add_distrib, Finset.sum_ite_eq' ]
  simp only [Finset.mem_univ, ite_true, Jet.sq_empty]
  rw [add_comm]
  rfl

lemma totalDegree_jetPt_ux_le (g : τ → ν → R) (x : ν → R) (μ : ν) :
    (jetPt (ux g x) μ).totalDegree ≤ 1 := by
  rw [jetPt_ux]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun i _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C]
  have : (X i : MvPolynomial τ R).totalDegree ≤ 1 := by
    refine (totalDegree_monomial_le _ _).trans ?_
    simp [Finsupp.sum_single_index]
  omega

lemma eval_jetPt_ux (g : τ → ν → R) (x : ν → R) (S : Finset τ) (μ : ν) :
    MvPolynomial.eval (fun i => if i ∈ S then (1 : R) else 0) (jetPt (ux g x) μ) =
      (x + ∑ i ∈ S, g i) μ := by
  rw [jetPt_ux]
  simp [Finset.sum_apply, ite_mul, Finset.sum_ite_mem]

lemma eval_aeval' {κ : Type*} (f : κ → R) (y : ν → MvPolynomial κ R) (Q : MvPolynomial ν R) :
    MvPolynomial.eval f (aeval y Q) = MvPolynomial.eval (fun μ => MvPolynomial.eval f (y μ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P μ hP => simp [hP]

/-- `x`-independence of the top coefficient. -/
lemma jc_ux_indep [Fintype ν] [DecidableEq ν] (g : τ → ν → R) (x : ν → R) (K : Finset τ) :
    ∀ Q : MvPolynomial ν R, Q.totalDegree ≤ K.card → jc (ux g x) K Q = jc (linJet g) K Q := by
  induction K using Finset.induction_on with
  | empty =>
    intro Q hQ
    simp only [Finset.card_empty, nonpos_iff_eq_zero] at hQ
    have hc := totalDegree_eq_zero_iff_eq_C.mp hQ
    rw [hc, jc_C, jc_C]
  | insert a K ha ih =>
    intro Q hQ
    rw [jc_peel _ (ux_linear g x) a Q K ha, jc_peel _ (linJet_linear g) a Q K ha, ux_single]
    have h1 : linJet g {a} = g a := by simp [linJet]
    rw [h1]
    refine ih _ ?_
    refine (totalDegree_dder_le _ _).trans ?_
    rw [Finset.card_insert_of_notMem ha] at hQ
    omega

lemma jc_eq_alt [Fintype ν] [DecidableEq ν] (g : τ → ν → R) (x : ν → R) (K : Finset τ)
    (Q : MvPolynomial ν R) (hQ : Q.totalDegree ≤ K.card) :
    ∑ S ∈ K.powerset, ((-1 : ℤ) ^ (K.card + S.card)) •
        MvPolynomial.eval (x + ∑ i ∈ S, g i) Q = jc (linJet g) K Q := by
  rw [← jc_ux_indep g x K Q hQ]
  have hdeg : (aeval (jetPt (ux g x)) Q).totalDegree ≤ K.card :=
    (totalDegree_aeval_le _ (totalDegree_jetPt_ux_le g x) Q).trans hQ
  unfold jc
  rw [← lemmaT K _ hdeg]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  rw [eval_aeval']
  simp only [eval_jetPt_ux]

lemma eval_dder [Fintype ν] (v : ν → R) (Q : MvPolynomial ν R) (y : ν → R) :
    MvPolynomial.eval y (dder v Q) = ∑ μ, v μ * MvPolynomial.eval y (pderiv μ Q) := by
  simp [dder]

/-- The iterated finite difference of the derivative `D_v Q` is the polar form. -/
lemma fwdDiff_eq_polar [Fintype ν] [DecidableEq ν] (t : ℕ) (Q : MvPolynomial ν R)
    (hQ : Q.totalDegree ≤ t + 1) (v : ν → R) (h : Fin t → ν → R) (x : ν → R) :
    GM.fwdDiffIter t h (fun y : ν → R => MvPolynomial.eval y (dder v Q)) x =
      polar (Finset.univ : Finset (Fin (t + 1))) Q (Fin.cons v h) := by
  set g : Fin (t + 1) → ν → R := Fin.cons v h with hg
  set K0 : Finset (Fin (t + 1)) := Finset.univ.map (Fin.succEmb t) with hK0
  have hu : (Finset.univ : Finset (Fin (t + 1))) = insert 0 K0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hK0]
  have h0 : (0 : Fin (t + 1)) ∉ K0 := by simp [hK0]
  have hcard : K0.card = t := by simp [hK0]
  have hgs : g ∘ (Fin.succEmb t) = h := by
    funext j; simp [hg, Fin.succEmb]
  have hdeg : (dder v Q).totalDegree ≤ K0.card := by
    refine (totalDegree_dder_le _ _).trans ?_
    omega
  have e1 : GM.fwdDiffIter t h (fun y : ν → R => MvPolynomial.eval y (dder v Q)) x =
      GM.diffSum K0 g (fun y : ν → R => MvPolynomial.eval y (dder v Q)) x := by
    rw [GM.fwdDiffIter_eq, hK0, GM.diffSum_map, hgs]
  rw [e1]
  unfold GM.diffSum
  rw [jc_eq_alt g x K0 (dder v Q) hdeg]
  unfold polar
  rw [hu, jc_peel (linJet g) (linJet_linear g) 0 Q K0 h0]
  have : linJet g {0} = v := by simp [linJet, hg]
  rw [this]

end Peel

section CS

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma pow_le_cubeAvg {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] (f : G → ℂ) :
    ∀ t : ℕ, ‖𝔼 x, f x‖ ^ (2 ^ t) ≤ ‖gowersCubeAvg t f‖ := by
  intro t
  induction t with
  | zero =>
    rw [gowersCubeAvg_eq_expect_cubeProd]
    simp [GM.cubeProd_zero]
  | succ t ih =>
    have hc : gowersCubeAvg (t + 1) f =
        ((𝔼 h : Fin t → G, ‖𝔼 x : G, cubeProd t f h x‖ ^ 2 : ℝ) : ℂ) := gowersCubeAvg_succ t f
    have hct : gowersCubeAvg t f = 𝔼 h : Fin t → G, 𝔼 x : G, cubeProd t f h x := by
      rw [gowersCubeAvg_eq_expect_cubeProd, Finset.expect_comm]
    have hnn : 0 ≤ 𝔼 h : Fin t → G, ‖𝔼 x : G, cubeProd t f h x‖ ^ 2 :=
      Finset.expect_nonneg fun _ _ => sq_nonneg _
    rw [hc, Complex.norm_real, Real.norm_of_nonneg hnn]
    have h1 := GM.jensen1 (fun h : Fin t → G => 𝔼 x : G, cubeProd t f h x)
    rw [← hct] at h1
    calc ‖𝔼 x, f x‖ ^ 2 ^ (t + 1) = (‖𝔼 x, f x‖ ^ 2 ^ t) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ‖gowersCubeAvg t f‖ ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ _ := h1

lemma mderIter_ep {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) (a : Fin m → G) (P : G → ZMod p) (y : G),
      GM.mderIter m a (fun y => ep p (P y)) y = ep p (GM.fwdDiffIter m a P (y - ∑ i, a i)) := by
  intro m
  induction m with
  | zero => intro a P y; simp [GM.mderIter, GM.fwdDiffIter]
  | succ m ih =>
    intro a P y
    show GM.mder (a 0) (GM.mderIter m (Fin.tail a) _) y = _
    simp only [GM.mder]
    rw [ih, ih, GM.ep_mul_conj]
    simp only [GM.fwdDiffIter, GM.fwdDiff]
    congr 1
    have e0 : ∑ i, a i = a 0 + ∑ i, Fin.tail a i := by
      rw [Fin.sum_univ_succ]; rfl
    have e1 : y - ∑ i, a i + a 0 = y - ∑ i, Fin.tail a i := by rw [e0]; abel
    have e2 : y - a 0 - ∑ i, Fin.tail a i = y - ∑ i, a i := by rw [e0]; abel
    rw [e1, e2]

lemma cubeAvg_dder [Fintype (Fin n → ZMod p)] (t : ℕ) (Q : MvPolynomial (Fin n) (ZMod p))
    (hQ : Q.totalDegree ≤ t + 1) (v : Fin n → ZMod p) :
    gowersCubeAvg t (fun y : Fin n → ZMod p => ep p (MvPolynomial.eval y (dder v Q))) =
      𝔼 a : Fin t → (Fin n → ZMod p),
        ep p (polar (Finset.univ : Finset (Fin (t + 1))) Q (Fin.cons v a)) := by
  rw [GM.gowersCubeAvg_eq_expect_mderIter]
  refine Finset.expect_congr rfl fun a _ => ?_
  have : ∀ x : Fin n → ZMod p, GM.mderIter t a
      (fun y : Fin n → ZMod p => ep p (MvPolynomial.eval y (dder v Q))) x =
      ep p (polar (Finset.univ : Finset (Fin (t + 1))) Q (Fin.cons v a)) := by
    intro x
    rw [mderIter_ep, fwdDiff_eq_polar t Q hQ v a]
  simp [this]

open Classical in
/-- The density of the critical points of `Q`. -/
def critDens (p : ℕ) [Fact p.Prime] {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ((Finset.univ.filter fun a : Fin n → ZMod p => Crit a Q).card : ℝ) / (p : ℝ) ^ n

lemma critDens_nonneg {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod p)) : 0 ≤ critDens p Q := by
  unfold critDens; positivity

lemma critDens_eq {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod p)) :
    ((critDens p Q : ℝ) : ℂ) =
      𝔼 v : Fin n → ZMod p, 𝔼 a : Fin n → ZMod p, ep p (MvPolynomial.eval a (dder v Q)) := by
  classical
  rw [Finset.expect_comm]
  have h : ∀ a : Fin n → ZMod p, (𝔼 v : Fin n → ZMod p, ep p (MvPolynomial.eval a (dder v Q))) =
      if Crit a Q then 1 else 0 := by
    intro a
    have e : ∀ v : Fin n → ZMod p, ep p (MvPolynomial.eval a (dder v Q)) =
        ep p ((fun μ => MvPolynomial.eval a (pderiv μ Q)) ⬝ᵥ v) := by
      intro v
      rw [eval_dder]
      congr 1
      simp [dotProduct, mul_comm]
    simp_rw [e]
    rw [expect_ep_dotProduct]
    have : ((fun μ => MvPolynomial.eval a (pderiv μ Q)) = 0) ↔ Crit a Q := by
      constructor
      · intro h μ; exact congrFun h μ
      · intro h; funext μ; exact h μ
    simp only [this]
  simp_rw [h]
  rw [Finset.expect_eq_sum_div_card]
  simp only [Finset.sum_boole, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    critDens]
  push_cast
  rfl

lemma bias_split (t : ℕ) (α : (Fin (t + 1) → (Fin n → ZMod p)) → ZMod p) :
    bias (ι := Fin (t + 1)) (G := fun _ => Fin n → ZMod p) p α =
      𝔼 v : Fin n → ZMod p, 𝔼 a : Fin t → (Fin n → ZMod p), ep p (α (Fin.cons v a)) := by
  unfold RestrictedAPInverse.bias
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (t + 1) => Fin n → ZMod p)
    (fun q : (Fin n → ZMod p) × (Fin t → (Fin n → ZMod p)) => ep p (α (Fin.cons q.1 q.2))) _
    (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- **Iterated Cauchy-Schwarz**: `μ_Q^{2^{q-1}} ≤ b(T_Q)` for `deg Q ≤ q = t + 1`, `t ≥ 1`. -/
theorem critDens_pow_le (t : ℕ) (ht : 1 ≤ t) (Q : MvPolynomial (Fin n) (ZMod p))
    (hQ : Q.totalDegree ≤ t + 1) :
    critDens p Q ^ (2 ^ t) ≤
      (bias (ι := Fin (t + 1)) (G := fun _ => Fin n → ZMod p) p
        (polar (Finset.univ : Finset (Fin (t + 1))) Q)).re := by
  set z : (Fin n → ZMod p) → ℂ := fun v => 𝔼 a : Fin n → ZMod p, ep p (MvPolynomial.eval a (dder v Q))
    with hz
  set c : (Fin n → ZMod p) → ℂ := fun v =>
    gowersCubeAvg t (fun y : Fin n → ZMod p => ep p (MvPolynomial.eval y (dder v Q))) with hc
  have h1 : critDens p Q ≤ 𝔼 v, ‖z v‖ := by
    have := critDens_eq Q
    have h := RCLike.norm_expect_le (K := ℂ) (s := (Finset.univ : Finset (Fin n → ZMod p))) (f := z)
    rw [← this, Complex.norm_real, Real.norm_of_nonneg (critDens_nonneg Q)] at h
    exact h
  have h2 : (𝔼 v, ‖z v‖) ^ (2 ^ t) ≤ 𝔼 v, ‖z v‖ ^ (2 ^ t) :=
    GM.pow_expect_le_expect_pow _ (fun _ => norm_nonneg _) _
  have h3 : ∀ v, ‖z v‖ ^ (2 ^ t) ≤ (c v).re := by
    intro v
    have h := pow_le_cubeAvg (fun y : Fin n → ZMod p => ep p (MvPolynomial.eval y (dder v Q))) t
    obtain ⟨h0, he⟩ := gowersCubeAvg_eq_ofReal t ht
      (fun y : Fin n → ZMod p => ep p (MvPolynomial.eval y (dder v Q)))
    have : ‖c v‖ = (c v).re := by
      simp only [hc]
      rw [he, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
    rw [← this]
    exact h
  have h4 : bias (ι := Fin (t + 1)) (G := fun _ => Fin n → ZMod p) p
        (polar (Finset.univ : Finset (Fin (t + 1))) Q) = 𝔼 v, c v := by
    rw [bias_split]
    refine Finset.expect_congr rfl fun v _ => ?_
    rw [hc]
    simp only
    rw [cubeAvg_dder t Q hQ v]
  calc critDens p Q ^ (2 ^ t) ≤ (𝔼 v, ‖z v‖) ^ (2 ^ t) :=
        pow_le_pow_left₀ (critDens_nonneg Q) h1 _
    _ ≤ 𝔼 v, ‖z v‖ ^ (2 ^ t) := h2
    _ ≤ 𝔼 v, (c v).re := Finset.expect_le_expect fun v _ => h3 v
    _ = _ := by rw [h4, Complex.re_expect]

/-- **Chen-Ye step**: a polynomial of degree `≤ q` whose critical density is at least `p^{-k}`
has a top polar of partition rank `≤ C k`. -/
theorem exists_rankConst (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (Q : MvPolynomial (Fin n) (ZMod p)),
      Q.totalDegree ≤ q → ((p : ℝ) ^ k)⁻¹ ≤ critDens p Q →
        PartitionRankLE p (polar (Finset.univ : Finset (Fin q)) Q) (C * k) := by
  obtain ⟨C0, hC0, hCY⟩ := chen_ye q hq
  refine ⟨⌈C0 * 2 ^ (q - 1)⌉₊, ?_⟩
  intro p _ n k Q hdeg hk
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  have ht : 1 ≤ t := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set α : (Fin (t + 1) → (Fin n → ZMod p)) → ZMod p := polar (Finset.univ : Finset (Fin (t + 1))) Q
    with hα
  have hform : IsFormOn p Finset.univ α := polar_isFormOn _ Q
  have hcs := critDens_pow_le (p := p) t ht Q hdeg
  have hpos : (0 : ℝ) < ((p : ℝ) ^ k)⁻¹ := by positivity
  have hb : ((p : ℝ) ^ (k * 2 ^ t))⁻¹ ≤
      (bias (ι := Fin (t + 1)) (G := fun _ => Fin n → ZMod p) p α).re := by
    refine le_trans ?_ hcs
    rw [pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ hpos.le hk _
  have har : arank (ι := Fin (t + 1)) (G := fun _ => Fin n → ZMod p) p α ≤ ((k * 2 ^ t : ℕ) : ℝ) := by
    unfold arank
    have h1 := Real.logb_le_logb_of_le hp1 (by positivity) hb
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one hp1] at h1
    push_cast at h1 ⊢
    linarith
  have hcy := (hCY p (fun _ : Fin (t + 1) => Fin n → ZMod p) α hform).2
  have hpr : (prank p α : ℝ) ≤ C0 * ((k * 2 ^ t : ℕ) : ℝ) :=
    hcy.trans (mul_le_mul_of_nonneg_left har hC0.le)
  have hspec := CFProofs.prank_spec (G := fun _ : Fin (t + 1) => Fin n → ZMod p) (by omega) α hform
  refine hspec.mono ?_
  have h2 : (prank p α : ℝ) ≤ (⌈C0 * 2 ^ (t + 1 - 1)⌉₊ * k : ℕ) := by
    refine hpr.trans ?_
    push_cast
    have := Nat.le_ceil (C0 * 2 ^ (t + 1 - 1))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [Nat.add_sub_cancel] at this ⊢
    calc C0 * (k * 2 ^ t) = (C0 * 2 ^ t) * k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hk0
  exact_mod_cast h2

end CS

section Glue

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The subspace of polynomials critical at `a`. -/
def critSub (a : Fin n → ZMod p) : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)) where
  carrier := {Q | Crit a Q}
  add_mem' := by
    intro P Q hP hQ μ
    simp [hP μ, hQ μ]
  zero_mem' := by intro μ; simp
  smul_mem' := by
    intro c Q hQ μ
    simp [hQ μ]

lemma mem_critSub (a : Fin n → ZMod p) (Q : MvPolynomial (Fin n) (ZMod p)) :
    Q ∈ critSub a ↔ Crit a Q := Iff.rfl

open Classical in
lemma card_crit_eq (Q : MvPolynomial (Fin n) (ZMod p)) :
    ((Finset.univ.filter fun a : Fin n → ZMod p => Crit a Q).card : ℝ) = critDens p Q * (p : ℝ) ^ n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  unfold critDens
  rw [div_mul_cancel₀ _ (by positivity)]

lemma discard_card (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)))
    [Module.Finite (ZMod p) B] (m : ℕ) (hm : Module.finrank (ZMod p) B ≤ m) (θ : ℝ) (hθ : 0 ≤ θ) :
    haveI := Classical.decPred fun a : Fin n → ZMod p => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ
    ((Finset.univ.filter fun a : Fin n → ZMod p => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ).card : ℝ) ≤
      (p : ℝ) ^ m * θ * (p : ℝ) ^ n := by
  classical
  haveI : Finite B := Module.finite_of_finite (ZMod p)
  haveI : Fintype B := Fintype.ofFinite B
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le
  have hsub : (Finset.univ.filter fun a : Fin n → ZMod p => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ) ⊆
      (Finset.univ.filter fun Q : B => critDens p Q.1 < θ).biUnion
        (fun Q => Finset.univ.filter fun a : Fin n → ZMod p => Crit a Q.1) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨Q, hQB, hQc, hQθ⟩ := ha
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨Q, hQB⟩, hQθ, hQc⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  push_cast
  have h1 : ∀ Q ∈ (Finset.univ.filter fun Q : B => critDens p Q.1 < θ),
      (((Finset.univ.filter fun a : Fin n → ZMod p => Crit a Q.1).card : ℕ) : ℝ) ≤ θ * (p : ℝ) ^ n := by
    intro Q hQ
    rw [card_crit_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    exact mul_le_mul_of_nonneg_right hQ.le (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ((Finset.univ.filter fun Q : B => critDens p Q.1 < θ).card : ℝ) ≤ (p : ℝ) ^ m := by
    have h3 : ((Finset.univ.filter fun Q : B => critDens p Q.1 < θ).card : ℝ) ≤ Fintype.card B := by
      exact_mod_cast (Finset.card_le_univ _)
    refine h3.trans ?_
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := B), ZMod.card]
    push_cast
    exact pow_le_pow_right₀ hp hm
  calc _ ≤ (p : ℝ) ^ m * (θ * (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

lemma exists_retained (B : Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)))
    [Module.Finite (ZMod p) B] (A : Finset (Fin n → ZMod p)) (m : ℕ)
    (hm : Module.finrank (ZMod p) B ≤ m) (hdens : ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n ≤ (A.card : ℝ)) :
    ∃ A' : Finset (Fin n → ZMod p), A' ⊆ A ∧
      ((p : ℝ) ^ (m + 1))⁻¹ * (p : ℝ) ^ n ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ Q ∈ B, Crit a Q → ((p : ℝ) ^ (2 * m + 1))⁻¹ ≤ critDens p Q := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set θ : ℝ := ((p : ℝ) ^ (2 * m + 1))⁻¹ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  refine ⟨A.filter (fun a => ¬ ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ), Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := A)
      (fun a => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ)
    have h2 := discard_card B m hm θ hθ0
    have h3 : (A.filter (fun a => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ)).card ≤
        (Finset.univ.filter fun a : Fin n → ZMod p => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ).card :=
      Finset.card_le_card fun a ha => by simpa using (Finset.mem_filter.mp ha).2
    have h4 : (p : ℝ) ^ m * θ * (p : ℝ) ^ n = ((p : ℝ) ^ (m + 1))⁻¹ * (p : ℝ) ^ n := by
      rw [hθ]
      congr 1
      rw [show 2 * m + 1 = (m + 1) + m by ring, pow_add, mul_inv, pow_succ]
      field_simp
    have h5 : ((A.filter (fun a => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ)).card : ℝ) ≤
        ((p : ℝ) ^ (m + 1))⁻¹ * (p : ℝ) ^ n := by
      rw [← h4]
      exact (Nat.cast_le.mpr h3).trans h2
    have h6 : ((p : ℝ) ^ (m + 1))⁻¹ * (p : ℝ) ^ n * 2 ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n := by
      have : ((p : ℝ) ^ (m + 1))⁻¹ * 2 ≤ ((p : ℝ) ^ m)⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc]
        have : 0 < ((p : ℝ) ^ m)⁻¹ := by positivity
        have h7 : (p : ℝ)⁻¹ * 2 ≤ 1 := by
          rw [inv_mul_le_iff₀ hp0]; linarith
        nlinarith
      nlinarith [pow_pos hp0 n]
    have h1' : ((A.filter (fun a => ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ)).card : ℝ) +
        ((A.filter (fun a => ¬ ∃ Q ∈ B, Crit a Q ∧ critDens p Q < θ)).card : ℝ) = A.card := by
      exact_mod_cast h1
    nlinarith
  · intro a ha Q hQ hcr
    rw [Finset.mem_filter] at ha
    by_contra hlt
    exact ha.2 ⟨Q, hQ, hcr, not_le.mp hlt⟩

/-- The uniform `PMF` on a nonempty finset, with explicit outer measure. -/
def unifOn {α : Type*} (A : Finset α) (hA : A.Nonempty) : PMF α :=
  haveI := Classical.propDecidable
  PMF.ofFinset (fun a => if a ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) A
    (by
      have h0 : (A.card : ℝ≥0∞) ≠ 0 := by simpa [Finset.card_eq_zero] using hA.ne_empty
      have h1 : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [Finset.sum_congr rfl (fun a ha => if_pos ha), Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel h0 h1])
    (fun a ha => if_neg ha)

lemma support_unifOn {α : Type*} (A : Finset α) (hA : A.Nonempty) :
    (unifOn A hA).support = ↑A := by
  classical
  have h1 : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  ext a
  rw [unifOn, PMF.support_ofFinset]
  simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support]
  constructor
  · exact fun h => h.1
  · intro ha
    refine ⟨ha, ?_⟩
    simp [ha, h1]

lemma toOuterMeasure_unifOn {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (hA : A.Nonempty)
    (S : Set α) [DecidablePred (· ∈ S)] :
    (unifOn A hA).toOuterMeasure S = ((A.filter (· ∈ S)).card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  have : ∀ x, S.indicator (unifOn A hA) x = if x ∈ A.filter (· ∈ S) then (A.card : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;> simp [Set.indicator, unifOn, hxS, hxA]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

end Glue

/-- **`R_q ⟹ IdealCaptureStmt`** ([PIT26] L1073-1108): Cauchy-Schwarz, Chen-Ye and `R_q` applied to
the conditional law of the kernel `K_q(a)`. -/
theorem idealCapture_of_R (p q : ℕ) [Fact p.Prime] (hq : 2 ≤ q) (hqp : q < p)
    (hR : RAssertion p q) : IdealCaptureStmt p q := by
  classical
  obtain ⟨CR, hCR⟩ := hR
  obtain ⟨Ccy, hCcy⟩ := exists_rankConst q hq
  refine ⟨CR * (1 + 2 * Ccy) + 1, ?_⟩
  intro n B A m hdeg hfin hrank hdens
  obtain ⟨A', hA'A, hA'card, hA'ret⟩ := exists_retained B A m hrank hdens
  haveI : Finite B := Module.finite_of_finite (ZMod p)
  haveI : Fintype B := Fintype.ofFinite B
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hne : A'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hA'card
    exact_mod_cast this
  set κ : (Fin n → ZMod p) → Submodule (ZMod p) B := fun a => (critSub a).comap B.subtype with hκ
  set μ : PMF (Submodule (ZMod p) B) := (unifOn A' hne).map κ with hμ
  set T : B →ₗ[ZMod p] ((Fin q → Fin n → ZMod p) → ZMod p) :=
    (polarL (Finset.univ : Finset (Fin q))).comp B.subtype with hT
  have hTapp : ∀ Q : B, T Q = polar (Finset.univ : Finset (Fin q)) Q.1 := fun Q => rfl
  have hform : ∀ Q : B, IsFormOn p Finset.univ (T Q) := fun Q => by
    rw [hTapp]; exact polar_isFormOn _ Q.1
  have hrk : ∀ K ∈ μ.support, ∀ a ∈ K,
      PartitionRankLE p (T a) (Ccy * (2 * m + 1)) := by
    intro K hK a haK
    rw [hμ, PMF.support_map, support_unifOn] at hK
    obtain ⟨a0, ha0, rfl⟩ := hK
    have hcr : Crit a0 a.1 := haK
    have h1 := hA'ret a0 ha0 a.1 a.2 hcr
    rw [hTapp]
    exact hCcy p n (2 * m + 1) a.1 (hdeg a.1 a.2) h1
  obtain ⟨m', J, φ, hm', hJ, hmeas⟩ := hCR (fun _ : Fin q => Fin n → ZMod p) B T μ _ hform hrk
  set E : ℕ := CR * (1 + Module.finrank (ZMod p) B + Ccy * (2 * m + 1)) with hE
  set S : Set (Submodule (ZMod p) B) := {K | ∀ a ∈ K, InIdealOf p J φ (T a)} with hS
  set A'' : Finset (Fin n → ZMod p) :=
    A'.filter (fun a => ∀ Q ∈ B, Crit a Q → InIdealOf p J φ (polar (Finset.univ : Finset (Fin q)) Q))
    with hA''
  have hpre : A'.filter (· ∈ κ ⁻¹' S) = A'' := by
    refine Finset.filter_congr fun a _ => ?_
    simp only [Set.mem_preimage, hS, Set.mem_setOf_eq]
    constructor
    · intro h Q hQ hc
      exact h ⟨Q, hQ⟩ (show (⟨Q, hQ⟩ : B) ∈ κ a from hc)
    · intro h x hx
      exact h x.1 x.2 hx
  have hc0 : (A'.card : ℝ≥0∞) ≠ 0 := by simpa [Finset.card_eq_zero] using hne.ne_empty
  rw [hμ, PMF.toOuterMeasure_map_apply, toOuterMeasure_unifOn, hpre] at hmeas
  have htop : (A''.card : ℝ≥0∞) * (A'.card : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hc0)
  have hreal : ((p : ℝ) ^ E)⁻¹ ≤ (A''.card : ℝ) * (A'.card : ℝ)⁻¹ := by
    have := ENNReal.toReal_mono htop hmeas
    simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow] using this
  have hA'pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hA'card
  have hA''card : ((p : ℝ) ^ E)⁻¹ * (A'.card : ℝ) ≤ (A''.card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hreal hA'pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hA'pos.ne', mul_one] at this
  have hEle : E + m + 1 ≤ (CR * (1 + 2 * Ccy) + 1) * (1 + m) := by
    have h1 : 1 + Module.finrank (ZMod p) B + Ccy * (2 * m + 1) ≤ (1 + 2 * Ccy) * (1 + m) := by
      nlinarith
    have h2 := Nat.mul_le_mul_left CR h1
    rw [hE]
    nlinarith
  refine ⟨m', J, φ, A'', ?_, ?_, hJ, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans hA'A
  · nlinarith
  · calc ((p : ℝ) ^ ((CR * (1 + 2 * Ccy) + 1) * (1 + m)))⁻¹ * (p : ℝ) ^ n
        ≤ ((p : ℝ) ^ (E + (m + 1)))⁻¹ * (p : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) ?_)
          omega
      _ = ((p : ℝ) ^ E)⁻¹ * (((p : ℝ) ^ (m + 1))⁻¹ * (p : ℝ) ^ n) := by
          rw [pow_add, mul_inv]; ring
      _ ≤ ((p : ℝ) ^ E)⁻¹ * (A'.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA'card (by positivity)
      _ ≤ _ := hA''card
  · intro a ha Q hQ hcr
    exact (Finset.mem_filter.mp ha).2 Q hQ hcr

/-- **`InterpSteps.jet_existence`**, proved from `idealCapture_of_R` and
`Jet.jet_existence_of_idealCapture` (statement verbatim). -/
theorem jet_existence_proof (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (d l : ℕ) (hl : 2 ≤ l)
    (hld : l ≤ d) (hdp : d < p) (hR : ∀ q, 2 ≤ q → q ≤ l → RAssertion p q) :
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
  jet_existence_of_idealCapture p d l hl hld hdp fun q hq hql =>
    idealCapture_of_R p q hq (by omega) (hR q hq hql)



end RestrictedKAP.PIT.InterpSteps.Capture
