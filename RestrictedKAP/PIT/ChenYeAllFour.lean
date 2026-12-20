module

public import RestrictedKAP.PIT.ChenYePartial

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.AllFour

open RestrictedKAP.PIT.ChenYe.Partial

section Rational

variable {F : Type*} [Field F] {k m n : ℕ}

/-- the exponent vector of the squarefree monomial `∏_{i ∈ J} u_i` -/
def sqE (J : Finset (Fin k)) : Fin k →₀ ℕ := J.sum fun i => Finsupp.single i 1

lemma sqE_apply (J : Finset (Fin k)) (i : Fin k) : sqE J i = if i ∈ J then 1 else 0 := by
  classical
  simp [sqE, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma sqE_injective : Function.Injective (sqE (k := k)) := by
  intro J J' h
  ext i
  have := congrArg (fun f => f i) h
  simp only [sqE_apply] at this
  by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ J' <;> simp_all

/-- scalar Leibniz rule -/
lemma sqfreeCoeff_mul (I : Finset (Fin k)) (φ ψ : MvPowerSeries (Fin k) F) :
    sqfreeCoeff I (φ * ψ) =
      ∑ J ∈ I.powerset, sqfreeCoeff J φ * sqfreeCoeff (I \ J) ψ := by
  classical
  unfold sqfreeCoeff
  change MvPowerSeries.coeff (sqE I) (φ * ψ) = ∑ J ∈ I.powerset,
    MvPowerSeries.coeff (sqE J) φ * MvPowerSeries.coeff (sqE (I \ J)) ψ
  rw [MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij (fun J _ => (sqE J, sqE (I \ J))) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_antidiagonal]
    rw [Finset.mem_powerset] at hJ
    ext i
    simp only [Finsupp.add_apply, sqE_apply]
    by_cases h1 : i ∈ J
    · have : i ∈ I := hJ h1
      simp [h1, this]
    · by_cases h2 : i ∈ I <;> simp [h1, h2]
  · intro J _ J' _ h
    exact sqE_injective (congrArg Prod.fst h)
  · intro q hq
    rw [Finset.mem_antidiagonal] at hq
    have hq' : ∀ i, q.1 i + q.2 i = if i ∈ I then 1 else 0 := by
      intro i
      have := congrArg (fun f => f i) hq
      simpa [sqE_apply] using this
    refine ⟨I.filter (fun i => q.1 i = 1), ?_, ?_⟩
    · simp [Finset.mem_powerset]
    · have h1 : sqE (I.filter (fun i => q.1 i = 1)) = q.1 := by
        ext i
        rw [sqE_apply]
        by_cases hi : i ∈ I
        · have := hq' i
          simp only [hi, ite_true] at this
          by_cases h : q.1 i = 1
          · simp [hi, h]
          · have : q.1 i = 0 := by omega
            simp [hi, this]
        · have := hq' i
          simp only [hi, ite_false] at this
          simp [hi]; omega
      have h2 : sqE (I \ I.filter (fun i => q.1 i = 1)) = q.2 := by
        ext i
        rw [sqE_apply]
        by_cases hi : i ∈ I
        · have := hq' i
          simp only [hi, ite_true] at this
          by_cases h : q.1 i = 1
          · simp [hi, h]; omega
          · have : q.1 i = 0 := by omega
            simp [hi, h]; omega
        · have := hq' i
          simp only [hi, ite_false] at this
          simp [hi]; omega
      ext <;> simp [h1, h2]
  · intro J _
    rfl

/-- Lemma `lem:coefficient rule`. -/
theorem lem_coefficient_rule_proof {l : ℕ} (R : Matrix (Fin m) (Fin n) (MvPowerSeries (Fin k) F))
    (Q : Matrix (Fin n) (Fin l) (MvPowerSeries (Fin k) F)) (I : Finset (Fin k)) :
    (R * Q).map (sqfreeCoeff I) =
      ∑ J ∈ I.powerset, R.map (sqfreeCoeff J) * Q.map (sqfreeCoeff (I \ J)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, sqfreeCoeff_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]


end Rational

section Refine

open RestrictedAPInverse

lemma isFormOn_piecewise {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] {S K : Finset ι} (hK : K ⊆ S) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) (a : ∀ i, G i) :
    IsFormOn p K (fun x => f (K.piecewise x a)) := by
  refine ⟨fun x y h => hf.1 _ _ fun i hi => ?_, fun i hi x u v => ?_⟩
  · by_cases hiK : i ∈ K
    · simp [Finset.piecewise_eq_of_mem _ _ _ hiK, h i hiK]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hiK]
  · have e : ∀ w : G i, K.piecewise (Function.update x i w) a
        = Function.update (K.piecewise x a) i w := fun w =>
      (Finset.update_piecewise_of_mem (s := K) (f := x) (g := a) hi w).symm
    simp only [e]
    exact hf.2 i (hK hi) _ u v

lemma form_zero_of_span {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {S : Finset ι}
    {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f) (a b : ∀ i, G i)
    (h0 : ∀ x : ∀ i, G i, (∀ i ∈ S, x i = a i ∨ x i = b i) → f x = 0)
    (c : ∀ i, G i) (hc : ∀ i ∈ S, c i ∈ Submodule.span (ZMod p) {a i, b i}) : f c = 0 := by
  have key : ∀ T : Finset ι, ∀ x : ∀ i, G i,
      (∀ i ∈ S, i ∉ T → x i = a i ∨ x i = b i) →
      (∀ i ∈ S, i ∈ T → x i ∈ Submodule.span (ZMod p) {a i, b i}) → f x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro x h1 _; exact h0 x (fun i hi => h1 i hi (by simp))
    | insert i0 T hi0 ih =>
      intro x h1 h2
      by_cases hS : i0 ∈ S
      · obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 (h2 i0 hS (by simp))
        have hx : Function.update x i0 (s • a i0 + t • b i0) = x := by
          rw [hst]; simp
        suffices H : f (Function.update x i0 (s • a i0 + t • b i0)) = 0 by rwa [hx] at H
        rw [hf.2 i0 hS, hf.map_update_smul hS, hf.map_update_smul hS]
        rw [ih (Function.update x i0 (a i0)), ih (Function.update x i0 (b i0))]
        · simp
        · intro i hi hiT
          by_cases h : i = i0
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact h1 i hi (by simp [h, hiT])
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hi0 (h ▸ hiT)
          rw [Function.update_of_ne h]
          exact h2 i hi (Finset.mem_insert_of_mem hiT)
        · intro i hi hiT
          by_cases h : i = i0
          · subst h; simp
          · rw [Function.update_of_ne h]
            exact h1 i hi (by simp [h, hiT])
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hi0 (h ▸ hiT)
          rw [Function.update_of_ne h]
          exact h2 i hi (Finset.mem_insert_of_mem hiT)
      · have : f x = f (Function.update x i0 (a i0)) :=
          hf.1 _ _ fun i hi => by
            have h : i ≠ i0 := fun h => hS (h ▸ hi)
            rw [Function.update_of_ne h]
        rw [this]
        refine ih _ ?_ ?_
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hS (h ▸ hi)
          rw [Function.update_of_ne h]
          exact h1 i hi (by simp [h, hiT])
        · intro i hi hiT
          have h : i ≠ i0 := fun h => hS (h ▸ hi)
          rw [Function.update_of_ne h]
          exact h2 i hi (Finset.mem_insert_of_mem hiT)
  exact key S c (fun i hi hn => absurd hi hn) (fun i hi _ => hc i hi)

/-- Lemma `lem:refine`. -/
theorem lem_refine_proof (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {s : ℕ}
    (Γ : MixedLinearMap p G s) (J : Finset ι) (hJ : ∀ j, Γ.supp j ⊆ J) (a : ∀ i, G i)
    (ha : a ∈ Γ.zeroSet) :
    ∃ (s' : ℕ) (Γa : MixedLinearMap p G s'), s' ≤ (2 ^ J.card - 1) * s ∧
      (∀ j, Γa.supp j ⊆ J) ∧ (Γ.IsHomogeneous → Γa.IsHomogeneous) ∧
      Γa.zeroSet ⊆ Γ.zeroSet ∧
      ∀ b ∈ Γa.zeroSet, ∀ c : ∀ i, G i,
        (∀ i ∈ J, c i ∈ Submodule.span (ZMod p) {a i, b i}) → c ∈ Γ.zeroSet := by
  let idx : Type := Σ j : Fin s, ↥((Γ.supp j).powerset.erase ∅)
  let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  have hmem : ∀ q : idx, q.2.1 ⊆ Γ.supp q.1 ∧ q.2.1.Nonempty := by
    intro q
    obtain ⟨K, hK⟩ := q.2
    rw [Finset.mem_erase, Finset.mem_powerset] at hK
    exact ⟨hK.2, Finset.ne_empty_iff_nonempty.1 hK.1⟩
  let Γa : MixedLinearMap p G (Fintype.card idx) :=
    ⟨fun n => (e.symm n).2.1,
     fun n x => Γ.comp (e.symm n).1 (((e.symm n).2.1).piecewise x a),
     fun n => isFormOn_piecewise (hmem _).1 (Γ.isFormOn _) a⟩
  have hZ : ∀ b ∈ Γa.zeroSet, ∀ c : ∀ i, G i,
      (∀ i ∈ J, c i ∈ Submodule.span (ZMod p) {a i, b i}) → c ∈ Γ.zeroSet := by
    classical
    intro b hb c hc j
    refine form_zero_of_span (Γ.isFormOn j) a b ?_ c (fun i hi => hc i (hJ j hi))
    intro x hx
    set K := (Γ.supp j).filter (fun i => x i = b i) with hKdef
    have hxK : Γ.comp j x = Γ.comp j (K.piecewise b a) := by
      refine (Γ.isFormOn j).1 _ _ fun i hi => ?_
      by_cases hiK : i ∈ K
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiK]
        exact (Finset.mem_filter.1 hiK).2
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiK]
        rcases hx i hi with h | h
        · exact h
        · exact absurd (Finset.mem_filter.2 ⟨hi, h⟩) hiK
    rw [hxK]
    by_cases hK : K = ∅
    · rw [hK, Finset.piecewise_empty]; exact ha j
    · let q : idx := ⟨j, ⟨K, Finset.mem_erase.2 ⟨hK, Finset.mem_powerset.2
        (Finset.filter_subset _ _)⟩⟩⟩
      have h : Γ.comp (e.symm (e q)).1 (((e.symm (e q)).2.1).piecewise b a) = 0 := hb (e q)
      rw [Equiv.symm_apply_apply] at h
      exact h
  refine ⟨Fintype.card idx, Γa, ?_, ?_, ?_, ?_, hZ⟩
  · rw [Fintype.card_sigma]
    have : ∀ j : Fin s, Fintype.card ↥((Γ.supp j).powerset.erase ∅) ≤ 2 ^ J.card - 1 := by
      intro j
      rw [Fintype.card_coe, Finset.card_erase_of_mem (by simp), Finset.card_powerset]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
        (Finset.card_le_card (hJ j))) 1
    calc ∑ j : Fin s, Fintype.card ↥((Γ.supp j).powerset.erase ∅)
        ≤ ∑ j : Fin s, (2 ^ J.card - 1) := Finset.sum_le_sum fun j _ => this j
      _ = (2 ^ J.card - 1) * s := by simp [mul_comm]
  · intro n
    exact (hmem _).1.trans (hJ _)
  · intro _ n
    exact (hmem _).2
  · intro b hb
    refine hZ b hb b fun i _ => Submodule.subset_span (by simp)


end Refine

end RestrictedKAP.PIT.ChenYe.AllFour
