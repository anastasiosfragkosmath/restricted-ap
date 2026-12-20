module

public import RestrictedKAP.PIT.ChenYePartial

/-!
# Proofs of the lemmas of Chen–Ye, Section 4

`lem_line_proof`, `lem_boolean_proof`, `lem_schur_coefficient_proof`, `lem_refine_proof`: proofs of the
(sorried) statements `Partial.lem_line`, `Partial.lem_boolean`, `Partial.lem_schur_coefficient`,
`Partial.lem_refine` (checked by `rfl` examples at the end).  `prop_relativeschur` is not proved here.
-/

@[expose] public noncomputable section

namespace RestrictedKAP.PIT.ChenYe.Schur

open RestrictedAPInverse
open RestrictedKAP.PIT.ChenYe


section Line

open Matrix Polynomial


lemma exists_det_ne_zero_submatrix {K : Type*} [Field K] {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n K) :
    ∃ (κ : Type) (_ : Fintype κ) (r : κ → m) (c : κ → n), Fintype.card κ = M.rank ∧
      ∃ _ : DecidableEq κ, (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨κ1, a1, ha1, hsp1, hli1⟩ := exists_linearIndependent' K M.row
  haveI : Fintype κ1 := Fintype.ofInjective a1 ha1
  have hc1 : Fintype.card κ1 = M.rank := by
    rw [← finrank_span_range_row, ← hsp1]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli1).trans (by simp [Set.finrank])
  let M1 : Matrix κ1 n K := M.submatrix a1 id
  have hM1 : M1.row = M.row ∘ a1 := rfl
  have hr1 : M1.rank = M.rank := by
    rw [← hc1]; exact LinearIndependent.rank_matrix (by simpa [hM1] using hli1)
  obtain ⟨κ2, a2, ha2, hsp2, hli2⟩ := exists_linearIndependent' K M1.col
  haveI : Fintype κ2 := Fintype.ofInjective a2 ha2
  have hc2 : Fintype.card κ2 = M.rank := by
    rw [← hr1, ← finrank_span_range_col, ← hsp2]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli2).trans (by simp [Set.finrank])
  let e : κ2 ≃ κ1 := Fintype.equivOfCardEq (hc2.trans hc1.symm)
  refine ⟨κ1, inferInstance, a1, a2 ∘ e.symm, hc1, inferInstance, ?_⟩
  have hsq : (M.submatrix a1 (a2 ∘ e.symm)) = M1.submatrix id (a2 ∘ e.symm) := rfl
  have hli3 : LinearIndependent K (M1.submatrix id (a2 ∘ e.symm)).col := by
    have : (M1.submatrix id (a2 ∘ e.symm)).col = M1.col ∘ a2 ∘ e.symm := rfl
    rw [this]
    exact (hli2.comp _ e.symm.injective)
  have := Matrix.linearIndependent_cols_iff_isUnit.mp hli3
  rw [hsq]
  exact (Matrix.isUnit_iff_isUnit_det _).mp this |>.ne_zero

lemma rank_updateRow_le {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i : Fin n)
    (q : Fin n → F) : (M.updateRow i q).rank ≤ M.rank + 1 := by
  rw [← finrank_span_range_row, ← finrank_span_range_row]
  have h : Submodule.span F (Set.range (M.updateRow i q).row) ≤
      Submodule.span F (Set.range M.row) ⊔ Submodule.span F {q} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      exact Submodule.mem_sup_right (Submodule.subset_span (by simp [Matrix.row]))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by simp [Matrix.row, hj]⟩)
  refine (Submodule.finrank_mono h).trans ?_
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  have : Module.finrank F (Submodule.span F {q}) ≤ 1 := by simpa using finrank_span_le_card (R := F) ({q} : Set (Fin n → F))
  omega

lemma pow_dvd_det_of_rank_le {F : Type*} [Field F] (a : F) :
    ∀ (d n : ℕ) (M : Matrix (Fin n) (Fin n) F[X]) (r : ℕ), r + d = n →
      (M.map (Polynomial.eval a)).rank ≤ r → (X - C a) ^ d ∣ M.det := by
  intro d
  induction d with
  | zero => intros; simp
  | succ d ih =>
    intro n M r hn hr
    have hdet : (M.map (Polynomial.eval a)).det = 0 := by
      by_contra h
      have := Matrix.rank_of_det_ne_zero h
      simp at this
      omega
    obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
    simp only [Pi.zero_apply] at hi0
    set w : Fin n → F[X] := fun i => C (v i) with hw
    have hrow : ∀ k, ((w ᵥ* M) k).IsRoot a := by
      intro k
      have := congrFun hvM k
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
      simp [hw, Polynomial.IsRoot, Polynomial.eval_finsetSum, this]
    have hdvd : ∀ k, ∃ q, (w ᵥ* M) k = (X - C a) * q := fun k =>
      ⟨_, ((Polynomial.mul_divByMonic_eq_iff_isRoot).2 (hrow k)).symm⟩
    choose q hq using hdvd
    let M' := M.updateRow i0 q
    have h1 : (M.updateRow i0 (w ᵥ* M)).det = C (v i0) * M.det := by
      have := Matrix.det_updateRow_sum M i0 w
      have e : (∑ i, w i • M i) = w ᵥ* M := by
        funext k; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
      rw [e] at this
      simpa [hw] using this
    have h2 : (M.updateRow i0 (w ᵥ* M)).det = (X - C a) * M'.det := by
      have : w ᵥ* M = (X - C a) • q := by funext k; simp [hq k]
      rw [this, Matrix.det_updateRow_smul]
    have hM'rank : (M'.map (Polynomial.eval a)).rank ≤ r + 1 := by
      have e : M'.map (Polynomial.eval a) =
          (M.map (Polynomial.eval a)).updateRow i0 (fun k => (q k).eval a) := by
        ext i j
        by_cases hi : i = i0
        · subst hi; simp [M']
        · simp [M', hi]
      rw [e]
      exact (rank_updateRow_le _ _ _).trans (by omega)
    have h3 := ih n M' (r + 1) (by omega) hM'rank
    have h4 : (X - C a) ^ (d + 1) ∣ C (v i0) * M.det := by
      rw [← h1, h2, pow_succ']
      exact mul_dvd_mul_left _ h3
    exact (IsUnit.dvd_mul_left (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hi0))).1 h4

lemma natDegree_det_le {F : Type*} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : Matrix κ κ F[X]) (α : ℕ) (h : ∀ i j, (N i j).natDegree ≤ α) :
    N.det.natDegree ≤ α * Fintype.card κ := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F[X]).natDegree = 0 := by
    simp
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : κ, α := Finset.sum_le_sum fun i _ => h _ _
    _ = α * Fintype.card κ := by simp [mul_comm]

theorem lem_line_proof {F : Type*} [Field F] {m n : ℕ} (L : Matrix (Fin m) (Fin n) (Polynomial F))
    (Δ : Finset F) (α β : ℕ)
    (hα : α < Δ.card) (hdeg : ∀ i j, (L i j).natDegree ≤ α)
    (hrk : ∀ a ∈ Δ, (L.map (Polynomial.eval a)).rank ≤ β) :
    ((L.map (algebraMap (Polynomial F) (RatFunc F))).rank : ℝ) - β ≤
      α * β / ((Δ.card : ℝ) - α) := by
  classical
  have hδ : (0 : ℝ) < (Δ.card : ℝ) - α := by
    have : (α : ℝ) < Δ.card := by exact_mod_cast hα
    linarith
  have hnn : (0 : ℝ) ≤ α * β / ((Δ.card : ℝ) - α) := by positivity
  obtain ⟨κ, _, r, c, hcard, _, hdet⟩ := exists_det_ne_zero_submatrix
    (L.map (algebraMap (Polynomial F) (RatFunc F)))
  set γ := (L.map (algebraMap (Polynomial F) (RatFunc F))).rank with hγ
  by_cases hγβ : γ ≤ β
  · have : (γ : ℝ) ≤ β := by exact_mod_cast hγβ
    linarith
  push_neg at hγβ
  set N : Matrix κ κ F[X] := L.submatrix r c with hN
  have hdetN : N.det ≠ 0 := by
    intro h0
    apply hdet
    have e1 : (N.map (algebraMap (Polynomial F) (RatFunc F))).det =
        algebraMap (Polynomial F) (RatFunc F) N.det :=
      (RingHom.map_det (algebraMap (Polynomial F) (RatFunc F)) N).symm
    have e2 : (L.map (algebraMap (Polynomial F) (RatFunc F))).submatrix r c =
        N.map (algebraMap (Polynomial F) (RatFunc F)) := rfl
    rw [e2, e1, h0, map_zero]
  have hdegN : N.det.natDegree ≤ α * γ := by
    rw [← hcard]; exact natDegree_det_le N α fun i j => hdeg _ _
  let e := Fintype.equivFin κ
  have hγe : Fintype.card κ = γ := hcard
  have hdiv : ∀ a ∈ Δ, (X - C a) ^ (γ - β) ∣ N.det := by
    intro a ha
    have hcd : Fintype.card κ = γ := hcard
    -- reindex to `Fin γ`
    let e2 : κ ≃ Fin γ := e.trans (finCongr hcd)
    let N2 : Matrix (Fin γ) (Fin γ) F[X] := N.submatrix e2.symm e2.symm
    have hdet2 : N2.det = N.det := Matrix.det_submatrix_equiv_self e2.symm N
    have hrk2 : (N2.map (Polynomial.eval a)).rank ≤ β := by
      have : N2.map (Polynomial.eval a) =
          (L.map (Polynomial.eval a)).submatrix (r ∘ e2.symm) (c ∘ e2.symm) := rfl
      rw [this]
      exact (Matrix.rank_submatrix_le _ _ _).trans (hrk a ha)
    have := pow_dvd_det_of_rank_le a (γ - β) γ N2 β (by omega) hrk2
    rwa [hdet2] at this
  have hprod : (∏ a ∈ Δ, (X - C a) ^ (γ - β)) ∣ N.det := by
    refine Finset.prod_dvd_of_coprime ?_ hdiv
    intro a _ b _ hab
    exact (Polynomial.pairwise_coprime_X_sub_C (s := (id : F → F)) Function.injective_id hab).pow
  have hdeg1 := Polynomial.natDegree_le_of_dvd hprod hdetN
  have hdeg2 : (∏ a ∈ Δ, (X - C a) ^ (γ - β)).natDegree = Δ.card * (γ - β) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => (Polynomial.monic_X_sub_C a).pow _)]
    simp [Polynomial.natDegree_pow]
  rw [hdeg2] at hdeg1
  have h5 : Δ.card * (γ - β) ≤ α * γ := hdeg1.trans hdegN
  have h6 : (Δ.card : ℝ) * ((γ : ℝ) - β) ≤ α * γ := by
    have : ((Δ.card * (γ - β) : ℕ) : ℝ) ≤ ((α * γ : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast [Nat.cast_sub hγβ.le] at this
    exact this
  rw [le_div_iff₀ hδ]
  nlinarith

end Line

section Boolean

open Polynomial Matrix

variable {F : Type*} [Field F] {k : ℕ}

/-- substitution `u_i ↦ t` for `i ∈ I`, `u_i ↦ 0` otherwise, polynomial version. -/
def lineP (I : Finset (Fin k)) : MvPolynomial (Fin k) F →ₐ[F] F[X] :=
  MvPolynomial.aeval fun i => if i ∈ I then Polynomial.X else 0

lemma lineP_monomial (I : Finset (Fin k)) (d : Fin k →₀ ℕ) (c : F) :
    lineP I (MvPolynomial.monomial d c) =
      if d.support ⊆ I then Polynomial.C c * Polynomial.X ^ (d.sum fun _ e => e) else 0 := by
  classical
  rw [lineP, MvPolynomial.aeval_monomial]
  unfold Finsupp.prod
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun s => (Polynomial.X : F[X]) ^ d s)]
    · rw [Finset.prod_pow_eq_pow_sum]; simp [Polynomial.algebraMap_apply, Finsupp.sum]
    · intro s hs; simp [h hs]
  · obtain ⟨s, hs, hsI⟩ := Finset.not_subset.1 h
    have : d s ≠ 0 := by simpa using hs
    rw [Finset.prod_eq_zero hs (by simp [hsI, this])]; simp

lemma eval_zero_lineP (I : Finset (Fin k)) (p : MvPolynomial (Fin k) F) :
    (lineP I p).eval 0 = MvPolynomial.constantCoeff p := by
  have h1 : (Polynomial.aeval (0 : F)) (lineP I p) =
      MvPolynomial.aeval (fun i => Polynomial.aeval (0 : F) (if i ∈ I then (Polynomial.X : F[X]) else 0)) p := by
    unfold lineP
    exact MvPolynomial.comp_aeval_apply _ _ _
  have h2 : (fun i => Polynomial.aeval (0 : F) (if i ∈ I then (Polynomial.X : F[X]) else 0)) = fun _ => (0 : F) := by
    funext i; by_cases h : i ∈ I <;> simp [h]
  rw [h2] at h1
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1

/-- inclusion-exclusion -/
lemma sum_sign_superset (S : Finset (Fin k)) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I => S ⊆ I), ((-1 : F) ^ (k - I.card)) =
      if S = Finset.univ then 1 else 0 := by
  classical
  have h1 : ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun I => S ⊆ I), ((-1 : F) ^ (k - I.card)) =
      ∑ J ∈ Sᶜ.powerset, ((-1 : F) ^ J.card) := by
    refine Finset.sum_nbij' (fun I => Iᶜ) (fun J => Jᶜ) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      simp only [Finset.mem_powerset]
      exact Finset.compl_subset_compl.2 hI
    · intro J hJ
      simp only [Finset.mem_powerset] at hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using Finset.compl_subset_compl.2 hJ
    · intro I _; simp
    · intro J _; simp
    · intro I _
      rw [Finset.card_compl, Fintype.card_fin]
  rw [h1]
  have h2 := congrArg (Int.cast : ℤ → F) (Finset.sum_powerset_neg_one_pow_card (x := Sᶜ))
  push_cast at h2
  rw [h2]
  by_cases hS : S = Finset.univ <;> simp [hS, Finset.compl_eq_empty_iff]

def oneV (k : ℕ) : Fin k →₀ ℕ := Finset.univ.sum fun i => Finsupp.single i 1

lemma oneV_apply (i : Fin k) : oneV k i = 1 := by
  simp [oneV, Finsupp.finsetSum_apply, Finsupp.single_apply]

def psi (p : MvPolynomial (Fin k) F) : F[X] :=
  ∑ I : Finset (Fin k), ((-1 : F) ^ (k - I.card)) • lineP I p

lemma psi_add (p q : MvPolynomial (Fin k) F) : psi (p + q) = psi p + psi q := by
  simp [psi, Finset.sum_add_distrib]

lemma psi_monomial (d : Fin k →₀ ℕ) (c : F) :
    psi (MvPolynomial.monomial d c) =
      if d.support = Finset.univ then Polynomial.C c * Polynomial.X ^ (d.sum fun _ e => e) else 0 := by
  classical
  simp only [psi, lineP_monomial]
  have : ∀ I : Finset (Fin k), ((-1 : F) ^ (k - I.card)) •
      (if d.support ⊆ I then Polynomial.C c * Polynomial.X ^ (d.sum fun _ e => e) else 0) =
      if d.support ⊆ I then ((-1 : F) ^ (k - I.card)) • (Polynomial.C c * Polynomial.X ^ (d.sum fun _ e => e)) else 0 := by
    intro I; split_ifs <;> simp
  simp only [this]
  rw [← Finset.sum_filter, ← Finset.sum_smul, sum_sign_superset]
  by_cases h : d.support = Finset.univ <;> simp [h]

lemma oneV_support : (oneV k).support = Finset.univ := by
  ext i; simp [oneV_apply]

lemma oneV_sum : ((oneV k).sum fun _ e => e) = k := by
  simp [Finsupp.sum, oneV_support, oneV_apply]

lemma psi_spec (p : MvPolynomial (Fin k) F) :
    (∀ n < k, (psi p).coeff n = 0) ∧ (psi p).coeff k = p.coeff (oneV k) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [psi_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d.support = Finset.univ
    · have hd : ∀ i, 1 ≤ d i := fun i => by
        have : i ∈ d.support := by rw [h]; exact Finset.mem_univ _
        exact Nat.one_le_iff_ne_zero.2 (by simpa using this)
      have hsum : k ≤ d.sum fun _ e => e := by
        have : ∑ _i : Fin k, 1 ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hd i
        simpa [Finsupp.sum, h] using this
      simp only [h, if_true, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine ⟨fun n hn => ?_, ?_⟩
      · rw [if_neg (by omega)]; simp
      · by_cases hk : k = d.sum fun _ e => e
        · have hdo : d = oneV k := by
            ext i
            rw [oneV_apply]
            have h1 : ∑ i, (d i - 1) = 0 := by
              have e1 : ∑ i, d i = d.sum fun _ e => e := by simp [Finsupp.sum, h]
              have e2 : ∑ i, (d i - 1) + ∑ _i : Fin k, 1 = ∑ i, d i := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hd i)
              simp at e2
              omega
            have := (Finset.sum_eq_zero_iff.1 h1) i (Finset.mem_univ _)
            have := hd i
            omega
          simp [hk, hdo]
        · have hdo : ¬ d = oneV k := by
            intro hdo; apply hk; rw [hdo, oneV_sum]
          simp [hk, hdo]
    · have hdo : ¬ d = oneV k := by
        intro hdo; apply h; rw [hdo, oneV_support]
      simp [h, hdo]
  | add p q hp hq =>
    rw [psi_add]
    refine ⟨fun n hn => ?_, ?_⟩
    · simp [Polynomial.coeff_add, hp.1 n hn, hq.1 n hn]
    · simp [Polynomial.coeff_add, hp.2, hq.2]


/-- polynomial truncation of a power series -/
def truncP (k : ℕ) (u : MvPowerSeries (Fin k) F) : MvPolynomial (Fin k) F :=
  ∑ b ∈ (Finset.univ : Finset (Fin k → Fin (k + 1))).image
      (fun f => (Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)) : Fin k →₀ ℕ)),
    MvPolynomial.monomial b (MvPowerSeries.coeff b u)

lemma coeff_truncP (u : MvPowerSeries (Fin k) F) (b : Fin k →₀ ℕ) (hb : ∀ i, b i ≤ k) :
    MvPowerSeries.coeff b (truncP k u : MvPowerSeries (Fin k) F) = MvPowerSeries.coeff b u := by
  classical
  rw [MvPolynomial.coeff_coe]
  simp only [truncP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; simp [hcb]
  · intro hb'
    exfalso; apply hb'
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun i => ⟨b i, Nat.lt_succ_of_le (hb i)⟩, by ext i; simp⟩

lemma coeff_mul_truncP (u : MvPowerSeries (Fin k) F) (x : MvPowerSeries (Fin k) F)
    (d : Fin k →₀ ℕ) (hd : ∀ i, d i ≤ k) :
    MvPowerSeries.coeff d (x * (truncP k u : MvPowerSeries (Fin k) F)) =
      MvPowerSeries.coeff d (x * u) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_truncP u p.2 (fun i => ?_)]
  have : p.2 i ≤ d i := by rw [← hp]; simp
  exact this.trans (hd i)


section Reg

variable {k : ℕ}


lemma algebraMap_ne_zero {d : F[X]} (h : d.eval 0 ≠ 0) : algebraMap F[X] (RatFunc F) d ≠ 0 := by
  intro h'
  have := (map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).1 h'
  simp [this] at h

/-- the subring of rational functions regular at `0` -/
def regSub (F : Type*) [Field F] : Subring (RatFunc F) where
  carrier := {x | ∃ n d : F[X], d.eval 0 ≠ 0 ∧
    x = algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n1, d1, h1, rfl⟩ ⟨n2, d2, h2, rfl⟩
    refine ⟨n1 * d2 + n2 * d1, d1 * d2, by simp [h1, h2], ?_⟩
    have e1 := algebraMap_ne_zero (F := F) h1
    have e2 := algebraMap_ne_zero (F := F) h2
    simp only [map_add, map_mul]
    field_simp
  neg_mem' := by
    rintro _ ⟨n, d, h, rfl⟩
    exact ⟨-n, d, h, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨n1, d1, h1, rfl⟩ ⟨n2, d2, h2, rfl⟩
    exact ⟨n1 * n2, d1 * d2, by simp [h1, h2], by simp [mul_div_mul_comm]⟩

def ev0Fun (x : regSub F) : F :=
  x.2.choose.eval 0 / x.2.choose_spec.choose.eval 0

lemma ev0Fun_spec (x : regSub F) (n d : F[X]) (hd : d.eval 0 ≠ 0)
    (hx : (x : RatFunc F) = algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d) :
    ev0Fun x = n.eval 0 / d.eval 0 := by
  obtain ⟨hd', hx'⟩ := x.2.choose_spec.choose_spec
  unfold ev0Fun
  set n' := x.2.choose
  set d' := x.2.choose_spec.choose
  have e1 := algebraMap_ne_zero (F := F) hd
  have e2 := algebraMap_ne_zero (F := F) hd'
  have h1 : algebraMap F[X] (RatFunc F) n / algebraMap F[X] (RatFunc F) d =
      algebraMap F[X] (RatFunc F) n' / algebraMap F[X] (RatFunc F) d' := hx.symm.trans hx'
  rw [div_eq_div_iff e1 e2] at h1
  have h2 : n * d' = n' * d := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    simpa using h1
  have h3 := congrArg (Polynomial.eval 0) h2
  simp only [eval_mul] at h3
  rw [div_eq_div_iff hd' hd]
  linear_combination (-1 : F) * h3

def ev0 : regSub F →+* F where
  toFun := ev0Fun
  map_one' := by
    rw [ev0Fun_spec (1 : regSub F) 1 1 (by simp) (by simp)]; simp
  map_zero' := by
    rw [ev0Fun_spec (0 : regSub F) 0 1 (by simp) (by simp)]; simp
  map_mul' := by
    intro x y
    obtain ⟨n1, d1, h1, hx⟩ := x.2
    obtain ⟨n2, d2, h2, hy⟩ := y.2
    rw [ev0Fun_spec x n1 d1 h1 hx, ev0Fun_spec y n2 d2 h2 hy,
      ev0Fun_spec (x * y) (n1 * n2) (d1 * d2) (by simp [h1, h2])
        (by simp [hx, hy, mul_div_mul_comm])]
    simp [mul_div_mul_comm]
  map_add' := by
    intro x y
    obtain ⟨n1, d1, h1, hx⟩ := x.2
    obtain ⟨n2, d2, h2, hy⟩ := y.2
    have e1 := algebraMap_ne_zero (F := F) h1
    have e2 := algebraMap_ne_zero (F := F) h2
    rw [ev0Fun_spec x n1 d1 h1 hx, ev0Fun_spec y n2 d2 h2 hy,
      ev0Fun_spec (x + y) (n1 * d2 + n2 * d1) (d1 * d2) (by simp [h1, h2])
        (by simp only [Subring.coe_add, hx, hy, map_add, map_mul]; field_simp)]
    simp only [eval_add, eval_mul]
    field_simp

lemma ev0_algebraMap (c : F) : ev0 (⟨algebraMap F (RatFunc F) c, ⟨Polynomial.C c, 1, by simp, by simp⟩⟩ : regSub F) = c := by
  rw [show (ev0 (⟨algebraMap F (RatFunc F) c, ⟨Polynomial.C c, 1, by simp, by simp⟩⟩ : regSub F)) =
      ev0Fun _ from rfl, ev0Fun_spec _ (Polynomial.C c) 1 (by simp) (by simp)]
  simp

lemma algebraMap_mem_regSub (c : F) : algebraMap F (RatFunc F) c ∈ regSub F :=
  ⟨Polynomial.C c, 1, by simp, by simp⟩

lemma X_mem_regSub : (RatFunc.X : RatFunc F) ∈ regSub F :=
  ⟨Polynomial.X, 1, by simp, by simp⟩

lemma ev0_X : ev0 (⟨RatFunc.X, X_mem_regSub⟩ : regSub F) = 0 := by
  rw [show (ev0 (⟨RatFunc.X, X_mem_regSub⟩ : regSub F)) = ev0Fun _ from rfl,
    ev0Fun_spec _ Polynomial.X 1 (by simp) (by simp)]
  simp

lemma rank_le_of_reg {m n : Type} [Fintype m] [Fintype n] (c : Matrix m n F)
    (Q : Matrix m n (RatFunc F))
    (hQ : ∀ i j, ∃ w ∈ regSub F, Q i j = algebraMap F (RatFunc F) (c i j) + RatFunc.X * w) :
    c.rank ≤ Q.rank := by
  classical
  choose w hw hQw using hQ
  let Qb : Matrix m n (regSub F) := fun i j =>
    ⟨algebraMap F (RatFunc F) (c i j) + RatFunc.X * w i j,
      (regSub F).add_mem (algebraMap_mem_regSub _) ((regSub F).mul_mem X_mem_regSub (hw i j))⟩
  have hev : ∀ i j, ev0 (Qb i j) = c i j := by
    intro i j
    have : Qb i j = ⟨algebraMap F (RatFunc F) (c i j), algebraMap_mem_regSub _⟩ +
        ⟨RatFunc.X, X_mem_regSub⟩ * ⟨w i j, hw i j⟩ := rfl
    rw [this, map_add, map_mul, ev0_algebraMap, ev0_X]
    simp
  have hsub : Qb.map (regSub F).subtype = Q := by
    ext i j; rw [hQw i j]; rfl
  obtain ⟨κ, _, r, s, hcard, _, hdet⟩ := exists_det_ne_zero_submatrix c
  have h1 : (Qb.submatrix r s).det ≠ 0 := by
    intro h0
    apply hdet
    have : ev0 (Qb.submatrix r s).det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det] at this
    convert this using 2
    ext i j; simp [hev]
  have h2 : (Q.submatrix r s).det ≠ 0 := by
    intro h0
    apply h1
    have : (Q.submatrix r s) = (regSub F).subtype.mapMatrix (Qb.submatrix r s) := by
      rw [← hsub]; ext i j; simp [RingHom.mapMatrix_apply]
    rw [this, ← RingHom.map_det] at h0
    exact Subtype.ext h0
  have h3 := Matrix.rank_of_det_ne_zero h2
  have h4 := Matrix.rank_submatrix_le Q r s
  omega


end Reg

end Boolean

section Entry

open Polynomial Matrix RestrictedKAP.PIT.ChenYe.Partial

variable {F : Type*} [Field F] {k : ℕ}

lemma lineEval_eq (I : Finset (Fin k)) (p : MvPolynomial (Fin k) F) :
    lineEval I p = algebraMap F[X] (RatFunc F) (lineP I p) := by
  have : (lineEval I : MvPolynomial (Fin k) F →ₐ[F] RatFunc F) =
      (IsScalarTower.toAlgHom F F[X] (RatFunc F)).comp (lineP I) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases h : i ∈ I
    · simp [lineEval, lineP, h, RatFunc.algebraMap_X]
    · simp [lineEval, lineP, h]
  exact congrArg (fun f => f p) this

lemma lineP_E_dvd (I : Finset (Fin k)) (E : MvPolynomial (Fin k) F)
    (hE : ∀ d : Fin k →₀ ℕ, (d.sum fun _ e => e) ≤ k → E.coeff d = 0) :
    (Polynomial.X : F[X]) ^ (k + 1) ∣ lineP I E := by
  classical
  rw [MvPolynomial.as_sum E, map_sum]
  refine Finset.dvd_sum fun v hv => ?_
  rw [lineP_monomial]
  split_ifs
  · have hv' : ¬ ((v.sum fun _ e => e) ≤ k) := fun h => by
      have := hE v h
      rw [MvPolynomial.mem_support_iff] at hv
      exact hv this
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  · exact dvd_zero _

lemma psi_decomp (p : MvPolynomial (Fin k) F) :
    ∃ q : F[X], psi p = Polynomial.X ^ k * (Polynomial.C (p.coeff (oneV k)) + Polynomial.X * q) := by
  obtain ⟨h1, h2⟩ := psi_spec p
  have hdvd : (Polynomial.X : F[X]) ^ k ∣ psi p := (Polynomial.X_pow_dvd_iff).2 h1
  obtain ⟨q', hq'⟩ := hdvd
  have h0 : q'.coeff 0 = p.coeff (oneV k) := by
    rw [← h2, hq', Polynomial.coeff_X_pow_mul']; simp
  refine ⟨q'.divX, ?_⟩
  rw [hq']
  congr 1
  have := Polynomial.divX_mul_X_add q'
  rw [← h0]
  rw [← this]
  simp [mul_comm, add_comm]

lemma sum_le_of_apply (d : Fin k →₀ ℕ) (i : Fin k) : d i ≤ d.sum fun _ e => e := by
  by_cases h : i ∈ d.support
  · exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) h
  · simp at h; simp [h]

lemma entry_expansion (g h : MvPolynomial (Fin k) F) (h0 : MvPolynomial.constantCoeff h ≠ 0) :
    ∃ w ∈ regSub F, ∑ I : Finset (Fin k), ((-1 : RatFunc F) ^ (k - I.card)) *
        (lineEval I g / lineEval I h) =
      RatFunc.X ^ k * (algebraMap F (RatFunc F) (sqfreeCoeff Finset.univ
          ((g : MvPowerSeries (Fin k) F) * (h : MvPowerSeries (Fin k) F)⁻¹)) + RatFunc.X * w) := by
  classical
  set u : MvPowerSeries (Fin k) F := (h : MvPowerSeries (Fin k) F)⁻¹ with hu_def
  have hu : (h : MvPowerSeries (Fin k) F) * u = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      simpa [MvPolynomial.constantCoeff_eq] using h0)
  set ht := truncP k u with hht
  set P := g * ht with hP
  set E := h * ht - 1 with hE_def
  have hc : sqfreeCoeff Finset.univ ((g : MvPowerSeries (Fin k) F) * u) = P.coeff (oneV k) := by
    have h1 : sqfreeCoeff Finset.univ ((g : MvPowerSeries (Fin k) F) * u) =
        MvPowerSeries.coeff (oneV k) ((g : MvPowerSeries (Fin k) F) * u) := rfl
    rw [h1, ← coeff_mul_truncP u _ (oneV k) (fun i => by
      rw [oneV_apply]; exact Nat.one_le_iff_ne_zero.2 (by have := i.2; omega)),
      ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe]
  have hE : ∀ d : Fin k →₀ ℕ, (d.sum fun _ e => e) ≤ k → E.coeff d = 0 := by
    intro d hd
    have hdi : ∀ i, d i ≤ k := fun i => (sum_le_of_apply d i).trans hd
    have : MvPowerSeries.coeff d (E : MvPowerSeries (Fin k) F) = 0 := by
      have hcoe : (E : MvPowerSeries (Fin k) F) = (h : MvPowerSeries (Fin k) F) * ht - 1 := by
        have := map_sub MvPolynomial.coeToMvPowerSeries.ringHom (h * ht) 1
        simpa [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul, hE_def] using this
      rw [hcoe, map_sub, coeff_mul_truncP u _ d hdi, hu, sub_self]
    rwa [MvPolynomial.coeff_coe] at this
  have hdiv : ∀ I, ∃ e : F[X], lineP I E = Polynomial.X ^ (k + 1) * e := fun I =>
    lineP_E_dvd I E hE
  choose e he using hdiv
  have hh : ∀ I, algebraMap F[X] (RatFunc F) (lineP I h) ≠ 0 := fun I =>
    algebraMap_ne_zero (by rw [eval_zero_lineP]; exact h0)
  have hhE : ∀ I, lineP I h * lineP I ht - 1 = Polynomial.X ^ (k + 1) * e I := by
    intro I
    rw [← he I, hE_def, map_sub, map_mul, map_one]
  have hterm : ∀ I : Finset (Fin k), lineEval I g / lineEval I h =
      algebraMap F[X] (RatFunc F) (lineP I P) -
        RatFunc.X ^ (k + 1) * (algebraMap F[X] (RatFunc F) (lineP I g * e I) /
          algebraMap F[X] (RatFunc F) (lineP I h)) := by
    intro I
    rw [lineEval_eq, lineEval_eq, hP, map_mul]
    have hb := hh I
    have hE' := congrArg (algebraMap F[X] (RatFunc F)) (hhE I)
    simp only [map_sub, map_mul, map_one, map_pow, RatFunc.algebraMap_X] at hE' ⊢
    field_simp
    linear_combination (-(algebraMap F[X] (RatFunc F) (lineP I g))) * hE'
  obtain ⟨q, hq⟩ := psi_decomp P
  refine ⟨algebraMap F[X] (RatFunc F) q -
    ∑ I : Finset (Fin k), ((-1 : RatFunc F) ^ (k - I.card)) *
      (algebraMap F[X] (RatFunc F) (lineP I g * e I) / algebraMap F[X] (RatFunc F) (lineP I h)),
    ?_, ?_⟩
  · refine (regSub F).sub_mem ⟨q, 1, by simp, by simp⟩ ?_
    refine (regSub F).sum_mem fun I _ => (regSub F).mul_mem ?_ ?_
    · exact (regSub F).pow_mem ((regSub F).neg_mem ((regSub F).one_mem)) _
    · exact ⟨lineP I g * e I, lineP I h, by rw [eval_zero_lineP]; exact h0, rfl⟩
  · simp_rw [hterm]
    have hsgn : ∀ n : ℕ, ((-1 : RatFunc F) ^ n) = algebraMap F (RatFunc F) ((-1 : F) ^ n) := by
      intro n; simp
    have hsm : ∀ (a : F) (q : F[X]), algebraMap F[X] (RatFunc F) (a • q) =
        algebraMap F (RatFunc F) a * algebraMap F[X] (RatFunc F) q := by
      intro a q
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    have hC : ∀ a : F, RatFunc.C a = algebraMap F (RatFunc F) a := fun a => by
      rw [RatFunc.algebraMap_eq_C]
    have hpsi : ∑ I : Finset (Fin k), ((-1 : RatFunc F) ^ (k - I.card)) *
        algebraMap F[X] (RatFunc F) (lineP I P) =
        algebraMap F[X] (RatFunc F) (psi P) := by
      unfold psi
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hsgn, hsm]
    have hq' := congrArg (algebraMap F[X] (RatFunc F)) hq
    simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at hq'
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [hC] at hq'
    rw [hpsi, hq', hc]
    have : ∀ I : Finset (Fin k), (-1 : RatFunc F) ^ (k - I.card) *
        (RatFunc.X ^ (k + 1) * (algebraMap F[X] (RatFunc F) (lineP I g * e I) /
          algebraMap F[X] (RatFunc F) (lineP I h))) =
        RatFunc.X ^ (k + 1) * ((-1 : RatFunc F) ^ (k - I.card) *
          (algebraMap F[X] (RatFunc F) (lineP I g * e I) / algebraMap F[X] (RatFunc F) (lineP I h))) :=
      fun I => by ring
    simp_rw [this]
    rw [← Finset.mul_sum]
    ring

end Entry

section BooleanMain

open Polynomial Matrix RestrictedKAP.PIT.ChenYe.Partial

lemma rank_add_le' {K : Type*} [Field K] {m n : Type} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_span_range_row, ← finrank_span_range_row, ← finrank_span_range_row]
  have h : Submodule.span K (Set.range (A + B).row) ≤
      Submodule.span K (Set.range A.row) ⊔ Submodule.span K (Set.range B.row) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have : (A + B).row j = A.row j + B.row j := rfl
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_sum_le {K : Type*} [Field K] {m n ι : Type} [Fintype m] [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n K) : (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

theorem lem_boolean_proof {F : Type*} [Field F] {k m n : ℕ} (R : RatMat F k m n) :
    ((R.coeffMat Finset.univ).rank : ℝ) ≤ ∑ I : Finset (Fin k), ((R.onLine I).rank : ℝ) := by
  classical
  have hent := fun i j => entry_expansion (R.g i j) (R.h i j) (R.h0 i j)
  choose w hw hsum using hent
  let c := R.coeffMat Finset.univ
  let Q : Matrix (Fin m) (Fin n) (RatFunc F) :=
    ∑ I : Finset (Fin k), ((-1 : RatFunc F) ^ (k - I.card)) • R.onLine I
  have hXk : (RatFunc.X : RatFunc F) ^ k ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  let Q' : Matrix (Fin m) (Fin n) (RatFunc F) :=
    fun i j => algebraMap F (RatFunc F) (c i j) + RatFunc.X * w i j
  have hQ : Q = ((RatFunc.X : RatFunc F) ^ k) • Q' := by
    ext i j
    have := hsum i j
    simp only [Q, Q', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Finset.sum_congr rfl (fun I _ => rfl)] 
    exact this
  have h1 : c.rank ≤ Q'.rank := rank_le_of_reg c Q' fun i j => ⟨w i j, hw i j, rfl⟩
  have h2 : Q.rank = Q'.rank := by
    rw [hQ]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hXk)
  have h3 : Q.rank ≤ ∑ I : Finset (Fin k), (R.onLine I).rank := by
    refine (rank_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun I _ => ?_
    refine le_of_eq (Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ?_))
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have : c.rank ≤ ∑ I : Finset (Fin k), (R.onLine I).rank := h1.trans (h2 ▸ h3)
  exact_mod_cast this

end BooleanMain

section SchurMain

open Polynomial Matrix RestrictedKAP.PIT.ChenYe.Partial

variable {F : Type*} [Field F] {k : ℕ}

lemma schur_rank_le {K : Type*} [Field K] {ι p q : Type} [Fintype ι] [DecidableEq ι] [Fintype p]
    [Fintype q]
    (A : Matrix ι ι K) (B : Matrix ι q K) (C : Matrix p ι K) (D : Matrix p q K)
    (hA : A.det ≠ 0) :
    (D - C * ((A.det)⁻¹ • A.adjugate) * B).rank + Fintype.card ι ≤
      (Matrix.fromBlocks A B C D).rank := by
  classical
  set Ai : Matrix ι ι K := (A.det)⁻¹ • A.adjugate with hAi
  have hAAi : A * Ai = 1 := by
    rw [hAi, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hA, one_smul]
  have hAiA : Ai * A = 1 := by
    rw [hAi, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hA, one_smul]
  set S := D - C * Ai * B with hS
  -- reduction to the block diagonal matrix
  have hdiag : Matrix.fromBlocks A 0 0 S =
      Matrix.fromBlocks 1 0 (-(C * Ai)) 1 * Matrix.fromBlocks A B C D *
        Matrix.fromBlocks 1 (-(Ai * B)) 0 1 := by
    simp only [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j)
    · simp
    · simp [hS, Matrix.mul_assoc, ← Matrix.mul_assoc A Ai B, hAAi]
    · simp [Matrix.mul_assoc, ← Matrix.mul_assoc C Ai A, hAiA]
    · simp [hS, hAiA, Matrix.mul_assoc]; abel
  have hle : (Matrix.fromBlocks A 0 0 S).rank ≤ (Matrix.fromBlocks A B C D).rank := by
    rw [hdiag]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  obtain ⟨κ, _, r, s, hcard, _, hdet⟩ := exists_det_ne_zero_submatrix S
  have hsub : (Matrix.fromBlocks A 0 0 S).submatrix (Sum.map id r) (Sum.map id s) =
      Matrix.fromBlocks A 0 0 (S.submatrix r s) := by
    ext (i | i) (j | j) <;> simp
  have hdet2 : ((Matrix.fromBlocks A 0 0 S).submatrix (Sum.map id r) (Sum.map id s)).det ≠ 0 := by
    rw [hsub, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hA hdet
  have h3 := Matrix.rank_of_det_ne_zero hdet2
  have h4 := Matrix.rank_submatrix_le (Matrix.fromBlocks A 0 0 S) (Sum.map id r) (Sum.map id s)
  rw [Fintype.card_sum] at h3
  omega

lemma natDegree_lineP_le (I : Finset (Fin k)) (p : MvPolynomial (Fin k) F)
    (hp : ∀ v, p.degreeOf v ≤ 1) : (lineP I p).natDegree ≤ I.card := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [lineP_monomial]
  split_ifs with h
  · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have h1 : ∀ i, d i ≤ 1 := fun i => (MvPolynomial.monomial_le_degreeOf i hd).trans (hp i)
    calc (d.sum fun _ e => e) = ∑ i ∈ d.support, d i := rfl
      _ ≤ ∑ _i ∈ d.support, 1 := Finset.sum_le_sum fun i _ => h1 i
      _ = d.support.card := by simp
      _ ≤ I.card := Finset.card_le_card h
  · simp

lemma sum_card_finset (k : ℕ) : ∑ I : Finset (Fin k), (I.card : ℝ) = k * 2 ^ (k - 1) := by
  classical
  have h1 : ∀ i : Fin k, ((Finset.univ : Finset (Finset (Fin k))).filter (fun I => i ∈ I)).card =
      2 ^ (k - 1) := by
    intro i
    have : (Finset.univ.filter (fun I : Finset (Fin k) => i ∈ I)).card =
        (Finset.univ.erase i).powerset.card := by
      refine Finset.card_nbij' (fun I => I.erase i) (fun J => insert i J) ?_ ?_ ?_ ?_
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hI
        simp [Finset.mem_powerset, Finset.erase_subset_erase]
      · intro J hJ
        simp only [Finset.mem_coe, Finset.mem_powerset] at hJ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_insert_self _ _
      · intro I hI
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hI
        simp [Finset.insert_erase hI]
      · intro J hJ
        simp only [Finset.mem_coe, Finset.mem_powerset] at hJ
        have : i ∉ J := fun h => by simpa using hJ h
        simp [Finset.erase_insert this]
    rw [this, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have h2 := Finset.sum_card (B := (Finset.univ : Finset (Finset (Fin k)))) (n := 2 ^ (k - 1)) h1
  have h3 : ∑ I : Finset (Fin k), (I.card : ℝ) = ((∑ I : Finset (Fin k), I.card : ℕ) : ℝ) := by
    push_cast; rfl
  rw [h3, h2]
  simp [mul_comm]

end SchurMain

section SchurFinal

open Polynomial Matrix RestrictedKAP.PIT.ChenYe.Partial

variable {F : Type*} [Field F] {k : ℕ}

lemma eval_lineP (I : Finset (Fin k)) (a : F) (p : MvPolynomial (Fin k) F) :
    (lineP I p).eval a = MvPolynomial.aeval (fun i => if i ∈ I then a else (0 : F)) p := by
  have h1 : (Polynomial.aeval a) (lineP I p) =
      MvPolynomial.aeval (fun i => Polynomial.aeval a
        (if i ∈ I then (Polynomial.X : F[X]) else 0)) p := by
    unfold lineP
    exact MvPolynomial.comp_aeval_apply _ _ _
  have h2 : (fun i => Polynomial.aeval a (if i ∈ I then (Polynomial.X : F[X]) else 0)) =
      fun i => if i ∈ I then a else (0 : F) := by
    funext i; by_cases h : i ∈ I <;> simp [h]
  rw [h2] at h1
  simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using h1

theorem lem_schur_coefficient_proof {ℓ m' n' : ℕ} (hk : 1 ≤ k) (Δ : Finset F) (h0 : (0 : F) ∈ Δ)
    (hΔ : k < Δ.card)
    (A : Matrix (Fin ℓ) (Fin ℓ) (MvPolynomial (Fin k) F))
    (B : Matrix (Fin ℓ) (Fin n') (MvPolynomial (Fin k) F))
    (C : Matrix (Fin m') (Fin ℓ) (MvPolynomial (Fin k) F))
    (D : Matrix (Fin m') (Fin n') (MvPolynomial (Fin k) F))
    (hdeg : ∀ i j v, ((Matrix.fromBlocks A B C D) i j).degreeOf v ≤ 1)
    (hA : MvPolynomial.constantCoeff A.det ≠ 0)
    (hℓ : ((Matrix.fromBlocks A B C D).map MvPolynomial.constantCoeff).rank = ℓ)
    (hrk : ∀ a ∈ Δ, ∀ I : Finset (Fin k), I.Nonempty →
      ((Matrix.fromBlocks A B C D).map
        (MvPolynomial.aeval fun i => if i ∈ I then a else (0 : F))).rank ≤ ℓ) :
    (((schurRat A B C D hA).coeffMat Finset.univ).rank : ℝ) ≤
      k * 2 ^ (k - 1) * ℓ / ((Δ.card : ℝ) - k) := by
  classical
  have hδ : (0 : ℝ) < (Δ.card : ℝ) - k := by
    have : (k : ℝ) < Δ.card := by exact_mod_cast hΔ
    linarith
  set L := Matrix.fromBlocks A B C D with hL
  have hbool := lem_boolean_proof (schurRat A B C D hA)
  have hI : ∀ I : Finset (Fin k),
      (((schurRat A B C D hA).onLine I).rank : ℝ) ≤ I.card * ℓ / ((Δ.card : ℝ) - k) := by
    intro I
    have hIk : I.card ≤ k := by simpa using Finset.card_le_univ I
    -- the Schur complement over `F(t)`
    let ev : MvPolynomial (Fin k) F →+* RatFunc F := (lineEval I : MvPolynomial (Fin k) F →ₐ[F] RatFunc F).toRingHom
    have hev : ∀ p, ev p = lineEval I p := fun p => rfl
    set A' := A.map ev with hA'
    have hdetev : ev A.det = A'.det := by
      have e := RingHom.map_det ev A
      exact e
    have hdetA : A'.det ≠ 0 := by
      rw [← hdetev, hev, lineEval_eq]
      exact algebraMap_ne_zero (by rw [eval_zero_lineP]; exact hA)
    have e2 : (schurRat A B C D hA).g.map ev =
        A'.det • D.map ev - (C.map ev) * A'.adjugate * (B.map ev) := by
      have : (schurRat A B C D hA).g = A.det • D - C * A.adjugate * B := rfl
      have hadj : A.adjugate.map ev = A'.adjugate := RingHom.map_adjugate ev A
      have hs : (A.det • D).map ev = ev A.det • D.map ev := by ext i j; simp
      rw [this, Matrix.map_sub (hf := fun a b => map_sub ev a b), hs, Matrix.map_mul (f := ev), Matrix.map_mul (f := ev),
        hdetev, hadj]
    have honline : (schurRat A B C D hA).onLine I =
        D.map ev - (C.map ev) * ((A'.det)⁻¹ • A'.adjugate) * (B.map ev) := by
      have e1 : (schurRat A B C D hA).onLine I = (A'.det)⁻¹ • ((schurRat A B C D hA).g.map ev) := by
        ext i j
        simp [RatMat.onLine, schurRat, div_eq_inv_mul, ← hdetev, hev]
      rw [e1, e2, smul_sub, smul_smul, inv_mul_cancel₀ hdetA, one_smul, Matrix.mul_smul,
        Matrix.smul_mul]
    have hS := schur_rank_le A' (B.map ev) (C.map ev) (D.map ev) hdetA
    rw [← honline, Fintype.card_fin] at hS
    have hLev : L.map ev = (L.map (lineP I)).map (algebraMap F[X] (RatFunc F)) := by
      ext i j; simp [hev, lineEval_eq]
    have hfb : Matrix.fromBlocks A' (B.map ev) (C.map ev) (D.map ev) = L.map ev := by
      rw [hL, Matrix.fromBlocks_map]
    rw [hfb, hLev] at hS
    -- the polynomial matrix, reindexed to `Fin`
    let e1 : Fin (ℓ + m') ≃ Fin ℓ ⊕ Fin m' := finSumFinEquiv.symm
    let e2' : Fin (ℓ + n') ≃ Fin ℓ ⊕ Fin n' := finSumFinEquiv.symm
    let M : Matrix (Fin (ℓ + m')) (Fin (ℓ + n')) F[X] := (L.map (lineP I)).submatrix e1 e2'
    have hMrank : (M.map (algebraMap F[X] (RatFunc F))).rank =
        ((L.map (lineP I)).map (algebraMap F[X] (RatFunc F))).rank := by
      have : M.map (algebraMap F[X] (RatFunc F)) =
          ((L.map (lineP I)).map (algebraMap F[X] (RatFunc F))).submatrix e1 e2' := rfl
      rw [this]
      exact Matrix.rank_submatrix _ _ _
    have hIδ : I.card < Δ.card := lt_of_le_of_lt hIk hΔ
    have hline := lem_line_proof M Δ I.card ℓ hIδ
      (fun i j => natDegree_lineP_le I _ (hdeg _ _))
      (fun a ha => by
        have hM : M.map (Polynomial.eval a) =
            (L.map (MvPolynomial.aeval fun i => if i ∈ I then a else (0 : F))).submatrix e1 e2' := by
          ext i j; simp [M, eval_lineP]
        rw [hM, Matrix.rank_submatrix]
        by_cases hI0 : I.Nonempty
        · exact hrk a ha I hI0
        · rw [Finset.not_nonempty_iff_eq_empty] at hI0
          subst hI0
          have : (L.map (MvPolynomial.aeval fun i => if i ∈ (∅ : Finset (Fin k)) then a else (0 : F))) =
              L.map MvPolynomial.constantCoeff := by
            ext i j; simp
          rw [this, hℓ])
    rw [hMrank] at hline
    have hS' : (((schurRat A B C D hA).onLine I).rank : ℝ) ≤
        (((L.map (lineP I)).map (algebraMap F[X] (RatFunc F))).rank : ℝ) - ℓ := by
      have : (((schurRat A B C D hA).onLine I).rank : ℝ) + ℓ ≤
          (((L.map (lineP I)).map (algebraMap F[X] (RatFunc F))).rank : ℝ) := by exact_mod_cast hS
      linarith
    refine hS'.trans (hline.trans ?_)
    have hIδ' : (0 : ℝ) < (Δ.card : ℝ) - I.card := by
      have : (I.card : ℝ) < Δ.card := by exact_mod_cast hIδ
      linarith
    have hIk' : (I.card : ℝ) ≤ k := by exact_mod_cast hIk
    have hnn : (0 : ℝ) ≤ I.card * ℓ := by positivity
    exact div_le_div_of_nonneg_left hnn hδ (by linarith)
  refine hbool.trans ?_
  calc ∑ I : Finset (Fin k), (((schurRat A B C D hA).onLine I).rank : ℝ)
      ≤ ∑ I : Finset (Fin k), (I.card : ℝ) * ℓ / ((Δ.card : ℝ) - k) := Finset.sum_le_sum fun I _ => hI I
    _ = k * 2 ^ (k - 1) * ℓ / ((Δ.card : ℝ) - k) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_card_finset]

end SchurFinal

section Refine

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]

/-- Multilinear expansion: the form `g` on `J` evaluated at points of `span {a i, b i}`. -/
lemma form_span_zero {g : (∀ i, G i) → ZMod p} {J : Finset ι} (hg : IsFormOn p J g)
    (a b c : ∀ i, G i)
    (hc : ∀ i ∈ J, c i ∈ Submodule.span (ZMod p) {a i, b i})
    (h : ∀ K : Finset ι, K ⊆ J → g (fun i => if i ∈ K then b i else a i) = 0) :
    g (fun i => if i ∈ J then c i else a i) = 0 := by
  have key : ∀ S : Finset ι, S ⊆ J → ∀ K : Finset ι, K ⊆ J → Disjoint S K →
      g (fun i => if i ∈ S then c i else if i ∈ K then b i else a i) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ K hK _
      simpa using h K hK
    | insert i S hi ih =>
      intro hS K hK hd
      have hiJ : i ∈ J := hS (Finset.mem_insert_self _ _)
      have hSJ : S ⊆ J := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have hiK : i ∉ K := Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _)
      obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 (hc i hiJ)
      -- base point
      set x : ∀ j, G j := fun j => if j ∈ S then c j else if j ∈ K then b j else a j with hx
      have e0 : (fun j => if j ∈ insert i S then c j else if j ∈ K then b j else a j) =
          Function.update x i (c i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hx, Function.update_of_ne hj, Finset.mem_insert, hj]
      rw [e0, ← hst]
      have hsm : g (Function.update x i (s • a i + t • b i)) =
          s * g (Function.update x i (a i)) + t * g (Function.update x i (b i)) := by
        rw [hg.2 i hiJ x (s • a i) (t • b i), hg.map_update_smul hiJ x s (a i),
          hg.map_update_smul hiJ x t (b i)]
      rw [hsm]
      have h1 : g (Function.update x i (a i)) = 0 := by
        have := ih hSJ K hK (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd)
        have e : Function.update x i (a i) = fun j => if j ∈ S then c j else if j ∈ K then b j else a j := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hx, hi, hiK]
          · simp [hx, Function.update_of_ne hj]
        rw [e]; exact this
      have h2 : g (Function.update x i (b i)) = 0 := by
        have := ih hSJ (insert i K) (Finset.insert_subset hiJ hK)
          (Finset.disjoint_insert_right.2 ⟨hi, Finset.disjoint_of_subset_left
            (Finset.subset_insert _ _) hd⟩)
        have e : Function.update x i (b i) = fun j => if j ∈ S then c j else if j ∈ insert i K then b j else a j := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hx, hi]
          · simp [hx, Function.update_of_ne hj, hj]
        rw [e]; exact this
      rw [h1, h2]; simp
  have := key J (Finset.Subset.refl _) ∅ (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  simpa using this

variable [Fintype ι]

theorem lem_refine_proof (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {s : ℕ}
    (Γ : MixedLinearMap p G s) (J : Finset ι) (hJ : ∀ j, Γ.supp j ⊆ J) (a : ∀ i, G i)
    (ha : a ∈ Γ.zeroSet) :
    ∃ (s' : ℕ) (Γa : MixedLinearMap p G s'), s' ≤ (2 ^ J.card - 1) * s ∧
      (∀ j, Γa.supp j ⊆ J) ∧ (Γ.IsHomogeneous → Γa.IsHomogeneous) ∧
      Γa.zeroSet ⊆ Γ.zeroSet ∧
      ∀ b ∈ Γa.zeroSet, ∀ c : ∀ i, G i,
        (∀ i ∈ J, c i ∈ Submodule.span (ZMod p) {a i, b i}) → c ∈ Γ.zeroSet := by
  classical
  let N : Finset (Finset ι) := J.powerset.filter Finset.Nonempty
  have hNcard : N.card = 2 ^ J.card - 1 := by
    have : N = J.powerset.erase ∅ := by
      ext K
      simp only [N, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
        Finset.nonempty_iff_ne_empty]
      tauto
    rw [this, Finset.card_erase_of_mem (by simp), Finset.card_powerset]
  let e : Fin (2 ^ J.card - 1) ≃ N := (Fintype.equivFinOfCardEq (by simp [hNcard])).symm
  let idx : Fin ((2 ^ J.card - 1) * s) ≃ Fin (2 ^ J.card - 1) × Fin s := finProdFinEquiv.symm
  let K : Fin ((2 ^ J.card - 1) * s) → Finset ι := fun m => (e (idx m).1).1
  let f : Fin ((2 ^ J.card - 1) * s) → Fin s := fun m => (idx m).2
  have hK : ∀ m, K m ⊆ J ∧ (K m).Nonempty := fun m => by
    have h : (e (idx m).1).1 ∈ J.powerset.filter Finset.Nonempty := (e (idx m).1).2
    rw [Finset.mem_filter, Finset.mem_powerset] at h
    exact h
  have upd : ∀ (m) (x : ∀ i, G i) (i : ι) (v : G i), i ∈ K m →
      (K m).piecewise (Function.update x i v) a = Function.update ((K m).piecewise x a) i v := by
    intro m x i v hi
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · by_cases hjK : j ∈ K m <;> simp [Finset.piecewise, hjK, Function.update_of_ne hj]
  let Γa : MixedLinearMap p G ((2 ^ J.card - 1) * s) :=
    { supp := K
      comp := fun m x => if K m ⊆ Γ.supp (f m) then Γ.comp (f m) ((K m).piecewise x a) else 0
      isFormOn := fun m => by
        by_cases hKs : K m ⊆ Γ.supp (f m)
        · simp only [hKs, if_true]
          refine ⟨fun y y' h => (Γ.isFormOn (f m)).1 _ _ fun i _ => ?_, fun i hi y u v => ?_⟩
          · by_cases hiK : i ∈ K m
            · simp [Finset.piecewise_eq_of_mem _ _ _ hiK, h i hiK]
            · simp [Finset.piecewise_eq_of_notMem _ _ _ hiK]
          · simp only [upd m _ i _ hi]
            exact (Γ.isFormOn (f m)).2 i (hKs hi) _ u v
        · simp only [hKs, if_false]
          exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩ }
  -- the equation for `K = supp j` of the original component `j`
  have hmem : ∀ j : Fin s, (Γ.supp j).Nonempty → ∃ m, f m = j ∧ K m = Γ.supp j := by
    intro j hne
    have hN : Γ.supp j ∈ N := by
      simp only [N, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJ j, hne⟩
    have hidx : idx (idx.symm ((e.symm ⟨Γ.supp j, hN⟩), j)) = ((e.symm ⟨Γ.supp j, hN⟩), j) :=
      idx.apply_symm_apply _
    refine ⟨idx.symm ((e.symm ⟨Γ.supp j, hN⟩), j), ?_, ?_⟩ <;> simp [f, K, hidx]
  have hconst : ∀ j : Fin s, Γ.supp j = ∅ → Γ.comp j a = 0 := fun j _ => ha j
  have hsupp0 : ∀ (j : Fin s), Γ.supp j = ∅ → ∀ x, Γ.comp j x = 0 := by
    intro j hj x
    rw [(Γ.isFormOn j).1 x a (by simp [hj])]
    exact ha j
  have hpw : ∀ j (x : ∀ i, G i), Γ.comp j ((Γ.supp j).piecewise x a) = Γ.comp j x :=
    fun j x => (Γ.isFormOn j).1 _ _ fun i hi => by simp [Finset.piecewise_eq_of_mem _ _ _ hi]
  refine ⟨(2 ^ J.card - 1) * s, Γa, le_of_eq rfl, fun m => (hK m).1, ?_, ?_, ?_⟩
  · intro _ m; exact (hK m).2
  · intro x hx j
    by_cases hne : (Γ.supp j).Nonempty
    · obtain ⟨m, hm1, hm2⟩ := hmem j hne
      have := hx m
      simp only [Γa, hm1, hm2, subset_refl, if_true] at this
      rw [← hpw j x]; rw [hm2] at this
      exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hsupp0 j hne x
  · intro b hb c hc j
    have hg := Γ.isFormOn j
    have h0 : ∀ K' : Finset ι, K' ⊆ Γ.supp j →
        Γ.comp j (fun i => if i ∈ K' then b i else a i) = 0 := by
      intro K'
      intro hK'
      by_cases hne : K'.Nonempty
      · have hN : K' ∈ N := by
          simp only [N, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hK'.trans (hJ j), hne⟩
        have := hb (idx.symm ((e.symm ⟨K', hN⟩), j))
        have hidx : idx (idx.symm ((e.symm ⟨K', hN⟩), j)) = ((e.symm ⟨K', hN⟩), j) :=
          idx.apply_symm_apply _
        have hKK : K (idx.symm ((e.symm ⟨K', hN⟩), j)) = K' := by simp [K, hidx]
        have hff : f (idx.symm ((e.symm ⟨K', hN⟩), j)) = j := by simp [f, hidx]
        simp only [Γa] at this
        rw [hKK, hff] at this
        have h2 : Γ.comp j (K'.piecewise b a) = 0 := by simpa [hK'] using this
        exact h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simpa using ha j
    have := form_span_zero hg a b c (fun i hi => hc i (hJ j hi)) h0
    rw [← this]
    exact (hg.1 _ _ fun i hi => by simp [hi]).symm

end Refine




end RestrictedKAP.PIT.ChenYe.Schur
