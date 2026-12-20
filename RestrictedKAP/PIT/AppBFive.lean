module

public import RestrictedKAP.PIT.AppBHeight
public import RestrictedKAP.PIT.AppBBlocks

/-!
# Lemma B.5 for `d` blocks (`appB5_d`)

Proof of `RestrictedKAP.PIT.AppBSteps.appB5_d`: mixed directional derivative in the `d` blocks,
random polynomial arcs over `GaloisField p m`, Lemma B.4 (`appB_4`) and projection to `F_p`.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace RestrictedKAP.PIT.AppBSteps.Five
open RestrictedKAP.PIT MSAux


/-! ## Part A: the order bound `(**)` for random polynomial arcs -/

section Arcs

variable {K : Type} [Field K] {σ : Type}

/-- `h ↦ h(tZ)`. -/
def scl : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun x => Polynomial.X * Polynomial.C (MvPolynomial.X x))

theorem scl_monomial (s : σ →₀ ℕ) (c : K) :
    scl (MvPolynomial.monomial s c) =
      Polynomial.X ^ s.degree * Polynomial.C (MvPolynomial.monomial s c) := by
  simp only [scl, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.comp_apply]
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  simp only [Finsupp.degree_apply, map_mul, map_prod, map_pow]
  ring

theorem scl_coeff (h : MvPolynomial σ K) (i : ℕ) :
    (scl h).coeff i = MvPolynomial.homogeneousComponent i h := by
  induction h using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [scl_monomial, Polynomial.coeff_X_pow_mul', MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : s.degree = i
    · subst h; simp
    · have h' : ¬ s.degree ≤ i ∨ i - s.degree ≠ 0 ∨ True := Or.inr (Or.inr trivial)
      by_cases h2 : s.degree ≤ i
      · have : i - s.degree ≠ 0 := by omega
        simp [h2, Polynomial.coeff_C, this, Ne.symm h]
      · simp [h2, Ne.symm h]
  | add p q hp hq => simp [hp, hq]

/-- `G ↦ G(t, a + tZ)`. -/
def stp (a : σ → K) : Polynomial (MvPolynomial σ K) →+* Polynomial (MvPolynomial σ K) :=
  Polynomial.eval₂RingHom (scl.comp (shiftPoly a).toRingHom) Polynomial.X

theorem stp_coeff (a : σ → K) (G : Polynomial (MvPolynomial σ K)) (i : ℕ) :
    (stp a G).coeff i = ∑ k ∈ Finset.range (i + 1),
      MvPolynomial.homogeneousComponent (i - k) (shiftPoly a (G.coeff k)) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, Finset.sum_add_distrib]
  | monomial k0 c =>
    have e : stp a (Polynomial.monomial k0 c) = scl (shiftPoly a c) * Polynomial.X ^ k0 := by
      simp [stp, Polynomial.eval₂_monomial]
    rw [e, Polynomial.coeff_mul_X_pow', scl_coeff]
    by_cases hk : k0 ≤ i
    · rw [if_pos hk, Finset.sum_eq_single_of_mem k0 (Finset.mem_range.2 (by omega))]
      · simp
      · intro b _ hb
        simp [Polynomial.coeff_monomial, Ne.symm hb]
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      have : k0 ≠ b := by have := Finset.mem_range.1 hb; omega
      simp [Polynomial.coeff_monomial, this]

theorem stp_coeff_deg (a : σ → K) (G : Polynomial (MvPolynomial σ K)) (i : ℕ) :
    ((stp a G).coeff i).totalDegree ≤ i := by
  rw [stp_coeff]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact ((MvPolynomial.homogeneousComponent_isHomogeneous _ _).totalDegree_le).trans (Nat.sub_le _ _)

theorem stp_coeff_ne (a : σ → K) (G : Polynomial (MvPolynomial σ K)) (hG : G ≠ 0) :
    (stp a G).coeff (G.natTrailingDegree + ordMin (shiftPoly a (G.coeff G.natTrailingDegree))) ≠ 0 := by
  set k0 := G.natTrailingDegree with hk0
  set h := shiftPoly a (G.coeff k0) with hh
  set u := ordMin h with hu
  have hc : G.coeff k0 ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.2 hG
  have hne : h ≠ 0 := fun h0 => hc (shiftPoly_injective a (by simpa using h0))
  intro h0
  have h1 := congrArg (MvPolynomial.homogeneousComponent u) h0
  rw [stp_coeff, map_sum, map_zero, Finset.sum_eq_single_of_mem k0 (Finset.mem_range.2 (by omega))] at h1
  · rw [show k0 + u - k0 = u by omega, MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _), if_pos rfl] at h1
    obtain ⟨α, hα, hαu⟩ := exists_ordMin h hne
    have := (MvPolynomial.ext_iff.1 h1) α
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hαu] at this
    exact (MvPolynomial.mem_support_iff.1 hα) (by simpa using this)
  · intro b hb hbk
    rcases lt_or_gt_of_ne hbk with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt]; simp
    · have := Finset.mem_range.1 hb
      rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _), if_neg (by omega)]

theorem stp_injective (a : σ → K) : Function.Injective (stp (σ := σ) a) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  by_contra hne
  exact stp_coeff_ne a G hne (by rw [hG]; simp)

/-- The arc `A(t) = ∑_{j<N} a_j t^j`. -/
def arcP {N : ℕ} (A : Fin N → σ → K) (x : σ) : Polynomial K :=
  ∑ j : Fin N, Polynomial.C (A j x) * Polynomial.X ^ (j : ℕ)

theorem arcP_cons {N : ℕ} (a : σ → K) (A : Fin N → σ → K) (x : σ) :
    arcP (Fin.cons a A : Fin (N + 1) → σ → K) x = Polynomial.C (a x) + Polynomial.X * arcP A x := by
  simp only [arcP, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `G ↦ G(t, A(t) + t^N Z)`. -/
def Sub {N : ℕ} (A : Fin N → σ → K) :
    Polynomial (MvPolynomial σ K) →+* Polynomial (MvPolynomial σ K) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun x => (arcP A x).map MvPolynomial.C + Polynomial.X ^ N * Polynomial.C (MvPolynomial.X x)))
    Polynomial.X

theorem Sub_X {N : ℕ} (A : Fin N → σ → K) : Sub A Polynomial.X = Polynomial.X := by
  simp [Sub]

theorem Sub_cons {N : ℕ} (a : σ → K) (A : Fin N → σ → K) :
    Sub (Fin.cons a A : Fin (N + 1) → σ → K) = (Sub A).comp (stp a) := by
  refine Polynomial.ringHom_ext' ?_ ?_
  · refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      simp [Sub, stp, scl, shiftPoly]
    · intro x
      simp only [Sub, stp, scl, shiftPoly, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, arcP_cons,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, map_add,
        MvPolynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      ring
  · simp [Sub, stp]

theorem Sub_zero (A : Fin 0 → σ → K) : Sub A = RingHom.id _ := by
  refine Polynomial.ringHom_ext' ?_ ?_
  · refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r; simp [Sub]
    · intro x
      have h0 : arcP A x = 0 := Fintype.sum_empty _
      simp only [Sub, h0, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        Polynomial.map_zero, pow_zero, one_mul, zero_add, RingHom.id_apply]
  · simp [Sub]

theorem Sub_injective : ∀ (N : ℕ) (A : Fin N → σ → K), Function.Injective (Sub A)
  | 0, A => by rw [Sub_zero]; exact Function.injective_id
  | N + 1, A => by
    have h : A = Fin.cons (A 0) (Fin.tail A) := (Fin.cons_self_tail A).symm
    rw [h, Sub_cons, RingHom.coe_comp]
    exact (Sub_injective N _).comp (stp_injective _)

theorem arc_main [Fintype K] [DecidableEq K] (n : ℕ) :
    ∀ (N : ℕ) (G : Polynomial (MvPolynomial (Fin n) K)), G.coeff 0 ≠ 0 →
      (Fintype.card K - 1) * ∑ A : Fin N → Fin n → K, (Sub A G).natTrailingDegree ≤
        (Fintype.card K) ^ (N * n) * (G.coeff 0).totalDegree
  | 0, G, hG => by
    have h0 : G.natTrailingDegree = 0 := Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero hG)
    simp [Sub_zero, h0]
  | N + 1, G, hG => by
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    set q := Fintype.card K with hqdef
    have hG0 : G ≠ 0 := fun h => hG (by simp [h])
    have hk0 : G.natTrailingDegree = 0 := Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero hG)
    have hcard : Fintype.card (Fin N → Fin n → K) = q ^ (N * n) := by
      simp [hqdef, pow_mul, mul_comm]
    have hsplit : ∑ A : Fin (N + 1) → Fin n → K, (Sub A G).natTrailingDegree =
        ∑ a : Fin n → K, ∑ A : Fin N → Fin n → K,
          (Sub (Fin.cons a A : Fin (N + 1) → Fin n → K) G).natTrailingDegree := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n → K) _ _ (fun x => rfl)).symm
    have hper : ∀ a : Fin n → K, (q - 1) * ∑ A : Fin N → Fin n → K,
        (Sub (Fin.cons a A : Fin (N + 1) → Fin n → K) G).natTrailingDegree ≤
        q ^ (N * n) * (q * ordMin (shiftPoly a (G.coeff 0))) := by
      intro a
      set F := stp a G with hF
      have hFne : F ≠ 0 := fun h => hG0 (stp_injective a (by rw [← hF, h, map_zero]))
      set j := F.natTrailingDegree with hj
      have hjle : j ≤ ordMin (shiftPoly a (G.coeff 0)) := by
        have := stp_coeff_ne a G hG0
        rw [hk0, zero_add] at this
        exact Polynomial.natTrailingDegree_le_of_ne_zero this
      obtain ⟨H, hH⟩ : Polynomial.X ^ j ∣ F :=
        Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
      have hH0 : H.coeff 0 = F.coeff j := by
        rw [hH]
        have := Polynomial.coeff_X_pow_mul H j 0
        rw [zero_add] at this
        exact this.symm
      have hHc : H.coeff 0 ≠ 0 := by
        rw [hH0]
        exact Polynomial.coeff_natTrailingDegree_ne_zero.2 hFne
      have hHne : H ≠ 0 := fun h => hHc (by simp [h])
      have hdeg : (H.coeff 0).totalDegree ≤ j := by rw [hH0]; exact stp_coeff_deg a G j
      have hA : ∀ A : Fin N → Fin n → K,
          (Sub (Fin.cons a A : Fin (N + 1) → Fin n → K) G).natTrailingDegree =
            (Sub A H).natTrailingDegree + j := by
        intro A
        rw [Sub_cons, RingHom.comp_apply, ← hF, hH, map_mul, map_pow, Sub_X, mul_comm]
        exact Polynomial.natTrailingDegree_mul_X_pow
          (fun h => hHne (Sub_injective N A (by rw [h, map_zero]))) j
      simp only [hA, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
      have ih := arc_main n N H hHc
      rw [← hqdef] at ih
      have h1 : (q - 1) * (∑ A : Fin N → Fin n → K, (Sub A H).natTrailingDegree + q ^ (N * n) * j) ≤
          q ^ (N * n) * j + (q - 1) * (q ^ (N * n) * j) := by
        rw [mul_add]
        exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul_left _ hdeg)) _
      refine h1.trans ?_
      have h2 : q ^ (N * n) * j + (q - 1) * (q ^ (N * n) * j) = q ^ (N * n) * (q * j) := by
        have h3 : (q - 1 + 1) * (q ^ (N * n) * j) = (q - 1) * (q ^ (N * n) * j) + q ^ (N * n) * j :=
          Nat.succ_mul _ _
        rw [Nat.sub_add_cancel hq] at h3
        have h4 : q ^ (N * n) * (q * j) = q * (q ^ (N * n) * j) := by ring
        omega
      rw [h2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjle)
    rw [hsplit, Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => hper a).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsz := sz_mult n (G.coeff 0) hG (fun x => ordMin (shiftPoly x (G.coeff 0)))
      (fun x => minDeg_ordMin _)
    rw [← hqdef] at hsz
    calc q ^ (N * n) * (q * ∑ a : Fin n → K, ordMin (shiftPoly a (G.coeff 0)))
        ≤ q ^ (N * n) * ((G.coeff 0).totalDegree * q ^ n) := Nat.mul_le_mul_left _ hsz
      _ = q ^ ((N + 1) * n) * (G.coeff 0).totalDegree := by ring

/-- `g(A(t))`. -/
def gArc {N : ℕ} (A : Fin N → σ → K) (g : MvPolynomial σ K) : Polynomial K :=
  MvPolynomial.aeval (arcP A) g

open Classical in
/-- `min(N, ord_t P)`. -/
def capN (N : ℕ) (P : Polynomial K) : ℕ :=
  if Polynomial.X ^ N ∣ P then N else P.natTrailingDegree

theorem capN_le (N : ℕ) (P : Polynomial K) : capN N P ≤ N := by
  unfold capN
  split_ifs with h
  · exact le_rfl
  · rw [Polynomial.X_pow_dvd_iff] at h
    obtain ⟨d, hd, hc⟩ : ∃ d, d < N ∧ P.coeff d ≠ 0 := by
      by_contra hh
      exact h (fun d hd => by_contra fun hc => hh ⟨d, hd, hc⟩)
    exact (Polynomial.natTrailingDegree_le_of_ne_zero hc).trans hd.le

theorem Sub_congr {N : ℕ} (A : Fin N → σ → K) (g : MvPolynomial σ K) :
    Polynomial.X ^ N ∣ Sub A (Polynomial.C g) - (gArc A g).map MvPolynomial.C := by
  have key : ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (MvPolynomial σ K)) ^ N})).comp
      ((Sub A).comp Polynomial.C)) =
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (MvPolynomial σ K)) ^ N})).comp
        ((Polynomial.mapRingHom MvPolynomial.C).comp
          (MvPolynomial.aeval (arcP A) : MvPolynomial σ K →ₐ[K] Polynomial K).toRingHom) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r; simp [Sub]
    · intro x
      simp only [RingHom.comp_apply, Sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, Polynomial.coe_mapRingHom]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨Polynomial.C (MvPolynomial.X x), by ring⟩
  have := DFunLike.congr_fun key g
  simp only [RingHom.comp_apply] at this
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
  exact this

theorem capN_le_Sub {N : ℕ} (A : Fin N → σ → K) (g : MvPolynomial σ K) (hg : g ≠ 0) :
    capN N (gArc A g) ≤ (Sub A (Polynomial.C g)).natTrailingDegree := by
  set F := Sub A (Polynomial.C g) with hF
  have hFne : F ≠ 0 := fun h => hg (Polynomial.C_injective (Sub_injective N A (by rw [← hF, h, map_zero, map_zero])))
  by_cases hJ : N ≤ F.natTrailingDegree
  · exact (capN_le _ _).trans hJ
  · have hJ := not_le.1 hJ
    obtain ⟨W, hW⟩ := Sub_congr A g
    have hc : F.coeff F.natTrailingDegree ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.2 hFne
    have hFe : F = (gArc A g).map MvPolynomial.C + Polynomial.X ^ N * W := by
      rw [← hW]; ring
    have hc2 : (gArc A g).coeff F.natTrailingDegree ≠ 0 := by
      intro h0
      apply hc
      have h5 := congrArg (fun P => P.coeff F.natTrailingDegree) hFe
      simp only [Polynomial.coeff_add, Polynomial.coeff_map, h0, Polynomial.coeff_X_pow_mul',
        if_neg (not_le.2 hJ), map_zero, add_zero] at h5
      exact h5
    have hnd : ¬ Polynomial.X ^ N ∣ gArc A g := by
      rw [Polynomial.X_pow_dvd_iff]
      exact fun hh => hc2 (hh _ hJ)
    unfold capN
    rw [if_neg hnd]
    exact Polynomial.natTrailingDegree_le_of_ne_zero hc2

/-- **The order bound `(**)`** (pit26.txt lines 1730-1747). -/
theorem arc_bound [Fintype K] [DecidableEq K] (n N : ℕ) (g : MvPolynomial (Fin n) K) (hg : g ≠ 0) :
    (Fintype.card K - 1) * ∑ A : Fin N → Fin n → K, capN N (gArc A g) ≤
      (Fintype.card K) ^ (N * n) * g.totalDegree := by
  have := arc_main (K := K) n N (Polynomial.C g) (by simpa using hg)
  rw [Polynomial.coeff_C_zero] at this
  refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun A _ => capN_le_Sub A g hg)) this

end Arcs

open B4Aux


/-! ## Part B: a directional derivative on `F_p(V)` -/

section LinAlg

theorem rank_fact {F : Type} [Field F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    ∃ (U : Matrix (Fin m) (Fin M.rank) F) (W : Matrix (Fin M.rank) (Fin n) F), M = U * W := by
  classical
  let b : Module.Basis (Fin M.rank) F (LinearMap.range M.mulVecLin) :=
    Module.finBasisOfFinrankEq F _ (Matrix.finrank_range_mulVecLin M)
  refine ⟨Matrix.of fun a i => (b i : Fin m → F) a,
    Matrix.of fun i c => b.repr ⟨M.mulVecLin (Pi.single c 1), LinearMap.mem_range_self _ _⟩ i, ?_⟩
  ext a c
  have h := b.sum_repr ⟨M.mulVecLin (Pi.single c 1), LinearMap.mem_range_self _ _⟩
  have h2 := congrArg (fun x : LinearMap.range M.mulVecLin => (x : Fin m → F) a) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVecLin_apply] at h2
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have h3 : M a c = (M.mulVec (Pi.single c 1)) a := by rw [Matrix.mulVec_single_one]; rfl
  rw [h3, ← h2]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end LinAlg

section Deriv

variable {V : Type} {p : ℕ} [Fact p.Prime]

theorem cong_poly {K : Type} [Field K] (e : ℕ) (P : Polynomial K) : Cong e (ι' P) P :=
  ⟨0, zero_mem _, by simp⟩

theorem cong_shift_pow {K : Type} [Field K] {g : RatFunc K} {T : Polynomial K} (h : Cong 0 g T) :
    ∀ k : ℕ, Cong k (tt ^ k * g) (Polynomial.X ^ k * T)
  | 0 => by simpa using h
  | k + 1 => by
    have := (cong_shift_pow h k).shift
    rwa [pow_succ', mul_assoc, pow_succ', mul_assoc]

/-- The polynomial derivation with `D(X v) = δ v`. -/
def dP (δ : V → PolyRing V p) : Derivation (ZMod p) (PolyRing V p) (PolyRing V p) :=
  MvPolynomial.mkDerivation (ZMod p) δ

/-- `n ↦ n(X + u δ)`. -/
def tauP (δ : V → PolyRing V p) : PolyRing V p →+* Polynomial (PolyRing V p) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun v => Polynomial.C (MvPolynomial.X v) + Polynomial.X * Polynomial.C (δ v))

theorem tauP_cong (δ : V → PolyRing V p) (n : PolyRing V p) :
    ∃ S, tauP δ n = Polynomial.C n + Polynomial.X * Polynomial.C (dP δ n) + Polynomial.X ^ 2 * S := by
  induction n using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    have : dP δ (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ _
    simp [tauP, this]
  | add f g hf hg =>
    obtain ⟨S1, h1⟩ := hf
    obtain ⟨S2, h2⟩ := hg
    refine ⟨S1 + S2, ?_⟩
    simp only [map_add, h1, h2]
    ring
  | mul_X f v hf =>
    obtain ⟨S, hS⟩ := hf
    refine ⟨Polynomial.C (dP δ f * δ v) + S * (Polynomial.C (MvPolynomial.X v) + Polynomial.X * Polynomial.C (δ v)), ?_⟩
    have hX : tauP δ (MvPolynomial.X v) = Polynomial.C (MvPolynomial.X v) + Polynomial.X * Polynomial.C (δ v) := by
      simp [tauP]
    have hd : dP δ (f * MvPolynomial.X v) = f * δ v + MvPolynomial.X v * dP δ f := by
      rw [Derivation.leibniz]
      simp [dP, MvPolynomial.mkDerivation_X]
    rw [map_mul, hX, hS, hd]
    simp only [map_add, map_mul]
    ring

theorem tauP_coeff_zero (δ : V → PolyRing V p) (n : PolyRing V p) : (tauP δ n).coeff 0 = n := by
  obtain ⟨S, hS⟩ := tauP_cong δ n
  rw [hS]
  simp

theorem tauP_coeff_one (δ : V → PolyRing V p) (n : PolyRing V p) : (tauP δ n).coeff 1 = dP δ n := by
  obtain ⟨S, hS⟩ := tauP_cong δ n
  rw [hS]
  simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]

theorem tauP_injective (δ : V → PolyRing V p) : Function.Injective (tauP δ) :=
  fun n m h => by
    have := congrArg (fun P : Polynomial (PolyRing V p) => P.coeff 0) h
    simpa [tauP_coeff_zero] using this

/-- `tauP` followed by the embedding into `F_p(V)(u)`. -/
def tauG (δ : V → PolyRing V p) : PolyRing V p →+* RatFunc (RatFn V p) :=
  (algebraMap (Polynomial (RatFn V p)) (RatFunc (RatFn V p))).comp
    ((Polynomial.mapRingHom (algebraMap (PolyRing V p) (RatFn V p))).comp (tauP δ))

theorem tauG_injective (δ : V → PolyRing V p) : Function.Injective (tauG δ) := by
  refine (RatFunc.algebraMap_injective _).comp
    ((Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp (tauP_injective δ))

/-- The field homomorphism `f ↦ f(X + u δ)`, `F_p(V) → F_p(V)(u)`. -/
def tau (δ : V → PolyRing V p) : RatFn V p →+* RatFunc (RatFn V p) :=
  IsFractionRing.lift (tauG_injective δ)

theorem tau_alg (δ : V → PolyRing V p) (n : PolyRing V p) :
    tau δ (algebraMap (PolyRing V p) (RatFn V p) n) =
      algebraMap (Polynomial (RatFn V p)) (RatFunc (RatFn V p))
        ((tauP δ n).map (algebraMap (PolyRing V p) (RatFn V p))) :=
  IsFractionRing.lift_algebraMap _ _

theorem tau_alg' (δ : V → PolyRing V p) (n : PolyRing V p) :
    tau δ (algebraMap (PolyRing V p) (RatFn V p) n) =
      ι' ((tauP δ n).map (algebraMap (PolyRing V p) (RatFn V p))) := tau_alg δ n

theorem exists_frac (f : RatFn V p) : ∃ a b : PolyRing V p, b ≠ 0 ∧
    f = algebraMap (PolyRing V p) (RatFn V p) a / algebraMap (PolyRing V p) (RatFn V p) b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PolyRing V p) f
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩

theorem alg_ne {b : PolyRing V p} (hb : b ≠ 0) : algebraMap (PolyRing V p) (RatFn V p) b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb

theorem tau_reg (δ : V → PolyRing V p) (f : RatFn V p) :
    tau δ f ∈ (regSub : Subring (RatFunc (RatFn V p))) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac f
  rw [map_div₀, tau_alg, tau_alg]
  exact ⟨_, _, by rw [Polynomial.coeff_map, tauP_coeff_zero]; exact alg_ne hb, rfl⟩

/-- The derivative: the `u`-coefficient of `f(X + u δ)`. -/
def Dv (δ : V → PolyRing V p) (f : RatFn V p) : RatFn V p :=
  (Classical.choose (exists_cong (tau_reg δ f) 1)).coeff 1

theorem Dv_unique (δ : V → PolyRing V p) (f : RatFn V p) (T : Polynomial (RatFn V p))
    (h : Cong 1 (tau δ f) T) : T.coeff 1 = Dv δ f :=
  h.coeff_unique (Classical.choose_spec (exists_cong (tau_reg δ f) 1)) 1 le_rfl

theorem tau_cong0 (δ : V → PolyRing V p) (f : RatFn V p) (T : Polynomial (RatFn V p))
    (h : Cong 1 (tau δ f) T) : T.coeff 0 = f := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac f
  have hb' := alg_ne (V := V) (p := p) hb
  have h1 : tau δ (algebraMap (PolyRing V p) (RatFn V p) a / algebraMap (PolyRing V p) (RatFn V p) b) *
      ι' ((tauP δ b).map (algebraMap (PolyRing V p) (RatFn V p))) =
      ι' ((tauP δ a).map (algebraMap (PolyRing V p) (RatFn V p))) := by
    rw [← tau_alg', ← tau_alg', ← map_mul, div_mul_cancel₀ _ hb']
  have h2 := (h.mul (cong_poly 1 ((tauP δ b).map (algebraMap (PolyRing V p) (RatFn V p))))).coeff_unique
    (h1 ▸ cong_poly 1 ((tauP δ a).map (algebraMap (PolyRing V p) (RatFn V p)))) 0 (by omega)
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_map, Polynomial.coeff_map, tauP_coeff_zero,
    tauP_coeff_zero] at h2
  rw [eq_div_iff hb', h2]

theorem tau_cong (δ : V → PolyRing V p) (f : RatFn V p) :
    Cong 1 (tau δ f) (Polynomial.C f + Polynomial.X * Polynomial.C (Dv δ f)) := by
  have hT := Classical.choose_spec (exists_cong (tau_reg δ f) 1)
  set T := Classical.choose (exists_cong (tau_reg δ f) 1) with hTdef
  have h0 : T.coeff 0 = f := tau_cong0 δ f T hT
  have h1 : T.coeff 1 = Dv δ f := rfl
  obtain ⟨S, hS⟩ : Polynomial.X ^ 2 ∣ T - (Polynomial.C f + Polynomial.X * Polynomial.C (Dv δ f)) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp [h0]
    · simp [h1, Polynomial.coeff_C]
  obtain ⟨hh, hmem, heq⟩ := hT
  refine ⟨ι' S + hh, add_mem (ι'_mem S) hmem, ?_⟩
  have hT' : T = (Polynomial.C f + Polynomial.X * Polynomial.C (Dv δ f)) + Polynomial.X ^ 2 * S := by
    rw [← hS]; ring
  rw [heq, hT']
  simp only [map_add, map_mul, map_pow]
  ring

theorem tau_congz (δ : V → PolyRing V p) (f : RatFn V p) : Cong 0 (tau δ f) (Polynomial.C f) := by
  obtain ⟨hh, hmem, heq⟩ := tau_cong δ f
  refine ⟨ι' (Polynomial.C (Dv δ f)) + tt * hh, add_mem (ι'_mem _) (mul_mem tt_mem hmem), ?_⟩
  rw [heq]
  simp only [map_add, map_mul]
  ring

theorem Dv_add (δ : V → PolyRing V p) (f g : RatFn V p) : Dv δ (f + g) = Dv δ f + Dv δ g := by
  have h := (tau_cong δ f).add (tau_cong δ g)
  rw [← map_add] at h
  rw [← Dv_unique δ _ _ h]
  simp [Polynomial.coeff_C]

theorem Dv_mul (δ : V → PolyRing V p) (f g : RatFn V p) :
    Dv δ (f * g) = f * Dv δ g + Dv δ f * g := by
  have h := (tau_cong δ f).mul (tau_cong δ g)
  rw [← map_mul] at h
  rw [← Dv_unique δ _ _ h, Polynomial.mul_coeff_one]
  simp [Polynomial.coeff_C]

theorem Dv_alg (δ : V → PolyRing V p) (n : PolyRing V p) :
    Dv δ (algebraMap (PolyRing V p) (RatFn V p) n) = algebraMap (PolyRing V p) (RatFn V p) (dP δ n) := by
  have h : Cong 1 (tau δ (algebraMap (PolyRing V p) (RatFn V p) n))
      ((tauP δ n).map (algebraMap (PolyRing V p) (RatFn V p))) := by
    rw [tau_alg]; exact cong_poly _ _
  rw [← Dv_unique δ _ _ h, Polynomial.coeff_map, tauP_coeff_one]

/-- `Dv` as an additive map. -/
def DvH (δ : V → PolyRing V p) : RatFn V p →+ RatFn V p :=
  AddMonoidHom.mk' (Dv δ) (Dv_add δ)

@[simp] theorem DvH_apply (δ : V → PolyRing V p) (f : RatFn V p) : DvH δ f = Dv δ f := rfl

theorem rank_Dv (δ : V → PolyRing V p) {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatFn V p)) :
    (M.map (Dv δ)).rank ≤ 2 * M.rank := by
  obtain ⟨U, W, hUW⟩ := rank_fact M
  have e : M.map (Dv δ) = U.map (Dv δ) * W + U * W.map (Dv δ) := by
    ext a c
    conv_lhs => rw [hUW]
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
    rw [← DvH_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DvH_apply, Dv_mul]; ring
  rw [e]
  have h1 := B4Aux.rank_add_le' (U.map (Dv δ) * W) (U * W.map (Dv δ))
  have h2 := (Matrix.rank_mul_le_right (U.map (Dv δ)) W).trans (Matrix.rank_le_height W)
  have h3 := (Matrix.rank_mul_le_left U (W.map (Dv δ))).trans (Matrix.rank_le_width U)
  omega

/-- `γ` clears the denominators of all minors of `M`. -/
def MinorsIn {n : ℕ} (γ : PolyRing V p) (M : Matrix (Fin n) (Fin n) (RatFn V p)) : Prop :=
  ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing V p,
    algebraMap (PolyRing V p) (RatFn V p) q =
      algebraMap (PolyRing V p) (RatFn V p) γ * (M.submatrix ρ c).det

/-- The additive subgroup used in `minors_Dv`. -/
def SQ (c : RatFunc (RatFn V p)) : AddSubgroup (RatFunc (RatFn V p)) where
  carrier := {x | ∃ Q : Polynomial (PolyRing V p),
    ι' (Q.map (algebraMap (PolyRing V p) (RatFn V p))) = c * x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨Q, hQ⟩ ⟨Q', hQ'⟩
    exact ⟨Q + Q', by simp only [ι', Polynomial.map_add, map_add] at *; rw [hQ, hQ', mul_add]⟩
  neg_mem' := by
    rintro x ⟨Q, hQ⟩
    exact ⟨-Q, by simp only [ι', Polynomial.map_neg, map_neg] at *; rw [hQ, mul_neg]⟩

theorem minors_Dv (δ : V → PolyRing V p) {n : ℕ} (γ : PolyRing V p)
    (M : Matrix (Fin n) (Fin n) (RatFn V p)) (h : MinorsIn γ M) :
    MinorsIn (γ ^ 2) (M.map (Dv δ)) := by
  intro k ρ c
  set al := algebraMap (PolyRing V p) (RatFn V p) with hal
  set N := M.submatrix ρ c with hN
  let Cc : RatFn V p →+* RatFunc (RatFn V p) :=
    (algebraMap (Polynomial (RatFn V p)) (RatFunc (RatFn V p))).comp Polynomial.C
  -- the remainders
  have hrem : ∀ a b, ∃ hh ∈ (regSub : Subring (RatFunc (RatFn V p))),
      tau δ (N a b) - Cc (N a b) = tt * (ι' (Polynomial.C (Dv δ (N a b))) + tt * hh) := by
    intro a b
    obtain ⟨hh, hmem, heq⟩ := tau_cong δ (N a b)
    refine ⟨hh, hmem, ?_⟩
    rw [heq]
    simp only [map_add, map_mul, Cc, RingHom.comp_apply]
    ring
  choose hh hmem heq using hrem
  let ρm : Matrix (Fin k) (Fin k) (RatFunc (RatFn V p)) :=
    Matrix.of fun a b => ι' (Polynomial.C (Dv δ (N a b))) + tt * hh a b
  have hE : N.map (tau δ) + (-N).map Cc = (tt : RatFunc (RatFn V p)) • ρm := by
    ext a b
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.neg_apply, map_neg, Matrix.smul_apply,
      smul_eq_mul, ρm, Matrix.of_apply]
    rw [← heq a b]; ring
  have hdet : (N.map (tau δ) + (-N).map Cc).det = tt ^ k * ρm.det := by
    rw [hE, Matrix.det_smul, Fintype.card_fin]
  have hcong : Cong 0 ρm.det (Polynomial.C (N.map (Dv δ)).det) :=
    det_cong0 ρm (N.map (Dv δ)) (fun a b => ⟨hh a b, hmem a b, by simp [ρm]⟩)
  -- membership
  have hmemS : (N.map (tau δ) + (-N).map Cc).det ∈ SQ (tau δ (al γ) * Cc (al γ)) := by
    refine Height.det_add_mem _ _ _ ?_
    intro j m' hjm ρ1 γ1 ρ2 γ2
    obtain ⟨q1, hq1⟩ := h j (ρ1.trans ρ) (γ1.trans c)
    obtain ⟨q2, hq2⟩ := h m' (ρ2.trans ρ) (γ2.trans c)
    have e1 : ((N.map (tau δ)).submatrix ρ1 γ1).det =
        tau δ ((M.submatrix (ρ1.trans ρ) (γ1.trans c)).det) := by
      rw [RingHom.map_det]; rfl
    have e2 : (((-N).map Cc).submatrix ρ2 γ2).det =
        (-1) ^ m' * Cc ((M.submatrix (ρ2.trans ρ) (γ2.trans c)).det) := by
      rw [RingHom.map_det]
      have : ((-N).map Cc).submatrix ρ2 γ2 = -(Cc.mapMatrix (M.submatrix (ρ2.trans ρ) (γ2.trans c))) := by
        ext a b; simp [N]
      rw [this, Matrix.det_neg, Fintype.card_fin]
    refine ⟨(-1) ^ m' * tauP δ q1 * Polynomial.C q2, ?_⟩
    rw [e1, e2]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_C, map_mul, map_pow, map_neg, map_one]
    rw [← tau_alg, hq1, ← hal, hq2, map_mul]
    simp only [Cc, RingHom.comp_apply, map_mul]
    ring
  obtain ⟨Q, hQ⟩ := hmemS
  rw [hdet] at hQ
  have hc1 : Cong k (ι' (Q.map al))
      (Polynomial.X ^ k * (Polynomial.C (al γ) * Polynomial.C (al γ) * Polynomial.C (N.map (Dv δ)).det)) := by
    rw [hQ]
    have h0 : Cong 0 (tau δ (al γ) * Cc (al γ) * ρm.det)
        (Polynomial.C (al γ) * Polynomial.C (al γ) * Polynomial.C (N.map (Dv δ)).det) :=
      ((tau_congz δ (al γ)).mul (cong_poly 0 (Polynomial.C (al γ)))).mul hcong
    have := cong_shift_pow h0 k
    rwa [show tau δ (al γ) * Cc (al γ) * (tt ^ k * ρm.det) =
      tt ^ k * (tau δ (al γ) * Cc (al γ) * ρm.det) by ring]
  have hc2 := (cong_poly k (Q.map al)).coeff_unique hc1 k le_rfl
  refine ⟨Q.coeff k, ?_⟩
  rw [Polynomial.coeff_map] at hc2
  rw [hc2]
  have := Polynomial.coeff_X_pow_mul
    (Polynomial.C (al γ) * Polynomial.C (al γ) * Polynomial.C (N.map (Dv δ)).det) k 0
  rw [zero_add] at this
  rw [this]
  simp only [← map_mul, Polynomial.coeff_C_zero, sq]
  rfl

end Deriv


/-! ## Part B': block structure of the mixed derivative -/

section Blocks

variable {d : ℕ} {nn : Fin d → ℕ}

/-- The doubled variable set `X ⊔ Y`. -/
abbrev VV (nn : Fin d → ℕ) := BlockVars nn ⊕ BlockVars nn

/-- Weights: the `Y`-variables of block `i` have weight `e_i`, the `X`-variables weight `0`. -/
def wV (nn : Fin d → ℕ) : VV nn → (Fin d → ℕ) := Sum.elim (fun _ => 0) (fun x => Pi.single x.1 1)

/-- Weights on one copy of the variables. -/
def wX (nn : Fin d → ℕ) : BlockVars nn → (Fin d → ℕ) := fun x => Pi.single x.1 1

/-- Block-multilinear polynomials over any coefficient ring. -/
def BMR {R : Type} [CommSemiring R] (f : MvPolynomial (BlockVars nn) R) : Prop :=
  ∀ mono ∈ f.support, ∀ i : Fin d, ∑ j : Fin (nn i), mono ⟨i, j⟩ = 1

theorem weight_wX (u : BlockVars nn →₀ ℕ) (i : Fin d) :
    Finsupp.weight (wX nn) u i = ∑ j : Fin (nn i), u ⟨i, j⟩ := by
  rw [Finsupp.weight_eq_sum, Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [wX]
  · intro b _ hb
    simp [wX, Ne.symm hb]
  · simp

theorem bmr_iff {R : Type} [CommSemiring R] (f : MvPolynomial (BlockVars nn) R) :
    BMR f ↔ MvPolynomial.IsWeightedHomogeneous (wX nn) f 1 := by
  constructor
  · intro h u hu
    funext i
    rw [weight_wX, h u (MvPolynomial.mem_support_iff.2 hu) i]; rfl
  · intro h u hu i
    have := congrFun (h (MvPolynomial.mem_support_iff.1 hu)) i
    rw [weight_wX] at this
    exact this

theorem weight_map_inl (u : BlockVars nn →₀ ℕ) :
    Finsupp.weight (wV nn) (u.mapDomain Sum.inl) = 0 := by
  have : Finsupp.weight (wV nn) (u.mapDomain Sum.inl) = Finsupp.weight (wV nn ∘ Sum.inl) u :=
    Finsupp.linearCombination_mapDomain (R := ℕ) (v' := wV nn) Sum.inl u
  rw [this, Finsupp.weight_apply]
  simp [wV, Finsupp.sum]

theorem weight_map_inr (u : BlockVars nn →₀ ℕ) :
    Finsupp.weight (wV nn) (u.mapDomain Sum.inr) = Finsupp.weight (wX nn) u := by
  exact Finsupp.linearCombination_mapDomain (R := ℕ) (v' := wV nn) Sum.inr u

theorem wh_rename_inl {R : Type} [CommSemiring R] (f : MvPolynomial (BlockVars nn) R) :
    MvPolynomial.IsWeightedHomogeneous (wV nn) (MvPolynomial.rename Sum.inl f) 0 := by
  intro s hs
  obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hs
  exact weight_map_inl u

theorem wh_rename_inr {R : Type} [CommSemiring R] (f : MvPolynomial (BlockVars nn) R) (hf : BMR f) :
    MvPolynomial.IsWeightedHomogeneous (wV nn) (MvPolynomial.rename Sum.inr f) 1 := by
  intro s hs
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hs
  rw [weight_map_inr]
  exact (bmr_iff f).1 hf hu

variable {p : ℕ} [Fact p.Prime]

/-- The direction of the derivative in block `i`: `X_{i,j} ↦ Y_{i,j}`. -/
def dlt (i : Fin d) : VV nn → PolyRing (VV nn) p :=
  Sum.elim (fun x => if x.1 = i then MvPolynomial.X (Sum.inr x) else 0) (fun _ => 0)

theorem dlt_wh (i : Fin d) (v : VV nn) :
    MvPolynomial.IsWeightedHomogeneous (wV nn) (dlt (p := p) i v) (wV nn v + Pi.single i 1) := by
  rcases v with x | x
  · by_cases h : x.1 = i
    · simp only [dlt, Sum.elim_inl, if_pos h]
      have := MvPolynomial.isWeightedHomogeneous_X (R := ZMod p) (wV nn) (Sum.inr x)
      simpa [wV, h] using this
    · simp only [dlt, Sum.elim_inl, if_neg h]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  · simp only [dlt, Sum.elim_inr]
    exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem dP_wh (i : Fin d) (n : PolyRing (VV nn) p) (T : Fin d → ℕ)
    (hn : MvPolynomial.IsWeightedHomogeneous (wV nn) n T) :
    MvPolynomial.IsWeightedHomogeneous (wV nn) (dP (dlt i) n) (T + Pi.single i 1) := by
  classical
  rw [← MvPolynomial.support_sum_monomial_coeff n, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  have hsT : Finsupp.weight (wV nn) s = T := hn (MvPolynomial.mem_support_iff.1 hs)
  rw [dP, MvPolynomial.mkDerivation_monomial]
  refine (MvPolynomial.weightedHomogeneousSubmodule (ZMod p) (wV nn) (T + Pi.single i 1)).smul_mem _ ?_
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  beta_reduce
  rw [smul_eq_mul]
  have hle : Finsupp.single v 1 ≤ s :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv))
  have hw : Finsupp.weight (wV nn) (s - Finsupp.single v 1) + wV nn v = T := by
    rw [← hsT]
    conv_rhs => rw [← tsub_add_cancel_of_le hle, map_add, Finsupp.weight_single, one_smul]
  have h1 := MvPolynomial.isWeightedHomogeneous_monomial (wV nn) (s - Finsupp.single v 1)
    ((s v : ℕ) : ZMod p) rfl
  have h2 := h1.mul (dlt_wh (p := p) i v)
  rw [← add_assoc, hw] at h2
  exact h2

/-- Rename: blocks in `B` go to the `Y`-copy, the others to the `X`-copy. -/
def renB (B : Finset (Fin d)) : PolyRing (BlockVars nn) p →ₐ[ZMod p] PolyRing (VV nn) p :=
  MvPolynomial.rename (fun x => if x.1 ∈ B then Sum.inr x else Sum.inl x)

theorem renB_empty (P : PolyRing (BlockVars nn) p) :
    renB ∅ P = MvPolynomial.rename Sum.inl P := by
  simp [renB]

theorem renB_univ (P : PolyRing (BlockVars nn) p) :
    renB Finset.univ P = MvPolynomial.rename Sum.inr P := by
  simp [renB]

theorem exists_unique_block (s : BlockVars nn →₀ ℕ) (i : Fin d)
    (h : ∑ j : Fin (nn i), s ⟨i, j⟩ = 1) :
    ∃ j0, s ⟨i, j0⟩ = 1 ∧ ∀ j, j ≠ j0 → s ⟨i, j⟩ = 0 := by
  classical
  have hne : ∃ j0, s ⟨i, j0⟩ ≠ 0 := by
    by_contra hh
    push Not at hh
    simp [hh] at h
  obtain ⟨j0, hj0⟩ := hne
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => s ⟨i, j⟩) (Finset.mem_univ j0)
  rw [h] at hsplit
  have h1 : s ⟨i, j0⟩ = 1 := by omega
  have h2 : ∑ j ∈ Finset.univ.erase j0, s ⟨i, j⟩ = 0 := by omega
  refine ⟨j0, h1, fun j hj => ?_⟩
  exact Finset.sum_eq_zero_iff.1 h2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

theorem dP_renB_monomial (B : Finset (Fin d)) (i : Fin d) (hi : i ∉ B) (s : BlockVars nn →₀ ℕ)
    (c : ZMod p) (hs : ∑ j : Fin (nn i), s ⟨i, j⟩ = 1) :
    dP (dlt i) (renB B (MvPolynomial.monomial s c)) = renB (insert i B) (MvPolynomial.monomial s c) := by
  classical
  obtain ⟨j0, hj0, hj⟩ := exists_unique_block s i hs
  set x0 : BlockVars nn := ⟨i, j0⟩ with hx0
  set s' := s - Finsupp.single x0 1 with hs'
  have hle : Finsupp.single x0 1 ≤ s := Finsupp.single_le_iff.2 hj0.ge
  have hs'i : ∀ x ∈ s'.support, x.1 ≠ i := by
    intro x hx hxi
    obtain ⟨i', j⟩ := x
    simp only at hxi
    subst hxi
    have hx' := Finsupp.mem_support_iff.1 hx
    apply hx'
    by_cases hjj : j = j0
    · rw [hjj]
      show (s - Finsupp.single x0 1 : BlockVars nn →₀ ℕ) x0 = 0
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hj0]
    · have : (⟨i', j⟩ : BlockVars nn) ≠ x0 := by
        intro h; apply hjj; simpa [hx0] using h
      simp [hs', Ne.symm this, hj j hjj]
  have hmono : MvPolynomial.monomial s c =
      MvPolynomial.X x0 * MvPolynomial.monomial s' c := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hs', add_tsub_cancel_of_le hle]
  have hren : renB (insert i B) (MvPolynomial.monomial s' c) = renB B (MvPolynomial.monomial s' c) := by
    simp only [renB, MvPolynomial.rename_monomial]
    have hm : Finsupp.mapDomain (fun x : BlockVars nn => if x.fst ∈ insert i B then
        (Sum.inr x : VV nn) else Sum.inl x) s' =
        Finsupp.mapDomain (fun x : BlockVars nn => if x.fst ∈ B then
        (Sum.inr x : VV nn) else Sum.inl x) s' := by
      refine Finsupp.mapDomain_congr rfl fun x hx => ?_
      have := hs'i x hx
      simp [Finset.mem_insert, this]
    rw [hm]
  have hd0 : dP (dlt i) (renB B (MvPolynomial.monomial s' c)) = 0 := by
    simp only [renB, MvPolynomial.rename_monomial, dP, MvPolynomial.mkDerivation_monomial]
    rw [Finsupp.sum]
    rw [Finset.sum_eq_zero, smul_zero]
    intro v hv
    have hv' := Finsupp.mapDomain_support hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
    have := hs'i x hx
    by_cases hxB : x.1 ∈ B <;> simp [hxB, dlt, this]
  rw [hmono, map_mul (renB B), map_mul (renB (insert i B)), Derivation.leibniz, hd0, hren]
  have e1 : renB B (MvPolynomial.X x0 : PolyRing (BlockVars nn) p) = MvPolynomial.X (Sum.inl x0) := by
    simp [renB, hx0, hi]
  have e2 : renB (insert i B) (MvPolynomial.X x0 : PolyRing (BlockVars nn) p) =
      MvPolynomial.X (Sum.inr x0) := by
    simp [renB, hx0]
  rw [e1, e2]
  simp [dP, MvPolynomial.mkDerivation_X, dlt, hx0, mul_comm]

theorem dP_renB (B : Finset (Fin d)) (i : Fin d) (hi : i ∉ B) (P : PolyRing (BlockVars nn) p)
    (hP : IsBlockMultilinear P) : dP (dlt i) (renB B P) = renB (insert i B) P := by
  rw [← MvPolynomial.support_sum_monomial_coeff P]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun s hs => dP_renB_monomial B i hi s _ (hP s hs i)

/-- The iterated derivative along a list of blocks. -/
def Dlist (l : List (Fin d)) (f : RatFn (VV nn) p) : RatFn (VV nn) p :=
  l.foldr (fun i acc => Dv (dlt i) acc) f

/-- Weight of a list of blocks. -/
def wl : List (Fin d) → (Fin d → ℕ)
  | [] => 0
  | i :: l => wl l + Pi.single i 1

theorem wl_apply (l : List (Fin d)) (j : Fin d) : wl l j = l.count j := by
  induction l with
  | nil => simp [wl]
  | cons i l ih =>
    simp only [wl, Pi.add_apply, ih, List.count_cons, Pi.single_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]

theorem wl_finRange : wl (List.finRange d) = 1 := by
  funext j
  rw [wl_apply]
  exact List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange j)

theorem Dlist_add (l : List (Fin d)) (f g : RatFn (VV nn) p) :
    Dlist l (f + g) = Dlist l f + Dlist l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [Dlist, List.foldr_cons] at ih ⊢; rw [ih, Dv_add]

theorem rank_Dlist (l : List (Fin d)) {n : ℕ} (M : Matrix (Fin n) (Fin n) (RatFn (VV nn) p)) :
    (M.map (Dlist l)).rank ≤ 2 ^ l.length * M.rank := by
  induction l with
  | nil =>
    have : M.map (Dlist []) = M := by ext a b; rfl
    simp [this]
  | cons i l ih =>
    have e : M.map (Dlist (i :: l)) = (M.map (Dlist l)).map (Dv (dlt i)) := by
      ext a b; simp [Dlist]
    rw [e]
    have := rank_Dv (dlt (p := p) i) (M.map (Dlist l))
    rw [List.length_cons, pow_succ]
    calc _ ≤ 2 * (M.map (Dlist l)).rank := this
      _ ≤ 2 * (2 ^ l.length * M.rank) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem minors_Dlist (l : List (Fin d)) {n : ℕ} (γ : PolyRing (VV nn) p)
    (M : Matrix (Fin n) (Fin n) (RatFn (VV nn) p)) (h : MinorsIn γ M) :
    MinorsIn (γ ^ 2 ^ l.length) (M.map (Dlist l)) := by
  induction l with
  | nil =>
    have : M.map (Dlist []) = M := by ext a b; rfl
    simpa [this] using h
  | cons i l ih =>
    have e : M.map (Dlist (i :: l)) = (M.map (Dlist l)).map (Dv (dlt i)) := by
      ext a b; simp [Dlist]
    rw [e, List.length_cons, pow_succ, pow_mul]
    exact minors_Dv _ _ _ ih

theorem gamma_dP_pow (δ : VV nn → PolyRing (VV nn) p) (γ : PolyRing (VV nn) p) (k : ℕ) :
    γ * dP δ (γ ^ k) = (k : PolyRing (VV nn) p) * (γ ^ k * dP δ γ) := by
  rw [Derivation.leibniz_pow]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
    ring

theorem ml_step (i : Fin d) (γ n : PolyRing (VV nn) p) (f : RatFn (VV nn) p) (k : ℕ) (T : Fin d → ℕ)
    (hγ : MvPolynomial.IsWeightedHomogeneous (wV nn) γ 0)
    (hn : MvPolynomial.IsWeightedHomogeneous (wV nn) n T)
    (hf : algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) n =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) γ ^ k * f) :
    ∃ n', MvPolynomial.IsWeightedHomogeneous (wV nn) n' (T + Pi.single i 1) ∧
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) n' =
        algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) γ ^ (k + 1) * Dv (dlt i) f := by
  set al := algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) with hal
  refine ⟨γ * dP (dlt i) n - (k : PolyRing (VV nn) p) * (n * dP (dlt i) γ), ?_, ?_⟩
  · have h1 := hγ.mul (dP_wh i n T hn)
    have h2 := hn.mul (dP_wh i γ 0 hγ)
    rw [zero_add] at h1 h2
    have h3 : MvPolynomial.IsWeightedHomogeneous (wV nn)
        ((k : PolyRing (VV nn) p) * (n * dP (dlt i) γ)) (T + Pi.single i 1) := by
      have : (k : PolyRing (VV nn) p) = MvPolynomial.C (k : ZMod p) := by simp
      rw [this]
      exact h2.C_mul _
    exact (MvPolynomial.weightedHomogeneousSubmodule (ZMod p) (wV nn) (T + Pi.single i 1)).sub_mem h1 h3
  · have h1 := congrArg (Dv (dlt (p := p) i)) hf
    rw [← map_pow, Dv_alg, Dv_mul, Dv_alg] at h1
    have h2 := congrArg al (gamma_dP_pow (dlt (p := p) i) γ k)
    simp only [map_mul, map_pow, map_natCast] at h2
    simp only [map_sub, map_mul, map_natCast, map_pow] at h1 ⊢
    rw [hf]
    linear_combination (al γ) * h1 + f * h2

theorem ml_Dlist (l : List (Fin d)) (γ n : PolyRing (VV nn) p) (f : RatFn (VV nn) p)
    (hγ : MvPolynomial.IsWeightedHomogeneous (wV nn) γ 0)
    (hn : MvPolynomial.IsWeightedHomogeneous (wV nn) n 0)
    (hf : algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) n =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) γ * f) :
    ∃ n', MvPolynomial.IsWeightedHomogeneous (wV nn) n' (wl l) ∧
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) n' =
        algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) γ ^ (l.length + 1) * Dlist l f := by
  induction l with
  | nil => exact ⟨n, hn, by simpa [Dlist] using hf⟩
  | cons i l ih =>
    obtain ⟨n1, h1, h2⟩ := ih
    exact ml_step i γ n1 (Dlist l f) (l.length + 1) (wl l) hγ h1 h2

theorem Dlist_fix (l : List (Fin d)) (hl : l.Nodup) (P : PolyRing (BlockVars nn) p)
    (hP : IsBlockMultilinear P) :
    Dlist l (algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (renB ∅ P)) =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (renB l.toFinset P) := by
  induction l with
  | nil => simp [Dlist]
  | cons i l ih =>
    have hi : i ∉ l.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.1 hl).1
    have e : Dlist (i :: l) (algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (renB ∅ P)) =
        Dv (dlt i) (Dlist l (algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (renB ∅ P))) := rfl
    rw [e, ih (List.nodup_cons.1 hl).2, Dv_alg, dP_renB _ i hi P hP, List.toFinset_cons]

end Blocks


/-! ## Part C: the constant Laurent coefficient as a functional -/

section CLCfun

variable {K : Type} [Field K]

/-- The constant Laurent coefficient. -/
def clc (f : RatFunc K) : K := Classical.choose (CLC_exists f)

theorem clc_spec (f : RatFunc K) : ConstLaurentCoeff f (clc f) := Classical.choose_spec (CLC_exists f)

theorem clc_eq {f : RatFunc K} {c : K} (h : ConstLaurentCoeff f c) : clc f = c :=
  CLC_unique (clc_spec f) h

theorem CLC_zero : ConstLaurentCoeff (0 : RatFunc K) 0 :=
  CLC_iff.2 ⟨0, 0, by simpa using Cong.zero (K := K) 0, by simp⟩

theorem CLC_one : ConstLaurentCoeff (1 : RatFunc K) 1 :=
  CLC_iff.2 ⟨0, 1, by simpa using Cong.one (K := K) 0, by simp⟩

theorem CLC_smul {f : RatFunc K} {c : K} (a : K) (h : ConstLaurentCoeff f c) :
    ConstLaurentCoeff (ι' (Polynomial.C a) * f) (a * c) := by
  obtain ⟨e, T, hT, hc⟩ := CLC_iff.1 h
  refine CLC_iff.2 ⟨e, Polynomial.C a * T, ?_, by rw [Polynomial.coeff_C_mul, hc]⟩
  rw [mul_assoc]
  exact (cong_poly e (Polynomial.C a)).mul hT

theorem CLC_sum {ι : Type} (s : Finset ι) (f : ι → RatFunc K) (c : ι → K)
    (h : ∀ i ∈ s, ConstLaurentCoeff (f i) (c i)) :
    ConstLaurentCoeff (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CLC_zero (K := K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact CLC.add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem CLC_map {K₁ K₂ : Type} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) (a b : Polynomial K₁)
    (hb : b ≠ 0) (c : K₁) (h : ConstLaurentCoeff (ι' a / ι' b) c) :
    ConstLaurentCoeff (ι' (a.map φ) / ι' (b.map φ)) (φ c) := by
  obtain ⟨e, N, D, T, hD, hf, hc, hdvd⟩ := h
  have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
  have hb1 : ι' b ≠ 0 := ι'_ne_zero hb
  have hD1 : ι' D ≠ 0 := ι'_ne_zero hD0
  have hpoly : a * Polynomial.X ^ e * D = N * b := by
    apply RatFunc.algebraMap_injective K₁
    have h1 : ι' a / ι' b * ι' (Polynomial.X ^ e) = ι' N / ι' D := by
      simpa [ι'] using hf
    rw [div_mul_eq_mul_div, div_eq_div_iff hb1 hD1] at h1
    simpa [ι'] using h1
  have hb' : b.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hb
  have hD' : (D.map φ).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; exact (map_ne_zero φ).2 hD
  have hD0' : D.map φ ≠ 0 := fun h0 => by simp [h0] at hD'
  refine ⟨e, N.map φ, D.map φ, T.map φ, hD', ?_, by rw [Polynomial.coeff_map, hc], ?_⟩
  · have h2 := congrArg (Polynomial.map φ) hpoly
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h2
    have h3 := congrArg (ι' (K := K₂)) h2
    simp only [ι', map_mul, map_pow] at h3 ⊢
    rw [div_mul_eq_mul_div, div_eq_div_iff (ι'_ne_zero hb') (ι'_ne_zero hD0')]
    exact h3
  · have := Polynomial.map_dvd φ hdvd
    simpa using this

/-- `λ_i = [t⁰] (t^i / B)`. -/
def lam (B : Polynomial K) (i : ℕ) : K := clc (ι' (Polynomial.X ^ i) / ι' B)

theorem lam_sum (B P : Polynomial K) :
    ConstLaurentCoeff (ι' P / ι' B) (∑ i ∈ P.support, P.coeff i * lam B i) := by
  have e : ι' P / ι' B = ∑ i ∈ P.support, ι' (Polynomial.C (P.coeff i)) * (ι' (Polynomial.X ^ i) / ι' B) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [ι', map_sum, map_mul, Finset.sum_div, mul_div_assoc]
  rw [e]
  exact CLC_sum _ _ _ fun i _ => CLC_smul _ (clc_spec _)

theorem b4_apply {n : ℕ} (Bm : Matrix (Fin n) (Fin n) (RatFunc K)) (B0 : Matrix (Fin n) (Fin n) K)
    (hB0 : ∀ i j, ConstLaurentCoeff (Bm i j) (B0 i j))
    (u : Polynomial K) (e E : ℕ) (hu : u.coeff 0 ≠ 0)
    (hmin : ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ Pm : Polynomial K,
      (Bm.submatrix ρ c).det = ι' Pm / ι' (Polynomial.X ^ e * u) ^ E) :
    B0.rank ≤ Bm.rank + E * e := by
  refine appB_4 Bm (E * e) ?_ B0 hB0
  intro k ρ c
  obtain ⟨Pm, hPm⟩ := hmin k ρ c
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hu1 : ι' u ≠ 0 := ι'_ne_zero hu0
  have ht : (ι' (Polynomial.X : Polynomial K)) ≠ 0 := ι'_ne_zero Polynomial.X_ne_zero
  refine ⟨Pm, u ^ E, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hu
  · rw [hPm]
    simp only [ι', map_mul, map_pow] at ht hu1 ⊢
    field_simp
    ring

end CLCfun

/-! ## The substitution `X ↦ arc`, `Y ↦ Y`, and the extended functional -/

section Subst

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Algebra (ZMod p) Fq]

/-- Coefficient ring `F_q[Y]`. -/
abbrev SS (nn : Fin d → ℕ) (Fq : Type) [Field Fq] := MvPolynomial (BlockVars nn) Fq

/-- The field `F_q(Y)`. -/
abbrev KK (nn : Fin d → ℕ) (Fq : Type) [Field Fq] := FractionRing (SS nn Fq)

/-- `X ↦ a(t)`, `Y ↦ Y`. -/
def psi (a : BlockVars nn → Polynomial Fq) : PolyRing (VV nn) p →+* Polynomial (SS nn Fq) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C.comp (algebraMap (ZMod p) Fq)))
    (Sum.elim (fun x => (a x).map MvPolynomial.C) (fun x => Polynomial.C (MvPolynomial.X x)))

/-- `g ↦ g(a(t))` for polynomials in the `X`-variables. -/
def psiX (a : BlockVars nn → Polynomial Fq) : PolyRing (BlockVars nn) p →+* Polynomial Fq :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap (ZMod p) Fq)) a

theorem psi_inl (a : BlockVars nn → Polynomial Fq) (g : PolyRing (BlockVars nn) p) :
    psi a (MvPolynomial.rename Sum.inl g) = (psiX a g).map MvPolynomial.C := by
  have key : (psi (p := p) a).comp (MvPolynomial.rename Sum.inl : PolyRing (BlockVars nn) p →ₐ[ZMod p] _).toRingHom =
      (Polynomial.mapRingHom MvPolynomial.C).comp (psiX a) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r; simp [psi, psiX]
    · intro x; simp [psi, psiX]
  exact DFunLike.congr_fun key g

theorem psi_inr (a : BlockVars nn → Polynomial Fq) (g : PolyRing (BlockVars nn) p) :
    psi a (MvPolynomial.rename Sum.inr g) =
      Polynomial.C (MvPolynomial.map (algebraMap (ZMod p) Fq) g) := by
  have key : (psi (p := p) a).comp (MvPolynomial.rename Sum.inr : PolyRing (BlockVars nn) p →ₐ[ZMod p] _).toRingHom =
      (Polynomial.C).comp (MvPolynomial.map (algebraMap (ZMod p) Fq)) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r; simp [psi]
    · intro x; simp [psi]
  exact DFunLike.congr_fun key g

/-- All coefficients weighted homogeneous. -/
def WW (T : Fin d → ℕ) (P : Polynomial (SS nn Fq)) : Prop :=
  ∀ i, MvPolynomial.IsWeightedHomogeneous (wX nn) (P.coeff i) T

theorem WW.mul {T T' : Fin d → ℕ} {P Q : Polynomial (SS nn Fq)} (hP : WW T P) (hQ : WW T' Q) :
    WW (T + T') (P * Q) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x _ => (hP x.1).mul (hQ x.2)

theorem WW.one : WW (nn := nn) (Fq := Fq) 0 1 := by
  intro i
  rw [Polynomial.coeff_one]
  split_ifs
  · exact MvPolynomial.isWeightedHomogeneous_one _ _
  · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem WW.pow {T : Fin d → ℕ} {P : Polynomial (SS nn Fq)} (hP : WW T P) :
    ∀ k : ℕ, WW (k • T) (P ^ k)
  | 0 => by rw [pow_zero, zero_smul]; exact WW.one
  | k + 1 => by rw [pow_succ, succ_nsmul]; exact (WW.pow hP k).mul hP

theorem psi_X_WW (a : BlockVars nn → Polynomial Fq) (v : VV nn) :
    WW (wV nn v) (psi (p := p) a (MvPolynomial.X v)) := by
  intro i
  rcases v with x | x
  · simp only [psi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl,
      Polynomial.coeff_map, wV]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · simp only [psi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr,
      Polynomial.coeff_C, wV]
    split_ifs
    · exact MvPolynomial.isWeightedHomogeneous_X (R := Fq) (wX nn) x
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem psi_monomial_WW (a : BlockVars nn → Polynomial Fq) (s : VV nn →₀ ℕ) (c : ZMod p) :
    WW (Finsupp.weight (wV nn) s) (psi (p := p) a (MvPolynomial.monomial s c)) := by
  classical
  refine Finsupp.induction s ?_ ?_
  · intro i
    have : psi (p := p) a (MvPolynomial.monomial 0 c) =
        Polynomial.C (MvPolynomial.C (algebraMap (ZMod p) Fq c)) := by
      simp [psi]
    have hw : Finsupp.weight (wV nn) (0 : VV nn →₀ ℕ) = 0 := map_zero _
    rw [this, Polynomial.coeff_C, hw]
    split_ifs
    · exact MvPolynomial.isWeightedHomogeneous_C _ _
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  · intro v k s' _ _ ih
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single]
    exact ((psi_X_WW a v).pow k).mul ih

theorem psi_WW (a : BlockVars nn → Polynomial Fq) (n : PolyRing (VV nn) p) (T : Fin d → ℕ)
    (hn : MvPolynomial.IsWeightedHomogeneous (wV nn) n T) : WW T (psi a n) := by
  intro i
  rw [← MvPolynomial.support_sum_monomial_coeff n, map_sum, Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  have := psi_monomial_WW (p := p) a s (n.coeff s) i
  rwa [hn (MvPolynomial.mem_support_iff.1 hs)] at this

/-- The extended functional `P ↦ [t⁰] (P / B)` on polynomials with coefficients in `F_q[Y]`. -/
def LamS (B : Polynomial Fq) (P : Polynomial (SS nn Fq)) : SS nn Fq :=
  P.sum fun i c => c * MvPolynomial.C (lam B i)

theorem LamS_eq (B : Polynomial Fq) (P : Polynomial (SS nn Fq)) (s : Finset ℕ) (hs : P.support ⊆ s) :
    LamS B P = ∑ i ∈ s, P.coeff i * MvPolynomial.C (lam B i) := by
  rw [LamS, Polynomial.sum_def]
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.1 hi, zero_mul]

theorem LamS_add (B : Polynomial Fq) (P Q : Polynomial (SS nn Fq)) :
    LamS B (P + Q) = LamS B P + LamS B Q := by
  classical
  rw [LamS_eq B (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    LamS_eq B P (P.support ∪ Q.support) Finset.subset_union_left,
    LamS_eq B Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_add, add_mul]

theorem LamS_WW (B : Polynomial Fq) (P : Polynomial (SS nn Fq)) (T : Fin d → ℕ) (hP : WW T P) :
    MvPolynomial.IsWeightedHomogeneous (wX nn) (LamS B P) T := by
  rw [LamS, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  have := (hP i).mul (MvPolynomial.isWeightedHomogeneous_C (wX nn) (lam B i))
  rwa [add_zero] at this

theorem LamS_const (B Q : Polynomial Fq) (s : SS nn Fq) :
    LamS B (Q.map MvPolynomial.C * Polynomial.C s) = s * MvPolynomial.C (clc (ι' Q / ι' B)) := by
  have hsub : (Q.map MvPolynomial.C * Polynomial.C s : Polynomial (SS nn Fq)).support ⊆ Q.support := by
    intro i hi
    rw [Polynomial.mem_support_iff] at hi ⊢
    intro h0
    apply hi
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, h0, map_zero, zero_mul]
  rw [LamS_eq B _ Q.support hsub, clc_eq (lam_sum B Q), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, map_mul]
  ring

theorem LamS_clc (B : Polynomial Fq) (hB : B ≠ 0) (P : Polynomial (SS nn Fq)) :
    ConstLaurentCoeff
      (ι' (P.map (algebraMap (SS nn Fq) (KK nn Fq))) / ι' (B.map (algebraMap Fq (KK nn Fq))))
      (algebraMap (SS nn Fq) (KK nn Fq) (LamS B P)) := by
  have e : ι' (P.map (algebraMap (SS nn Fq) (KK nn Fq))) / ι' (B.map (algebraMap Fq (KK nn Fq))) =
      ∑ i ∈ P.support, ι' (Polynomial.C (algebraMap (SS nn Fq) (KK nn Fq) (P.coeff i))) *
        (ι' ((Polynomial.X ^ i : Polynomial Fq).map (algebraMap Fq (KK nn Fq))) /
          ι' (B.map (algebraMap Fq (KK nn Fq)))) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [ι', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_sum, map_mul, Finset.sum_div, mul_div_assoc]
  rw [e, LamS, Polynomial.sum_def, map_sum]
  refine CLC_sum _ _ _ fun i _ => ?_
  rw [map_mul]
  have h1 := CLC_map (algebraMap Fq (KK nn Fq)) (Polynomial.X ^ i) B hB _ (clc_spec _)
  have h2 : algebraMap (SS nn Fq) (KK nn Fq) (MvPolynomial.C (lam B i)) =
      algebraMap Fq (KK nn Fq) (lam B i) := by
    rw [IsScalarTower.algebraMap_apply Fq (SS nn Fq) (KK nn Fq), MvPolynomial.algebraMap_eq]
  rw [h2]
  exact CLC_smul _ h1

end Subst


/-! ## Part D: the projection `L : F_q → F_p` costs a factor `m` in rank -/

section Proj

variable {σ : Type} {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Algebra (ZMod p) Fq]

/-- Apply a function to each coefficient. -/
def mapC {A B : Type} [CommSemiring A] [CommSemiring B] (g : A → B) (f : MvPolynomial σ A) :
    MvPolynomial σ B :=
  ∑ s ∈ f.support, MvPolynomial.monomial s (g (f.coeff s))

theorem mapC_coeff {A B : Type} [CommSemiring A] [CommSemiring B] (g : A → B) (hg : g 0 = 0)
    (f : MvPolynomial σ A) (t : σ →₀ ℕ) : (mapC g f).coeff t = g (f.coeff t) := by
  classical
  rw [mapC, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' f.support t]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, hg]

theorem mapC_support {A B : Type} [CommSemiring A] [CommSemiring B] (g : A → B) (hg : g 0 = 0)
    (f : MvPolynomial σ A) : (mapC g f).support ⊆ f.support := by
  intro t ht
  rw [MvPolynomial.mem_support_iff, mapC_coeff g hg] at ht
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact ht (by rw [h0, hg])

/-- Coefficientwise application of an `F_p`-linear functional. -/
def Lt (L : Fq →ₗ[ZMod p] ZMod p) (f : MvPolynomial σ Fq) : MvPolynomial σ (ZMod p) := mapC L f

theorem Lt_coeff (L : Fq →ₗ[ZMod p] ZMod p) (f : MvPolynomial σ Fq) (t : σ →₀ ℕ) :
    (Lt L f).coeff t = L (f.coeff t) := mapC_coeff L (map_zero L) f t

theorem Lt_add (L : Fq →ₗ[ZMod p] ZMod p) (f g : MvPolynomial σ Fq) :
    Lt L (f + g) = Lt L f + Lt L g := by
  ext t; simp [Lt_coeff]

theorem Lt_zero (L : Fq →ₗ[ZMod p] ZMod p) : Lt L (0 : MvPolynomial σ Fq) = 0 := by
  ext t; simp [Lt_coeff]

theorem Lt_sum (L : Fq →ₗ[ZMod p] ZMod p) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ Fq) :
    Lt L (∑ i ∈ s, f i) = ∑ i ∈ s, Lt L (f i) := by
  ext t; simp [Lt_coeff]

theorem Lt_smul (L : Fq →ₗ[ZMod p] ZMod p) (g : MvPolynomial σ (ZMod p)) (f : MvPolynomial σ Fq) :
    Lt L (MvPolynomial.map (algebraMap (ZMod p) Fq) g * f) = g * Lt L f := by
  classical
  ext t
  rw [Lt_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, Lt_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem Lt_map (L : Fq →ₗ[ZMod p] ZMod p) (hL : L 1 = 1) (g : MvPolynomial σ (ZMod p)) :
    Lt L (MvPolynomial.map (algebraMap (ZMod p) Fq) g) = g := by
  have := Lt_smul L g 1
  rw [mul_one] at this
  rw [this]
  have h1 : Lt L (1 : MvPolynomial σ Fq) = 1 := by
    classical
    ext t
    rw [Lt_coeff, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hL
    · exact map_zero L
  rw [h1, mul_one]

theorem Lt_support (L : Fq →ₗ[ZMod p] ZMod p) (f : MvPolynomial σ Fq) :
    (Lt L f).support ⊆ f.support := mapC_support L (map_zero L) f

theorem basis_decomp {m : ℕ} (β : Module.Basis (Fin m) (ZMod p) Fq) (f : MvPolynomial σ Fq) :
    f = ∑ l : Fin m, MvPolynomial.C (β l) *
      MvPolynomial.map (algebraMap (ZMod p) Fq) (Lt (β.coord l) f) := by
  ext t
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Lt_coeff]
  conv_lhs => rw [← β.sum_repr (f.coeff t)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, mul_comm]
  rfl

theorem frob_fixed [Fintype Fq] (c : Fq) (hc : c ^ p = c) : ∃ a : ZMod p, algebraMap (ZMod p) Fq a = c := by
  classical
  by_contra hcon
  push Not at hcon
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  set P : Polynomial Fq := Polynomial.X ^ p - Polynomial.X with hP
  have hdeg : P.natDegree = p := Polynomial.natDegree_X_pow_sub_X hp1
  have hP0 : P ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg; omega
  have hinj : Function.Injective (algebraMap (ZMod p) Fq) := (algebraMap (ZMod p) Fq).injective
  let T : Finset Fq := insert c (Finset.univ.image (algebraMap (ZMod p) Fq))
  have hT : T ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [hc, sub_self]
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← map_pow, ZMod.pow_card, sub_self]
  have hcardT : T.card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ZMod.card]
    intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    exact hcon a ha
  have h1 := Finset.card_le_card hT
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  omega

/-- A nonzero polynomial over `F_q` has a nonzero multiple with coefficients in `F_p`. -/
theorem exists_norm [Fintype Fq] [CharP Fq p] (m : ℕ) (hm : 1 ≤ m) (hq : ∀ x : Fq, x ^ p ^ m = x)
    (h : MvPolynomial σ Fq) (hh : h ≠ 0) :
    ∃ (h' : MvPolynomial σ Fq) (h0 : MvPolynomial σ (ZMod p)), h0 ≠ 0 ∧
      h' * h = MvPolynomial.map (algebraMap (ZMod p) Fq) h0 := by
  classical
  let f : ℕ → MvPolynomial σ Fq := fun k => MvPolynomial.map (iterateFrobenius Fq p k) h
  have hf0 : f 0 = h := by
    simp only [f]
    rw [iterateFrobenius_zero, MvPolynomial.map_id]
  have hfm : f m = h := by
    have : iterateFrobenius Fq p m = RingHom.id Fq := by
      ext x; simp [iterateFrobenius_def, hq x]
    simp only [f]
    rw [this, MvPolynomial.map_id]
  have hfne : ∀ k, f k ≠ 0 := fun k =>
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (iterateFrobenius Fq p k).injective)).2 hh
  have hfs : ∀ k, MvPolynomial.map (frobenius Fq p) (f k) = f (k + 1) := by
    intro k
    simp only [f]
    have e : (frobenius Fq p).comp (iterateFrobenius Fq p k) = iterateFrobenius Fq p (k + 1) := by
      ext x
      simp [iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
    rw [MvPolynomial.map_map, e]
  set N := ∏ k ∈ Finset.range m, f k with hN
  have hNne : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hfne k
  have hfix : MvPolynomial.map (frobenius Fq p) N = N := by
    rw [hN, map_prod]
    simp only [hfs]
    have h1 := Finset.prod_range_succ' f m
    have h2 := Finset.prod_range_succ f m
    rw [h2, hfm, hf0] at h1
    exact (mul_right_cancel₀ hh h1).symm
  have hcoef : ∀ t, ∃ a : ZMod p, algebraMap (ZMod p) Fq a = N.coeff t := by
    intro t
    apply frob_fixed
    have := congrArg (fun P : MvPolynomial σ Fq => P.coeff t) hfix
    simp only [MvPolynomial.coeff_map, frobenius_def] at this
    exact this
  choose a ha using hcoef
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : (∏ k ∈ Finset.range m', f (k + 1)) * h = N := by
    rw [hN, Finset.prod_range_succ' f m', hf0]
  have e2 : MvPolynomial.map (algebraMap (ZMod p) Fq)
      (∑ s ∈ N.support, MvPolynomial.monomial s (a s)) = N := by
    ext t
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' N.support t]
    by_cases ht : t ∈ N.support
    · rw [if_pos ht, ha]
    · rw [if_neg ht, MvPolynomial.notMem_support_iff.1 ht, map_zero]
  exact ⟨∏ k ∈ Finset.range m', f (k + 1), ∑ s ∈ N.support, MvPolynomial.monomial s (a s),
    fun hz => hNne (by rw [← e2, hz, map_zero]), by rw [e1, e2]⟩

end Proj


section ProjRank

variable {σ : Type} {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Algebra (ZMod p) Fq]

theorem proj_rank [Fintype Fq] [CharP Fq p] {m : ℕ} (hm : 1 ≤ m) (hq : ∀ x : Fq, x ^ p ^ m = x)
    (β : Module.Basis (Fin m) (ZMod p) Fq) (L : Fq →ₗ[ZMod p] ZMod p) {n : ℕ}
    (Tq : Matrix (Fin n) (Fin n) (MvPolynomial σ Fq)) :
    ((Tq.map (Lt L)).map (algebraMap (MvPolynomial σ (ZMod p))
        (FractionRing (MvPolynomial σ (ZMod p))))).rank ≤
      m * (Tq.map (algebraMap (MvPolynomial σ Fq) (FractionRing (MvPolynomial σ Fq)))).rank := by
  classical
  set al := algebraMap (MvPolynomial σ Fq) (FractionRing (MvPolynomial σ Fq)) with hal
  set alp := algebraMap (MvPolynomial σ (ZMod p)) (FractionRing (MvPolynomial σ (ZMod p))) with halp
  set ρ := (Tq.map al).rank with hρ
  obtain ⟨U, W, hUW⟩ : ∃ (U : Matrix (Fin n) (Fin ρ) (FractionRing (MvPolynomial σ Fq)))
      (W : Matrix (Fin ρ) (Fin n) (FractionRing (MvPolynomial σ Fq))), Tq.map al = U * W :=
    rank_fact (Tq.map al)
  obtain ⟨b1, hb1⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial σ Fq)) (fun x : Fin n × Fin ρ => U x.1 x.2)
  obtain ⟨b2, hb2⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial σ Fq)) (fun x : Fin ρ × Fin n => W x.1 x.2)
  choose U0 hU0 using hb1
  choose W0 hW0 using hb2
  have hne : ((b1 : MvPolynomial σ Fq) * (b2 : MvPolynomial σ Fq)) ≠ 0 :=
    mul_ne_zero (nonZeroDivisors.ne_zero b1.2) (nonZeroDivisors.ne_zero b2.2)
  have key1 : ∀ a c, ((b1 : MvPolynomial σ Fq) * (b2 : MvPolynomial σ Fq)) * Tq a c =
      ∑ i, U0 (a, i) * W0 (i, c) := by
    intro a c
    apply IsFractionRing.injective (MvPolynomial σ Fq) (FractionRing (MvPolynomial σ Fq))
    have h1 : al (Tq a c) = ∑ i, U a i * W i c := by
      have := congrFun (congrFun hUW a) c
      simpa [Matrix.mul_apply] using this
    simp only [map_mul, map_sum]
    rw [← hal, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := hU0 (a, i)
    have e2 := hW0 (i, c)
    simp only [Algebra.smul_def] at e1 e2
    rw [← hal] at e1 e2
    rw [e1, e2]; ring
  obtain ⟨h', h0, hh0, hnorm⟩ := exists_norm m hm hq _ hne
  have key2 : ∀ a c, MvPolynomial.map (algebraMap (ZMod p) Fq) h0 * Tq a c =
      ∑ i, (h' * U0 (a, i)) * W0 (i, c) := by
    intro a c
    rw [← hnorm, mul_assoc, key1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key3 : ∀ a c, h0 * Lt L (Tq a c) =
      ∑ x : Fin ρ × Fin m, Lt (β.coord x.2) (h' * U0 (a, x.1)) *
        Lt L (MvPolynomial.C (β x.2) * W0 (x.1, c)) := by
    intro a c
    rw [← Lt_smul, key2, Lt_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdec := basis_decomp β (h' * U0 (a, i))
    have h1 := congrArg (fun z => Lt L (z * W0 (i, c))) hdec
    beta_reduce at h1
    rw [h1, Finset.sum_mul, Lt_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Lt_smul]
    congr 1
    ring
  let U2 : Matrix (Fin n) (Fin ρ × Fin m) (MvPolynomial σ (ZMod p)) :=
    Matrix.of fun a x => Lt (β.coord x.2) (h' * U0 (a, x.1))
  let W2 : Matrix (Fin ρ × Fin m) (Fin n) (MvPolynomial σ (ZMod p)) :=
    Matrix.of fun x c => Lt L (MvPolynomial.C (β x.2) * W0 (x.1, c))
  have heq : alp h0 • (Tq.map (Lt L)).map alp = U2.map alp * W2.map alp := by
    ext a c
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mul_apply, U2, W2,
      Matrix.of_apply]
    rw [← map_mul, key3, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul]
  have hh0' : alp h0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hh0
  rw [← AppASteps.rank_smul_of_ne hh0', heq]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp [mul_comm]

end ProjRank


/-! ## Part E: assembly -/

section Assembly

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- A common denominator of all minors, of degree at most the height. -/
theorem exists_den (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) :
    ∃ g : PolyRing (BlockVars nn) p, g ≠ 0 ∧ g.totalDegree ≤ height M ∧
      ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing (BlockVars nn) p,
        algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
          algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) g * (M.submatrix ρ c).det := by
  obtain ⟨w, hw, hh⟩ := Height.height_spec M
  obtain ⟨s, hs, hws⟩ := hw.1
  have h0 := hws (Height.I0 n n)
  rw [Height.minors_I0, mul_one] at h0
  refine ⟨w (Height.I0 n n), ?_, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at h0
    exact hs h0.symm
  · rw [hh]
    exact Finset.le_sup (f := fun i => (w i).totalDegree) (Finset.mem_univ _)
  · intro k ρ c
    have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding ρ
    refine ⟨w ⟨⟨k, by omega⟩, (ρ, c)⟩, ?_⟩
    rw [hws, h0]
    rfl

/-- The embedding `F_p(X) → F_p(X, Y)`. -/
def iXg : PolyRing (BlockVars nn) p →+* RatFn (VV nn) p :=
  (algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p)).comp
    (MvPolynomial.rename Sum.inl : PolyRing (BlockVars nn) p →ₐ[ZMod p] PolyRing (VV nn) p).toRingHom

theorem iXg_inj : Function.Injective (iXg (nn := nn) (p := p)) := by
  unfold iXg
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact (IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _ Sum.inl_injective)

/-- The embedding `F_p(X) → F_p(X, Y)`. -/
def iX : RatFn (BlockVars nn) p →+* RatFn (VV nn) p := IsFractionRing.lift iXg_inj

theorem iX_alg (q : PolyRing (BlockVars nn) p) :
    iX (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q) =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (MvPolynomial.rename Sum.inl q) :=
  IsFractionRing.lift_algebraMap _ _

/-- The mixed derivative, once in each block. -/
def Sd (f : RatFn (BlockVars nn) p) : RatFn (VV nn) p := Dlist (List.finRange d) (iX f)

theorem Sd_add (f g : RatFn (BlockVars nn) p) : Sd (f + g) = Sd f + Sd g := by
  rw [Sd, map_add, Dlist_add]; rfl

theorem Sd_zero : Sd (0 : RatFn (BlockVars nn) p) = 0 := by
  have := Sd_add (0 : RatFn (BlockVars nn) p) 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem Sd_neg (f : RatFn (BlockVars nn) p) : Sd (-f) = - Sd f := by
  have := Sd_add f (-f)
  rw [add_neg_cancel, Sd_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem Sd_fix (P : PolyRing (BlockVars nn) p) (hP : IsBlockMultilinear P) :
    Sd (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) P) =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (MvPolynomial.rename Sum.inr P) := by
  rw [Sd, iX_alg, ← renB_empty, Dlist_fix _ (List.nodup_finRange d) P hP, List.toFinset_finRange,
    renB_univ]

theorem S_minors (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) (g : PolyRing (BlockVars nn) p)
    (hg : ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing (BlockVars nn) p,
        algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
          algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) g * (M.submatrix ρ c).det) :
    MinorsIn ((MvPolynomial.rename Sum.inl g : PolyRing (VV nn) p) ^ 2 ^ d) (M.map Sd) := by
  have h1 : MinorsIn (MvPolynomial.rename Sum.inl g : PolyRing (VV nn) p) (M.map iX) := by
    intro k ρ c
    obtain ⟨q, hq⟩ := hg k ρ c
    refine ⟨MvPolynomial.rename Sum.inl q, ?_⟩
    rw [← iX_alg, hq, map_mul, iX_alg, RingHom.map_det]
    rfl
  have h2 := minors_Dlist (List.finRange d) _ _ h1
  rw [List.length_finRange] at h2
  exact h2

theorem S_rank (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) :
    (M.map Sd).rank ≤ 2 ^ d * M.rank := by
  have h1 := rank_Dlist (List.finRange d) (M.map (iX (nn := nn) (p := p)))
  rw [List.length_finRange] at h1
  have h2 : (M.map (iX (nn := nn) (p := p))).rank ≤ M.rank := by
    obtain ⟨ρ, c, hdet⟩ := exists_minor_ne_zero (M.map (iX (nn := nn) (p := p)))
    refine le_rank_of_minor_ne_zero M ρ c fun h0 => hdet ?_
    have : ((M.map iX).submatrix ρ c).det = iX (M.submatrix ρ c).det := by
      rw [RingHom.map_det]; rfl
    rw [this, h0, map_zero]
  exact h1.trans (Nat.mul_le_mul_left _ h2)

theorem S_entry (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) (g : PolyRing (BlockVars nn) p)
    (hg : ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing (BlockVars nn) p,
        algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
          algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) g * (M.submatrix ρ c).det)
    (a b : Fin n) :
    ∃ n' : PolyRing (VV nn) p, MvPolynomial.IsWeightedHomogeneous (wV nn) n' 1 ∧
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) n' =
        algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (MvPolynomial.rename Sum.inl g) ^ (d + 1) *
          Sd (M a b) := by
  obtain ⟨q, hq⟩ := hg 1 ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
    ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  rw [Matrix.det_unique] at hq
  have hq : algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
      algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) g * M a b := hq
  have := ml_Dlist (List.finRange d) (MvPolynomial.rename Sum.inl g) (MvPolynomial.rename Sum.inl q)
    (iX (M a b)) (wh_rename_inl g) (wh_rename_inl q) (by rw [← iX_alg, hq, map_mul, iX_alg])
  rw [wl_finRange, List.length_finRange] at this
  exact this

/-- Entries whose mixed derivative has a block-multilinear numerator over `G^(d+1)`. -/
def WG (G : PolyRing (BlockVars nn) p) : AddSubgroup (RatFn (BlockVars nn) p) where
  carrier := {f | ∃ n' : PolyRing (VV nn) p, MvPolynomial.IsWeightedHomogeneous (wV nn) n' 1 ∧
    algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) n' =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (MvPolynomial.rename Sum.inl G) ^ (d + 1) * Sd f}
  zero_mem' := ⟨0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, by rw [Sd_zero]; simp⟩
  add_mem' := by
    rintro f g ⟨n1, h1, e1⟩ ⟨n2, h2, e2⟩
    exact ⟨n1 + n2, h1.add h2, by rw [map_add, e1, e2, Sd_add, mul_add]⟩
  neg_mem' := by
    rintro f ⟨n1, h1, e1⟩
    exact ⟨-n1, (MvPolynomial.weightedHomogeneousSubmodule (ZMod p) (wV nn) 1).neg_mem h1,
      by rw [map_neg, e1, Sd_neg, mul_neg]⟩

theorem mem_WG_of_minors (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))
    (G gM cM : PolyRing (BlockVars nn) p) (hG : G = gM * cM)
    (hg : ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing (BlockVars nn) p,
        algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
          algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) gM * (M.submatrix ρ c).det)
    (a b : Fin n) : M a b ∈ WG G := by
  obtain ⟨n', h1, e1⟩ := S_entry M gM hg a b
  refine ⟨n' * (MvPolynomial.rename Sum.inl cM) ^ (d + 1), ?_, ?_⟩
  · have := h1.mul ((wh_rename_inl (nn := nn) cM).pow (d + 1))
    simpa using this
  · rw [map_mul, e1, hG, map_mul, map_mul, map_pow, mul_pow]
    ring

theorem alg_mem_WG (G : PolyRing (BlockVars nn) p) (P : PolyRing (BlockVars nn) p)
    (hP : IsBlockMultilinear P) :
    algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) P ∈ WG G := by
  refine ⟨(MvPolynomial.rename Sum.inl G) ^ (d + 1) * MvPolynomial.rename Sum.inr P, ?_, ?_⟩
  · have := ((wh_rename_inl (nn := nn) G).pow (d + 1)).mul (wh_rename_inr P hP)
    simpa using this
  · rw [map_mul, map_pow, Sd_fix P hP]

open Classical in
/-- The numerator of the mixed derivative over `G^(d+1)`. -/
def numf (G : PolyRing (BlockVars nn) p) (f : RatFn (BlockVars nn) p) : PolyRing (VV nn) p :=
  if h : f ∈ WG G then Classical.choose h else 0

theorem numf_spec (G : PolyRing (BlockVars nn) p) {f : RatFn (BlockVars nn) p} (h : f ∈ WG G) :
    MvPolynomial.IsWeightedHomogeneous (wV nn) (numf G f) 1 ∧
    algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (numf G f) =
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (MvPolynomial.rename Sum.inl G) ^ (d + 1) * Sd f := by
  rw [numf, dif_pos h]
  exact Classical.choose_spec h

theorem numf_wh (G : PolyRing (BlockVars nn) p) (f : RatFn (BlockVars nn) p) :
    MvPolynomial.IsWeightedHomogeneous (wV nn) (numf G f) 1 := by
  by_cases h : f ∈ WG G
  · exact (numf_spec G h).1
  · rw [numf, dif_neg h]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem numf_add (G : PolyRing (BlockVars nn) p) {f g : RatFn (BlockVars nn) p} (hf : f ∈ WG G)
    (hg : g ∈ WG G) : numf G (f + g) = numf G f + numf G g := by
  apply IsFractionRing.injective (PolyRing (VV nn) p) (RatFn (VV nn) p)
  rw [map_add, (numf_spec G hf).2, (numf_spec G hg).2, (numf_spec G ((WG G).add_mem hf hg)).2,
    Sd_add, mul_add]

variable {Fq : Type} [Field Fq] [Algebra (ZMod p) Fq]

/-- The entrywise operation. -/
def entryMap (L : Fq →ₗ[ZMod p] ZMod p) (G : PolyRing (BlockVars nn) p)
    (a : BlockVars nn → Polynomial Fq) (f : RatFn (BlockVars nn) p) : PolyRing (BlockVars nn) p :=
  Lt L (LamS ((psiX a G) ^ (d + 1)) (psi a (numf G f)))

theorem entryMap_add (L : Fq →ₗ[ZMod p] ZMod p) (G : PolyRing (BlockVars nn) p)
    (a : BlockVars nn → Polynomial Fq) {f g : RatFn (BlockVars nn) p} (hf : f ∈ WG G)
    (hg : g ∈ WG G) : entryMap L G a (f + g) = entryMap L G a f + entryMap L G a g := by
  rw [entryMap, numf_add G hf hg, map_add, LamS_add, Lt_add]; rfl

theorem entryMap_bm (L : Fq →ₗ[ZMod p] ZMod p) (G : PolyRing (BlockVars nn) p)
    (a : BlockVars nn → Polynomial Fq) (f : RatFn (BlockVars nn) p) :
    IsBlockMultilinear (entryMap L G a f) := by
  have h1 := LamS_WW ((psiX a G) ^ (d + 1)) _ 1 (psi_WW a _ 1 (numf_wh G f))
  have h2 := (bmr_iff _).2 h1
  intro mono hmono i
  exact h2 mono (Lt_support L _ hmono) i

theorem entryMap_fix (L : Fq →ₗ[ZMod p] ZMod p) (hL : L 1 = 1) (G : PolyRing (BlockVars nn) p)
    (a : BlockVars nn → Polynomial Fq) (hGa : psiX a G ≠ 0) (P : PolyRing (BlockVars nn) p)
    (hP : IsBlockMultilinear P) :
    entryMap L G a (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) P) = P := by
  have hmem := alg_mem_WG G P hP
  have hnum : numf G (algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) P) =
      (MvPolynomial.rename Sum.inl G) ^ (d + 1) * MvPolynomial.rename Sum.inr P := by
    apply IsFractionRing.injective (PolyRing (VV nn) p) (RatFn (VV nn) p)
    rw [(numf_spec G hmem).2, map_mul, map_pow, Sd_fix P hP]
  have hB : (psiX a G) ^ (d + 1) ≠ 0 := pow_ne_zero _ hGa
  rw [entryMap, hnum, map_mul, map_pow, psi_inl, psi_inr, ← Polynomial.map_pow, LamS_const,
    div_self (ι'_ne_zero hB), clc_eq CLC_one, map_one, mul_one, Lt_map L hL]

/-- `psi` followed by the embedding into `F_q(Y)(t)`. -/
def psiK (a : BlockVars nn → Polynomial Fq) : PolyRing (VV nn) p →+* RatFunc (KK nn Fq) :=
  (algebraMap (Polynomial (KK nn Fq)) (RatFunc (KK nn Fq))).comp
    ((Polynomial.mapRingHom (algebraMap (SS nn Fq) (KK nn Fq))).comp (psi a))

theorem algFqK_eq : algebraMap Fq (KK nn Fq) =
    (algebraMap (SS nn Fq) (KK nn Fq)).comp MvPolynomial.C := by
  ext c
  rw [IsScalarTower.algebraMap_apply Fq (SS nn Fq) (KK nn Fq), MvPolynomial.algebraMap_eq]
  rfl

theorem psiK_inl (a : BlockVars nn → Polynomial Fq) (g : PolyRing (BlockVars nn) p) :
    psiK a (MvPolynomial.rename Sum.inl g) = ι' ((psiX a g).map (algebraMap Fq (KK nn Fq))) := by
  rw [psiK, RingHom.comp_apply, RingHom.comp_apply, psi_inl, Polynomial.coe_mapRingHom,
    Polynomial.map_map, algFqK_eq]

theorem psiK_inl_ne (a : BlockVars nn → Polynomial Fq) (g : PolyRing (BlockVars nn) p)
    (hg : psiX a g ≠ 0) : psiK a (MvPolynomial.rename Sum.inl g) ≠ 0 := by
  rw [psiK_inl]
  exact ι'_ne_zero ((Polynomial.map_ne_zero_iff (algebraMap Fq (KK nn Fq)).injective).2 hg)

end Assembly


section EntryRank

variable {d : ℕ} {nn : Fin d → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {Fq : Type} [Field Fq] [Algebra (ZMod p) Fq]

theorem minor_transfer (G gM : PolyRing (BlockVars nn) p) (a : BlockVars nn → Polynomial Fq)
    (hGa : psiX a G ≠ 0) (hgMa : psiX a gM ≠ 0)
    (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))
    (hgM : ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing (BlockVars nn) p,
        algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
          algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) gM * (M.submatrix ρ c).det)
    (hW : ∀ i j, M i j ∈ WG G) (k : ℕ) (ρ c : Fin k ↪ Fin n) :
    ∃ q : PolyRing (VV nn) p,
      algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) q =
        algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) (MvPolynomial.rename Sum.inl gM) ^ 2 ^ d *
          ((M.map Sd).submatrix ρ c).det ∧
      ((Matrix.of fun i j => psiK a (numf G (M i j)) /
          psiK a (MvPolynomial.rename Sum.inl G) ^ (d + 1) :
            Matrix (Fin n) (Fin n) (RatFunc (KK nn Fq))).submatrix ρ c).det =
        psiK a q / psiK a (MvPolynomial.rename Sum.inl gM) ^ 2 ^ d := by
  set al := algebraMap (PolyRing (VV nn) p) (RatFn (VV nn) p) with hal
  set γ : PolyRing (VV nn) p := MvPolynomial.rename Sum.inl gM with hγ
  set 𝔤 : PolyRing (VV nn) p := MvPolynomial.rename Sum.inl G with h𝔤
  obtain ⟨q, hq⟩ := S_minors M gM hgM k ρ c
  rw [map_pow] at hq
  refine ⟨q, hq, ?_⟩
  let Nm : Matrix (Fin k) (Fin k) (PolyRing (VV nn) p) := Matrix.of fun i j => numf G (M (ρ i) (c j))
  have hNm : al.mapMatrix Nm = (al 𝔤 ^ (d + 1)) • (M.map Sd).submatrix ρ c := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Nm, Matrix.of_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    exact (numf_spec G (hW _ _)).2
  have hdetN : al Nm.det = (al 𝔤 ^ (d + 1)) ^ k * ((M.map Sd).submatrix ρ c).det := by
    rw [RingHom.map_det, hNm, Matrix.det_smul, Fintype.card_fin]
  have hpoly : Nm.det * γ ^ 2 ^ d = 𝔤 ^ ((d + 1) * k) * q := by
    apply IsFractionRing.injective (PolyRing (VV nn) p) (RatFn (VV nn) p)
    rw [map_mul, map_mul, map_pow, map_pow, ← hal, hdetN, hq, pow_mul]
    ring
  have h𝔤0 : psiK a 𝔤 ≠ 0 := psiK_inl_ne a G hGa
  have hγ0 : psiK a γ ≠ 0 := psiK_inl_ne a gM hgMa
  have hBm : (Matrix.of fun i j => psiK a (numf G (M i j)) / psiK a 𝔤 ^ (d + 1) :
      Matrix (Fin n) (Fin n) (RatFunc (KK nn Fq))).submatrix ρ c =
      (psiK a 𝔤 ^ (d + 1))⁻¹ • (psiK a).mapMatrix Nm := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Nm, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [hBm, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, eq_div_iff (pow_ne_zero _ hγ0)]
  have hψ := congrArg (psiK a) hpoly
  rw [map_mul, map_mul, map_pow, map_pow] at hψ
  rw [mul_assoc, hψ, inv_pow, ← pow_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h𝔤0), one_mul]

theorem entry_rank [Fintype Fq] [CharP Fq p] {m : ℕ} (hm : 1 ≤ m) (hq : ∀ x : Fq, x ^ p ^ m = x)
    (β : Module.Basis (Fin m) (ZMod p) Fq) (L : Fq →ₗ[ZMod p] ZMod p)
    (G gM cM : PolyRing (BlockVars nn) p) (hG : G = gM * cM) (a : BlockVars nn → Polynomial Fq)
    (hGa : psiX a G ≠ 0) (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))
    (hgM : ∀ (k : ℕ) (ρ c : Fin k ↪ Fin n), ∃ q : PolyRing (BlockVars nn) p,
        algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) q =
          algebraMap (PolyRing (BlockVars nn) p) (RatFn (BlockVars nn) p) gM * (M.submatrix ρ c).det)
    (hW : ∀ i j, M i j ∈ WG G) :
    ratRank (Matrix.of fun i j => entryMap L G a (M i j)) ≤
      m * (2 ^ d * M.rank + 2 ^ d * (psiX a gM).natTrailingDegree) := by
  classical
  set B : Polynomial Fq := (psiX a G) ^ (d + 1) with hBdef
  have hB : B ≠ 0 := pow_ne_zero _ hGa
  have hgMa : psiX a gM ≠ 0 := by
    intro h0; apply hGa; rw [hG, map_mul, h0, zero_mul]
  let Tq : Matrix (Fin n) (Fin n) (SS nn Fq) := Matrix.of fun i j => LamS B (psi a (numf G (M i j)))
  have e0 : (Matrix.of fun i j => entryMap L G a (M i j)) = Tq.map (Lt L) := by
    ext i j; rfl
  unfold ratRank ratMat
  rw [e0]
  refine (proj_rank hm hq β L Tq).trans (Nat.mul_le_mul_left _ ?_)
  -- factor the denominator of `M`
  set e := (psiX a gM).natTrailingDegree with he
  obtain ⟨u, hu⟩ : Polynomial.X ^ e ∣ psiX a gM :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hu0 : u.coeff 0 ≠ 0 := by
    have h1 := Polynomial.coeff_X_pow_mul u e 0
    rw [zero_add, ← hu] at h1
    rw [← h1]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.2 hgMa
  set φ := algebraMap Fq (KK nn Fq) with hφ
  have huK : (u.map φ).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; exact (map_ne_zero φ).2 hu0
  let Bm : Matrix (Fin n) (Fin n) (RatFunc (KK nn Fq)) :=
    Matrix.of fun i j => psiK a (numf G (M i j)) / psiK a (MvPolynomial.rename Sum.inl G) ^ (d + 1)
  have hBK : psiK a (MvPolynomial.rename Sum.inl G) ^ (d + 1) = ι' (B.map φ) := by
    rw [psiK_inl, hBdef, Polynomial.map_pow]
    exact (map_pow (algebraMap (Polynomial (KK nn Fq)) (RatFunc (KK nn Fq))) _ _).symm
  have hB0 : ∀ i j, ConstLaurentCoeff (Bm i j)
      ((Tq.map (algebraMap (SS nn Fq) (KK nn Fq))) i j) := by
    intro i j
    have := LamS_clc (nn := nn) B hB (psi a (numf G (M i j)))
    simp only [Bm, Matrix.of_apply, Matrix.map_apply, Tq, hBK]
    exact this
  have hγK : psiK a (MvPolynomial.rename Sum.inl gM) = ι' (Polynomial.X ^ e * u.map φ) := by
    rw [psiK_inl, hu, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hb4 := b4_apply Bm (Tq.map (algebraMap (SS nn Fq) (KK nn Fq))) hB0 (u.map φ) e (2 ^ d) huK
    (by
      intro k ρ c
      obtain ⟨q, -, hq2⟩ := minor_transfer G gM a hGa hgMa M hgM hW k ρ c
      exact ⟨(psi a q).map (algebraMap (SS nn Fq) (KK nn Fq)), by rw [← hγK]; exact hq2⟩)
  have hrankB : Bm.rank ≤ (M.map (Sd (nn := nn) (p := p))).rank := by
    obtain ⟨ρ, c, hdet⟩ := exists_minor_ne_zero Bm
    obtain ⟨q, hq1, hq2⟩ := minor_transfer G gM a hGa hgMa M hgM hW _ ρ c
    refine le_rank_of_minor_ne_zero _ ρ c fun h0 => hdet ?_
    rw [h0, mul_zero] at hq1
    have hq0 : q = 0 := by
      apply IsFractionRing.injective (PolyRing (VV nn) p) (RatFn (VV nn) p)
      rw [hq1, map_zero]
    rw [hq2, hq0, map_zero, zero_div]
  have := S_rank (nn := nn) (p := p) M
  refine hb4.trans ?_
  omega

end EntryRank


section Count

variable {K : Type} [Field K] [Fintype K]

omit [Field K] in
theorem card_arcs (n' N : ℕ) : Fintype.card (Fin N → Fin n' → K) = Fintype.card K ^ (N * n') := by
  simp [pow_mul, mul_comm]

open Classical in
theorem good_sum (n' N : ℕ) (Gt g : MvPolynomial (Fin n') K) (hg : g ≠ 0) (hdvd : g ∣ Gt) :
    (Fintype.card K - 1) * ∑ A ∈ Finset.univ.filter
        (fun A : Fin N → Fin n' → K => ¬ Polynomial.X ^ N ∣ gArc A Gt),
        (gArc A g).natTrailingDegree ≤
      Fintype.card (Fin N → Fin n' → K) * g.totalDegree := by
  classical
  have h1 : ∑ A ∈ Finset.univ.filter (fun A : Fin N → Fin n' → K => ¬ Polynomial.X ^ N ∣ gArc A Gt),
      (gArc A g).natTrailingDegree ≤ ∑ A : Fin N → Fin n' → K, capN N (gArc A g) := by
    refine (Finset.sum_le_sum fun A hA => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hA' := (Finset.mem_filter.1 hA).2
    have : ¬ Polynomial.X ^ N ∣ gArc A g := fun h => hA' (h.trans (map_dvd _ hdvd))
    unfold capN
    rw [if_neg this]
  rw [card_arcs]
  exact (Nat.mul_le_mul_left _ h1).trans (arc_bound n' N g hg)

open Classical in
theorem good_stats (n' : ℕ) (Gt : MvPolynomial (Fin n') K) (hG : Gt ≠ 0) :
    Fintype.card (Fin (2 * Gt.totalDegree + 1) → Fin n' → K) ≤
      2 * (Finset.univ.filter (fun A : Fin (2 * Gt.totalDegree + 1) → Fin n' → K =>
        ¬ Polynomial.X ^ (2 * Gt.totalDegree + 1) ∣ gArc A Gt)).card := by
  classical
  set D := Gt.totalDegree with hD
  set N := 2 * D + 1 with hN
  set bad := Finset.univ.filter (fun A : Fin N → Fin n' → K => Polynomial.X ^ N ∣ gArc A Gt) with hbad
  set good := Finset.univ.filter (fun A : Fin N → Fin n' → K => ¬ Polynomial.X ^ N ∣ gArc A Gt)
    with hgood
  have hsplit : bad.card + good.card = Fintype.card (Fin N → Fin n' → K) := by
    rw [hbad, hgood, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h1 : N * bad.card ≤ ∑ A : Fin N → Fin n' → K, capN N (gArc A Gt) := by
    have : ∑ A ∈ bad, capN N (gArc A Gt) = N * bad.card := by
      rw [Finset.sum_congr rfl (fun A hA => by
        unfold capN; rw [if_pos (Finset.mem_filter.1 hA).2]), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← this]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 := arc_bound n' N Gt hG
  rw [← card_arcs] at h2
  have hq : 1 ≤ Fintype.card K - 1 := by
    have := Fintype.one_lt_card (α := K)
    omega
  have h3 : N * bad.card ≤ Fintype.card (Fin N → Fin n' → K) * D :=
    (Nat.le_mul_of_pos_left _ hq).trans ((Nat.mul_le_mul_left _ h1).trans h2)
  set all := Fintype.card (Fin N → Fin n' → K) with hall
  by_contra hcon
  have hc : 2 * good.card + 1 ≤ all := by omega
  have hb : all + 1 ≤ 2 * bad.card := by omega
  have h3' : (2 * D + 1) * bad.card ≤ all * D := h3
  nlinarith

end Count


/-- **Lemma B.5, `d`-block version** (statement verbatim from `AppBSteps.appB5_d`). -/
theorem appB5_d_proof (d : ℕ) (p : ℕ) [Fact p.Prime] (nn : Fin d → ℕ) (n m : ℕ) (hm : 1 ≤ m)
    (ℳ : Finset (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ)
      (Φ : Ω → Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)),
      (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      (∀ ω M, IsBM (Φ ω M)) ∧
      (∀ ω (P : Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p)), IsBM P →
        ∀ hmem : ratMat P ∈ Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))),
          Φ ω ⟨ratMat P, hmem⟩ = P) ∧
      (∀ ω (M M' : Submodule.span (ZMod p)
          (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)))),
        (M' : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) =
          (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)).transpose →
          Φ ω M' = (Φ ω M).transpose) ∧
      (∀ (M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p)) (hM : M ∈ ℳ),
        (∑ ω, w ω * ((ratRank (Φ ω ⟨M, Submodule.subset_span hM⟩) : ℕ) : ℝ)) ≤
          2 ^ d * m * ((M.rank : ℝ) + 2 * (height M : ℝ) / ((p : ℝ) ^ m - 1))) := by
  classical
  have hm0 : m ≠ 0 := by omega
  haveI : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm0]
  have hq : ∀ x : GaloisField p m, x ^ p ^ m = x := fun x => by
    rw [← hcard]; exact FiniteField.pow_card x
  let β : Module.Basis (Fin m) (ZMod p) (GaloisField p m) :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p hm0)
  obtain ⟨L, hL⟩ : ∃ L : GaloisField p m →ₗ[ZMod p] ZMod p, L 1 = 1 := by
    have h1 : β.repr (1 : GaloisField p m) ≠ 0 := by
      intro h; exact one_ne_zero (β.repr.map_eq_zero_iff.1 h)
    obtain ⟨l, hl⟩ := DFunLike.ne_iff.1 h1
    refine ⟨(β.repr 1 l)⁻¹ • β.coord l, ?_⟩
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hl
  choose gM hgM0 hgMdeg hgMmin using
    fun M : Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p) => exists_den M
  set G : PolyRing (BlockVars nn) p := ∏ M ∈ ℳ, gM M with hGdef
  have hG0 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun M _ => hgM0 M
  have hGfac : ∀ M ∈ ℳ, G = gM M * ∏ M' ∈ ℳ.erase M, gM M' :=
    fun M hM => (Finset.mul_prod_erase ℳ gM hM).symm
  have hWspan : ∀ M ∈ Submodule.span (ZMod p)
      (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))), ∀ i j, M i j ∈ WG G := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx => exact fun i j => mem_WG_of_minors x G (gM x) _ (hGfac x hx) (hgMmin x) i j
    | zero => exact fun i j => (WG G).zero_mem
    | add x y _ _ hx hy => exact fun i j => (WG G).add_mem (hx i j) (hy i j)
    | smul c x _ hx =>
      intro i j
      have : (c • x) i j = c.val • x i j := by
        rw [Matrix.smul_apply, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [this]
      exact (WG G).nsmul_mem (hx i j) _
  -- arcs
  set n' := Fintype.card (BlockVars nn) with hn'
  let e : BlockVars nn ≃ Fin n' := Fintype.equivFin _
  let tw : PolyRing (BlockVars nn) p →+* MvPolynomial (Fin n') (GaloisField p m) :=
    (MvPolynomial.rename e : MvPolynomial (BlockVars nn) (GaloisField p m) →ₐ[GaloisField p m]
      MvPolynomial (Fin n') (GaloisField p m)).toRingHom.comp
      (MvPolynomial.map (algebraMap (ZMod p) (GaloisField p m)))
  have htwinj : Function.Injective tw := by
    simp only [tw, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact (MvPolynomial.rename_injective _ e.injective).comp
      (MvPolynomial.map_injective _ (algebraMap (ZMod p) (GaloisField p m)).injective)
  have htw0 : ∀ g, g ≠ 0 → tw g ≠ 0 := fun g hg => (map_ne_zero_iff tw htwinj).2 hg
  have htwdeg : ∀ g, (tw g).totalDegree ≤ g.totalDegree := by
    intro g
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  set N := 2 * (tw G).totalDegree + 1 with hN
  let aA : (Fin N → Fin n' → GaloisField p m) → BlockVars nn → Polynomial (GaloisField p m) :=
    fun A x => arcP A (e x)
  have hpsi : ∀ A g, psiX (aA A) g = gArc A (tw g) := by
    intro A g
    have key : (psiX (p := p) (aA A)) =
        (MvPolynomial.aeval (arcP A) : MvPolynomial (Fin n') (GaloisField p m) →ₐ[GaloisField p m]
          Polynomial (GaloisField p m)).toRingHom.comp tw := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r; simp [psiX, tw]
      · intro x; simp [psiX, tw, aA]
    exact DFunLike.congr_fun key g
  let good : (Fin N → Fin n' → GaloisField p m) → Prop :=
    fun A => ¬ Polynomial.X ^ N ∣ gArc A (tw G)
  let Ω : Type := {A : Fin N → Fin n' → GaloisField p m // good A}
  have hGa : ∀ ω : Ω, psiX (aA ω.1) G ≠ 0 := by
    intro ω h0
    rw [hpsi] at h0
    exact ω.2 (h0 ▸ dvd_zero _)
  let F : Ω → Submodule.span (ZMod p)
      (ℳ : Set (Matrix (Fin n) (Fin n) (RatFn (BlockVars nn) p))) →+
        Matrix (Fin n) (Fin n) (PolyRing (BlockVars nn) p) := fun ω =>
    AddMonoidHom.mk' (fun M => Matrix.of fun i j => entryMap L G (aA ω.1) (M.1 i j)) (by
      intro M1 M2
      refine Matrix.ext fun i j => ?_
      exact entryMap_add L G _ (hWspan _ M1.2 i j) (hWspan _ M2.2 i j))
  -- statistics
  have hall0 : 0 < Fintype.card (Fin N → Fin n' → GaloisField p m) := Fintype.card_pos
  have hstats := good_stats n' (tw G) (htw0 G hG0)
  rw [← hN] at hstats
  have hcΩ : Fintype.card Ω = (Finset.univ.filter good).card := Fintype.card_subtype _
  have hc2 : Fintype.card (Fin N → Fin n' → GaloisField p m) ≤ 2 * Fintype.card Ω := by
    rw [hcΩ]; exact hstats
  have hcpos : 0 < Fintype.card Ω := by omega
  have hcR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hcpos
  refine ⟨Ω, inferInstance, fun _ => 1 / (Fintype.card Ω : ℝ), fun ω => (F ω).toZModLinearMap p,
    fun _ => by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro ω M i j
    exact entryMap_bm L G _ _
  · intro ω P hP hmem
    refine Matrix.ext fun i j => ?_
    exact entryMap_fix L hL G (aA ω.1) (hGa ω) (P i j) (hP i j)
  · intro ω M M' h
    refine Matrix.ext fun i j => ?_
    show entryMap L G (aA ω.1) (M'.1 i j) = entryMap L G (aA ω.1) (M.1 j i)
    rw [h]; rfl
  · intro M hM
    set E : Ω → ℕ := fun ω => (psiX (aA ω.1) (gM M)).natTrailingDegree with hE
    have hrank : ∀ ω : Ω, ratRank ((F ω).toZModLinearMap p ⟨M, Submodule.subset_span hM⟩) ≤
        m * (2 ^ d * M.rank + 2 ^ d * E ω) := fun ω =>
      entry_rank hm hq β L G (gM M) _ (hGfac M hM) (aA ω.1) (hGa ω) M (hgMmin M)
        (hWspan M (Submodule.subset_span hM))
    have hsumE : (Fintype.card (GaloisField p m) - 1) * ∑ ω : Ω, E ω ≤
        2 * Fintype.card Ω * height M := by
      have h1 : ∑ ω : Ω, E ω = ∑ A ∈ Finset.univ.filter good,
          (gArc A (tw (gM M))).natTrailingDegree := by
        rw [Finset.sum_subtype (Finset.univ.filter good) (fun A => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
          (fun A => (gArc A (tw (gM M))).natTrailingDegree)]
        exact Finset.sum_congr rfl fun ω _ => by simp only [hE, hpsi]
      rw [h1]
      have h2 := good_sum n' N (tw G) (tw (gM M)) (htw0 _ (hgM0 M))
        (map_dvd tw (Dvd.intro _ (hGfac M hM).symm))
      refine h2.trans ?_
      exact Nat.mul_le_mul hc2 ((htwdeg _).trans (hgMdeg M))
    -- real arithmetic
    have hq2 : 2 ≤ Fintype.card (GaloisField p m) := Fintype.one_lt_card
    have hQ : ((Fintype.card (GaloisField p m) - 1 : ℕ) : ℝ) = (p : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (by omega), hcard]; push_cast; ring
    have hQpos : (0 : ℝ) < (p : ℝ) ^ m - 1 := by
      rw [← hQ]
      have : 0 < Fintype.card (GaloisField p m) - 1 := by omega
      exact_mod_cast this
    have hsumE' : ((p : ℝ) ^ m - 1) * ∑ ω : Ω, (E ω : ℝ) ≤
        2 * (Fintype.card Ω : ℝ) * (height M : ℝ) := by
      rw [← hQ]
      exact_mod_cast hsumE
    have hkey : (∑ ω : Ω, (E ω : ℝ)) / (Fintype.card Ω : ℝ) ≤
        2 * (height M : ℝ) / ((p : ℝ) ^ m - 1) := by
      rw [div_le_div_iff₀ hcR hQpos]
      linarith
    have hω : ∀ ω : Ω, ((ratRank ((F ω).toZModLinearMap p ⟨M, Submodule.subset_span hM⟩) : ℕ) : ℝ) ≤
        (m : ℝ) * (2 ^ d * (M.rank : ℝ) + 2 ^ d * (E ω : ℝ)) := fun ω => by
      exact_mod_cast hrank ω
    have hA : (∑ ω : Ω, 1 / (Fintype.card Ω : ℝ) *
          ((ratRank ((F ω).toZModLinearMap p ⟨M, Submodule.subset_span hM⟩) : ℕ) : ℝ))
        ≤ ∑ ω : Ω, 1 / (Fintype.card Ω : ℝ) *
            ((m : ℝ) * (2 ^ d * (M.rank : ℝ) + 2 ^ d * (E ω : ℝ))) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (by positivity)
    have hB : (∑ ω : Ω, 1 / (Fintype.card Ω : ℝ) *
            ((m : ℝ) * (2 ^ d * (M.rank : ℝ) + 2 ^ d * (E ω : ℝ))))
        = 2 ^ d * (m : ℝ) * ((M.rank : ℝ) + (∑ ω : Ω, (E ω : ℝ)) / (Fintype.card Ω : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
    have h2d : (0 : ℝ) ≤ 2 ^ d * (m : ℝ) := by positivity
    have hC : 2 ^ d * (m : ℝ) * ((M.rank : ℝ) + (∑ ω : Ω, (E ω : ℝ)) / (Fintype.card Ω : ℝ))
        ≤ 2 ^ d * (m : ℝ) * ((M.rank : ℝ) + 2 * (height M : ℝ) / ((p : ℝ) ^ m - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2d
    exact hA.trans (hB.le.trans hC)


end RestrictedKAP.PIT.AppBSteps.Five
