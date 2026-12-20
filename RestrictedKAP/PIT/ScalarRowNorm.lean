module

public import RestrictedKAP.PIT.ScalarInduction
public import RestrictedKAP.PIT.ScalarAnalyticProofs
public import RestrictedAPInverse.GM.BoxExpansion
public import RestrictedAPInverse.GM.BoxNorm

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedKAP.PIT.RowNorm

open RestrictedAP RestrictedKAP.PIT

section Triangle

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma expect_sum_fiber (m : ℕ) (Ψ : G → ℂ) :
    𝔼 v : Fin (m + 1) → G, Ψ (∑ i, v i) = 𝔼 x : G, Ψ x := by
  have h1 : ∀ t : G, (𝔼 v : Fin (m + 1) → G, Ψ (∑ i, v i)) =
      𝔼 v : Fin (m + 1) → G, Ψ (∑ i, v i + t) := by
    intro t
    refine Fintype.expect_equiv (Equiv.subRight (Pi.single 0 t : Fin (m + 1) → G)) _ _ ?_
    intro v
    simp [Finset.sum_add_distrib]
  calc (𝔼 v : Fin (m + 1) → G, Ψ (∑ i, v i))
      = 𝔼 t : G, 𝔼 v : Fin (m + 1) → G, Ψ (∑ i, v i) := by simp
    _ = 𝔼 t : G, 𝔼 v : Fin (m + 1) → G, Ψ (∑ i, v i + t) :=
        Finset.expect_congr rfl fun t _ => h1 t
    _ = 𝔼 v : Fin (m + 1) → G, 𝔼 t : G, Ψ (∑ i, v i + t) := Finset.expect_comm _ _ _
    _ = 𝔼 v : Fin (m + 1) → G, 𝔼 x : G, Ψ x :=
        Finset.expect_congr rfl fun v _ =>
          Fintype.expect_equiv (Equiv.addLeft (∑ i, v i)) _ _ (fun t => rfl)
    _ = 𝔼 x : G, Ψ x := by simp

lemma cubeF_eq' {r : ℕ} (f : G → ℂ) (h : Fin r → G) (x : G) :
    ∏ I : Finset (Fin r), (starRingEnd ℂ)^[I.card] (f (x + ∑ i ∈ I, h i)) =
      RestrictedAPInverse.cubeProd r f h x := by
  rw [RestrictedAPInverse.GM.prod_finset_eq_prod_fin2]
  unfold RestrictedAPInverse.cubeProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  have h1 : (Finset.univ.filter fun i => ω i = 1).card = ∑ j, (ω j : ℕ) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ω j = 0 ∨ ω j = 1 := by
      have := (ω j).2
      omega
    rcases this with h0 | h0 <;> simp [h0]
  have h2 : ∑ i ∈ (Finset.univ.filter fun i => ω i = 1), h i = ∑ j, (ω j : ℕ) • h j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ω j = 0 ∨ ω j = 1 := by
      have := (ω j).2
      omega
    rcases this with h0 | h0 <;> simp [h0]
  rw [h1, h2]

lemma sum_piecewise_eq' {r : ℕ} (I : Finset (Fin r)) (u v : Fin r → G) :
    ∑ i, I.piecewise u v i = ∑ i, v i - ∑ i ∈ I, (v i - u i) := by
  classical
  have : ∀ i, I.piecewise u v i = v i - (if i ∈ I then v i - u i else 0) := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi, Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.univ_inter]

lemma boxNormPow_comp_sum (m : ℕ) (F : G → ℂ) :
    RestrictedAPInverse.boxNormPow (fun a : Fin (m + 1) → G => F (∑ i, a i)) =
      RestrictedAPInverse.gowersCubeAvg (m + 1) F := by
  classical
  unfold RestrictedAPInverse.boxNormPow
  have h1 : ∀ u v : Fin (m + 1) → G,
      ∏ I : Finset (Fin (m + 1)), (starRingEnd ℂ)^[I.card] (F (∑ i, I.piecewise u v i)) =
        RestrictedAPInverse.cubeProd (m + 1) F (u - v) (∑ i, v i) := by
    intro u v
    rw [← cubeF_eq']
    refine Finset.prod_congr rfl fun I _ => ?_
    rw [sum_piecewise_eq']
    have : ∀ i, (u - v) i = u i - v i := fun i => rfl
    simp only [this]
    congr 2
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  simp_rw [h1]
  rw [Finset.expect_comm]
  have h2 : ∀ v : Fin (m + 1) → G, (𝔼 u : Fin (m + 1) → G,
      RestrictedAPInverse.cubeProd (m + 1) F (u - v) (∑ i, v i)) =
      𝔼 h : Fin (m + 1) → G, RestrictedAPInverse.cubeProd (m + 1) F h (∑ i, v i) := fun v =>
    Fintype.expect_equiv (Equiv.subRight v) _ _ (fun u => rfl)
  simp_rw [h2]
  rw [Finset.expect_comm]
  have h3 : ∀ h : Fin (m + 1) → G, (𝔼 v : Fin (m + 1) → G,
      RestrictedAPInverse.cubeProd (m + 1) F h (∑ i, v i)) =
      𝔼 x : G, RestrictedAPInverse.cubeProd (m + 1) F h x := fun h =>
    expect_sum_fiber m (fun x => RestrictedAPInverse.cubeProd (m + 1) F h x)
  simp_rw [h3]
  rw [Finset.expect_comm]
  rfl

lemma lam_bound (m : ℕ) (F : Finset (Fin (m + 1)) → G → ℂ) :
    ‖𝔼 x : Fin (m + 1) → G, 𝔼 y : Fin (m + 1) → G, ∏ I : Finset (Fin (m + 1)),
        (starRingEnd ℂ)^[I.card] (F I (∑ i, I.piecewise x y i))‖ ≤
      ∏ I : Finset (Fin (m + 1)), gowersNorm (m + 1) (F I) := by
  classical
  have := RestrictedAPInverse.GM.unifBound (X := fun _ : Fin (m + 1) => G)
    (fun I a => F I (∑ i, a i))
  refine this.trans (le_of_eq (Finset.prod_congr rfl fun I _ => ?_))
  unfold RestrictedAPInverse.boxNorm
  rw [boxNormPow_comp_sum, Fintype.card_fin]
  rfl

lemma iter_conj_sum {T : Type*} (s : Finset T) (n : ℕ) (a : T → ℂ) :
    (starRingEnd ℂ)^[n] (∑ t ∈ s, a t) = ∑ t ∈ s, (starRingEnd ℂ)^[n] (a t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun t _ => (Function.iterate_succ_apply' _ _ _).symm

lemma gowersNorm_pow_eq_norm (k : ℕ) (f : G → ℂ) :
    gowersNorm k f ^ (2 ^ k) = ‖gowersCubeAvg k f‖ := by
  unfold gowersNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have : (1 : ℝ) / 2 ^ k * ((2 ^ k : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

lemma gowersNorm_nonneg' (k : ℕ) (f : G → ℂ) : 0 ≤ gowersNorm k f :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem gowersNorm_sum_le (m : ℕ) {T : Type*} [Fintype T] (f : T → G → ℂ) :
    gowersNorm (m + 1) (fun x => ∑ t, f t x) ≤ ∑ t, gowersNorm (m + 1) (f t) := by
  classical
  have hA : gowersCubeAvg (m + 1) (fun x => ∑ t, f t x) = ∑ c : Finset (Fin (m + 1)) → T,
      𝔼 x : Fin (m + 1) → G, 𝔼 y : Fin (m + 1) → G, ∏ I : Finset (Fin (m + 1)),
        (starRingEnd ℂ)^[I.card] (f (c I) (∑ i, I.piecewise x y i)) := by
    rw [show gowersCubeAvg (m + 1) (fun x => ∑ t, f t x) =
      RestrictedAPInverse.gowersCubeAvg (m + 1) (fun x => ∑ t, f t x) from rfl,
      ← boxNormPow_comp_sum]
    unfold RestrictedAPInverse.boxNormPow
    simp_rw [iter_conj_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [Finset.expect_sum_comm (s := (Finset.univ : Finset (Fin (m + 1) → G)))]
  set S := ∑ t, gowersNorm (m + 1) (f t) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => gowersNorm_nonneg' _ _
  have hprod : ∑ c : Finset (Fin (m + 1)) → T, ∏ I : Finset (Fin (m + 1)),
      gowersNorm (m + 1) (f (c I)) = S ^ (2 ^ (m + 1)) := by
    have := Finset.prod_univ_sum (fun _ : Finset (Fin (m + 1)) => (Finset.univ : Finset T))
      (fun _ t => gowersNorm (m + 1) (f t))
    rw [Fintype.piFinset_univ] at this
    rw [← this, Finset.prod_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have h1 : ‖gowersCubeAvg (m + 1) (fun x => ∑ t, f t x)‖ ≤ S ^ (2 ^ (m + 1)) := by
    rw [hA, ← hprod]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    exact lam_bound m (fun I => f (c I))
  rw [← gowersNorm_pow_eq_norm] at h1
  exact (pow_le_pow_iff_left₀ (gowersNorm_nonneg' _ _) hS0 (by positivity)).1 h1

theorem gowersNorm_smul_real (k : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : G → ℂ) :
    gowersNorm k (fun x => (c : ℂ) * f x) = c * gowersNorm k f := by
  have h1 : gowersCubeAvg k (fun x => (c : ℂ) * f x) = ((c : ℂ)) ^ (2 ^ k) * gowersCubeAvg k f := by
    unfold gowersCubeAvg
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun h _ => ?_
    simp only [RestrictedAP.iterate_conj_mul, conj_iterate_ofReal]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  unfold gowersNorm
  rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc,
    Real.mul_rpow (pow_nonneg hc _) (norm_nonneg _)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  have : ((2 ^ k : ℕ) : ℝ) * (1 / 2 ^ k) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

end Triangle

section PhaseInvariance

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem gowersNorm_mul_ep_of_deg (m : ℕ) (g : (Fin n → ZMod p) → ℂ)
    (Q : (Fin n → ZMod p) → ZMod p) (hQ : IsPolyDeg p m Q) :
    gowersNorm (m + 1) (fun x => g x * ep p (-Q x)) = gowersNorm (m + 1) g := by
  have hQ' : IsPolyDeg p (m + 1) Q := by
    obtain ⟨q, hq, hqe⟩ := hQ
    exact ⟨q, hq.trans (Nat.le_succ _), hqe⟩
  have h0' : IsPolyDeg p (m + 1) (fun _ : Fin n → ZMod p => (0 : ZMod p)) :=
    ⟨0, by simp, fun x => by simp⟩
  have h0 : IsPolyDeg p m (fun _ : Fin n → ZMod p => (0 : ZMod p)) :=
    ⟨0, by simp, fun x => by simp⟩
  have e1 := rowNorm_pow_eq_expect_topDiff p (m + 1) (by omega) g Q hQ'
  have e2 := rowNorm_pow_eq_expect_topDiff p (m + 1) (by omega) g _ h0'
  simp only [topDiff_eq_zero_of_deg m Q hQ, topDiff_eq_zero_of_deg m _ h0] at e1 e2
  have e3 : gowersNorm (m + 1) (fun x => g x * ep p (-Q x)) ^ (2 ^ (m + 1)) =
      gowersNorm (m + 1) (fun x => g x * ep p (-(0 : ZMod p))) ^ (2 ^ (m + 1)) := by
    apply Complex.ofReal_injective
    rw [e1, e2]
  simp only [neg_zero, ep_zero, mul_one] at e3
  exact (pow_left_inj₀ (gowersNorm_nonneg' _ _) (gowersNorm_nonneg' _ _) (by positivity)).1 e3

end PhaseInvariance



section Main

lemma totalDegree_sum_le' {σ ι : Type*} {R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (h : ∀ k ∈ s, (f k).totalDegree ≤ d) :
    (∑ k ∈ s, f k).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

open RestrictedKAP.PIT.Analytic

theorem rowNorm_replace (p : ℕ) [Fact p.Prime] {n : ℕ} (j : ℕ) (hj : 2 ≤ j)
    (g : (Fin n → ZMod p) → ℂ) (Q S : (Fin n → ZMod p) → ZMod p)
    (R : MvPolynomial (Fin n) (ZMod p)) (r : ℕ) (u v : Fin r → MvPolynomial (Fin n) (ZMod p))
    (hR : R.totalDegree ≤ j - 1) (huv : ∀ i, (u i).totalDegree ≤ j - 1 ∧ (v i).totalDegree ≤ j - 1)
    (hQS : ∀ x, Q x - S x = MvPolynomial.eval x R +
      ∑ i, MvPolynomial.eval x (u i) * MvPolynomial.eval x (v i)) :
    (p : ℝ) ^ (-(r : ℝ)) * gowersNorm j (fun x => g x * ep p (-Q x)) ≤
      gowersNorm j (fun x => g x * ep p (-S x)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  rw [hm] at hR huv
  set W : (Fin n → ZMod p) → ℂ := fun x => g x * ep p (-S x) with hW
  let ψ : (Fin r → ZMod p × ZMod p) → (Fin n → ZMod p) → ZMod p := fun q x =>
    MvPolynomial.eval x R + ∑ k, ((q k).1 * (q k).2 + (q k).1 * MvPolynomial.eval x (u k) +
      (-(q k).2) * MvPolynomial.eval x (v k))
  have hψ : ∀ q, IsPolyDeg p m (ψ q) := by
    intro q
    refine ⟨R + ∑ k, (MvPolynomial.C ((q k).1 * (q k).2) + MvPolynomial.C (q k).1 * u k +
      MvPolynomial.C (-(q k).2) * v k), ?_, fun x => ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hR
        (totalDegree_sum_le' _ _ _ fun k _ => ?_))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp [(huv k).1]))))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp [(huv k).2])))
    · simp [ψ, map_sum]
  have key : ∀ q x, ep p (-ψ q x) = ep p (-MvPolynomial.eval x R) *
      ∏ k, (ep p (-((q k).1 * (q k).2)) * ep p ((q k).1 * (-(MvPolynomial.eval x (u k)))) *
        ep p ((q k).2 * MvPolynomial.eval x (v k))) := by
    intro q x
    have h1 : ∏ k, (ep p (-((q k).1 * (q k).2)) * ep p ((q k).1 * (-(MvPolynomial.eval x (u k)))) *
        ep p ((q k).2 * MvPolynomial.eval x (v k))) =
        ep p (∑ k, (-((q k).1 * (q k).2) + (q k).1 * (-(MvPolynomial.eval x (u k))) +
          (q k).2 * MvPolynomial.eval x (v k))) := by
      rw [← prod_ep']
      exact Finset.prod_congr rfl fun k _ => by rw [ep_add', ep_add']
    rw [h1, ← ep_add']
    congr 1
    simp only [ψ]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hexp : ∀ x, g x * ep p (-Q x) =
      (((((p : ℝ)⁻¹) ^ r : ℝ)) : ℂ) * ∑ q : Fin r → ZMod p × ZMod p, W x * ep p (-ψ q x) := by
    intro x
    have h1 : -Q x = -S x + (-MvPolynomial.eval x R +
        ∑ k, -(MvPolynomial.eval x (u k) * MvPolynomial.eval x (v k))) := by
      have := hQS x
      rw [Finset.sum_neg_distrib]
      linear_combination -this
    rw [h1, ep_add', ep_add', ← prod_ep', prod_expand p (fun k => MvPolynomial.eval x (u k))
      (fun k => MvPolynomial.eval x (v k))]
    simp only [key, hW]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hc0 : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ r := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcard : (Fintype.card (Fin r → ZMod p × ZMod p) : ℝ) = ((p : ℝ) * p) ^ r := by
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast; ring
  have hphase : ∀ q : Fin r → ZMod p × ZMod p,
      gowersNorm (m + 1) (fun x => W x * ep p (-ψ q x)) = gowersNorm (m + 1) W :=
    fun q => gowersNorm_mul_ep_of_deg m W (ψ q) (hψ q)
  have hmain : gowersNorm (m + 1) (fun x => g x * ep p (-Q x)) ≤
      ((p : ℝ) ^ r) * gowersNorm (m + 1) W := by
    have e1 : (fun x => g x * ep p (-Q x)) = fun x => (((((p : ℝ)⁻¹) ^ r : ℝ)) : ℂ) *
        ∑ q : Fin r → ZMod p × ZMod p, W x * ep p (-ψ q x) := funext hexp
    rw [e1, gowersNorm_smul_real _ _ hc0]
    refine (mul_le_mul_of_nonneg_left (gowersNorm_sum_le m (fun q x => W x * ep p (-ψ q x))) hc0).trans ?_
    simp only [hphase, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have : ((p : ℝ)⁻¹) ^ r * (((p : ℝ) * p) ^ r * gowersNorm (m + 1) W) =
        (p : ℝ) ^ r * gowersNorm (m + 1) W := by
      rw [← mul_assoc, ← mul_pow]
      congr 1
      field_simp
    exact this.le
  rw [Real.rpow_neg hp0.le, Real.rpow_natCast]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hmain

end Main

end RestrictedKAP.PIT.RowNorm
