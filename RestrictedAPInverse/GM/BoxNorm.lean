module

public import RestrictedAPInverse.Multilinear.BoxNorm
public import RestrictedAPInverse.Toolbox.GowersRecursion
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# [GM] §12.3: the generalised Cauchy–Schwarz inequality for box norms

* `GM.unifBound` — `unifBound` of [GM] ([GM] L4138-L4140): for `f_I : X_1 × ⋯ × X_k → ℂ` (`I ⊆ [k]`),
  `|𝔼_{x,y} ∏_I Conj^{|I|} f_I(x_I, y_{[k]∖I})| ≤ ∏_I ‖f_I‖_{□^k}`. The box norm is `boxNorm`
  (see `GM.boxNormPow_def` in `GM/Defs.lean`).
* `GM.unifBound2` — `unifBound2` of [GM] ([GM] L4144-L4146): `|𝔼_x f(x) ∏_i f_i(x_{[k]∖{i}})| ≤ ‖f‖_{□^k}` for 1-bounded
  `f` and `f_i`, derived from `unifBound` with `G_{[k]} = Conj^k f`, `G_{[k]∖{i}} = Conj^{k-1} f_i` and all other `G_I = 1`.

Proof of `unifBound` (the source cites it as "well known"). One Cauchy–Schwarz step in a coordinate `i` gives
`|Λ(G)|² ≤ |Λ(G_{·∖i})| |Λ(G_{·∪i})|` (`Lam_step`), where `Λ(G) = 𝔼_{x,y} ∏_I Conj^{|I|} G_I(x_I, y_{[k]∖I})`. Iterating over the
coordinates of `S ⊆ [k]` (`Lam_induct`) gives `|Λ(G)|^{2^{|S|}} ≤ ∏_{K ⊆ S} |Λ(G^{S,K})|` with `G^{S,K}_I = G_{(I∖S) ∪ K}`, and for
`S = [k]` the right side is `∏_K ‖G_K‖_{□^k}^{2^k}`. No real powers are used until the final root extraction.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedAPInverse
namespace GM

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The box-type average `Λ(G) = 𝔼_{x,y} ∏_I Conj^{|I|} G_I(x_I, y_{ι∖I})`. -/
def Lam (G : Finset ι → (∀ i, X i) → ℂ) : ℂ :=
  𝔼 x, 𝔼 y, ∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (G I (I.piecewise x y))

lemma boxNormPow_eq_Lam (f : (∀ i, X i) → ℂ) : boxNormPow f = Lam (fun _ => f) := rfl

/-- The factor of the cube product attached to the sets `J ∌ i`, with the `i`-coordinate replaced by `t`. -/
def Psi (i : ι) (F : Finset ι → (∀ i, X i) → ℂ) (x y : ∀ i, X i) (t : X i) : ℂ :=
  ∏ J ∈ Finset.univ.filter (fun J : Finset ι => i ∉ J),
    (starRingEnd ℂ)^[J.card] (F J (Function.update (J.piecewise x y) i t))

lemma Psi_congr (i : ι) {F F' : Finset ι → (∀ i, X i) → ℂ} (h : ∀ J, i ∉ J → F J = F' J) (x y t) :
    Psi i F x y t = Psi i F' x y t := by
  unfold Psi
  refine Finset.prod_congr rfl fun J hJ => ?_
  rw [h J (Finset.mem_filter.1 hJ).2]

lemma Psi_update (i : ι) (F : Finset ι → (∀ i, X i) → ℂ) (x y : ∀ i, X i) (a b t : X i) :
    Psi i F (Function.update x i a) (Function.update y i b) t = Psi i F x y t := by
  unfold Psi
  refine Finset.prod_congr rfl fun J hJ => ?_
  have key : Function.update (J.piecewise (Function.update x i a) (Function.update y i b)) i t =
      Function.update (J.piecewise x y) i t := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      by_cases hjJ : j ∈ J
      · rw [Finset.piecewise_eq_of_mem _ _ _ hjJ, Finset.piecewise_eq_of_mem _ _ _ hjJ,
          Function.update_of_ne hj]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hjJ, Finset.piecewise_eq_of_notMem _ _ _ hjJ,
          Function.update_of_ne hj]
  rw [key]

lemma prod_mem_eq {M : Type*} [CommMonoid M] (i : ι) (f : Finset ι → M) :
    ∏ I ∈ Finset.univ.filter (fun I : Finset ι => i ∈ I), f I =
      ∏ J ∈ Finset.univ.filter (fun J : Finset ι => i ∉ J), f (insert i J) := by
  refine Finset.prod_nbij' (fun I => I.erase i) (fun J => insert i J) ?_ ?_ ?_ ?_ ?_
  · intro I hI; simp
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    exact Finset.mem_insert_self _ _
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    exact Finset.insert_erase hI
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    exact Finset.erase_insert hJ
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    rw [Finset.insert_erase hI]

lemma piecewise_insert_eq (i : ι) {J : Finset ι} (x y : ∀ i, X i) :
    (insert i J).piecewise x y = Function.update (J.piecewise x y) i (x i) :=
  Finset.piecewise_insert J x y i

lemma piecewise_notMem_eq (i : ι) {J : Finset ι} (hJ : i ∉ J) (x y : ∀ i, X i) :
    J.piecewise x y = Function.update (J.piecewise x y) i (y i) := by
  conv_lhs => rw [← Function.update_eq_self i (J.piecewise x y)]
  rw [Finset.piecewise_eq_of_notMem _ _ _ hJ]

/-- `Λ(G) = 𝔼_{x,y} conj Ψ_{G'}(x,y,x_i) Ψ_{G''}(x,y,y_i)` with `G'_J = G_{J ∪ {i}}`, `G''_J = G_J`. -/
lemma Lam_eq (i : ι) (G : Finset ι → (∀ i, X i) → ℂ) :
    Lam G = 𝔼 x, 𝔼 y, conj (Psi i (fun J => G (insert i J)) x y (x i)) * Psi i G x y (y i) := by
  unfold Lam
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun I : Finset ι => i ∈ I), prod_mem_eq]
  congr 1
  · unfold Psi
    rw [map_prod]
    refine Finset.prod_congr rfl fun J hJ => ?_
    have hJ' : i ∉ J := (Finset.mem_filter.1 hJ).2
    rw [Finset.card_insert_of_notMem hJ', Function.iterate_succ_apply', piecewise_insert_eq]
  · unfold Psi
    refine Finset.prod_congr rfl fun J hJ => ?_
    have hJ' : i ∉ J := (Finset.mem_filter.1 hJ).2
    rw [← piecewise_notMem_eq i hJ']

lemma expect_update {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (i : ι) (F : (∀ i, X i) → M) :
    𝔼 x, F x = 𝔼 x, 𝔼 a : X i, F (Function.update x i a) := by
  rcases isEmpty_or_nonempty (∀ i, X i) with hP | hP
  · simp
  · have hX : Nonempty (X i) := ⟨(Classical.arbitrary (∀ i, X i)) i⟩
    let e : (∀ i, X i) × X i ≃ (∀ i, X i) × X i :=
      { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
        invFun := fun z => (Function.update z.1 i z.2, z.1 i)
        left_inv := fun q => by simp
        right_inv := fun z => by simp }
    have h1 : (𝔼 q : (∀ i, X i) × X i, F (Function.update q.1 i q.2)) =
        𝔼 z : (∀ i, X i) × X i, F z.1 := Fintype.expect_equiv e _ _ (fun q => rfl)
    have h2 : (𝔼 z : (∀ i, X i) × X i, F z.1) = 𝔼 x, F x := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp
    rw [← h2, ← h1, ← Finset.univ_product_univ, Finset.expect_product]

lemma expect_update₂ {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (i : ι) (H : (∀ i, X i) → (∀ i, X i) → M) :
    𝔼 x, 𝔼 y, H x y = 𝔼 x, 𝔼 y, 𝔼 a : X i, 𝔼 b : X i, H (Function.update x i a) (Function.update y i b) := by
  rw [expect_update i (fun x => 𝔼 y, H x y)]
  refine Finset.expect_congr rfl fun x _ => ?_
  have h : ∀ a : X i, (𝔼 y, H (Function.update x i a) y) =
      𝔼 y, 𝔼 b : X i, H (Function.update x i a) (Function.update y i b) := fun a =>
    expect_update i (fun y => H (Function.update x i a) y)
  simp only [h]
  exact Finset.expect_comm _ _ _

/-- `M_F(x,y) = 𝔼_t Ψ_F(x,y,t)`. -/
def Mavg (i : ι) (F : Finset ι → (∀ i, X i) → ℂ) (x y : ∀ i, X i) : ℂ := 𝔼 t : X i, Psi i F x y t

lemma Lam_eq_Mavg (i : ι) (G : Finset ι → (∀ i, X i) → ℂ) :
    Lam G = 𝔼 x, 𝔼 y, conj (Mavg i (fun J => G (insert i J)) x y) * Mavg i G x y := by
  rw [Lam_eq i G, expect_update₂ i]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  unfold Mavg
  rw [map_expect, Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
  simp only [Function.update_self, Psi_update]

lemma Mavg_congr (i : ι) {F F' : Finset ι → (∀ i, X i) → ℂ} (h : ∀ J, i ∉ J → F J = F' J) (x y) :
    Mavg i F x y = Mavg i F' x y := by
  unfold Mavg
  exact Finset.expect_congr rfl fun t _ => Psi_congr i h x y t

lemma Lam_G1 (i : ι) (G : Finset ι → (∀ i, X i) → ℂ) :
    Lam (fun I => G (insert i I)) =
      ((𝔼 x, 𝔼 y, ‖Mavg i (fun J => G (insert i J)) x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Lam_eq_Mavg i (fun I => G (insert i I))]
  have hG : (fun J => (fun I => G (insert i I)) (insert i J)) = fun J => G (insert i J) := by
    funext J; simp
  simp only [hG, Complex.ofReal_expect, Complex.ofReal_pow]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [Complex.conj_mul']

lemma Lam_G0 (i : ι) (G : Finset ι → (∀ i, X i) → ℂ) :
    Lam (fun I => G (I.erase i)) = ((𝔼 x, 𝔼 y, ‖Mavg i G x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Lam_eq_Mavg i (fun I => G (I.erase i))]
  have h1 : ∀ x y, Mavg i (fun J => (fun I => G (I.erase i)) (insert i J)) x y = Mavg i G x y := fun x y =>
    Mavg_congr i (fun J hJ => by simp [Finset.erase_insert hJ]) x y
  have h2 : ∀ x y, Mavg i (fun I => G (I.erase i)) x y = Mavg i G x y := fun x y =>
    Mavg_congr i (fun J hJ => by simp [Finset.erase_eq_of_notMem hJ]) x y
  simp only [h1, h2, Complex.ofReal_expect, Complex.ofReal_pow]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [Complex.conj_mul']

/-- One Cauchy–Schwarz step in the coordinate `i`: `|Λ(G)|² ≤ |Λ(G_{·∖i})| |Λ(G_{·∪i})|`. -/
lemma Lam_step (i : ι) (G : Finset ι → (∀ i, X i) → ℂ) :
    ‖Lam G‖ ^ 2 ≤ ‖Lam (fun I => G (I.erase i))‖ * ‖Lam (fun I => G (insert i I))‖ := by
  set A : (∀ i, X i) → (∀ i, X i) → ℂ := Mavg i (fun J => G (insert i J)) with hA
  set B : (∀ i, X i) → (∀ i, X i) → ℂ := Mavg i G with hB
  have h0 : 0 ≤ 𝔼 x, 𝔼 y, ‖B x y‖ ^ 2 :=
    Finset.expect_nonneg fun x _ => Finset.expect_nonneg fun y _ => sq_nonneg _
  have h1 : 0 ≤ 𝔼 x, 𝔼 y, ‖A x y‖ ^ 2 :=
    Finset.expect_nonneg fun x _ => Finset.expect_nonneg fun y _ => sq_nonneg _
  rw [Lam_G0, Lam_G1, Complex.norm_of_nonneg h0, Complex.norm_of_nonneg h1, Lam_eq_Mavg i G]
  have e1 : ‖𝔼 x, 𝔼 y, conj (A x y) * B x y‖ ≤ 𝔼 x, 𝔼 y, ‖A x y‖ * ‖B x y‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun x _ => ?_)
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun y _ => ?_)
    rw [norm_mul, Complex.norm_conj]
  have e2 : (𝔼 x, 𝔼 y, ‖A x y‖ * ‖B x y‖) ^ 2 ≤ (𝔼 x, 𝔼 y, ‖A x y‖ ^ 2) * 𝔼 x, 𝔼 y, ‖B x y‖ ^ 2 := by
    have key : ∀ F : (∀ i, X i) → (∀ i, X i) → ℝ,
        (𝔼 x, 𝔼 y, F x y) = 𝔼 z : (∀ i, X i) × (∀ i, X i), F z.1 z.2 := fun F => by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    rw [key, key, key]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ (fun z : (∀ i, X i) × (∀ i, X i) => ‖A z.1 z.2‖)
      (fun z => ‖B z.1 z.2‖)
  calc ‖𝔼 x, 𝔼 y, conj (A x y) * B x y‖ ^ 2 ≤ (𝔼 x, 𝔼 y, ‖A x y‖ * ‖B x y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) e1 2
    _ ≤ _ := e2
    _ = _ := mul_comm _ _

/-- Iterating `Lam_step` over the coordinates of `S`: `|Λ(G)|^{2^{|S|}} ≤ ∏_{K ⊆ S} |Λ(G^{S,K})|`,
`G^{S,K}_I = G_{(I ∖ S) ∪ K}`. -/
lemma Lam_induct (S : Finset ι) (G : Finset ι → (∀ i, X i) → ℂ) :
    ‖Lam G‖ ^ (2 ^ S.card) ≤ ∏ K ∈ S.powerset, ‖Lam (fun I => G ((I \ S) ∪ K))‖ := by
  induction S using Finset.induction_on generalizing G with
  | empty => simp
  | insert i S hi ih =>
    have hstep : ∀ K ∈ S.powerset,
        ‖Lam (fun I => G ((I \ S) ∪ K))‖ ^ 2 ≤
          ‖Lam (fun I => G ((I \ insert i S) ∪ K))‖ *
            ‖Lam (fun I => G ((I \ insert i S) ∪ insert i K))‖ := by
      intro K hK
      have h := Lam_step i (fun I => G ((I \ S) ∪ K))
      have s1 : ∀ I : Finset ι, (I.erase i \ S) ∪ K = (I \ insert i S) ∪ K := by
        intro I
        ext j
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      have s2 : ∀ I : Finset ι, (insert i I \ S) ∪ K = (I \ insert i S) ∪ insert i K := by
        intro I
        ext j
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      have e1 : (fun I : Finset ι => (fun I' : Finset ι => G ((I' \ S) ∪ K)) (I.erase i)) =
          fun I => G ((I \ insert i S) ∪ K) := by
        funext I
        simp only [s1]
      have e2 : (fun I : Finset ι => (fun I' : Finset ι => G ((I' \ S) ∪ K)) (insert i I)) =
          fun I => G ((I \ insert i S) ∪ insert i K) := by
        funext I
        simp only [s2]
      rw [e1, e2] at h
      exact h
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_mul, Finset.prod_powerset_insert hi]
    have h1 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (ih G) 2
    refine h1.trans ?_
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hstep

/-- `|Λ(G)|^{2^k} ≤ ∏_K ‖G_K‖_{□}^{2^k}` (the case `S = [k]` of `Lam_induct`). -/
lemma norm_Lam_pow_le (G : Finset ι → (∀ i, X i) → ℂ) :
    ‖Lam G‖ ^ (2 ^ Fintype.card ι) ≤ ∏ K : Finset ι, ‖boxNormPow (G K)‖ := by
  have h := Lam_induct (Finset.univ : Finset ι) G
  rw [Finset.card_univ, Finset.powerset_univ] at h
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun K _ => ?_))
  congr 2
  funext I
  simp

lemma boxNorm_nonneg' (f : (∀ i, X i) → ℂ) : 0 ≤ boxNorm f :=
  Real.rpow_nonneg (norm_nonneg _) _

lemma boxNorm_pow_eq (f : (∀ i, X i) → ℂ) : boxNorm f ^ (2 ^ Fintype.card ι) = ‖boxNormPow f‖ := by
  unfold boxNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have : (1 : ℝ) / 2 ^ Fintype.card ι * ((2 ^ Fintype.card ι : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

/-- **`GM.unifBound`** ([GM] L4138-L4140): the generalised Cauchy–Schwarz inequality for box norms,
`|𝔼_{x,y} ∏_{I ⊆ [k]} Conj^{|I|} f_I(x_I, y_{[k]∖I})| ≤ ∏_{I ⊆ [k]} ‖f_I‖_{□^k}`. -/
theorem unifBound (f : Finset ι → (∀ i, X i) → ℂ) :
    ‖𝔼 x, 𝔼 y, ∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (f I (I.piecewise x y))‖ ≤
      ∏ I : Finset ι, boxNorm (f I) := by
  have h := norm_Lam_pow_le f
  have hprod : ∏ K : Finset ι, ‖boxNormPow (f K)‖ = (∏ K : Finset ι, boxNorm (f K)) ^ (2 ^ Fintype.card ι) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun K _ => (boxNorm_pow_eq _).symm
  rw [hprod] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.prod_nonneg fun K _ => boxNorm_nonneg' _)
    (by positivity)).1 h

lemma conj_iterate_iterate (n : ℕ) (z : ℂ) : (starRingEnd ℂ)^[n] ((starRingEnd ℂ)^[n] z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n z, iterate_conj_conj, Function.iterate_succ_apply _ n,
      iterate_conj_conj, Complex.conj_conj, ih]

lemma boxNormPow_conj (f : (∀ i, X i) → ℂ) :
    boxNormPow (fun z => conj (f z)) = conj (boxNormPow f) := by
  unfold boxNormPow
  rw [map_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [map_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun I _ => ?_
  rw [iterate_conj_conj]

lemma norm_boxNormPow_iterate (n : ℕ) (f : (∀ i, X i) → ℂ) :
    ‖boxNormPow (fun z => (starRingEnd ℂ)^[n] (f z))‖ = ‖boxNormPow f‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (fun z => (starRingEnd ℂ)^[n + 1] (f z)) = fun z => conj ((starRingEnd ℂ)^[n] (f z)) := by
      funext z; rw [Function.iterate_succ_apply']
    rw [this, boxNormPow_conj, Complex.norm_conj, ih]

lemma norm_boxNormPow_le_one (h : (∀ i, X i) → ℂ) (hh : ∀ z, ‖h z‖ ≤ 1) : ‖boxNormPow h‖ ≤ 1 := by
  have h1 : ∀ x y : ∀ i, X i, ‖∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (h (I.piecewise x y))‖ ≤ 1 :=
    fun x y => by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun I _ => by
        rw [norm_iterate_conj]; exact hh _
  unfold boxNormPow
  calc _ ≤ 𝔼 x : ∀ i, X i, ‖𝔼 y : ∀ i, X i, ∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (h (I.piecewise x y))‖ :=
        RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, ‖∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (h (I.piecewise x y))‖ :=
        Finset.expect_le_expect fun x _ => RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, (1 : ℝ) :=
        Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ => h1 x y
    _ ≤ 1 := by
        rcases isEmpty_or_nonempty (∀ i, X i) with hP | hP
        · simp
        · simp

lemma boxNorm_le_one (h : (∀ i, X i) → ℂ) (hh : ∀ z, ‖h z‖ ≤ 1) : boxNorm h ≤ 1 :=
  Real.rpow_le_one (norm_nonneg _) (norm_boxNormPow_le_one h hh) (by positivity)

lemma erase_univ_injective (i j : ι)
    (h : (Finset.univ : Finset ι).erase i = Finset.univ.erase j) : i = j := by
  by_contra hij
  have : i ∈ (Finset.univ : Finset ι).erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
  rw [← h] at this
  exact (Finset.notMem_erase i _) this

/-- **`GM.unifBound2`** ([GM] L4144-L4146): `f : X_1 × ⋯ × X_k → 𝔻` and, for each `i`, `f_i : ∏_{j ≠ i} X_j → 𝔻`,
here a map `g i` on the whole product that does not depend on the `i`-th coordinate (`hind`):
`|𝔼_x f(x) ∏_i f_i(x_{[k]∖{i}})| ≤ ‖f‖_{□^k}`. -/
theorem unifBound2 (f : (∀ i, X i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (g : ι → (∀ i, X i) → ℂ)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (hind : ∀ i x a, g i (Function.update x i a) = g i x) :
    ‖𝔼 x, f x * ∏ i, g i x‖ ≤ boxNorm f := by
  classical
  set k := Fintype.card ι with hk
  let G : Finset ι → (∀ i, X i) → ℂ := fun I =>
    if I = Finset.univ then (fun z => (starRingEnd ℂ)^[k] (f z))
    else if h : ∃ i, Finset.univ.erase i = I then
      (fun z => (starRingEnd ℂ)^[k - 1] (g (Classical.choose h) z))
    else fun _ => 1
  have hGb : ∀ I z, ‖G I z‖ ≤ 1 := by
    intro I z
    simp only [G]
    split_ifs
    · rw [norm_iterate_conj]; exact hf z
    · rw [norm_iterate_conj]; exact hg _ z
    · simp
  have hGuniv : G Finset.univ = fun z => (starRingEnd ℂ)^[k] (f z) := by simp [G]
  have hGerase : ∀ i, G (Finset.univ.erase i) = fun z => (starRingEnd ℂ)^[k - 1] (g i z) := by
    intro i
    have hne : Finset.univ.erase i ≠ Finset.univ := fun h => by
      have : i ∈ (Finset.univ : Finset ι).erase i := by rw [h]; exact Finset.mem_univ _
      exact Finset.notMem_erase i _ this
    have hex : ∃ j, Finset.univ.erase j = Finset.univ.erase i := ⟨i, rfl⟩
    have hc : Classical.choose hex = i := erase_univ_injective _ _ (Classical.choose_spec hex)
    simp only [G, hne, if_false, dif_pos hex, hc]
  have hGother : ∀ I, I ≠ Finset.univ → (¬ ∃ i, Finset.univ.erase i = I) → G I = fun _ => 1 := by
    intro I h1 h2
    simp [G, h1, h2]
  -- the cube product
  have hprod : ∀ x y : ∀ i, X i, ∏ I : Finset ι, (starRingEnd ℂ)^[I.card] (G I (I.piecewise x y)) =
      f x * ∏ i, g i x := by
    intro x y
    set T : Finset ι → ℂ := fun I => (starRingEnd ℂ)^[I.card] (G I (I.piecewise x y)) with hT
    have hsupp : ∀ I ∈ (Finset.univ : Finset (Finset ι)),
        I ∉ insert Finset.univ ((Finset.univ : Finset ι).image (Finset.erase Finset.univ)) → T I = 1 := by
      intro I _ hI
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hI
      rw [hT]
      simp only [hGother I hI.1 hI.2]
      exact Function.iterate_fixed (map_one _) _
    rw [← Finset.prod_subset (Finset.subset_univ _) hsupp]
    have hnotin : (Finset.univ : Finset ι) ∉ (Finset.univ : Finset ι).image (Finset.erase Finset.univ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i h
      have : i ∈ (Finset.univ : Finset ι).erase i := by rw [h]; exact Finset.mem_univ _
      exact Finset.notMem_erase i _ this
    rw [Finset.prod_insert hnotin, Finset.prod_image (fun i _ j _ h => erase_univ_injective i j h)]
    congr 1
    · simp only [hT, hGuniv, Finset.piecewise_univ, Finset.card_univ]
      exact conj_iterate_iterate k (f x)
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hT, hGerase]
      have hcard : (Finset.univ.erase i : Finset ι).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have hpw : (Finset.univ.erase i : Finset ι).piecewise x y = Function.update x i (y i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [Finset.piecewise_eq_of_notMem _ _ _ (Finset.notMem_erase j _)]
        · simp [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩),
            Function.update_of_ne hj]
      rw [hcard, hpw, hind]
      exact conj_iterate_iterate (k - 1) (g i x)
  have hLam : Lam G = 𝔼 x, f x * ∏ i, g i x := by
    unfold Lam
    simp only [hprod]
    rcases isEmpty_or_nonempty (∀ i, X i) with hP | hP
    · simp
    · simp
  have h1 := unifBound G
  rw [← hLam]
  refine h1.trans ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun I => boxNorm (G I)) (Finset.mem_univ Finset.univ)]
  have hb : ∏ I ∈ (Finset.univ : Finset (Finset ι)).erase Finset.univ, boxNorm (G I) ≤ 1 :=
    Finset.prod_le_one₀ (fun I _ => boxNorm_nonneg' _) fun I _ => boxNorm_le_one _ (hGb I)
  have hbu : boxNorm (G Finset.univ) = boxNorm f := by
    rw [hGuniv]
    unfold boxNorm
    rw [norm_boxNormPow_iterate]
  rw [hbu]
  calc _ ≤ boxNorm f * 1 := mul_le_mul_of_nonneg_left hb (boxNorm_nonneg' _)
    _ = _ := mul_one _

end GM
end RestrictedAPInverse
