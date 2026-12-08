module

public import RestrictedAPInverse.Mil26E.QuasiRest
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [Mil26] Gowers-Cauchy-Schwarz inequality

Source passage `gowers-cauchy-schwarz-inequality` (arXiv:2609.33733v2/multihom2.tex L508-L511): `gowers_cauchy_schwarz`.

Proof: `gcs_induct` proves `‖𝔼_ω 𝔼_x ∏_{J ⊆ S} f^ω_J(x)‖^{2^{|S|}} ≤ ‖𝔼_ω box_S(f^ω_S)‖` by induction on the coordinate
set `S`, for an arbitrary finite family `ω` of such functions. The family is what makes the induction close without
Jensen's inequality: peeling a coordinate `a` and applying Cauchy-Schwarz replaces `(ω, x)` by `(ω, t, t')` and the
functions by `g_J = f_{J ∪ {a}}(·, t) conj f_{J ∪ {a}}(·, t')` (`boxS_insert`).
Functions `f_I` of `(x_i)_{i∈I}` are represented as functions of the full point that depend only on `x_I`.
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

universe u v

namespace RestrictedAPInverse.Mil26E

open Finset

variable {ι : Type u} [DecidableEq ι] [Fintype ι] {X : ι → Type v} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

/-- `𝔼_{x,y} ∏_{J ⊆ S} Conj^{|S|-|J|} F(x_J, y_{S∖J})`, the `2^{|S|}`-th power of the box norm of `F` on `S`. -/
def boxS (S : Finset ι) (F : (∀ i, X i) → ℂ) : ℂ :=
  𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, ∏ J ∈ S.powerset, (starRingEnd ℂ)^[S.card - J.card] (F (J.piecewise x y))

lemma iter_conj_mul (m : ℕ) (z w : ℂ) :
    (starRingEnd ℂ)^[m] (z * w) = (starRingEnd ℂ)^[m] z * (starRingEnd ℂ)^[m] w := by
  induction m generalizing z w with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, map_mul, ih]

lemma pw_upd_notMem {J : Finset ι} {a : ι} (ha : a ∉ J) (x y : ∀ i, X i) (t t' : X a) :
    J.piecewise (Function.update x a t) (Function.update y a t') =
      Function.update (J.piecewise x y) a t' := by
  funext i
  by_cases hi : i ∈ J
  · have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [Finset.piecewise_eq_of_mem _ _ _ hi, Function.update_of_ne hia]
  · by_cases hia : i = a
    · subst hia; simp [Finset.piecewise_eq_of_notMem _ _ _ hi]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hi, Function.update_of_ne hia]

lemma pw_insert_upd {J : Finset ι} {a : ι} (ha : a ∉ J) (x y : ∀ i, X i) (t t' : X a) :
    (insert a J).piecewise (Function.update x a t) (Function.update y a t') =
      Function.update (J.piecewise x y) a t := by
  rw [Finset.piecewise_insert, pw_upd_notMem ha]
  simp

lemma expect_two_update (a : ι) (Φ : (∀ i, X i) → (∀ i, X i) → ℂ) :
    𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, Φ x y =
      𝔼 t : X a, 𝔼 t' : X a, 𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i,
        Φ (Function.update x a t) (Function.update y a t') := by
  calc 𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, Φ x y
      = 𝔼 x : ∀ i, X i, 𝔼 t : X a, 𝔼 y : ∀ i, X i, Φ (Function.update x a t) y :=
        (expect_expect_update a (fun x => 𝔼 y : ∀ i, X i, Φ x y)).symm
    _ = 𝔼 x : ∀ i, X i, 𝔼 t : X a, 𝔼 y : ∀ i, X i, 𝔼 t' : X a,
          Φ (Function.update x a t) (Function.update y a t') :=
        Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun t _ =>
          (expect_expect_update a (fun y => Φ (Function.update x a t) y)).symm
    _ = 𝔼 t : X a, 𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, 𝔼 t' : X a,
          Φ (Function.update x a t) (Function.update y a t') := Finset.expect_comm _ _ _
    _ = 𝔼 t : X a, 𝔼 x : ∀ i, X i, 𝔼 t' : X a, 𝔼 y : ∀ i, X i,
          Φ (Function.update x a t) (Function.update y a t') :=
        Finset.expect_congr rfl fun t _ => Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _
    _ = _ := Finset.expect_congr rfl fun t _ => Finset.expect_comm _ _ _

/-- Peeling the coordinate `a` off the box quantity. -/
lemma boxS_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (F : (∀ i, X i) → ℂ) :
    boxS (insert a S) F = 𝔼 t : X a, 𝔼 t' : X a, boxS S
      (fun z => F (Function.update z a t) * (starRingEnd ℂ) (F (Function.update z a t'))) := by
  unfold boxS
  rw [expect_two_update a]
  refine Finset.expect_congr rfl fun t _ => Finset.expect_congr rfl fun t' _ =>
    Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [Finset.prod_powerset_insert ha, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun J hJ => ?_
  have hJS : J ⊆ S := Finset.mem_powerset.1 hJ
  have haJ : a ∉ J := fun h => ha (hJS h)
  have hle : J.card ≤ S.card := Finset.card_le_card hJS
  rw [pw_upd_notMem haJ, pw_insert_upd haJ, Finset.card_insert_of_notMem ha,
    Finset.card_insert_of_notMem haJ]
  have e1 : S.card + 1 - J.card = (S.card - J.card) + 1 := by omega
  have e2 : S.card + 1 - (J.card + 1) = S.card - J.card := by omega
  rw [e1, e2, iter_conj_mul, Function.iterate_succ_apply, mul_comm]

lemma expect_prod3 {A B C M : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M] [Module ℚ≥0 M]
    (f : A → B → C → M) :
    𝔼 z : A × B × C, f z.1 z.2.1 z.2.2 = 𝔼 a, 𝔼 b, 𝔼 c, f a b c := by
  rw [expect_prod_univ (fun a (bc : B × C) => f a bc.1 bc.2)]
  refine Finset.expect_congr rfl fun a _ => ?_
  exact expect_prod_univ (fun b c => f a b c)

lemma sq_expect_le {Y : Type*} [Fintype Y] (a : Y → ℝ) : (𝔼 i, a i) ^ 2 ≤ 𝔼 i, a i ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow] at h
  by_cases hY : Nonempty Y
  · rwa [Finset.expect_const Finset.univ_nonempty, mul_one] at h
  · simp [not_nonempty_iff.1 hY]

/-- The inductive form of the Gowers-Cauchy-Schwarz inequality, for a finite family `ω ↦ f^ω` of systems of
functions. -/
theorem gcs_induct : ∀ (S : Finset ι) {Ω : Type v} [Fintype Ω] (f : Ω → Finset ι → (∀ i, X i) → ℂ),
    (∀ ω J, J ⊆ S → ∀ x y : ∀ i, X i, (∀ i ∈ J, x i = y i) → f ω J x = f ω J y) →
    (∀ ω J, J ⊆ S → ∀ x, ‖f ω J x‖ ≤ 1) →
    ‖𝔼 ω, 𝔼 x : ∀ i, X i, ∏ J ∈ S.powerset, f ω J x‖ ^ 2 ^ S.card ≤ ‖𝔼 ω, boxS S (f ω S)‖ := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Ω _ f _ _
    have h1 : ∀ ω, boxS (∅ : Finset ι) (f ω ∅) = 𝔼 x : ∀ i, X i, f ω ∅ x := by
      intro ω
      simp [boxS]
    simp [h1]
  | insert a S0 ha ih =>
    intro Ω _ f hdep hbd
    have hS0 : S0 ⊆ insert a S0 := Finset.subset_insert a S0
    let A : Ω → (∀ i, X i) → ℂ := fun ω x => ∏ J ∈ S0.powerset, f ω J x
    let B : Ω → (∀ i, X i) → ℂ := fun ω x => ∏ J ∈ S0.powerset, f ω (insert a J) x
    have hprod : ∀ ω x, ∏ J ∈ (insert a S0).powerset, f ω J x = A ω x * B ω x :=
      fun ω x => Finset.prod_powerset_insert ha _
    have hA_upd : ∀ ω w t, A ω (Function.update w a t) = A ω w := by
      intro ω w t
      refine Finset.prod_congr rfl fun J hJ => ?_
      have hJS : J ⊆ S0 := Finset.mem_powerset.1 hJ
      refine hdep ω J (hJS.trans hS0) _ _ fun i hi => ?_
      have : i ≠ a := fun h => ha (h ▸ hJS hi)
      exact Function.update_of_ne this _ _
    have hA_bd : ∀ ω x, ‖A ω x‖ ≤ 1 := by
      intro ω x
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun J hJ =>
        hbd ω J ((Finset.mem_powerset.1 hJ).trans hS0) x
    let g : Ω × X a × X a → Finset ι → (∀ i, X i) → ℂ := fun ω' J x =>
      f ω'.1 (insert a J) (Function.update x a ω'.2.1) *
        (starRingEnd ℂ) (f ω'.1 (insert a J) (Function.update x a ω'.2.2))
    have hg_dep : ∀ ω' J, J ⊆ S0 → ∀ x y : ∀ i, X i, (∀ i ∈ J, x i = y i) → g ω' J x = g ω' J y := by
      intro ω' J hJ x y hxy
      have hsub : insert a J ⊆ insert a S0 := Finset.insert_subset_insert a hJ
      have hag : ∀ t : X a, f ω'.1 (insert a J) (Function.update x a t) =
          f ω'.1 (insert a J) (Function.update y a t) := by
        intro t
        refine hdep ω'.1 (insert a J) hsub _ _ fun i hi => ?_
        by_cases hia : i = a
        · subst hia; simp
        · rw [Function.update_of_ne hia, Function.update_of_ne hia]
          exact hxy i ((Finset.mem_insert.1 hi).resolve_left hia)
      simp only [g, hag]
    have hg_bd : ∀ ω' J, J ⊆ S0 → ∀ x, ‖g ω' J x‖ ≤ 1 := by
      intro ω' J hJ x
      have h1 := hbd ω'.1 (insert a J) (Finset.insert_subset_insert a hJ) (Function.update x a ω'.2.1)
      have h2 := hbd ω'.1 (insert a J) (Finset.insert_subset_insert a hJ) (Function.update x a ω'.2.2)
      simp only [g, norm_mul, RCLike.norm_conj]
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have IH := ih g hg_dep hg_bd
    have key1 : 𝔼 ω' : Ω × X a × X a, boxS S0 (g ω' S0) = 𝔼 ω, boxS (insert a S0) (f ω (insert a S0)) := by
      rw [expect_prod3 (fun ω t t' => boxS S0 (g (ω, t, t') S0))]
      refine Finset.expect_congr rfl fun ω _ => ?_
      rw [boxS_insert ha (f ω (insert a S0))]
    -- Cauchy-Schwarz in the coordinate `a`
    have hin : ∀ ω, 𝔼 x : ∀ i, X i, ∏ J ∈ (insert a S0).powerset, f ω J x =
        𝔼 w : ∀ i, X i, A ω w * 𝔼 t : X a, B ω (Function.update w a t) := by
      intro ω
      simp_rw [hprod]
      rw [← expect_expect_update a (fun x => A ω x * B ω x)]
      refine Finset.expect_congr rfl fun w _ => ?_
      simp_rw [hA_upd]
      rw [Finset.mul_expect]
    have hUM : ‖𝔼 ω, 𝔼 x : ∀ i, X i, ∏ J ∈ (insert a S0).powerset, f ω J x‖ ≤
        𝔼 ω, 𝔼 w : ∀ i, X i, ‖𝔼 t : X a, B ω (Function.update w a t)‖ := by
      simp_rw [hin]
      calc _ ≤ 𝔼 ω, ‖𝔼 w : ∀ i, X i, A ω w * 𝔼 t : X a, B ω (Function.update w a t)‖ :=
            RCLike.norm_expect_le (K := ℂ)
        _ ≤ 𝔼 ω, 𝔼 w : ∀ i, X i, ‖A ω w * 𝔼 t : X a, B ω (Function.update w a t)‖ :=
            Finset.expect_le_expect fun ω _ => RCLike.norm_expect_le (K := ℂ)
        _ ≤ _ := Finset.expect_le_expect fun ω _ => Finset.expect_le_expect fun w _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hA_bd ω w)
    have hMR : (𝔼 ω, 𝔼 w : ∀ i, X i, ‖𝔼 t : X a, B ω (Function.update w a t)‖) ^ 2 ≤
        𝔼 ω, 𝔼 w : ∀ i, X i, ‖𝔼 t : X a, B ω (Function.update w a t)‖ ^ 2 := by
      calc _ ≤ 𝔼 ω, (𝔼 w : ∀ i, X i, ‖𝔼 t : X a, B ω (Function.update w a t)‖) ^ 2 := sq_expect_le _
        _ ≤ _ := Finset.expect_le_expect fun ω _ => sq_expect_le _
    set R : ℝ := 𝔼 ω, 𝔼 w : ∀ i, X i, ‖𝔼 t : X a, B ω (Function.update w a t)‖ ^ 2 with hR
    have hz : ∀ (ω : Ω) (w : ∀ i, X i),
        (((‖𝔼 t : X a, B ω (Function.update w a t)‖ ^ 2 : ℝ)) : ℂ) =
          𝔼 t : X a, 𝔼 t' : X a, ∏ J ∈ S0.powerset, g (ω, t, t') J w := by
      intro ω w
      set z : ℂ := 𝔼 t : X a, B ω (Function.update w a t) with hzdef
      have h1 : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * (starRingEnd ℂ) z := by
        rw [Complex.mul_conj']; push_cast; ring
      have h2 : (starRingEnd ℂ) z = 𝔼 t' : X a, (starRingEnd ℂ) (B ω (Function.update w a t')) := by
        rw [hzdef, map_expect]
      rw [h1, h2, Finset.expect_mul_expect]
      refine Finset.expect_congr rfl fun t _ => Finset.expect_congr rfl fun t' _ => ?_
      simp only [B, map_prod, ← Finset.prod_mul_distrib, g]
    have hRc : (R : ℂ) = 𝔼 ω' : Ω × X a × X a, 𝔼 w : ∀ i, X i, ∏ J ∈ S0.powerset, g ω' J w := by
      rw [expect_prod3 (fun ω t t' => 𝔼 w : ∀ i, X i, ∏ J ∈ S0.powerset, g (ω, t, t') J w)]
      rw [hR, Complex.ofReal_expect]
      refine Finset.expect_congr rfl fun ω _ => ?_
      rw [Complex.ofReal_expect]
      calc 𝔼 w : ∀ i, X i, (((‖𝔼 t : X a, B ω (Function.update w a t)‖ ^ 2 : ℝ)) : ℂ)
          = 𝔼 w : ∀ i, X i, 𝔼 t : X a, 𝔼 t' : X a, ∏ J ∈ S0.powerset, g (ω, t, t') J w :=
            Finset.expect_congr rfl fun w _ => hz ω w
        _ = 𝔼 t : X a, 𝔼 t' : X a, 𝔼 w : ∀ i, X i, ∏ J ∈ S0.powerset, g (ω, t, t') J w := by
            rw [Finset.expect_comm]
            refine Finset.expect_congr rfl fun t _ => ?_
            rw [Finset.expect_comm]
    have hR0 : 0 ≤ R := Finset.expect_nonneg fun ω _ => Finset.expect_nonneg fun w _ => by positivity
    have hRn : R = ‖𝔼 ω' : Ω × X a × X a, 𝔼 w : ∀ i, X i, ∏ J ∈ S0.powerset, g ω' J w‖ := by
      rw [← hRc, Complex.norm_real, Real.norm_of_nonneg hR0]
    have hU2 : ‖𝔼 ω, 𝔼 x : ∀ i, X i, ∏ J ∈ (insert a S0).powerset, f ω J x‖ ^ 2 ≤ R :=
      (pow_le_pow_left₀ (norm_nonneg _) hUM 2).trans hMR
    rw [Finset.card_insert_of_notMem ha, pow_succ', pow_mul]
    calc (‖𝔼 ω, 𝔼 x : ∀ i, X i, ∏ J ∈ (insert a S0).powerset, f ω J x‖ ^ 2) ^ 2 ^ S0.card
        ≤ R ^ 2 ^ S0.card := pow_le_pow_left₀ (by positivity) hU2 _
      _ = ‖𝔼 ω' : Ω × X a × X a, 𝔼 w : ∀ i, X i, ∏ J ∈ S0.powerset, g ω' J w‖ ^ 2 ^ S0.card := by
          rw [hRn]
      _ ≤ ‖𝔼 ω' : Ω × X a × X a, boxS S0 (g ω' S0)‖ := IH
      _ = _ := by rw [key1]

/-- **`gowers-cauchy-schwarz-inequality`** ([Mil26] L508-L511): for functions `f_I` of `x_I` (`I ⊆ [k]`; here
functions of the full point depending only on `x_I`) with values in the unit disc,
`|𝔼_x ∏_I f_I(x_I)| ≤ |𝔼_{x,y} ∏_I Conj^{k-|I|} f_{[k]}(x_I, y_{I^c})|^{2^{-k}}`.

Deviation: the finite sets `X_i` are assumed nonempty (if one is empty both sides are `0`). -/
theorem gowers_cauchy_schwarz (f : Finset ι → (∀ i, X i) → ℂ)
    (hdep : ∀ I (x y : ∀ i, X i), (∀ i ∈ I, x i = y i) → f I x = f I y) (hbd : ∀ I x, ‖f I x‖ ≤ 1) :
    ‖𝔼 x : ∀ i, X i, ∏ I : Finset ι, f I x‖ ≤
      ‖𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, ∏ I : Finset ι,
        (starRingEnd ℂ)^[Fintype.card ι - I.card] (f Finset.univ (I.piecewise x y))‖ ^
          ((1 : ℝ) / 2 ^ Fintype.card ι) := by
  have h := gcs_induct (Finset.univ : Finset ι) (Ω := PUnit.{v + 1}) (fun _ => f)
    (fun _ J _ x y hxy => hdep J x y hxy) (fun _ J _ x => hbd J x)
  have hpow : (Finset.univ : Finset ι).powerset = Finset.univ := Finset.powerset_univ
  simp only [hpow, Finset.card_univ, boxS] at h
  have h' : ‖𝔼 x : ∀ i, X i, ∏ I : Finset ι, f I x‖ ^ 2 ^ Fintype.card ι ≤
      ‖𝔼 x : ∀ i, X i, 𝔼 y : ∀ i, X i, ∏ I : Finset ι,
        (starRingEnd ℂ)^[Fintype.card ι - I.card] (f Finset.univ (I.piecewise x y))‖ := by
    simpa using h
  have hN : ((1 : ℝ) / 2 ^ Fintype.card ι) = (((2 ^ Fintype.card ι : ℕ) : ℝ))⁻¹ := by simp
  rw [hN]
  calc _ = (‖𝔼 x : ∀ i, X i, ∏ I : Finset ι, f I x‖ ^ 2 ^ Fintype.card ι) ^
        (((2 ^ Fintype.card ι : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h' (by positivity)

end RestrictedAPInverse.Mil26E
