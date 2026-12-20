module

public import RestrictedKAP.PIT.AffineFitSteps
public import RestrictedAPInverse.Multilinear.Character

@[expose] public noncomputable section


open scoped BigOperators ENNReal
open Classical

namespace RestrictedKAP.PIT.AffineSteps.Fix

theorem bias_re_eq (p : ℕ) [Fact p.Prime] (d : ℕ)
    (V : Fin (d + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    [∀ i, Fintype (V i)] (f : (∀ i, V i) → ZMod p)
    (hf : ∀ u (a b : V (Fin.last d)), f (Fin.snoc (α := V) u (a + b)) =
      f (Fin.snoc (α := V) u a) + f (Fin.snoc (α := V) u b)) :
    (RestrictedAPInverse.bias p f).re =
      𝔼 u : (∀ i : Fin d, V i.castSucc),
        (if ∀ w, f (Fin.snoc (α := V) u w) = 0 then (1 : ℝ) else 0) := by
  unfold RestrictedAPInverse.bias
  rw [← Fintype.expect_equiv (Fin.snocEquiv V) (fun y => RestrictedAPInverse.ep p (f (Fin.snocEquiv V y)))
    (fun x => RestrictedAPInverse.ep p (f x)) (fun _ => rfl)]
  rw [Finset.univ_product_univ.symm, Finset.expect_product, Finset.expect_comm]
  rw [Complex.re_expect]
  refine Finset.expect_congr rfl fun u _ => ?_
  have h := RestrictedAPInverse.expect_ep_addMonoidHom (p := p) (V := V (Fin.last d))
    (AddMonoidHom.mk' (fun w => f (Fin.snoc (α := V) u w)) (hf u))
  simp only [Fin.snocEquiv_apply]
  simp only [AddMonoidHom.mk'_apply] at h
  rw [h]
  by_cases h0 : ∀ w, f (Fin.snoc (α := V) u w) = 0
  · have : AddMonoidHom.mk' (fun w => f (Fin.snoc (α := V) u w)) (hf u) = 0 :=
      AddMonoidHom.ext fun w => h0 w
    rw [if_pos this, if_pos h0]; simp
  · have : AddMonoidHom.mk' (fun w => f (Fin.snoc (α := V) u w)) (hf u) ≠ 0 := fun hh =>
      h0 fun w => by simpa using DFunLike.congr_fun hh w
    rw [if_neg this, if_neg h0]; simp

theorem pairs_ge {α β : Type*} (S : Finset α) (φ : α → β) (R : Finset β)
    (hR : ∀ a ∈ S, φ a ∈ R) :
    (S.card : ℝ) ^ 2 ≤ R.card * (((S ×ˢ S).filter (fun x => φ x.1 = φ x.2)).card : ℝ) := by
  set n : β → ℕ := fun c => (S.filter (fun b => φ b = c)).card with hn
  have h1 : S.card = ∑ c ∈ R, n c := Finset.card_eq_sum_card_fiberwise hR
  have h2 : ((S ×ˢ S).filter (fun x => φ x.1 = φ x.2)).card = ∑ c ∈ R, n c * n c := by
    rw [Finset.card_filter, Finset.sum_product]
    have : ∀ a ∈ S, (∑ b ∈ S, if φ a = φ b then 1 else 0) = n (φ a) := by
      intro a _
      rw [hn]; simp only [← Finset.card_filter]
      congr 1
      ext b; simp [eq_comm]
    rw [Finset.sum_congr rfl this, ← Finset.sum_fiberwise_of_maps_to hR]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => n c)]
    · simp [hn]
    · intro a ha
      rw [(Finset.mem_filter.1 ha).2]
  rw [h1, h2]
  have := sq_sum_le_card_mul_sum_sq (s := R) (f := fun c => (n c : ℝ))
  push_cast
  simpa [sq] using this

theorem exists_range_finset (p : ℕ) [Fact p.Prime] {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y] (D : X →ₗ[ZMod p] Y) :
    ∃ R : Finset Y, (∀ x, D x ∈ R) ∧ R.card = p ^ lrank D := by
  have hfin : (LinearMap.range D : Set Y).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, fun x => by simp, ?_⟩
  have := Nat.card_eq_card_finite_toFinset hfin
  have h2 : Nat.card (LinearMap.range D) = p ^ lrank D := by
    have : Module.Finite (ZMod p) (LinearMap.range D) := inferInstance
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [← this]
  exact h2

theorem finite_dual (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] : Finite (V →ₗ[ZMod p] ZMod p) := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have : Module.Finite (ZMod p) (V →ₗ[ZMod p] ZMod p) := inferInstance
  exact Module.finite_of_finite (ZMod p)

theorem form_snoc_add {p : ℕ} {d : ℕ} {V : Fin (d + 1) → Type}
    [∀ i, AddCommGroup (V i)] {f : (∀ i, V i) → ZMod p}
    (hf : RestrictedAPInverse.IsFormOn p Finset.univ f) (u : ∀ i : Fin d, V i.castSucc)
    (a b : V (Fin.last d)) :
    f (Fin.snoc (α := V) u (a + b)) = f (Fin.snoc (α := V) u a) + f (Fin.snoc (α := V) u b) := by
  have := hf.2 (Fin.last d) (Finset.mem_univ _) (Fin.snoc (α := V) u 0) a b
  simpa only [Fin.update_snoc_last] using this

/-- The affine field `P`. -/
def Pfun {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    (F : G → (∀ i, V i) → ZMod p)
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc)
      ((G × ZMod p) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))) (h0 h : G)
    (x : ∀ i, V i) : ZMod p :=
  F h0 x + A (Fin.init x) (h - h0, 0) (x (Fin.last d))

theorem Pfun_isForm {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    (F : G → (∀ i, V i) → ZMod p) (hF : ∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (F h))
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc)
      ((G × ZMod p) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))) (h0 h : G) :
    RestrictedAPInverse.IsFormOn p Finset.univ (Pfun F A h0 h) := by
  have hN := isFormOn_snoc (p := p) V
    ((LinearMap.applyₗ (R := ZMod p) ((h - h0, 0) : G × ZMod p)).compMultilinearMap A)
  refine ⟨fun x y hxy => ?_, fun i hi x a b => ?_⟩
  · unfold Pfun
    have h1 := (hF h0).1 x y hxy
    have h2 := hN.1 x y hxy
    simp only [LinearMap.compMultilinearMap_apply] at h2
    rw [h1]; simp only [LinearMap.applyₗ_apply_apply] at h2; rw [h2]
  · unfold Pfun
    have h1 := (hF h0).2 i hi x a b
    have h2 := hN.2 i hi x a b
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply] at h2
    rw [h1, h2]; ring

theorem Pfun_affine {p : ℕ} [Fact p.Prime] {d : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {V : Fin (d + 1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    (F : G → (∀ i, V i) → ZMod p)
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc)
      ((G × ZMod p) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))) (h0 a b : G)
    (x : ∀ i, V i) :
    Pfun F A h0 (a + b) x + Pfun F A h0 0 x = Pfun F A h0 a x + Pfun F A h0 b x := by
  unfold Pfun
  have key : A (Fin.init x) (a + b - h0, 0) + A (Fin.init x) (0 - h0, 0) =
      A (Fin.init x) (a - h0, 0) + A (Fin.init x) (b - h0, 0) := by
    rw [← map_add, ← map_add]
    congr 1
    simp only [Prod.mk_add_mk, add_zero]
    congr 1
    abel
  have := congrArg (fun L => L (x (Fin.last d))) key
  simp only [LinearMap.add_apply] at this
  linear_combination this

theorem jensen_rpow {T : Type*} [Fintype T] [Nonempty T] (b : ℝ) (hb : 1 < b) (X : T → ℝ) (c : ℝ)
    (hc : 𝔼 u, X u ≤ c) : b ^ (-c) ≤ 𝔼 u, b ^ (-(X u)) := by
  have ha : 0 < Real.log b := Real.log_pos hb
  have hb0 : 0 < b := by linarith
  have hpexp : ∀ y : ℝ, b ^ y = Real.exp (Real.log b * y) := fun y => by
    rw [Real.rpow_def_of_pos hb0]
  set m := 𝔼 u, X u with hm
  have h1 : ∀ u, Real.exp (-(Real.log b * m)) * (1 - Real.log b * (X u - m)) ≤ b ^ (-(X u)) := by
    intro u
    rw [hpexp]
    have := Real.add_one_le_exp (-(Real.log b * (X u - m)))
    have e : Real.exp (Real.log b * -X u) =
        Real.exp (-(Real.log b * m)) * Real.exp (-(Real.log b * (X u - m))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have hpos := Real.exp_pos (-(Real.log b * m))
    nlinarith
  have h2 : 𝔼 u, Real.exp (-(Real.log b * m)) * (1 - Real.log b * (X u - m)) =
      Real.exp (-(Real.log b * m)) := by
    rw [← Finset.mul_expect, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
      Finset.expect_const Finset.univ_nonempty, ← hm]
    simp
  calc b ^ (-c) = Real.exp (Real.log b * (-c)) := hpexp _
    _ ≤ Real.exp (-(Real.log b * m)) := by
        apply Real.exp_le_exp.2; nlinarith
    _ = _ := h2.symm
    _ ≤ _ := Finset.expect_le_expect fun u _ => h1 u

theorem fix_h0_proof (p : ℕ) [Fact p.Prime] (d : ℕ)
    (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (V : Fin (d + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    [∀ i, Fintype (V i)] (H : Finset G) (F : G → (∀ i, V i) → ZMod p)
    (hF : ∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (F h))
    (C : (∀ i : Fin d, V i.castSucc) →
      ((G × ZMod p) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p)))
    (A : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d => V i.castSucc)
      ((G × ZMod p) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p))) (K : ℝ)
    (hg : ∀ u, 0 < ((H.filter fun h => ∀ w, F h (Fin.snoc (α := V) u w) = C u (h, 1) w).card : ℝ) /
      Fintype.card G)
    (hK : (𝔼 u : (∀ i : Fin d, V i.castSucc), ((lrank (C u - A u) : ℝ) +
      Real.logb p (1 / (((H.filter fun h => ∀ w, F h (Fin.snoc (α := V) u w) = C u (h, 1) w).card : ℝ) /
        Fintype.card G)))) ≤ K) :
    ∃ P : G → (∀ i, V i) → ZMod p,
      (∀ h, RestrictedAPInverse.IsFormOn p Finset.univ (P h)) ∧
      (∀ a b x, P (a + b) x + P 0 x = P a x + P b x) ∧
      (p : ℝ) ^ (-(2 * K)) ≤
        𝔼 h : G, (if h ∈ H then (RestrictedAPInverse.bias p (fun x => F h x - P h x)).re else 0) := by
  classical
  haveI := finite_dual p (V (Fin.last d))
  obtain ⟨S, hS⟩ : ∃ S : (∀ i : Fin d, V i.castSucc) → Finset G, ∀ u, S u =
      H.filter fun h => ∀ w, F h (Fin.snoc (α := V) u w) = C u (h, 1) w := ⟨_, fun _ => rfl⟩
  simp only [← hS] at hg hK
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hGn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  -- the counting function
  let D : (∀ i : Fin d, V i.castSucc) → ((G × ZMod p) →ₗ[ZMod p] (V (Fin.last d) →ₗ[ZMod p] ZMod p)) :=
    fun u => C u - A u
  let Nf : (∀ i : Fin d, V i.castSucc) → G → G → ℝ := fun u h h0 =>
    if h ∈ S u ∧ h0 ∈ S u ∧ D u (h, 1) = D u (h0, 1) then 1 else 0
  let L : (∀ i : Fin d, V i.castSucc) → ℝ := fun u =>
    Real.logb p (1 / (((S u).card : ℝ) / Fintype.card G))
  let X : (∀ i : Fin d, V i.castSucc) → ℝ := fun u => (lrank (D u) : ℝ) + 2 * L u
  have hΦ : ∀ u, (Fintype.card G : ℝ) ^ 2 * (p : ℝ) ^ (-(X u)) ≤ ∑ h, ∑ h0, Nf u h h0 := by
    intro u
    obtain ⟨R, hR, hRc⟩ := exists_range_finset p (D u)
    have h1 := pairs_ge (S u) (fun a => D u (a, 1)) R (fun a _ => hR _)
    rw [hRc] at h1
    have h2 : ∑ h, ∑ h0, Nf u h h0 =
        (((S u ×ˢ S u).filter (fun x => D u (x.1, 1) = D u (x.2, 1))).card : ℝ) := by
      have : (S u ×ˢ S u).filter (fun x => D u (x.1, 1) = D u (x.2, 1)) =
          (Finset.univ ×ˢ Finset.univ).filter (fun x : G × G =>
            x.1 ∈ S u ∧ x.2 ∈ S u ∧ D u (x.1, 1) = D u (x.2, 1)) := by
        ext x; simp [and_assoc]
      rw [this, Finset.card_filter, Finset.sum_product]
      push_cast
      rfl
    rw [h2]
    have hgpos : 0 < ((S u).card : ℝ) / Fintype.card G := hg u
    have hspos : 0 < ((S u).card : ℝ) := by
      have := (div_pos_iff_of_pos_right hGn).1 hgpos
      exact this
    have e1 : (p : ℝ) ^ (-(X u)) =
        ((p : ℝ) ^ (lrank (D u)))⁻¹ * (((S u).card : ℝ) / Fintype.card G) ^ 2 := by
      have hL : (p : ℝ) ^ (L u) = 1 / (((S u).card : ℝ) / Fintype.card G) :=
        Real.rpow_logb hp0 hp1.ne' (by positivity)
      simp only [X]
      rw [Real.rpow_neg hp0.le, Real.rpow_add hp0, two_mul, Real.rpow_add hp0, hL,
        Real.rpow_natCast]
      field_simp
    rw [e1]
    have hpr : (0 : ℝ) < (p : ℝ) ^ (lrank (D u)) := by positivity
    rw [show (Fintype.card G : ℝ) ^ 2 * (((p : ℝ) ^ (lrank (D u)))⁻¹ *
        (((S u).card : ℝ) / Fintype.card G) ^ 2) = ((S u).card : ℝ) ^ 2 / (p : ℝ) ^ (lrank (D u)) by
      field_simp]
    rw [div_le_iff₀ hpr]
    push_cast at h1
    linarith [h1]
  have hJ : (p : ℝ) ^ (-(2 * K)) ≤ 𝔼 u, (p : ℝ) ^ (-(X u)) := by
    refine jensen_rpow (p : ℝ) hp1 X (2 * K) ?_
    have hK' : 𝔼 u, ((lrank (D u) : ℝ) + L u) ≤ K := hK
    calc 𝔼 u, X u ≤ 𝔼 u, (2 * ((lrank (D u) : ℝ) + L u)) := by
          refine Finset.expect_le_expect fun u _ => ?_
          have : (0 : ℝ) ≤ (lrank (D u) : ℝ) := Nat.cast_nonneg _
          simp only [X]; linarith
      _ = 2 * 𝔼 u, ((lrank (D u) : ℝ) + L u) := by rw [Finset.mul_expect]
      _ ≤ 2 * K := by linarith
  have hsum : (Fintype.card G : ℝ) ^ 2 * (p : ℝ) ^ (-(2 * K)) ≤ ∑ h0, ∑ h, 𝔼 u, Nf u h h0 := by
    calc (Fintype.card G : ℝ) ^ 2 * (p : ℝ) ^ (-(2 * K))
        ≤ (Fintype.card G : ℝ) ^ 2 * 𝔼 u, (p : ℝ) ^ (-(X u)) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = 𝔼 u, ((Fintype.card G : ℝ) ^ 2 * (p : ℝ) ^ (-(X u))) := by rw [Finset.mul_expect]
      _ ≤ 𝔼 u, ∑ h, ∑ h0, Nf u h h0 := Finset.expect_le_expect fun u _ => hΦ u
      _ = ∑ h, ∑ h0, 𝔼 u, Nf u h h0 := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.expect_sum_comm]
      _ = ∑ h0, ∑ h, 𝔼 u, Nf u h h0 := Finset.sum_comm
  obtain ⟨h0, hh0⟩ : ∃ h0, (Fintype.card G : ℝ) * (p : ℝ) ^ (-(2 * K)) ≤ ∑ h, 𝔼 u, Nf u h h0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h0 _ => hcon h0)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith
  refine ⟨Pfun F A h0, Pfun_isForm F hF A h0, Pfun_affine F A h0, ?_⟩
  have hper : ∀ h : G, (𝔼 u, Nf u h h0) ≤
      (if h ∈ H then (RestrictedAPInverse.bias p (fun x => F h x - Pfun F A h0 h x)).re else 0) := by
    intro h
    by_cases hh : h ∈ H
    · rw [if_pos hh]
      have hform : (RestrictedAPInverse.bias p (fun x => F h x - Pfun F A h0 h x)).re =
          𝔼 u : (∀ i : Fin d, V i.castSucc),
            (if ∀ w, (F h (Fin.snoc (α := V) u w) - Pfun F A h0 h (Fin.snoc (α := V) u w)) = 0
              then (1 : ℝ) else 0) := by
        refine bias_re_eq p d V (fun x => F h x - Pfun F A h0 h x) (fun u a b => ?_)
        rw [form_snoc_add (hF h) u a b, form_snoc_add (Pfun_isForm F hF A h0 h) u a b]
        ring
      rw [hform]
      refine Finset.expect_le_expect fun u _ => ?_
      by_cases c : h ∈ S u ∧ h0 ∈ S u ∧ D u (h, 1) = D u (h0, 1)
      · have c2 : ∀ w, (F h (Fin.snoc (α := V) u w) - Pfun F A h0 h (Fin.snoc (α := V) u w)) = 0 := by
          obtain ⟨hhS, hh0S, heq⟩ := c
          intro w
          rw [hS] at hhS hh0S
          have e1 := (Finset.mem_filter.1 hhS).2 w
          have e2 := (Finset.mem_filter.1 hh0S).2 w
          have e3 := congrArg (fun L => L w) heq
          have e4 : ((h - h0, 0) : G × ZMod p) = (h, 1) - (h0, 1) := by simp
          simp only [D, LinearMap.sub_apply] at e3
          simp only [Pfun, Fin.init_snoc, Fin.snoc_last, e4, map_sub, LinearMap.sub_apply]
          linear_combination e1 - e2 + e3
        have hN : Nf u h h0 = 1 := if_pos c
        rw [hN, if_pos c2]
      · have : Nf u h h0 = 0 := if_neg c
        rw [this]
        split_ifs <;> norm_num
    · rw [if_neg hh]
      have : ∀ u, Nf u h h0 = 0 := by
        intro u
        have : ¬ (h ∈ S u ∧ h0 ∈ S u ∧ D u (h, 1) = D u (h0, 1)) := by
          rintro ⟨h1, -⟩
          rw [hS] at h1
          exact hh (Finset.mem_filter.1 h1).1
        exact if_neg this
      simp only [this, Finset.expect_const_zero]
      exact le_rfl
  calc (p : ℝ) ^ (-(2 * K)) = ((Fintype.card G : ℝ) * (p : ℝ) ^ (-(2 * K))) / Fintype.card G := by
        field_simp
    _ ≤ (∑ h, 𝔼 u, Nf u h h0) / Fintype.card G := by gcongr
    _ = 𝔼 h : G, 𝔼 u, Nf u h h0 := by rw [Finset.expect_eq_sum_div_card]; simp
    _ ≤ _ := Finset.expect_le_expect fun h _ => hper h


end RestrictedKAP.PIT.AffineSteps.Fix

