module

public import RestrictedKAP.PIT.ScalarInduction
public import RestrictedAPInverse.GM.Symmetrize
public import RestrictedAPInverse.GM.BoxPassage
-- Imported explicitly: a module-system file does not see the private imports of the modules it
-- imports, which this file, written as a non-module file, used.
public import RestrictedAPInverse.Proof.LukaRank.StrongInvThm
public import RestrictedAPInverse.Rank.Coupled

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace RestrictedKAP.PIT.Analytic

open RestrictedAP

section EpGeneral

lemma ep_add' (p : ℕ) (s t : ZMod p) : ep p (s + t) = ep p s * ep p t := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [ep]
  · have : NeZero p := ⟨hp.ne'⟩
    have h : ∀ t : ZMod p, ep p t = ZMod.stdAddChar t := fun t => by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ep]
      congr 1
      ring
    simp only [h, AddChar.map_add_eq_mul]

lemma norm_ep' (p : ℕ) (t : ZMod p) : ‖ep p t‖ = 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [ep]
  · have : NeZero p := ⟨hp.ne'⟩
    have h : ∀ t : ZMod p, ep p t = ZMod.stdAddChar t := fun t => by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ep]
      congr 1
      ring
    rw [h, ZMod.stdAddChar_apply]
    exact Circle.norm_coe _

lemma ep_zero' (p : ℕ) : ep p 0 = 1 := by
  have := ep_add' p 0 0
  rw [add_zero] at this
  have h1 : ep p 0 ≠ 0 := fun h => by
    have := norm_ep' p 0
    rw [h] at this; simp at this
  exact (mul_right_eq_self₀.1 this.symm).resolve_right h1

lemma conj_ep' (p : ℕ) (t : ZMod p) : conj (ep p t) = ep p (-t) := by
  have h1 : ep p t * ep p (-t) = 1 := by rw [← ep_add', add_neg_cancel, ep_zero']
  have h2 : ep p t * conj (ep p t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep']; simp
  have h3 : ep p t ≠ 0 := fun h => by rw [h] at h1; simp at h1
  exact mul_left_cancel₀ h3 (h2.trans h1.symm)

end EpGeneral


section Test

variable {G : Type*} [AddCommGroup G]

lemma mderiv_comm (a b : G) (f : G → ℂ) : mderiv a (mderiv b f) = mderiv b (mderiv a f) := by
  funext x
  simp only [mderiv, map_mul, Complex.conj_conj]
  rw [add_right_comm]
  ring

lemma iterMDeriv_mderiv (m : ℕ) : ∀ (z : Fin m → G) (h : G) (f : G → ℂ),
    iterMDeriv m z (mderiv h f) = mderiv h (iterMDeriv m z f) := by
  induction m with
  | zero => intro z h f; rfl
  | succ m ih =>
    intro z h f
    simp only [iterMDeriv]
    rw [mderiv_comm, ih]

lemma iterMDeriv_cons (m : ℕ) (h : G) (z : Fin m → G) (f : G → ℂ) :
    iterMDeriv (m + 1) (Fin.cons h z) f = iterMDeriv m z (mderiv h f) := by
  simp [iterMDeriv]

variable [Fintype G]

lemma expect_triple {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid δ]
    [Module ℚ≥0 δ] (F : α → β → γ → δ) :
    𝔼 x, 𝔼 h, 𝔼 z, F x h z = 𝔼 z, 𝔼 h, 𝔼 x, F x h z := by
  calc _ = 𝔼 h, 𝔼 x, 𝔼 z, F x h z := Finset.expect_comm _ _ _
    _ = 𝔼 h, 𝔼 z, 𝔼 x, F x h z :=
      Finset.expect_congr rfl fun h _ => Finset.expect_comm _ _ _
    _ = _ := Finset.expect_comm _ _ _

lemma expect_mderiv_char (g c : G → ℂ) (hc : ∀ a b, c (a + b) = c a * c b)
    (hn : ∀ a, ‖c a‖ = 1) :
    𝔼 h : G, 𝔼 x : G, mderiv h g x * c h = ((‖𝔼 y : G, g y * c y‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : ∀ x, c x * conj (c x) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have key : (((‖𝔼 y : G, g y * c y‖ ^ 2 : ℝ)) : ℂ) =
      (𝔼 y : G, g y * c y) * conj (𝔼 y : G, g y * c y) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [key, map_expect, Finset.expect_mul_expect]
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h => ?_
  simp only [mderiv, Equiv.coe_addLeft, map_mul, hc]
  have := h2 x
  linear_combination (-(g (x + h) * conj (g x) * c h)) * this


theorem test_le_cubeAverage (p j : ℕ) (f : G → ℂ) (P : G → (Fin j → G) → ZMod p)
    (haff : ∀ a b x, P (a + b) x + P 0 x = P a x + P b x) :
    ‖𝔼 h : G, 𝔼 z : Fin j → G, 𝔼 x : G, iterMDeriv j z (mderiv h f) x * ep p (-P h z)‖ ≤
      (𝔼 x : G, 𝔼 w : Fin (j + 1) → G,
        iterMDeriv (j + 1) w f x * ep p (-affinePart p j P w)).re := by
  set c : (Fin j → G) → G → ℂ := fun z h => ep p (-(P h z - P 0 z)) with hcdef
  have hc : ∀ z a b, c z (a + b) = c z a * c z b := by
    intro z a b
    simp only [hcdef]
    rw [← ep_add']
    congr 1
    have := haff a b z
    linear_combination (-1 : ZMod p) * this
  have hn : ∀ z a, ‖c z a‖ = 1 := fun z a => norm_ep' p _
  set r : (Fin j → G) → ℝ := fun z => ‖𝔼 y : G, iterMDeriv j z f y * c z y‖ ^ 2 with hr
  have ha : ∀ z, 𝔼 h : G, 𝔼 x : G, iterMDeriv j z (mderiv h f) x * c z h = (r z : ℂ) := by
    intro z
    have := expect_mderiv_char (iterMDeriv j z f) (c z) (hc z) (hn z)
    simpa only [iterMDeriv_mderiv] using this
  have hL : 𝔼 h : G, 𝔼 z : Fin j → G, 𝔼 x : G, iterMDeriv j z (mderiv h f) x * ep p (-P h z) =
      𝔼 z : Fin j → G, ep p (-P 0 z) * (r z : ℂ) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [← ha z, Finset.mul_expect]
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hcdef]
    have : ep p (-P h z) = ep p (-P 0 z) * ep p (-(P h z - P 0 z)) := by
      rw [← ep_add']; congr 1; ring
    rw [this]; ring
  have hR : (𝔼 x : G, 𝔼 w : Fin (j + 1) → G,
        iterMDeriv (j + 1) w f x * ep p (-affinePart p j P w)) =
      ((𝔼 z : Fin j → G, r z : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    have e1 : ∀ x : G, (𝔼 w : Fin (j + 1) → G,
        iterMDeriv (j + 1) w f x * ep p (-affinePart p j P w)) =
        𝔼 h : G, 𝔼 z : Fin j → G, iterMDeriv j z (mderiv h f) x * c z h := by
      intro x
      rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (j + 1) => G)
        (fun q : G × (Fin j → G) => iterMDeriv (j + 1) (Fin.cons q.1 q.2) f x *
          ep p (-affinePart p j P (Fin.cons q.1 q.2))) _ (fun _ => rfl)]
      rw [← Finset.univ_product_univ, Finset.expect_product]
      refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun z _ => ?_
      simp [iterMDeriv_cons, affinePart, hcdef]
    rw [Finset.expect_congr rfl fun x _ => e1 x]
    rw [expect_triple (fun x h z => iterMDeriv j z (mderiv h f) x * c z h)]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [← ha z, Finset.expect_comm]
  rw [hL, hR, Complex.ofReal_re]
  calc ‖𝔼 z, ep p (-P 0 z) * (r z : ℂ)‖ ≤ 𝔼 z, ‖ep p (-P 0 z) * (r z : ℂ)‖ :=
        RCLike.norm_expect_le (K := ℝ)
    _ = 𝔼 z, r z := by
        refine Finset.expect_congr rfl fun z _ => ?_
        rw [norm_mul, norm_ep', one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

end Test


section BilinCS

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma norm_expect_sq_le {ι : Type*} [Fintype ι] (A : ι → ℂ) :
    ‖𝔼 i, A i‖ ^ 2 ≤ 𝔼 i, ‖A i‖ ^ 2 := by
  have h1 : ‖𝔼 i, A i‖ ≤ 𝔼 i, ‖A i‖ := RCLike.norm_expect_le (K := ℝ)
  calc ‖𝔼 i, A i‖ ^ 2 ≤ (𝔼 i, ‖A i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (𝔼 i, (1 : ℝ) * ‖A i‖) ^ 2 := by simp
    _ ≤ (𝔼 i : ι, (1 : ℝ) ^ 2) * 𝔼 i, ‖A i‖ ^ 2 := Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ = 𝔼 i, ‖A i‖ ^ 2 := by
      by_cases h : Nonempty ι
      · simp [Finset.expect_const Finset.univ_nonempty]
      · simp [not_nonempty_iff.1 h]

lemma ep_ne_one' (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) : ep p t ≠ 1 := by
  have h : ∀ t : ZMod p, ep p t = ZMod.stdAddChar t := fun t => by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ep]
    congr 1
    ring
  rw [h, ← AddChar.map_zero_eq_one (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ))]
  exact fun h => ht (ZMod.injective_stdAddChar h)

lemma expect_ep_eq_ite (p : ℕ) [Fact p.Prime] (φ : G → ZMod p) (hφ : ∀ a b, φ (a + b) = φ a + φ b) :
    𝔼 a : G, ep p (φ a) = if ∀ a, φ a = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, ep_zero']
  · push Not at h
    obtain ⟨a0, ha0⟩ := h
    have h1 : 𝔼 a : G, ep p (φ a) = ep p (φ a0) * 𝔼 a : G, ep p (φ a) := by
      rw [Finset.mul_expect]
      exact (Fintype.expect_equiv (Equiv.addRight a0) _ _ (fun a => by
        simp [hφ, ep_add']; ring)).symm
    have h2 : ep p (φ a0) ≠ 1 := ep_ne_one' p ha0
    have h3 : (ep p (φ a0) - 1) * 𝔼 a : G, ep p (φ a) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)


lemma bilin_cs (p : ℕ) [Fact p.Prime] (u v : G → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1)
    (B : G → G → ZMod p) (hBa : ∀ a a' b, B (a + a') b = B a b + B a' b)
    (hBb : ∀ a b b', B a (b + b') = B a b + B a b') :
    ‖𝔼 a : G, 𝔼 b : G, u a * v b * ep p (B a b)‖ ^ 2 ≤
      (𝔼 a : G, 𝔼 b : G, ep p (B a b)).re := by
  set T : G → ℂ := fun a => 𝔼 b, v b * ep p (B a b) with hT
  have h1 : (𝔼 a, 𝔼 b, u a * v b * ep p (B a b)) = 𝔼 a, u a * T a := by
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [hT, Finset.mul_expect]
    refine Finset.expect_congr rfl fun b _ => ?_
    ring
  have h2 : ‖𝔼 a, u a * T a‖ ^ 2 ≤ 𝔼 a, ‖T a‖ ^ 2 := by
    calc _ ≤ 𝔼 a, ‖u a * T a‖ ^ 2 := norm_expect_sq_le _
      _ ≤ _ := Finset.expect_le_expect fun a _ => by
          rw [norm_mul, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hu a))
  set κ : G → ℝ := fun t => if ∀ a, B a t = 0 then 1 else 0 with hκ
  have hκ0 : ∀ t, 0 ≤ κ t := fun t => by by_cases h : ∀ a, B a t = 0 <;> simp [hκ, h]
  have hK : ∀ t, 𝔼 a, ep p (B a t) = (κ t : ℂ) := by
    intro t
    rw [expect_ep_eq_ite p (fun a => B a t) (fun a a' => hBa a a' t)]
    by_cases h : ∀ a, B a t = 0 <;> simp [hκ, h]
  have hTT : ∀ a, ((‖T a‖ ^ 2 : ℝ) : ℂ) =
      𝔼 b, 𝔼 b', v b * conj (v b') * ep p (B a (b - b')) := by
    intro a
    have key : ((‖T a‖ ^ 2 : ℝ) : ℂ) = T a * conj (T a) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [key, hT]
    simp only [map_expect]
    rw [Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun b _ => Finset.expect_congr rfl fun b' _ => ?_
    have : B a (b - b') = B a b - B a b' := by
      have := hBb a (b - b') b'
      rw [sub_add_cancel] at this
      linear_combination -this
    rw [this, sub_eq_add_neg, ep_add', map_mul, conj_ep']
    ring
  have h3 : ((𝔼 a, ‖T a‖ ^ 2 : ℝ) : ℂ) = 𝔼 b', 𝔼 b, v b * conj (v b') * (κ (b - b') : ℂ) := by
    rw [Complex.ofReal_expect]
    simp_rw [hTT]
    rw [expect_triple (fun a b b' => v b * conj (v b') * ep p (B a (b - b')))]
    refine Finset.expect_congr rfl fun b' _ => Finset.expect_congr rfl fun b _ => ?_
    rw [← hK, Finset.mul_expect]
  have h4 : (𝔼 a, ‖T a‖ ^ 2 : ℝ) ≤ 𝔼 b' : G, 𝔼 b : G, κ (b - b') := by
    have := congrArg Complex.re h3
    rw [Complex.ofReal_re, Complex.re_expect] at this
    rw [this]
    refine Finset.expect_le_expect fun b' _ => ?_
    rw [Complex.re_expect]
    refine Finset.expect_le_expect fun b _ => ?_
    have : v b * conj (v b') * (κ (b - b') : ℂ) = ((κ (b - b') : ℝ) : ℂ) * (v b * conj (v b')) := by
      ring
    rw [this, Complex.re_ofReal_mul]
    have h5 : (v b * conj (v b')).re ≤ 1 := by
      calc _ ≤ ‖v b * conj (v b')‖ := Complex.re_le_norm _
        _ ≤ 1 := by
          rw [norm_mul, Complex.norm_conj]
          calc ‖v b‖ * ‖v b'‖ ≤ 1 * 1 := mul_le_mul (hv b) (hv b') (norm_nonneg _) zero_le_one
            _ = 1 := by ring
    exact mul_le_of_le_one_right (hκ0 _) h5
  have h5 : (𝔼 b' : G, 𝔼 b : G, κ (b - b')) = 𝔼 t : G, κ t := by
    have : ∀ b' : G, (𝔼 b : G, κ (b - b')) = 𝔼 t : G, κ t := fun b' =>
      Fintype.expect_equiv (Equiv.subRight b') _ _ (fun _ => rfl)
    simp_rw [this]
    exact Finset.expect_const Finset.univ_nonempty _
  have h6 : (𝔼 a : G, 𝔼 b : G, ep p (B a b)).re = 𝔼 t : G, κ t := by
    rw [Finset.expect_comm]
    simp_rw [hK]
    rw [← Complex.ofReal_expect, Complex.ofReal_re]
  rw [h1, h6, ← h5]
  exact h2.trans h4


lemma expect_reindex3 (F : G → G → G → ℂ) :
    𝔼 x, 𝔼 h, 𝔼 l, F x h l = 𝔼 c, 𝔼 a, 𝔼 b, F a (b - a) (c - (a + b)) := by
  have e1 : ∀ a : G, (𝔼 h, 𝔼 l, F a h l) = 𝔼 b, 𝔼 c, F a (b - a) (c - (a + b)) := by
    intro a
    symm
    calc (𝔼 b, 𝔼 c, F a (b - a) (c - (a + b)))
        = 𝔼 b, 𝔼 l, F a (b - a) l :=
          Finset.expect_congr rfl fun b _ =>
            Fintype.expect_equiv (Equiv.subRight (a + b)) _ _ (fun _ => rfl)
      _ = 𝔼 h, 𝔼 l, F a h l :=
          Fintype.expect_equiv (Equiv.subRight a) (fun b => 𝔼 l, F a (b - a) l)
            (fun h => 𝔼 l, F a h l) (fun _ => rfl)
  simp_rw [e1]
  calc (𝔼 a, 𝔼 b, 𝔼 c, F a (b - a) (c - (a + b)))
      = 𝔼 c, 𝔼 b, 𝔼 a, F a (b - a) (c - (a + b)) :=
        expect_triple (fun a b c => F a (b - a) (c - (a + b)))
    _ = _ := Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _

lemma four_cs (p : ℕ) [Fact p.Prime] (g : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (J : G → G → ZMod p)
    (hJ1 : ∀ h h' l, J (h + h') l = J h l + J h' l)
    (hJ2 : ∀ h l l', J h (l + l') = J h l + J h l') :
    ‖𝔼 x : G, 𝔼 h : G, 𝔼 l : G, mderiv l (mderiv h g) x * ep p (-J h l)‖ ^ 2 ≤
      (𝔼 h : G, 𝔼 l : G, ep p (J h l - J l h)).re := by
  let J1 : G → G →+ ZMod p := fun l => AddMonoidHom.mk' (fun h => J h l) (fun h h' => hJ1 h h' l)
  let J2 : G → G →+ ZMod p := fun h => AddMonoidHom.mk' (fun l => J h l) (fun l l' => hJ2 h l l')
  have hsub1 : ∀ h h' l, J (h - h') l = J h l - J h' l := fun h h' l => (J1 l).map_sub h h'
  have hsub2 : ∀ h l l', J h (l - l') = J h l - J h l' := fun h l l' => (J2 h).map_sub l l'
  rw [expect_reindex3 (fun x h l => mderiv l (mderiv h g) x * ep p (-J h l))]
  set B : G → G → ZMod p := fun a b => J b a - J a b with hB
  set u : G → G → ℂ := fun c a => g (c - a) * g a * ep p (J a c - J a a) with hu
  set v : G → G → ℂ := fun c b => conj (g (c - b)) * conj (g b) * ep p (-J b c + J b b) with hv
  have hu1 : ∀ c a, ‖u c a‖ ≤ 1 := fun c a => by
    simp only [hu, norm_mul, norm_ep', mul_one]
    nlinarith [hg (c - a), hg a, norm_nonneg (g a), norm_nonneg (g (c - a))]
  have hv1 : ∀ c b, ‖v c b‖ ≤ 1 := fun c b => by
    simp only [hv, norm_mul, norm_ep', mul_one, Complex.norm_conj]
    nlinarith [hg (c - b), hg b, norm_nonneg (g b), norm_nonneg (g (c - b))]
  have hpt : ∀ c a b : G, mderiv (c - (a + b)) (mderiv (b - a) g) a *
      ep p (-J (b - a) (c - (a + b))) = u c a * v c b * ep p (B a b) := by
    intro c a b
    have e2 : a + (c - (a + b)) = c - b := by abel
    have e3 : a + (b - a) = b := by abel
    have e4 : c - b + (b - a) = c - a := by abel
    have ph : -J (b - a) (c - (a + b)) =
        (J a c - J a a) + (-J b c + J b b) + B a b := by
      simp only [hsub1, hsub2, hJ2, hB]
      ring
    simp only [mderiv, e2, e3, e4, map_mul, Complex.conj_conj, u, v]
    rw [ph, ep_add', ep_add']
    ring
  have hBa : ∀ a a' b, B (a + a') b = B a b + B a' b := fun a a' b => by
    simp only [hB, hJ1, hJ2]; ring
  have hBb : ∀ a b b', B a (b + b') = B a b + B a b' := fun a b b' => by
    simp only [hB, hJ1, hJ2]; ring
  have hbilin : ∀ c, ‖𝔼 a : G, 𝔼 b : G, u c a * v c b * ep p (B a b)‖ ^ 2 ≤
      (𝔼 a : G, 𝔼 b : G, ep p (B a b)).re := fun c =>
    bilin_cs p (u c) (v c) (hu1 c) (hv1 c) B hBa hBb
  have hrhs : (𝔼 a : G, 𝔼 b : G, ep p (B a b)).re =
      (𝔼 h : G, 𝔼 l : G, ep p (J h l - J l h)).re := by
    rw [Finset.expect_comm]
  simp_rw [hpt]
  calc _ ≤ 𝔼 c : G, ‖𝔼 a : G, 𝔼 b : G, u c a * v c b * ep p (B a b)‖ ^ 2 := norm_expect_sq_le _
    _ ≤ 𝔼 c : G, (𝔼 a : G, 𝔼 b : G, ep p (B a b)).re :=
        Finset.expect_le_expect fun c _ => hbilin c
    _ = _ := by
        rw [Finset.expect_const Finset.univ_nonempty, hrhs]

end BilinCS


section IterCube

variable {G : Type*} [AddCommGroup G]

lemma cubeProd_conj (t : ℕ) (F : G → ℂ) (h : Fin t → G) (x : G) :
    cubeProd t (fun y => conj (F y)) h x = conj (cubeProd t F h x) := by
  unfold cubeProd
  rw [map_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [iterate_conj_conj]

lemma iterMDeriv_eq_cubeProd (m : ℕ) : ∀ (w : Fin m → G) (f : G → ℂ) (x : G),
    iterMDeriv m w f x = (starRingEnd ℂ)^[m] (cubeProd m f w x) := by
  induction m with
  | zero =>
    intro w f x
    simp [iterMDeriv, cubeProd]
  | succ m ih =>
    intro w f x
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    simp only [iterMDeriv]
    rw [ih]
    have : mderiv (w 0) f = fun y => conj (f y * conj (f (y + w 0))) := by
      funext y; simp [mderiv, mul_comm]
    rw [this, cubeProd_conj, cubeProd_mul_conj_shift, ← hw, Function.iterate_succ_apply]

lemma cubeProd_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (f : G → ℂ) (w : Fin m → G) (x : G) :
    cubeProd m f (w ∘ σ) x = cubeProd m f w x := by
  unfold cubeProd
  refine Fintype.prod_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 2))) _ _ (fun ω => ?_)
  have h1 : ∑ j, ((Equiv.arrowCongr σ (Equiv.refl (Fin 2))) ω j : ℕ) = ∑ j, (ω j : ℕ) := by
    rw [← Equiv.sum_comp σ]; simp
  have h2 : ∑ j, ((Equiv.arrowCongr σ (Equiv.refl (Fin 2))) ω j : ℕ) • w j =
      ∑ j, (ω j : ℕ) • (w ∘ σ) j := by
    rw [← Equiv.sum_comp σ]; simp
  rw [h1, h2]


lemma iterMDeriv_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (f : G → ℂ) (w : Fin m → G) :
    iterMDeriv m (w ∘ σ) f = iterMDeriv m w f := by
  funext x
  rw [iterMDeriv_eq_cubeProd, iterMDeriv_eq_cubeProd, cubeProd_perm]

lemma norm_iterMDeriv_le (m : ℕ) :
    ∀ (w : Fin m → G) (f : G → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ x, ‖iterMDeriv m w f x‖ ≤ 1 := by
  induction m with
  | zero => intro w f hf x; exact hf x
  | succ m ih =>
    intro w f hf x
    simp only [iterMDeriv]
    refine ih _ _ (fun y => ?_) x
    simp only [mderiv, norm_mul, Complex.norm_conj]
    nlinarith [hf (y + w 0), hf y, norm_nonneg (f y), norm_nonneg (f (y + w 0))]

lemma cons_swap {k : ℕ} (h l : G) (r : Fin k → G) :
    (Fin.cons h (Fin.cons l r : Fin (k + 1) → G) : Fin (k + 2) → G) ∘ Equiv.swap 0 1 =
      Fin.cons l (Fin.cons h r : Fin (k + 1) → G) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · have h1 : (Fin.succ (Fin.succ j') : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h2 : (Fin.succ (Fin.succ j') : Fin (k + 2)) ≠ 1 := by
        intro h
        have := Fin.succ_injective _ (h.trans (Fin.succ_zero_eq_one).symm)
        exact Fin.succ_ne_zero _ this
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma expect_fin_cons {α : Type*} [Fintype α] [AddCommGroup α] (n : ℕ) (F : (Fin (n + 1) → α) → ℂ) :
    𝔼 u : Fin (n + 1) → α, F u = 𝔼 h : α, 𝔼 z : Fin n → α, F (Fin.cons h z) := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n + 1) => α)
      (fun q : α × (Fin n → α) => F (Fin.cons q.1 q.2)) _ (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]


variable [Fintype G]

lemma core_front (p : ℕ) [Fact p.Prime] (k : ℕ) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M₀ : (Fin (k + 2) → G) → ZMod p)
    (h0 : ∀ h h' l (r : Fin k → G), M₀ (Fin.cons (h + h') (Fin.cons l r)) =
      M₀ (Fin.cons h (Fin.cons l r)) + M₀ (Fin.cons h' (Fin.cons l r)))
    (h1 : ∀ h l l' (r : Fin k → G), M₀ (Fin.cons h (Fin.cons (l + l') r)) =
      M₀ (Fin.cons h (Fin.cons l r)) + M₀ (Fin.cons h (Fin.cons l' r))) :
    ‖𝔼 x : G, 𝔼 u : Fin (k + 2) → G, iterMDeriv (k + 2) u f x * ep p (-M₀ u)‖ ^ 2 ≤
      (𝔼 u : Fin (k + 2) → G, ep p (M₀ u - M₀ (u ∘ Equiv.swap 0 1))).re := by
  have hiter : ∀ (h l : G) (r : Fin k → G), iterMDeriv (k + 2) (Fin.cons h (Fin.cons l r)) f =
      mderiv l (mderiv h (iterMDeriv k r f)) := by
    intro h l r
    rw [iterMDeriv_cons, iterMDeriv_cons, iterMDeriv_mderiv, iterMDeriv_mderiv]
  have e1 : ∀ x : G, (𝔼 u : Fin (k + 2) → G, iterMDeriv (k + 2) u f x * ep p (-M₀ u)) =
      𝔼 r : Fin k → G, 𝔼 h : G, 𝔼 l : G,
        mderiv l (mderiv h (iterMDeriv k r f)) x * ep p (-M₀ (Fin.cons h (Fin.cons l r))) := by
    intro x
    rw [expect_fin_cons (n := k + 1)]
    simp_rw [expect_fin_cons (n := k)]
    simp_rw [hiter]
    calc _ = 𝔼 h : G, 𝔼 r : Fin k → G, 𝔼 l : G,
          mderiv l (mderiv h (iterMDeriv k r f)) x * ep p (-M₀ (Fin.cons h (Fin.cons l r))) :=
          Finset.expect_congr rfl fun h _ => Finset.expect_comm _ _ _
      _ = _ := Finset.expect_comm _ _ _
  have e2 : (𝔼 u : Fin (k + 2) → G, ep p (M₀ u - M₀ (u ∘ Equiv.swap 0 1))) =
      𝔼 r : Fin k → G, 𝔼 h : G, 𝔼 l : G,
        ep p (M₀ (Fin.cons h (Fin.cons l r)) - M₀ (Fin.cons l (Fin.cons h r))) := by
    rw [expect_fin_cons (n := k + 1)]
    simp_rw [expect_fin_cons (n := k)]
    simp_rw [cons_swap]
    calc _ = 𝔼 h : G, 𝔼 r : Fin k → G, 𝔼 l : G,
          ep p (M₀ (Fin.cons h (Fin.cons l r)) - M₀ (Fin.cons l (Fin.cons h r))) :=
          Finset.expect_congr rfl fun h _ => Finset.expect_comm _ _ _
      _ = _ := Finset.expect_comm _ _ _
  rw [Finset.expect_congr rfl (fun x _ => e1 x), Finset.expect_comm, e2]
  have hr : ∀ r : Fin k → G,
      ‖𝔼 x : G, 𝔼 h : G, 𝔼 l : G, mderiv l (mderiv h (iterMDeriv k r f)) x *
        ep p (-M₀ (Fin.cons h (Fin.cons l r)))‖ ^ 2 ≤
      (𝔼 h : G, 𝔼 l : G,
        ep p (M₀ (Fin.cons h (Fin.cons l r)) - M₀ (Fin.cons l (Fin.cons h r)))).re := fun r =>
    four_cs p (iterMDeriv k r f) (norm_iterMDeriv_le k r f hf)
      (fun h l => M₀ (Fin.cons h (Fin.cons l r)))
      (fun h h' l => h0 h h' l r) (fun h l l' => h1 h l l' r)
  calc _ ≤ 𝔼 r : Fin k → G, ‖𝔼 x : G, 𝔼 h : G, 𝔼 l : G, mderiv l (mderiv h (iterMDeriv k r f)) x *
        ep p (-M₀ (Fin.cons h (Fin.cons l r)))‖ ^ 2 := norm_expect_sq_le _
    _ ≤ 𝔼 r : Fin k → G, (𝔼 h : G, 𝔼 l : G,
        ep p (M₀ (Fin.cons h (Fin.cons l r)) - M₀ (Fin.cons l (Fin.cons h r)))).re :=
        Finset.expect_le_expect fun r _ => hr r
    _ = _ := by rw [Complex.re_expect]


theorem cubeAverage_sq_le_bias (p : ℕ) [Fact p.Prime] (m : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (M : (Fin m → G) → ZMod p) (hM : IsMForm p m M) (a b : Fin m)
    (hab : a ≠ b) :
    ‖𝔼 x : G, 𝔼 w : Fin m → G, iterMDeriv m w f x * ep p (-M w)‖ ^ 2 ≤
      (RestrictedAPInverse.bias (G := fun _ : Fin m => G) p
        (fun w => M w - M (w ∘ Equiv.swap a b))).re := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := by
    rcases m with _ | _ | k
    · exact a.elim0
    · have := a.isLt; have := b.isLt
      exact absurd (Fin.ext (by omega)) hab
    · exact ⟨k, rfl⟩
  -- a permutation sending `0 ↦ a`, `1 ↦ b`
  obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin (k + 2)), σ 0 = a ∧ σ 1 = b := by
    set τ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 a with hτ
    have hτ0 : τ 0 = a := by simp [hτ]
    have hc : τ b ≠ 0 := by
      intro h
      apply hab
      have : τ b = τ a := by rw [h]; simp [hτ]
      exact (τ.injective this).symm
    refine ⟨τ * Equiv.swap 1 (τ b), ?_, ?_⟩
    · have h1 : (0 : Fin (k + 2)) ≠ 1 := by simp
      simp [Equiv.swap_apply_of_ne_of_ne h1 hc.symm, hτ0]
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      rw [hτ, Equiv.swap_apply_self]
  set M₀ : (Fin (k + 2) → G) → ZMod p := fun u => M (u ∘ σ.symm) with hM₀
  have hupd : ∀ (u : Fin (k + 2) → G) (i : Fin (k + 2)) (v : G),
      M₀ (Function.update u i v) = M (Function.update (u ∘ σ.symm) (σ i) v) := by
    intro u i v
    simp only [hM₀]
    rw [Function.update_comp_equiv]
    simp
  have hadd : ∀ (u : Fin (k + 2) → G) (i : Fin (k + 2)) (v v' : G),
      M₀ (Function.update u i (v + v')) =
        M₀ (Function.update u i v) + M₀ (Function.update u i v') := by
    intro u i v v'
    rw [hupd, hupd, hupd]
    exact hM.2 (σ i) (Finset.mem_univ _) _ v v'
  have h0 : ∀ h h' l (r : Fin k → G), M₀ (Fin.cons (h + h') (Fin.cons l r)) =
      M₀ (Fin.cons h (Fin.cons l r)) + M₀ (Fin.cons h' (Fin.cons l r)) := by
    intro h h' l r
    have := hadd (Fin.cons h (Fin.cons l r)) 0 h h'
    simpa using this
  have h1 : ∀ h l l' (r : Fin k → G), M₀ (Fin.cons h (Fin.cons (l + l') r)) =
      M₀ (Fin.cons h (Fin.cons l r)) + M₀ (Fin.cons h (Fin.cons l' r)) := by
    intro h l l' r
    have hu : ∀ v : G, Function.update (Fin.cons h (Fin.cons l r) : Fin (k + 2) → G) 1 v =
        Fin.cons h (Fin.cons v r) := by
      intro v
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · have : (Fin.succ (Fin.succ j') : Fin (k + 2)) ≠ 1 := by
            intro h
            have := Fin.succ_injective _ (h.trans (Fin.succ_zero_eq_one).symm)
            exact Fin.succ_ne_zero _ this
          simp [Function.update_of_ne this]
    have := hadd (Fin.cons h (Fin.cons l r)) 1 l l'
    rw [hu, hu, hu] at this
    exact this
  have hcore := core_front p k f hf M₀ h0 h1
  have hsw : ∀ z, σ.symm (Equiv.swap a b z) = Equiv.swap 0 1 (σ.symm z) := by
    intro z
    have := congrArg (fun π => π z) (Equiv.swap_apply_apply σ 0 1)
    simp only [hσ0, hσ1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at this
    rw [this]; simp
  have hL : ∀ x : G, (𝔼 w : Fin (k + 2) → G, iterMDeriv (k + 2) w f x * ep p (-M w)) =
      𝔼 u : Fin (k + 2) → G, iterMDeriv (k + 2) u f x * ep p (-M₀ u) := by
    intro x
    symm
    refine Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl G)) _ _ (fun u => ?_)
    have : (Equiv.arrowCongr σ (Equiv.refl G)) u = u ∘ σ.symm := by
      funext i; simp
    rw [this, iterMDeriv_perm]
  have hR : (𝔼 w : Fin (k + 2) → G, ep p (M w - M (w ∘ Equiv.swap a b))) =
      𝔼 u : Fin (k + 2) → G, ep p (M₀ u - M₀ (u ∘ Equiv.swap 0 1)) := by
    symm
    refine Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl G)) _ _ (fun u => ?_)
    have : (Equiv.arrowCongr σ (Equiv.refl G)) u = u ∘ σ.symm := by
      funext i; simp
    rw [this]
    have h2 : (u ∘ Equiv.swap 0 1) ∘ σ.symm = (u ∘ σ.symm) ∘ Equiv.swap a b := by
      funext z; simp [hsw]
    simp only [hM₀]
    rw [h2]
  simp_rw [hL]
  show _ ≤ (𝔼 w : Fin (k + 2) → G, ep p (M w - M (w ∘ Equiv.swap a b))).re
  rw [hR]
  exact hcore


lemma autocorr_bound (g φ : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖𝔼 h : G, φ h * 𝔼 x : G, mderiv h g x‖ ^ 4 ≤
      𝔼 d : G, ‖𝔼 t : G, φ (t + d) * conj (φ t)‖ ^ 2 := by
  set V : G → ℂ := fun x => 𝔼 h, g (x + h) * φ h with hV
  set ψ : G → ℂ := fun d => 𝔼 x : G, mderiv d g x with hψ
  set ρ : G → ℂ := fun d => 𝔼 t : G, φ (t + d) * conj (φ t) with hρ
  have h1 : (𝔼 h : G, φ h * 𝔼 x : G, mderiv h g x) = 𝔼 x : G, conj (g x) * V x := by
    simp only [hV, mderiv, Finset.mul_expect]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun h _ => ?_
    ring
  have h2 : ‖𝔼 x : G, conj (g x) * V x‖ ^ 2 ≤ 𝔼 x : G, ‖V x‖ ^ 2 := by
    calc _ ≤ 𝔼 x : G, ‖conj (g x) * V x‖ ^ 2 := norm_expect_sq_le _
      _ ≤ _ := Finset.expect_le_expect fun x _ => by
          rw [norm_mul, mul_pow, Complex.norm_conj]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hg x))
  have h3 : ((𝔼 x : G, ‖V x‖ ^ 2 : ℝ) : ℂ) = 𝔼 d : G, ψ d * ρ d := by
    rw [Complex.ofReal_expect]
    have key : ∀ x, (((‖V x‖ ^ 2 : ℝ)) : ℂ) = V x * conj (V x) := fun x => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [key, hV]
    simp only [map_expect, Finset.expect_mul_expect, map_mul]
    rw [expect_triple (fun x h h' => g (x + h) * φ h * (conj (g (x + h')) * conj (φ h')))]
    have e1 : ∀ h' : G, (𝔼 h : G, 𝔼 x : G, g (x + h) * φ h * (conj (g (x + h')) * conj (φ h'))) =
        𝔼 d : G, ψ d * (φ (h' + d) * conj (φ h')) := by
      intro h'
      calc (𝔼 h : G, 𝔼 x : G, g (x + h) * φ h * (conj (g (x + h')) * conj (φ h')))
          = 𝔼 d : G, 𝔼 x : G, g (x + (h' + d)) * φ (h' + d) * (conj (g (x + h')) * conj (φ h')) :=
            (Fintype.expect_equiv (Equiv.addLeft h') (fun d : G => 𝔼 x : G,
              g (x + (h' + d)) * φ (h' + d) * (conj (g (x + h')) * conj (φ h')))
              (fun h : G => 𝔼 x : G, g (x + h) * φ h * (conj (g (x + h')) * conj (φ h')))
              (fun _ => rfl)).symm
        _ = _ := by
          refine Finset.expect_congr rfl fun d _ => ?_
          have : ∀ x : G, g (x + (h' + d)) * φ (h' + d) * (conj (g (x + h')) * conj (φ h')) =
              mderiv d g (x + h') * (φ (h' + d) * conj (φ h')) := by
            intro x
            simp only [mderiv]
            rw [← add_assoc]
            ring
          simp_rw [this]
          rw [← Finset.expect_mul]
          refine congrArg (· * (φ (h' + d) * conj (φ h'))) ?_
          exact Fintype.expect_equiv (Equiv.addRight h') (fun x => mderiv d g (x + h'))
            (fun x => mderiv d g x) (fun _ => rfl)
    simp_rw [e1]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun d _ => ?_
    rw [← Finset.mul_expect]
  have hψ1 : ∀ d, ‖ψ d‖ ≤ 1 := fun d => by
    calc ‖ψ d‖ ≤ 𝔼 x : G, ‖mderiv d g x‖ := RCLike.norm_expect_le (K := ℝ)
      _ ≤ 𝔼 x : G, (1 : ℝ) := Finset.expect_le_expect fun x _ => by
          simp only [mderiv, norm_mul, Complex.norm_conj]
          nlinarith [hg (x + d), hg x, norm_nonneg (g x), norm_nonneg (g (x + d))]
      _ = 1 := by simp
  have h4 : (𝔼 x : G, ‖V x‖ ^ 2 : ℝ) ≤ 𝔼 d : G, ‖ρ d‖ := by
    have hnn : 0 ≤ (𝔼 x : G, ‖V x‖ ^ 2 : ℝ) := Finset.expect_nonneg fun _ _ => sq_nonneg _
    have : (𝔼 x : G, ‖V x‖ ^ 2 : ℝ) = ‖((𝔼 x : G, ‖V x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [this, h3]
    calc ‖𝔼 d : G, ψ d * ρ d‖ ≤ 𝔼 d : G, ‖ψ d * ρ d‖ := RCLike.norm_expect_le (K := ℝ)
      _ ≤ 𝔼 d : G, ‖ρ d‖ := Finset.expect_le_expect fun d _ => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 d)
  have h5 : (𝔼 d : G, ‖ρ d‖) ^ 2 ≤ 𝔼 d : G, ‖ρ d‖ ^ 2 := by
    calc (𝔼 d : G, ‖ρ d‖) ^ 2 = (𝔼 d : G, (1 : ℝ) * ‖ρ d‖) ^ 2 := by simp
      _ ≤ (𝔼 d : G, (1 : ℝ) ^ 2) * 𝔼 d : G, ‖ρ d‖ ^ 2 :=
          Finset.expect_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp
  rw [h1]
  calc ‖𝔼 x : G, conj (g x) * V x‖ ^ 4 = (‖𝔼 x : G, conj (g x) * V x‖ ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 x : G, ‖V x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ ≤ (𝔼 d : G, ‖ρ d‖) ^ 2 :=
        pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => sq_nonneg _) h4 2
    _ ≤ _ := h5


lemma real_expect_sq_le {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    (𝔼 i, y i) ^ 2 ≤ 𝔼 i, y i ^ 2 := by
  calc (𝔼 i, y i) ^ 2 = (𝔼 i, (1 : ℝ) * y i) ^ 2 := by simp
    _ ≤ (𝔼 i : ι, (1 : ℝ) ^ 2) * 𝔼 i, y i ^ 2 := Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      by_cases h : Nonempty ι
      · simp [Finset.expect_const Finset.univ_nonempty]
      · simp [not_nonempty_iff.1 h]

lemma real_expect_pow4_le {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    (𝔼 i, y i) ^ 4 ≤ 𝔼 i, y i ^ 4 := by
  calc (𝔼 i, y i) ^ 4 = ((𝔼 i, y i) ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 i, y i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (real_expect_sq_le y) 2
    _ ≤ 𝔼 i, (y i ^ 2) ^ 2 := real_expect_sq_le (fun i => y i ^ 2)
    _ = _ := by simp_rw [← pow_mul]

open Classical in
lemma quad_expect (p : ℕ) (H : Finset G) (τ : G → ZMod p) (φ : G → ℂ)
    (hφ : ∀ t, φ t = if t ∈ H then ep p (-τ t) else 0) :
    (𝔼 d : G, ‖𝔼 t : G, φ (t + d) * conj (φ t)‖ ^ 2) =
      𝔼 a : G, 𝔼 b : G, 𝔼 c : G,
        if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
          (ep p (τ a + τ b - τ c - τ (a + b - c))).re else 0 := by
  set ρ : G → ℂ := fun d => 𝔼 t : G, φ (t + d) * conj (φ t) with hρ
  have h1 : ((𝔼 d : G, ‖ρ d‖ ^ 2 : ℝ) : ℂ) =
      𝔼 d : G, 𝔼 t : G, 𝔼 t' : G, φ (t + d) * conj (φ t) * (conj (φ (t' + d)) * φ t') := by
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun d _ => ?_
    have key : (((‖ρ d‖ ^ 2 : ℝ)) : ℂ) = ρ d * conj (ρ d) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [key, hρ]
    simp only [map_expect, map_mul, Complex.conj_conj]
    rw [Finset.expect_mul_expect]
  have h2 : (𝔼 d : G, 𝔼 t : G, 𝔼 t' : G, φ (t + d) * conj (φ t) * (conj (φ (t' + d)) * φ t')) =
      𝔼 a : G, 𝔼 b : G, 𝔼 c : G,
        φ a * conj (φ c) * (conj (φ (b + (a - c))) * φ b) := by
    have e1 : ∀ t : G, (𝔼 d : G, 𝔼 t' : G, φ (t + d) * conj (φ t) * (conj (φ (t' + d)) * φ t')) =
        𝔼 a : G, 𝔼 b : G, φ a * conj (φ t) * (conj (φ (b + (a - t))) * φ b) := by
      intro t
      symm
      have := Fintype.expect_equiv (Equiv.subRight t)
        (fun a : G => 𝔼 b : G, φ (t + (a - t)) * conj (φ t) * (conj (φ (b + (a - t))) * φ b))
        (fun d : G => 𝔼 t' : G, φ (t + d) * conj (φ t) * (conj (φ (t' + d)) * φ t'))
        (fun _ => rfl)
      simp only [add_sub_cancel] at this
      exact this
    calc (𝔼 d : G, 𝔼 t : G, 𝔼 t' : G, φ (t + d) * conj (φ t) * (conj (φ (t' + d)) * φ t'))
        = 𝔼 t : G, 𝔼 d : G, 𝔼 t' : G, φ (t + d) * conj (φ t) * (conj (φ (t' + d)) * φ t') :=
          Finset.expect_comm _ _ _
      _ = 𝔼 c : G, 𝔼 a : G, 𝔼 b : G, φ a * conj (φ c) * (conj (φ (b + (a - c))) * φ b) :=
          Finset.expect_congr rfl fun t _ => e1 t
      _ = 𝔼 a : G, 𝔼 c : G, 𝔼 b : G, φ a * conj (φ c) * (conj (φ (b + (a - c))) * φ b) :=
          Finset.expect_comm _ _ _
      _ = _ := Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
  have h3 : ((𝔼 d : G, ‖ρ d‖ ^ 2 : ℝ)) =
      𝔼 a : G, 𝔼 b : G, 𝔼 c : G,
        if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
          (ep p (τ a + τ b - τ c - τ (a + b - c))).re else 0 := by
    have := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re] at this
    rw [this]
    simp only [Complex.re_expect]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
      Finset.expect_congr rfl fun c _ => ?_
    have e : b + (a - c) = a + b - c := by abel
    have key2 : ∀ x y z w : ZMod p, (ep p (-x + z + (w - y))).re = (ep p (x + y - z - w)).re := by
      intro x y z w
      have : -x + z + (w - y) = -(x + y - z - w) := by ring
      rw [this, ← conj_ep', Complex.conj_re]
    rw [e]
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> by_cases hc : c ∈ H <;>
      by_cases hd : a + b - c ∈ H <;>
      simp [hφ _, ha, hb, hc, hd, conj_ep', ← ep_add', ← sub_eq_add_neg, key2]
  exact h3

end IterCube

open Classical in
lemma quadBias_eq (p : ℕ) (j : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] (H : Finset G)
    (T : G → (Fin j → G) → ZMod p) :
    quadBias p (V := fun _ : Fin j => G) H T =
      𝔼 z : Fin j → G, 𝔼 a : G, 𝔼 b : G, 𝔼 c : G,
        if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
          (ep p (T a z + T b z - T c z - T (a + b - c) z)).re else 0 := by
  unfold quadBias
  symm
  calc _ = 𝔼 a : G, 𝔼 z : Fin j → G, 𝔼 b : G, 𝔼 c : G,
        if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
          (ep p (T a z + T b z - T c z - T (a + b - c) z)).re else 0 := Finset.expect_comm _ _ _
    _ = 𝔼 a : G, 𝔼 b : G, 𝔼 z : Fin j → G, 𝔼 c : G,
        if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
          (ep p (T a z + T b z - T c z - T (a + b - c) z)).re else 0 :=
        Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
    _ = 𝔼 a : G, 𝔼 b : G, 𝔼 c : G, 𝔼 z : Fin j → G,
        if a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H then
          (ep p (T a z + T b z - T c z - T (a + b - c) z)).re else 0 :=
        Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
          Finset.expect_comm _ _ _
    _ = _ := by
        refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
          Finset.expect_congr rfl fun c _ => ?_
        by_cases h : a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a + b - c ∈ H
        · simp only [h, and_self, ite_true]
          rw [RestrictedAPInverse.bias, Complex.re_expect]
          rfl
        · simp [h]

theorem quadBias_of_test (p : ℕ) [Fact p.Prime] (j : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset G) (T : G → (Fin j → G) → ZMod p)
    (η : ℝ) (hη : 0 ≤ η)
    (htest : η ≤ ‖𝔼 h : G, 𝔼 z : Fin j → G, 𝔼 x : G,
        (if h ∈ H then iterMDeriv j z (mderiv h f) x * ep p (-T h z) else 0)‖) :
    η ^ 4 ≤ quadBias p (V := fun _ : Fin j => G) H T := by
  classical
  set φ : (Fin j → G) → G → ℂ := fun z h => if h ∈ H then ep p (-T h z) else 0 with hφ
  set S : (Fin j → G) → ℂ := fun z =>
    𝔼 h : G, φ z h * 𝔼 x : G, mderiv h (iterMDeriv j z f) x with hS
  have h1 : (𝔼 h : G, 𝔼 z : Fin j → G, 𝔼 x : G,
        (if h ∈ H then iterMDeriv j z (mderiv h f) x * ep p (-T h z) else 0)) = 𝔼 z, S z := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun h _ => ?_
    by_cases hh : h ∈ H
    · simp only [hh, ite_true, hφ]
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [iterMDeriv_mderiv]; ring
    · simp [hh, hφ]
  rw [h1] at htest
  have hQ : ∀ z : Fin j → G, ‖S z‖ ^ 4 ≤
      𝔼 d : G, ‖𝔼 t : G, φ z (t + d) * conj (φ z t)‖ ^ 2 := fun z =>
    autocorr_bound (iterMDeriv j z f) (φ z) (norm_iterMDeriv_le j z f hf)
  have h2 : η ≤ 𝔼 z : Fin j → G, ‖S z‖ := htest.trans (RCLike.norm_expect_le (K := ℝ))
  refine (show η ^ 4 ≤ 𝔼 z : Fin j → G, 𝔼 d : G, ‖𝔼 t : G, φ z (t + d) * conj (φ z t)‖ ^ 2 from ?_).trans
    (le_of_eq ?_)
  · calc η ^ 4 ≤ (𝔼 z : Fin j → G, ‖S z‖) ^ 4 := pow_le_pow_left₀ hη h2 4
      _ ≤ 𝔼 z : Fin j → G, ‖S z‖ ^ 4 := real_expect_pow4_le _
      _ ≤ _ := Finset.expect_le_expect fun z _ => hQ z
  · rw [quadBias_eq]
    exact Finset.expect_congr rfl fun z _ =>
      quad_expect p H (fun h => T h z) (φ z) (fun t => by
        by_cases ht : t ∈ H <;> simp [hφ, ht])

section SymmFacts

variable {G : Type*} [AddCommGroup G]

lemma symmForm_isForm (p m : ℕ) (P : (Fin m → G) → ZMod p) (hP : IsMForm p m P) :
    IsMForm p m (symmForm p m P) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · have : x = y := funext fun j => h j (Finset.mem_univ j)
    rw [this]
  · simp only [symmForm, permForm]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : ∀ v : G, (Function.update x i v) ∘ σ = Function.update (x ∘ σ) (σ.symm i) v :=
      fun v => Function.update_comp_equiv x σ i v
    rw [h1, h1, h1]
    exact hP.2 (σ.symm i) (Finset.mem_univ _) _ a b

lemma symmForm_symm (p m : ℕ) (P : (Fin m → G) → ZMod p) (τ : Equiv.Perm (Fin m)) (z : Fin m → G) :
    symmForm p m P (z ∘ τ) = symmForm p m P z := by
  simp only [symmForm, permForm]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)

lemma form_neg (p m : ℕ) (P : (Fin m → G) → ZMod p) (hP : IsMForm p m P) (w : Fin m → G) :
    P (fun i => -w i) = (-1) ^ m * P w := by
  classical
  have key : ∀ s : Finset (Fin m), P (fun i => if i ∈ s then -w i else w i) = (-1) ^ s.card * P w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have e : (fun i => if i ∈ insert j s then -w i else w i) =
          Function.update (fun i => if i ∈ s then -w i else w i) j (-w j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have e2 : (fun i => if i ∈ s then -w i else w i) =
          Function.update (fun i => if i ∈ s then -w i else w i) j (w j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      have h3 := hP.2 j (Finset.mem_univ j) (fun i => if i ∈ s then -w i else w i) (w j) (-w j)
      rw [add_neg_cancel, hP.map_update_zero (Finset.mem_univ j), ← e2] at h3
      rw [e, Finset.card_insert_of_notMem hj, pow_succ]
      linear_combination (-1 : ZMod p) * h3 + (-1 : ZMod p) * ih
  have := key Finset.univ
  simpa using this

end SymmFacts

section Polar

open RestrictedAPInverse.GM in
lemma diag_polar (p : ℕ) [Fact p.Prime] {n : ℕ} (r : ℕ) (hr : r < p)
    (σ : (Fin r → (Fin n → ZMod p)) → ZMod p) (hσ : IsMForm p r σ)
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (a : Fin r → (Fin n → ZMod p)), σ (fun j => a (π j)) = σ a)
    (x : Fin r → (Fin n → ZMod p)) (y : Fin n → ZMod p) :
    fwdDiffIter r x (diagForm p r σ) y = σ x := by
  let σ' : MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin r => (Fin n → ZMod p)) (ZMod p) :=
    { toFun := σ
      map_update_add' := fun {D} x i a b => by
        obtain rfl := Subsingleton.elim D (instDecidableEqFin r)
        exact hσ.2 i (Finset.mem_univ i) x a b
      map_update_smul' := fun {D} x i c a => by
        obtain rfl := Subsingleton.elim D (instDecidableEqFin r)
        simpa using hσ.map_update_smul (Finset.mem_univ i) x c a }
  have hne : (r.factorial : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd ((Nat.Prime.dvd_factorial (Fact.out : Nat.Prime p)).1 h) (by omega)
  rw [fwdDiffIter_eq]
  unfold diffSum
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ]
  have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin r))),
      ((-1 : ℤ) ^ (r + S.card)) • diagForm p r σ (y + ∑ i ∈ S, x i) =
        (r.factorial : ZMod p)⁻¹ * (((-1 : ℤ) ^ (r + S.card)) • σ' (fun _ => y + ∑ i ∈ S, x i)) := by
    intro S _
    simp only [diagForm, zsmul_eq_mul]
    show _ = _ * (_ * σ (fun _ => y + ∑ i ∈ S, x i))
    ring
  have hinv : ((r.factorial : ZMod p))⁻¹ * (r.factorial : ZMod p) = 1 := inv_mul_cancel₀ hne
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, alt_sum_diag σ' hsym x y, ← mul_assoc, hinv, one_mul]
  rfl

open RestrictedAPInverse.GM in
lemma diag_polar_backward (p : ℕ) [Fact p.Prime] {n : ℕ} (r : ℕ) (hr : r < p)
    (σ : (Fin r → (Fin n → ZMod p)) → ZMod p) (hσ : IsMForm p r σ)
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (a : Fin r → (Fin n → ZMod p)), σ (fun j => a (π j)) = σ a)
    (a : Fin r → (Fin n → ZMod p)) (x : Fin n → ZMod p) :
    ∑ I : Finset (Fin r), ((-1 : ℤ) ^ I.card) • diagForm p r σ (x - ∑ i ∈ I, a i) = σ a := by
  classical
  have h := diag_polar p r hr σ hσ hsym a (x - ∑ i, a i)
  rw [fwdDiffIter_eq] at h
  unfold diffSum at h
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [← h]
  refine (Fintype.sum_equiv (Function.Involutive.toPerm (fun I : Finset (Fin r) => Iᶜ) compl_involutive) _ _ ?_)
  intro I
  have h1 : x - ∑ i ∈ I, a i = x - ∑ i, a i + ∑ i ∈ Iᶜ, a i := by
    have := Finset.sum_compl_add_sum I a
    rw [← this]; abel
  have h2 : (-1 : ℤ) ^ I.card = (-1 : ℤ) ^ (r + (Iᶜ).card) := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hk : I.card ≤ r := by simpa using Finset.card_le_univ I
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hk
    rw [show r + (r - I.card) = I.card + 2 * d by omega, pow_add, pow_mul]
    simp
  show ((-1 : ℤ) ^ I.card) • diagForm p r σ (x - ∑ i ∈ I, a i) =
    ((-1 : ℤ) ^ (r + (Iᶜ).card)) • diagForm p r σ (x - ∑ i, a i + ∑ i ∈ Iᶜ, a i)
  rw [h1, h2]

end Polar

section RankExist

lemma form_sum_update (p : ℕ) {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    {α : (∀ i, G i) → ZMod p} (hα : RestrictedAPInverse.IsFormOn p Finset.univ α) (i : ι)
    {κ : Type*} (v : κ → G i) (s : Finset κ) (x : ∀ j, G j) :
    α (Function.update x i (∑ k ∈ s, v k)) = ∑ k ∈ s, α (Function.update x i (v k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hα.map_update_zero (Finset.mem_univ i) x
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hα.2 i (Finset.mem_univ i), ih]

lemma exists_partitionRankLE (p : ℕ) [Fact p.Prime] {n m : ℕ} (hm : 2 ≤ m)
    (α : (Fin m → (Fin n → ZMod p)) → ZMod p) (hα : IsMForm p m α) :
    ∃ r0, RestrictedAPInverse.PartitionRankLE p α r0 := by
  classical
  set i0 : Fin m := ⟨0, by omega⟩ with hi0
  set i1 : Fin m := ⟨1, by omega⟩ with hi1
  have h01 : i1 ≠ i0 := by simp [hi0, hi1, Fin.ext_iff]
  refine ⟨n, n, le_rfl, fun _ => {i0}, fun k x => x i0 k,
    fun k x => α (Function.update x i0 (Pi.single k 1)), ?_, ?_⟩
  · intro k
    refine ⟨⟨i0, Finset.mem_singleton_self _⟩, ⟨i1, by simpa using h01⟩, ?_, ?_⟩
    · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
      · show x i0 k = y i0 k
        rw [h i0 (Finset.mem_singleton_self _)]
      · have : i = i0 := Finset.mem_singleton.1 hi
        subst this
        simp only [Function.update_self]
        rfl
    · refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
      · have : Function.update x i0 (Pi.single k 1) = Function.update y i0 (Pi.single k 1) := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
            exact h j (by simpa using hj)
        simp only [this]
      · have hi' : i ≠ i0 := by simpa using hi
        simp only
        rw [Function.update_comm hi', Function.update_comm hi', Function.update_comm hi']
        exact hα.2 i (Finset.mem_univ i) _ a b
  · intro x
    have e : x i0 = ∑ k : Fin n, (x i0 k) • (Pi.single k 1 : Fin n → ZMod p) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have : α x = α (Function.update x i0 (x i0)) := by simp
    rw [this, e, form_sum_update p hα i0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hα.map_update_smul (Finset.mem_univ i0)]

lemma partitionRankLE_of_prank (p : ℕ) [Fact p.Prime] {n m : ℕ} (hm : 2 ≤ m)
    (α : (Fin m → (Fin n → ZMod p)) → ZMod p) (hα : IsMForm p m α) (r : ℕ)
    (hr : mrank p m α ≤ r) : RestrictedAPInverse.PartitionRankLE p α r := by
  classical
  have hex := exists_partitionRankLE p hm α hα
  have : mrank p m α = Nat.find hex := by
    unfold mrank prank
    simp only [hex, ↓reduceDIte]
  rw [this] at hr
  exact (Nat.find_spec hex).mono hr

end RankExist

section LeNorm

open RestrictedAPInverse.GM in
lemma norm_L_eq_R (p : ℕ) [Fact p.Prime] {n : ℕ} (m : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (M : (Fin m → (Fin n → ZMod p)) → ZMod p) (hM : IsMForm p m M) :
    ‖𝔼 x : Fin n → ZMod p, 𝔼 w : Fin m → (Fin n → ZMod p),
        iterMDeriv m w f x * ep p (-M w)‖ =
      ‖𝔼 a : Fin m → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        mderIter m a f x * ep p (-M a)‖ := by
  have hpt : ∀ (x : Fin n → ZMod p) (w : Fin m → (Fin n → ZMod p)),
      iterMDeriv m w f x * ep p (-M w) =
        (starRingEnd ℂ)^[m] (mderIter m (fun i => -w i) f x * ep p (-M (fun i => -w i))) := by
    intro x w
    rw [iterate_conj_mul, iterMDeriv_eq_cubeProd, mderIter_eq_cubeProd]
    simp only [neg_neg]
    congr 1
    have h1 : (starRingEnd ℂ)^[m] (ep p (-M (fun i => -w i))) = ep p (-M w) := by
      have := conj_iterate_ep p m (-M (fun i => -w i))
      show (starRingEnd ℂ)^[m] (RestrictedAPInverse.ep p _) = RestrictedAPInverse.ep p _
      rw [this]
      congr 1
      rw [form_neg p m M hM w]
      have h2 : ((-1 : ZMod p) ^ m) * ((-1 : ZMod p) ^ m) = 1 := by rw [← mul_pow]; simp
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination (-(M w)) * h2
    exact h1.symm
  simp_rw [hpt]
  rw [← norm_iterate_conj m (𝔼 a : Fin m → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
    mderIter m a f x * ep p (-M a))]
  rw [conj_iterate_expect]
  simp_rw [conj_iterate_expect]
  congr 1
  rw [Finset.expect_comm]
  refine Fintype.expect_equiv (Equiv.neg (Fin m → (Fin n → ZMod p))) _ _ (fun w => ?_)
  rfl

end LeNorm

section Expand

lemma sum_ep_mul (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    ∑ d : ZMod p, ep p (d * t) = (p : ℂ) * (if t = 0 then 1 else 0) := by
  have h := expect_ep_eq_ite p (G := ZMod p) (fun d => d * t) (fun a b => by ring)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card] at h
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h2 : (∀ d : ZMod p, d * t = 0) ↔ t = 0 := by
    constructor
    · intro h; simpa using h 1
    · intro h d; simp [h]
  simp only [h2] at h
  rw [div_eq_iff hp] at h
  rw [h]
  split_ifs <;> simp

lemma ep_expand (p : ℕ) [Fact p.Prime] (u v : ZMod p) :
    ep p (u * v) = ((p : ℂ))⁻¹ * ∑ c : ZMod p, ∑ d : ZMod p, ep p (-(c * d) + c * u + d * v) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : ∀ c : ZMod p, ∑ d : ZMod p, ep p (-(c * d) + c * u + d * v) =
      ep p (c * u) * ((p : ℂ) * (if v - c = 0 then 1 else 0)) := by
    intro c
    rw [← sum_ep_mul p (v - c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ep_add']
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_eq_single v]
  · simp only [sub_self, ite_true]
    field_simp
  · intro c _ hc
    have : v - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    simp [this]
  · simp

end Expand

section TermBound

open RestrictedAPInverse.GM in
lemma term_bound (p : ℕ) [Fact p.Prime] {n : ℕ} (m' : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (σ : (Fin (m' + 1) → (Fin n → ZMod p)) → ZMod p) (hσ : IsMForm p (m' + 1) σ)
    {r' : ℕ} (I : Fin r' → Finset (Fin (m' + 1)))
    (β γ : Fin r' → (Fin (m' + 1) → (Fin n → ZMod p)) → ZMod p)
    (hI : ∀ j, (I j).Nonempty ∧ (I j)ᶜ.Nonempty ∧ RestrictedAPInverse.IsFormOn p (I j) (β j) ∧
      RestrictedAPInverse.IsFormOn p (I j)ᶜ (γ j))
    (cc dd : Fin r' → ZMod p) (Nr : ℝ) (hN0 : 0 ≤ Nr)
    (hcube : ((Nr ^ (2 ^ (m' + 1)) : ℝ) : ℂ) =
      𝔼 a : Fin (m' + 1) → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        mderIter (m' + 1) a f x * ep p (-σ a)) :
    ‖𝔼 a : Fin (m' + 1) → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        mderIter (m' + 1) a f x * ep p (-σ a) *
          ∏ k, (ep p (-(cc k * dd k)) * ep p (cc k * (-(β k a))) * ep p (dd k * γ k a))‖ ≤ Nr := by
  classical
  let cβ : Fin r' → Fin (m' + 1) := fun k => ((hI k).2.1).choose
  let cγ : Fin r' → Fin (m' + 1) := fun k => ((hI k).1).choose
  have hcβ : ∀ k, cβ k ∉ I k := fun k => Finset.mem_compl.1 ((hI k).2.1).choose_spec
  have hcγ : ∀ k, cγ k ∈ I k := fun k => ((hI k).1).choose_spec
  let h : Fin r' ⊕ Fin r' → (Fin (m' + 1) → (Fin n → ZMod p)) → ℂ :=
    Sum.elim (fun k a => ep p (-(cc k * dd k)) * ep p (cc k * (-(β k a))))
      (fun k a => ep p (dd k * γ k a))
  have hh : ∀ t a, ‖h t a‖ ≤ 1 := by
    intro t a
    rcases t with k | k
    · simp [h, norm_ep']
    · simp [h, norm_ep']
  have hind : ∀ t a v, h t (Function.update a (Sum.elim cβ cγ t) v) = h t a := by
    intro t a v
    rcases t with k | k
    · have : β k (Function.update a (cβ k) v) = β k a := (hI k).2.2.1.1 _ _ fun i hi => by
        rw [Function.update_of_ne]
        rintro rfl
        exact hcβ k hi
      simp only [h, Sum.elim_inl, this]
    · have : γ k (Function.update a (cγ k) v) = γ k a := (hI k).2.2.2.1 _ _ fun i hi => by
        rw [Function.update_of_ne]
        rintro rfl
        exact (Finset.mem_compl.1 hi) (hcγ k)
      simp only [h, Sum.elim_inr, this]
  have hψ : ∀ i x a b, (fun a => -σ a) (Function.update x i (a + b)) =
      (fun a => -σ a) (Function.update x i a) + (fun a => -σ a) (Function.update x i b) := by
    intro i x a b
    simp only
    rw [hσ.2 i (Finset.mem_univ i)]
    ring
  have hprod : ∀ a, ∏ k, (ep p (-(cc k * dd k)) * ep p (cc k * (-(β k a))) * ep p (dd k * γ k a)) =
      ∏ t, h t a := by
    intro a
    rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
    simp only [h, Sum.elim_inl, Sum.elim_inr]
  simp_rw [hprod]
  set δ := ‖𝔼 a : Fin (m' + 1) → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        mderIter (m' + 1) a f x * ep p (-σ a) * ∏ t, h t a‖ with hδ
  obtain ⟨h1, h2⟩ := box_norm_passage p m' f hf (fun a => -σ a) hψ (Sum.elim cβ cγ) h hh hind
    (fun a => ∏ t, h t a) (fun a => rfl) δ (norm_nonneg _) le_rfl
  have h3 : (𝔼 x : Fin n → ZMod p, RestrictedAPInverse.boxNorm (fun a : Fin (m' + 1) → (Fin n → ZMod p) =>
      f (x - ∑ i, a i) * RestrictedAPInverse.ep p ((fun a => -σ a) (-a))) ^ (2 ^ (m' + 1))) =
      Nr ^ (2 ^ (m' + 1)) := by
    apply Complex.ofReal_injective
    rw [h2, hcube]
    rfl
  rw [h3] at h1
  exact le_of_pow_le_pow_left₀ (by positivity) hN0 h1

end TermBound

lemma prod_ep' (p : ℕ) {α : Type*} (s : Finset α) (t : α → ZMod p) :
    ∏ a ∈ s, ep p (t a) = ep p (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ep_zero']
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ep_add']

lemma prod_expand (p : ℕ) [Fact p.Prime] {r' : ℕ} (u v : Fin r' → ZMod p) :
    ∏ k, ep p (-(u k * v k)) = ((p : ℂ)⁻¹) ^ r' *
      ∑ q : Fin r' → ZMod p × ZMod p, ∏ k, (ep p (-((q k).1 * (q k).2)) *
        ep p ((q k).1 * (-(u k))) * ep p ((q k).2 * v k)) := by
  have h1 : ∀ k, ep p (-(u k * v k)) = (p : ℂ)⁻¹ * ∑ q : ZMod p × ZMod p,
      (ep p (-(q.1 * q.2)) * ep p (q.1 * (-(u k))) * ep p (q.2 * v k)) := by
    intro k
    have := ep_expand p (-(u k)) (v k)
    rw [neg_mul] at this
    rw [this, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [ep_add', ep_add']
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma isMForm_sub {G : Type*} [AddCommGroup G] (p m : ℕ) (P Q : (Fin m → G) → ZMod p)
    (hP : IsMForm p m P) (hQ : IsMForm p m Q) : IsMForm p m (fun w => P w - Q w) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · simp only [hP.1 x y h, hQ.1 x y h]
  · simp only [hP.2 i hi x a b, hQ.2 i hi x a b]
    ring

open RestrictedAPInverse.GM in
theorem cubeAverage_le_norm (p : ℕ) [Fact p.Prime] {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (hmp : m < p)
    (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : (Fin m → (Fin n → ZMod p)) → ZMod p) (hM : IsMForm p m M) (r : ℕ)
    (hr : mrank p m (fun w => M w - symmForm p m M w) ≤ r) :
    ‖𝔼 x : Fin n → ZMod p, 𝔼 w : Fin m → (Fin n → ZMod p),
        iterMDeriv m w f x * ep p (-M w)‖ ≤
      (p : ℝ) ^ r * gowersNorm m (fun x => f x * ep p (-diagForm p m (symmForm p m M) x)) := by
  classical
  have hσ : IsMForm p m (symmForm p m M) := symmForm_isForm p m M hM
  have hσsym : ∀ (π : Equiv.Perm (Fin m)) (a : Fin m → (Fin n → ZMod p)),
      symmForm p m M (fun j => a (π j)) = symmForm p m M a := fun π a => symmForm_symm p m M π a
  have hrank := partitionRankLE_of_prank p hm (fun w => M w - symmForm p m M w)
    (isMForm_sub p m M _ hM hσ) r hr
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  generalize symmForm p (m' + 1) M = σ at hσ hσsym hrank ⊢
  obtain ⟨r', hr', I, β, γ, hI, hsum⟩ := hrank
  set N := gowersNorm (m' + 1) (fun x => f x * ep p (-diagForm p (m' + 1) σ x)) with hNdef
  have hN0 : 0 ≤ N := (gowersCubeAvg_eq_ofReal (m' + 1) (by omega) _).1
  have hcube : ((N ^ (2 ^ (m' + 1)) : ℝ) : ℂ) =
      𝔼 a : Fin (m' + 1) → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
        mderIter (m' + 1) a f x * ep p (-σ a) := by
    rw [← (gowersCubeAvg_eq_ofReal (m' + 1) (by omega) _).2]
    show RestrictedAPInverse.gowersCubeAvg (m' + 1) (fun x => f x * RestrictedAPInverse.ep p
      (-diagForm p (m' + 1) σ x)) = _
    rw [gowersCubeAvg_eq_expect_mderIter]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun x _ => ?_
    rw [mderIter_twist p (m' + 1) f (fun y => -diagForm p (m' + 1) σ y) a x]
    congr 2
    have := diag_polar_backward p (m' + 1) hmp σ hσ hσsym a x
    simp only [smul_neg, Finset.sum_neg_distrib, this]
  rw [norm_L_eq_R p (m' + 1) f M hM]
  set c : ℂ := ((p : ℂ)⁻¹) ^ r' with hc
  set P : (Fin r' → ZMod p × ZMod p) → (Fin (m' + 1) → (Fin n → ZMod p)) → ℂ := fun q a =>
    ∏ k, (ep p (-((q k).1 * (q k).2)) * ep p ((q k).1 * (-(β k a))) * ep p ((q k).2 * γ k a)) with hP
  have hexp : ∀ a, ep p (-M a) = ep p (-σ a) * (c * ∑ q, P q a) := by
    intro a
    have h1 : -M a = -σ a + ∑ k, -(β k a * γ k a) := by
      have := hsum a
      simp only [Finset.sum_neg_distrib]
      linear_combination -this
    rw [h1, ep_add', ← prod_ep' p, prod_expand p (fun k => β k a) (fun k => γ k a)]
  set W : (Fin r' → ZMod p × ZMod p) → ℂ := fun q =>
    𝔼 a : Fin (m' + 1) → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
      mderIter (m' + 1) a f x * ep p (-σ a) * P q a with hW
  have hsplit : (𝔼 a : Fin (m' + 1) → (Fin n → ZMod p), 𝔼 x : Fin n → ZMod p,
      mderIter (m' + 1) a f x * ep p (-M a)) = c * ∑ q, W q := by
    simp_rw [hexp]
    have e1 : ∀ (a : Fin (m' + 1) → (Fin n → ZMod p)) (x : Fin n → ZMod p),
        mderIter (m' + 1) a f x * (ep p (-σ a) * (c * ∑ q, P q a)) =
          c * ∑ q, mderIter (m' + 1) a f x * ep p (-σ a) * P q a := by
      intro a x
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [e1]
    simp_rw [← Finset.mul_expect, Finset.expect_sum_comm]
    simp only [hW]
  have hbound : ∀ q, ‖W q‖ ≤ N := fun q =>
    term_bound p m' f hf σ hσ I β γ hI (fun k => (q k).1) (fun k => (q k).2) N hN0 hcube
  rw [hsplit]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  calc ‖c * ∑ q, W q‖ = ‖c‖ * ‖∑ q, W q‖ := norm_mul _ _
    _ ≤ ‖c‖ * ∑ q, ‖W q‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖c‖ * ∑ _q : Fin r' → ZMod p × ZMod p, N :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hbound q) (norm_nonneg _)
    _ = (p : ℝ) ^ r' * N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, norm_pow, norm_inv,
          Complex.norm_natCast]
        simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        push_cast
        have e : ((p : ℝ))⁻¹ * ((p : ℝ) * (p : ℝ)) = p := by field_simp
        calc ((p : ℝ)⁻¹) ^ r' * (((p : ℝ) * (p : ℝ)) ^ r' * N)
            = (((p : ℝ))⁻¹ * ((p : ℝ) * (p : ℝ))) ^ r' * N := by rw [mul_pow]; ring
          _ = _ := by rw [e]
    _ ≤ (p : ℝ) ^ r * N := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 hr') hN0

