module

public import RestrictedKAP.PIT.Defs
public import RestrictedKAP.PIT.External
public import RestrictedAPInverse.Rank.WeakConv

/-!
# `arank_ge_half` (Lemma bias (iv) of Chen-Ye), proved directly

Via `bias α = Pr_{x'}[lastForm α x' = 0]` and a Schwartz-Zippel bound for nonzero multilinear
maps into a vector space (induction on the number of slots).
-/

@[expose] public noncomputable section


open scoped BigOperators
open Classical

namespace RestrictedKAP.PIT.ChenYe.Half

universe u

open RestrictedAPInverse

/-- A nonzero linear map kills at most a `1/p` fraction. -/
lemma linear_kernel_card {p : ℕ} [Fact p.Prime] {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] [AddCommGroup W] [Module (ZMod p) W] (f : V →ₗ[ZMod p] W) (hf : f ≠ 0) :
    p * (Finset.univ.filter fun x => f x = 0).card ≤ Fintype.card V := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have inj : Function.Injective
      (fun q : ZMod p × {x // f x = 0} => q.1 • v + q.2.1) := by
    intro q q' h
    simp only at h
    have h1 : q.1 • f v = q'.1 • f v := by
      have := congrArg f h
      simpa [q.2.2, q'.2.2] using this
    have hc : q.1 = q'.1 := smul_left_injective (ZMod p) hv h1
    have h2 : q.2.1 = q'.2.1 := by
      rw [hc] at h
      exact add_left_cancel h
    exact Prod.ext hc (Subtype.ext h2)
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, ZMod.card, Fintype.card_subtype] at this
  exact this

/-- Schwartz-Zippel for nonzero multilinear maps. -/
theorem multilinear_zero_card {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) {W : Type u} [AddCommGroup W] [Module (ZMod p) W] (V : Fin n → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
      [∀ i, Fintype (V i)] (M : MultilinearMap (RingHom.id (ZMod p)) V W), M ≠ 0 →
      p * (Finset.univ.filter fun x => M x = 0).card ≤ n * Fintype.card (∀ i, V i) := by
  intro n
  induction n with
  | zero =>
    intro W _ _ V _ _ _ M hM
    have hne : M (fun i => i.elim0) ≠ 0 := by
      intro h
      apply hM
      ext x
      have : x = fun i => i.elim0 := Subsingleton.elim _ _
      simp [this, h]
    have : (Finset.univ.filter fun x => M x = 0) = ∅ := by
      ext x
      have : x = fun i => i.elim0 := Subsingleton.elim _ _
      simp [this, hne]
    rw [this]; simp
  | succ n ih =>
    intro W _ _ V _ _ _ M hM
    set M' := M.curryRight with hM'
    have hM'0 : M' ≠ 0 := by
      intro h
      apply hM
      ext x
      have := congrArg (fun F => F (Fin.init x) (x (Fin.last n))) h
      simpa [hM'] using this
    have key : (Finset.univ.filter fun x => M x = 0).card =
        ∑ x' : (∀ i : Fin n, V i.castSucc),
          (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0).card := by
      rw [Finset.card_filter, ← (Fin.snocEquiv V).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hM', Fin.snocEquiv, MultilinearMap.curryRight_apply]
      congr 1
    have hcard : Fintype.card (∀ i, V i) =
        Fintype.card (V (Fin.last n)) * Fintype.card (∀ i : Fin n, V i.castSucc) := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr (Fin.snocEquiv V)).symm
    have ih' := ih (W := V (Fin.last n) →ₗ[ZMod p] W) (fun i => V i.castSucc) M' hM'0
    have pt : ∀ x' : (∀ i : Fin n, V i.castSucc),
        p * (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0).card ≤
          Fintype.card (V (Fin.last n)) * (if M' x' = 0 then p else 1) := by
      intro x'
      by_cases h : M' x' = 0
      · have h1 : (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0) = Finset.univ := by
          ext y; simp [h]
        rw [h1]; simp [h, mul_comm]
      · simp only [h, ite_false, mul_one]
        exact linear_kernel_card (M' x') h
    rw [key, Finset.mul_sum]
    calc ∑ x', p * (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0).card
        ≤ ∑ x' : (∀ i : Fin n, V i.castSucc),
            Fintype.card (V (Fin.last n)) * (if M' x' = 0 then p else 1) :=
          Finset.sum_le_sum fun x' _ => pt x'
      _ = Fintype.card (V (Fin.last n)) *
            ∑ x' : (∀ i : Fin n, V i.castSucc), (if M' x' = 0 then p else 1) := by
          rw [Finset.mul_sum]
      _ ≤ Fintype.card (V (Fin.last n)) *
            (p * (Finset.univ.filter fun x => M' x = 0).card +
              Fintype.card (∀ i : Fin n, V i.castSucc)) := by
          apply Nat.mul_le_mul_left
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
            mul_comm _ p]
          simp only [mul_one]
          have := Finset.card_filter_le (Finset.univ : Finset (∀ i : Fin n, V i.castSucc))
            (fun x => ¬ M' x = 0)
          have h2 : (Finset.univ.filter fun x => ¬ M' x = 0).card ≤
              Fintype.card (∀ i : Fin n, V i.castSucc) := by
            simpa using this
          omega
      _ ≤ _ := by
          rw [hcard]
          have : p * (Finset.univ.filter fun x => M' x = 0).card +
              Fintype.card (∀ i : Fin n, V i.castSucc) ≤
              (n + 1) * Fintype.card (∀ i : Fin n, V i.castSucc) := by nlinarith
          calc _ ≤ Fintype.card (V (Fin.last n)) * ((n + 1) * Fintype.card (∀ i : Fin n, V i.castSucc)) :=
                Nat.mul_le_mul_left _ this
            _ = _ := by ring

/-- Real inequality `(k+1)/p ≤ p^{-1/2}` from `(k+1)^2 ≤ p`. -/
lemma frac_le_rpow (k p : ℕ) (hp : 0 < p) (h : (k + 1) ^ 2 ≤ p) :
    ((k : ℝ) + 1) / p ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : ((k : ℝ) + 1) ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast h
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp'.le
  have hspos : 0 < Real.sqrt p := Real.sqrt_pos.2 hp'
  rw [Real.rpow_neg hp'.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hp']
  calc _ ≤ Real.sqrt p := hs
    _ = (Real.sqrt p)⁻¹ * p := by field_simp; linarith [hsq]

theorem arank_ge_half_proof (a : ℕ) (ha : 2 ≤ a) (p : ℕ) [Fact p.Prime] (hp : (a - 1) ^ 2 ≤ p)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → ZMod p) (hT : IsFormOn p Finset.univ T)
    (hne : ∃ x, T x ≠ 0) : (1 : ℝ) / 2 ≤ arank p T := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 + 1 := ⟨a - 2, by omega⟩
  let M : MultilinearMap (RingHom.id (ZMod p)) G (ZMod p) :=
    MultilinearMap.mk' T (fun x i a b => hT.2 i (Finset.mem_univ _) x a b)
      (fun x i c a => by
        simpa [smul_eq_mul] using hT.map_update_smul (Finset.mem_univ i) x c a)
  have hMT : ∀ x, M x = T x := fun x => rfl
  set M' := M.curryRight with hM'
  have hM'0 : M' ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hne
    apply hx
    rw [← hMT]
    have := congrArg (fun F => F (Fin.init x) (x (Fin.last (k + 1)))) h
    simpa [hM'] using this
  have hcount := multilinear_zero_card (p := p) (k + 1) (fun i : Fin (k + 1) => G i.castSucc) M' hM'0
  have hfilter : (Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) =>
      Rank.lastForm T hT x' = 0) = Finset.univ.filter fun x' => M' x' = 0 := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> (ext y; have := congrArg (fun F => F y) h; simpa [Rank.lastForm_apply, hM', hMT] using this)
  have hdens := Rank.bias_eq_density T hT
  set c := (Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => M' x' = 0).card with hc
  set N := Fintype.card (∀ i : Fin (k + 1), G i.castSucc) with hN
  rw [hfilter] at hdens
  have hNpos : 0 < N := Fintype.card_pos
  have hc1 : 1 ≤ c := by
    apply Finset.card_pos.2
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact MultilinearMap.map_coord_zero M' (0 : Fin (k + 1)) rfl
  have hbias : (bias p T).re = (c : ℝ) / N := by
    rw [hdens]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    exact Complex.ofReal_re _
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hbpos : 0 < (c : ℝ) / N := by
    have : (0 : ℝ) < c := by exact_mod_cast hc1
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    positivity
  have hble : (c : ℝ) / N ≤ ((k : ℝ) + 1) / p := by
    have h1 : (p : ℝ) * c ≤ (k + 1 : ℕ) * N := by exact_mod_cast hcount
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hpr : (0 : ℝ) < p := by exact_mod_cast hpp
    rw [div_le_div_iff₀ hNr hpr]
    push_cast at h1
    linarith
  have hk : (k + 1) ^ 2 ≤ p := by simpa using hp
  have hfin := hble.trans (frac_le_rpow k p hpp hk)
  unfold arank
  rw [hbias]
  have : Real.logb p ((c : ℝ) / N) ≤ -(1 / 2 : ℝ) := by
    calc Real.logb p ((c : ℝ) / N) ≤ Real.logb p ((p : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Real.logb_le_logb_of_le hp' hbpos hfin
      _ = -(1 / 2) := Real.logb_rpow (by linarith) hp'.ne'
  linarith



end RestrictedKAP.PIT.ChenYe.Half
