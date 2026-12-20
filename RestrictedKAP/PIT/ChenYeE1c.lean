module

public import RestrictedKAP.PIT.ChenYeE1b
public import RestrictedKAP.PIT.ChenYeHalf
public import RestrictedAPInverse.Rank.WeakConv

/-!
# Chen-Ye over an arbitrary finite field `E`: `ar ≥ 1/2` (part c)

`E`-version of `ChenYeHalf` (Schwartz-Zippel for nonzero multilinear maps over `E`).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small Finset
open scoped BigOperators Classical

universe u

/-- A nonzero linear map kills at most a `1/p` fraction. -/
lemma linear_kernel_cardE {E : Type*} [Field E] [Fintype E] {V W : Type*} [AddCommGroup V] [Module (E) V]
    [Fintype V] [AddCommGroup W] [Module (E) W] (f : V →ₗ[E] W) (hf : f ≠ 0) :
    Fintype.card E * (Finset.univ.filter fun x => f x = 0).card ≤ Fintype.card V := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have inj : Function.Injective
      (fun q : E × {x // f x = 0} => q.1 • v + q.2.1) := by
    intro q q' h
    simp only at h
    have h1 : q.1 • f v = q'.1 • f v := by
      have := congrArg f h
      simpa [q.2.2, q'.2.2] using this
    have hc : q.1 = q'.1 := smul_left_injective E hv h1
    have h2 : q.2.1 = q'.2.1 := by
      rw [hc] at h
      exact add_left_cancel h
    exact Prod.ext hc (Subtype.ext h2)
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_subtype] at this
  exact this

/-- Schwartz-Zippel for nonzero multilinear maps. -/
theorem multilinear_zero_cardE {E : Type*} [Field E] [Fintype E] :
    ∀ (n : ℕ) {W : Type u} [AddCommGroup W] [Module (E) W] (V : Fin n → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (E) (V i)]
      [∀ i, Fintype (V i)] (M : MultilinearMap (RingHom.id (E)) V W), M ≠ 0 →
      Fintype.card E * (Finset.univ.filter fun x => M x = 0).card ≤ n * Fintype.card (∀ i, V i) := by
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
    have ih' := ih (W := V (Fin.last n) →ₗ[E] W) (fun i => V i.castSucc) M' hM'0
    have pt : ∀ x' : (∀ i : Fin n, V i.castSucc),
        Fintype.card E * (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0).card ≤
          Fintype.card (V (Fin.last n)) * (if M' x' = 0 then Fintype.card E else 1) := by
      intro x'
      by_cases h : M' x' = 0
      · have h1 : (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0) = Finset.univ := by
          ext y; simp [h]
        rw [h1]; simp [h, mul_comm]
      · simp only [h, ite_false, mul_one]
        exact linear_kernel_cardE (M' x') h
    rw [key, Finset.mul_sum]
    calc ∑ x', Fintype.card E * (Finset.univ.filter fun y : V (Fin.last n) => M' x' y = 0).card
        ≤ ∑ x' : (∀ i : Fin n, V i.castSucc),
            Fintype.card (V (Fin.last n)) * (if M' x' = 0 then Fintype.card E else 1) :=
          Finset.sum_le_sum fun x' _ => pt x'
      _ = Fintype.card (V (Fin.last n)) *
            ∑ x' : (∀ i : Fin n, V i.castSucc), (if M' x' = 0 then Fintype.card E else 1) := by
          rw [Finset.mul_sum]
      _ ≤ Fintype.card (V (Fin.last n)) *
            (Fintype.card E * (Finset.univ.filter fun x => M' x = 0).card +
              Fintype.card (∀ i : Fin n, V i.castSucc)) := by
          apply Nat.mul_le_mul_left
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
            mul_comm _ (Fintype.card E)]
          simp only [mul_one]
          have := Finset.card_filter_le (Finset.univ : Finset (∀ i : Fin n, V i.castSucc))
            (fun x => ¬ M' x = 0)
          have h2 : (Finset.univ.filter fun x => ¬ M' x = 0).card ≤
              Fintype.card (∀ i : Fin n, V i.castSucc) := by
            simpa using this
          omega
      _ ≤ _ := by
          rw [hcard]
          have : Fintype.card E * (Finset.univ.filter fun x => M' x = 0).card +
              Fintype.card (∀ i : Fin n, V i.castSucc) ≤
              (n + 1) * Fintype.card (∀ i : Fin n, V i.castSucc) := by nlinarith
          calc _ ≤ Fintype.card (V (Fin.last n)) * ((n + 1) * Fintype.card (∀ i : Fin n, V i.castSucc)) :=
                Nat.mul_le_mul_left _ this
            _ = _ := by ring


section Density

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {k : ℕ} {G : Fin (k + 1 + 1) → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
  [∀ i, Fintype (G i)]

/-- The bias is the density of the points whose last slice vanishes. -/
theorem biasE_eq_density (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T) :
    biasE p E T =
      ((Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) =>
        ∀ y : G (Fin.last (k + 1)), T (Fin.snoc x' y) = 0).card : ℂ) /
      (Fintype.card (∀ i : Fin (k + 1), G i.castSucc) : ℂ) := by
  have h1 : biasE p E T = 𝔼 x' : (∀ i : Fin (k + 1), G i.castSucc), 𝔼 y : G (Fin.last (k + 1)),
      psiE p E (T (Fin.snoc x' y)) := by
    unfold biasE
    rw [← Fintype.expect_equiv (Fin.snocEquiv G) (fun z => psiE p E (T (Fin.snoc z.2 z.1))) _
      (fun z => rfl)]
    rw [RestrictedAPInverse.Rank.expect_prod_univ_gen, Finset.expect_comm]
  have h2 : ∀ x' : (∀ i : Fin (k + 1), G i.castSucc),
      𝔼 y : G (Fin.last (k + 1)), psiE p E (T (Fin.snoc x' y)) =
      if (∀ y : G (Fin.last (k + 1)), T (Fin.snoc x' y) = 0) then 1 else 0 := by
    intro x'
    have := expect_psiE_slice (p := p) hT (Finset.mem_univ (Fin.last (k + 1)))
      (Fin.snoc (α := G) x' 0)
    simpa only [Fin.update_snoc_last] using this
  rw [h1]
  simp only [h2]
  rw [Finset.expect_eq_sum_div_card]
  simp [Finset.sum_boole]

end Density

theorem arank_ge_halfE (a : ℕ) (ha : 2 ≤ a) {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Fintype E] [Algebra (ZMod p) E] (hq : (a - 1) ^ 2 ≤ Fintype.card E)
    (G : Fin a → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]
    [∀ i, Fintype (G i)] (T : (∀ i, G i) → E) (hT : IsFormOnE E Finset.univ T)
    (hne : ∃ x, T x ≠ 0) : (1 : ℝ) / 2 ≤ arankE p E T := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 + 1 := ⟨a - 2, by omega⟩
  let M : MultilinearMap (RingHom.id E) G E :=
    MultilinearMap.mk' T (fun x i a b => hT.2.1 i (Finset.mem_univ _) x a b)
      (fun x i c a => by
        simpa [smul_eq_mul] using hT.2.2 i (Finset.mem_univ i) x c a)
  have hMT : ∀ x, M x = T x := fun x => rfl
  set M' := M.curryRight with hM'
  have hM'0 : M' ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hne
    apply hx
    rw [← hMT]
    have := congrArg (fun F => F (Fin.init x) (x (Fin.last (k + 1)))) h
    simpa [hM'] using this
  have hcount := multilinear_zero_cardE (k + 1) (fun i : Fin (k + 1) => G i.castSucc) M' hM'0
  have hfilter : (Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) =>
      ∀ y : G (Fin.last (k + 1)), T (Fin.snoc x' y) = 0) =
      Finset.univ.filter fun x' => M' x' = 0 := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      ext y
      simpa [hM', hMT] using h y
    · intro h y
      have := congrArg (fun F => F y) h
      simpa [hM', hMT] using this
  have hdens := biasE_eq_density (p := p) T hT
  set c := (Finset.univ.filter fun x' : (∀ i : Fin (k + 1), G i.castSucc) => M' x' = 0).card
    with hc
  set N := Fintype.card (∀ i : Fin (k + 1), G i.castSucc) with hN
  rw [hfilter] at hdens
  have hNpos : 0 < N := Fintype.card_pos
  have hc1 : 1 ≤ c := by
    apply Finset.card_pos.2
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact MultilinearMap.map_coord_zero M' (0 : Fin (k + 1)) rfl
  have hbias : (biasE p E T).re = (c : ℝ) / N := by
    rw [hdens]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    exact Complex.ofReal_re _
  have hpp : 0 < Fintype.card E := Fintype.card_pos
  have hp' : (1 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.one_lt_card
  have hbpos : 0 < (c : ℝ) / N := by
    have : (0 : ℝ) < c := by exact_mod_cast hc1
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    positivity
  have hble : (c : ℝ) / N ≤ ((k : ℝ) + 1) / Fintype.card E := by
    have h1 : (Fintype.card E : ℝ) * c ≤ (k + 1 : ℕ) * N := by exact_mod_cast hcount
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hpr : (0 : ℝ) < Fintype.card E := by exact_mod_cast hpp
    rw [div_le_div_iff₀ hNr hpr]
    push_cast at h1
    linarith
  have hk : (k + 1) ^ 2 ≤ Fintype.card E := by simpa using hq
  have hfin := hble.trans (RestrictedKAP.PIT.ChenYe.Half.frac_le_rpow k _ hpp hk)
  unfold arankE
  rw [hbias]
  have : Real.logb (Fintype.card E) ((c : ℝ) / N) ≤ -(1 / 2 : ℝ) := by
    calc Real.logb (Fintype.card E) ((c : ℝ) / N)
        ≤ Real.logb (Fintype.card E) ((Fintype.card E : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Real.logb_le_logb_of_le hp' hbpos hfin
      _ = -(1 / 2) := Real.logb_rpow (by linarith) hp'.ne'
  linarith

end RestrictedKAP.PIT.ChenYe.E
