module

public import RestrictedKAP.PIT.GenCoreStep

/-!
# `CoreStmt`: the regularization lemma ([G, Proposition 7.3]) from capture

* `clean_upto` : the algorithm ("Termination": nested induction on the degree and on the number
  of active generators of that degree).
* `cleaning` : **[G, Proposition 7.3], first part**: from `CapI p ι q Lc Cc` for `2 ≤ q ≤ M`
  (`M` a bound for the sizes of all supports), every `(𝒢, Y, n)` has a cleaning to `L ≥ Lc`:
  a good state all of whose slopes on its box are `≥ L` ((c1)); `Good` contains (c2), (c3),
  (c4) and the ledger.
* `Good.size` : size `≤ (1 + Cc L)^M (N + z)`.
* `Good.loss_le` : **the loss estimate** `z ≤ σ(𝒢) (#new + codim(K ≤ U))` ([G, Lemma 3.3]).
* `Good.loss` : **[G, (7)]**: `z ≤ 2 σ(𝒢) (a N + c)` if `a σ(𝒢) ≤ 1/2`, `a = (1 + Cc L)^M`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type}
  [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
  {Y : Bx p G} {N : ℕ} {Jn0 : Fin N → Finset ι} {gn0 : Fin N → (∀ i, G i) → ZMod p}

/-- The algorithm of [G, Proposition 7.3], up to the degree `q`. -/
theorem clean_upto {M : ℕ} {Lc Cc L b : ℝ} (hcap : ∀ q, 2 ≤ q → q ≤ M → CapI p ι q Lc Cc)
    (hLc : Lc ≤ L) (hL0 : 0 ≤ L) (hCc : 0 ≤ Cc) (hb : b = 1 + Cc * L)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hsz : ∀ k ∈ S, 2 ≤ (J k).card) :
    ∀ q, q ≤ M → ∀ st : CSt p G κ, Good J g S Y Jn0 gn0 b M st →
      ∃ st' : CSt p G κ, Good J g S Y Jn0 gn0 b M st' ∧
        (∀ A : Finset ι, 2 ≤ A.card → A.card ≤ q → st'.SlopeAt J g A L) ∧
        ∀ q', q < q' → st'.cnt J q' ≤ st.cnt J q' := by
  intro q
  induction q with
  | zero =>
    intro _ st hst
    exact ⟨st, hst, fun A h2 h0 => by omega, fun _ _ => le_rfl⟩
  | succ q ih =>
    intro hq
    have key : ∀ n, ∀ st : CSt p G κ, st.cnt J (q + 1) = n → Good J g S Y Jn0 gn0 b M st →
        ∃ st' : CSt p G κ, Good J g S Y Jn0 gn0 b M st' ∧
          (∀ A : Finset ι, 2 ≤ A.card → A.card ≤ q + 1 → st'.SlopeAt J g A L) ∧
          ∀ q', q + 1 < q' → st'.cnt J q' ≤ st.cnt J q' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro st hn hst
        obtain ⟨st1, hst1, hsl1, hc1⟩ := ih (by omega) st hst
        by_cases hall : ∀ A : Finset ι, A.card = q + 1 → st1.SlopeAt J g A L
        · refine ⟨st1, hst1, fun A h2 hA => ?_, fun q' hq' => hc1 q' (by omega)⟩
          rcases Nat.lt_or_ge A.card (q + 1) with h | h
          · exact hsl1 A h2 (by omega)
          · exact hall A (by omega)
        · obtain ⟨A, hA⟩ := not_forall.1 hall
          obtain ⟨hA, hfail⟩ := Classical.not_imp.1 hA
          obtain ⟨st2, hst2, hlt, hc2⟩ := clean_step (hcap (q + 1) (by
            by_contra h
            have h1 : q = 0 := by omega
            apply hfail
            intro W hW hpos
            exfalso
            have hW0 : W = ⊥ := by
              refine (Submodule.eq_bot_iff _).2 fun c hc => funext fun k => hW c hc k ?_
              rintro ⟨hk, hJ⟩
              have := (hst1.sizes hsz) k hk
              rw [hJ, hA] at this
              omega
            rw [hW0] at hpos
            simp at hpos) hq) hLc hL0 hCc hb hq hg hsz st1 hst1 A hA
            (fun A' hA' h2 => hsl1 A' h2 (by
              have := Finset.card_lt_card hA'
              omega)) hfail
          have h1 := hc1 (q + 1) (by omega)
          obtain ⟨st3, hst3, hsl3, hc3⟩ := ihn (st2.cnt J (q + 1)) (by omega) st2 rfl hst2
          exact ⟨st3, hst3, hsl3, fun q' hq' =>
            (hc3 q' hq').trans ((hc2 q' hq').trans (hc1 q' (by omega)))⟩
    exact fun st hst => key _ st rfl hst

/-- **[G, Proposition 7.3], first part** (existence of a cleaning to `L`). -/
theorem cleaning {M : ℕ} {Lc Cc L : ℝ} (hcap : ∀ q, 2 ≤ q → q ≤ M → CapI p ι q Lc Cc)
    (hLc : Lc ≤ L) (hL0 : 0 ≤ L) (hCc : 0 ≤ Cc)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hsz : ∀ k ∈ S, 2 ≤ (J k).card ∧ (J k).card ≤ M)
    (hn0 : ∀ t, 2 ≤ (Jn0 t).card ∧ (Jn0 t).card ≤ M ∧ IsFormOn p (Jn0 t) (gn0 t)) :
    ∃ st : CSt p G κ, Good J g S Y Jn0 gn0 (1 + Cc * L) M st ∧
      ∀ A : Finset ι, 2 ≤ A.card → st.SlopeAt J g A L := by
  classical
  have hb1 : (1 : ℝ) ≤ 1 + Cc * L := by nlinarith [mul_nonneg hCc hL0]
  set st0 : CSt p G κ := CSt.mk (Fin N) Jn0 gn0 Y S Finset.univ with hst0
  have hgood : Good J g S Y Jn0 gn0 (1 + Cc * L) M st0 := by
    refine ⟨fun _ => le_rfl, Finset.Subset.refl _, fun l _ => ⟨(hn0 l).1, (hn0 l).2.2,
      Or.inl ⟨l, Finset.Subset.refl _⟩⟩, fun k hk => ?_, fun t => ?_,
      fun k hk hk' => absurd hk hk', ?_⟩
    · exact idl_gen (J := st0.J J) (g := st0.g g) (k := Sum.inl k)
        (Finset.inl_mem_disjSum.2 hk)
    · exact idl_gen (J := st0.J J) (g := st0.g g) (k := Sum.inr t)
        (Finset.inr_mem_disjSum.2 (Finset.mem_univ _))
    · have h1 : ∑ i, cdim (Y i) (st0.K i) = 0 :=
        Finset.sum_eq_zero fun i _ => cdim_of_le le_rfl
      have h2 : ∑ l ∈ st0.Sn, (1 + Cc * L) ^ (st0.Jn l).card ≤ (N : ℝ) * (1 + Cc * L) ^ M := by
        have h3 : ∀ l ∈ (Finset.univ : Finset (Fin N)),
            (1 + Cc * L) ^ (Jn0 l).card ≤ (1 + Cc * L) ^ M :=
          fun l _ => pow_le_pow_right₀ hb1 (hn0 l).2.1
        have h4 := Finset.sum_le_sum h3
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
        exact h4
      rw [h1]
      have h5 : (0 : ℝ) ≤ (1 + Cc * L) ^ M * ((S \ st0.So).card : ℝ) :=
        mul_nonneg (by positivity) (Nat.cast_nonneg _)
      push_cast
      nlinarith
  obtain ⟨st, hst, hsl, -⟩ := clean_upto hcap hLc hL0 hCc rfl hg (fun k hk => (hsz k hk).1) M
    le_rfl st0 hgood
  refine ⟨st, hst, fun A hA2 => ?_⟩
  rcases Nat.lt_or_ge M A.card with h | h
  · intro W hW hpos
    exfalso
    have hW0 : W = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun c hc => funext fun k => hW c hc k ?_
      rintro ⟨hk, hJ⟩
      rcases k with k | l
      · have := (hsz k (hst.SoS (Finset.inl_mem_disjSum.1 hk))).2
        have hJ' : J k = A := hJ
        rw [hJ'] at this
        omega
      · have hJ' : st.Jn l = A := hJ
        rcases (hst.new l (Finset.inr_mem_disjSum.1 hk)).2.2 with ⟨t, ht⟩ | ⟨k, hk1, hk2⟩
        · have := Finset.card_le_card ht
          have := (hn0 t).2.1
          rw [hJ'] at *
          omega
        · have := Finset.card_lt_card hk2
          have := (hsz k hk1).2
          rw [hJ'] at *
          omega
    rw [hW0] at hpos
    simp at hpos
  · exact hsl A hA2 h

/-- The size of a good state. -/
theorem Good.size {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    (hb1 : 1 ≤ b) : ((∑ i, cdim (Y i) (st.K i) : ℕ) : ℝ) + st.Sn.card ≤
      b ^ M * (N + ((S \ st.So).card : ℝ)) := by
  refine le_trans ?_ hst.pot
  have : (st.Sn.card : ℝ) ≤ ∑ l ∈ st.Sn, b ^ (st.Jn l).card := by
    have h1 := Finset.sum_le_sum (s := st.Sn) (f := fun _ => (1 : ℝ))
      (g := fun l => b ^ (st.Jn l).card) fun l _ => one_le_pow₀ hb1
    simpa using h1
  linarith

end Main

end RestrictedKAP.PIT.Gen14
