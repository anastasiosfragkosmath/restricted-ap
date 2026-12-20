module

public import RestrictedKAP.PIT.GenCoreCleanMain

/-!
# `CoreStmt`: the loss estimate of the cleaning ([G, Proposition 7.3, (7)])

* `Good.low_rel` : an element of the strictly lower ideal of a good state has, for the old list,
  relative rank at most the number of active new forms.
* `Good.loss_at` : `L_A · #(lost at A) ≤ #new + ∑_{i ∈ A} codim(K_i ≤ U_i)` ([G, Lemma 3.3]).
* `Good.loss_le` : `z ≤ σ(𝒢) (#new + codim(K ≤ U))`.
* `Good.loss` : **[G, (7)]**: `z ≤ 2 σ(𝒢) (a N + c)` if `a σ(𝒢) ≤ 1/2`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

section Loss

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type}
  [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
  {Y : Bx p G} {N : ℕ} {Jn0 : Fin N → Finset ι} {gn0 : Fin N → (∀ i, G i) → ZMod p}

/-- An element of the strictly lower ideal of a good state at `A` is, on the box of the state,
an element of the strictly lower ideal of the old list plus at most `#new` partition products. -/
theorem Good.low_rel {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    {A : Finset ι} {α : (∀ i, G i) → ZMod p} (h : α ∈ st.Low J g A) :
    RelLE J g S A st.K α st.Sn.card := by
  classical
  obtain ⟨ψ, hψ, hα⟩ := h
  set F : Finset (κ ⊕ st.ν) :=
    (st.act.filter fun l => st.J J l ⊂ A).filter (fun l => st.J J l ⊆ A) with hF
  have hFm : ∀ l ∈ F, l ∈ st.act ∧ st.J J l ⊂ A ∧ IsFormOn p (A \ st.J J l) (ψ l) := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    exact ⟨h3, h4, hψ l h1 h2⟩
  have hsplit : ∀ x : ∀ i, G i, ∑ l ∈ F, st.g g l x * ψ l x =
      ∑ k ∈ F.toLeft, g k x * ψ (Sum.inl k) x + ∑ l ∈ F.toRight, st.gn l x * ψ (Sum.inr l) x := by
    intro x
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := F)]
    rw [Finset.sum_disjSum]
    rfl
  refine ⟨fun x => ∑ k ∈ F.toLeft, g k x * ψ (Sum.inl k) x,
    fun x => ∑ l ∈ F.toRight, st.gn l x * ψ (Sum.inr l) x, ?_, ?_, fun x hx => ?_⟩
  · refine idl_of_finset F.toLeft id (fun k => ψ (Sum.inl k)) (fun k hk => ?_) (fun x _ => rfl)
    obtain ⟨h1, h2, h3⟩ := hFm _ (Finset.mem_toLeft.1 hk)
    exact ⟨Finset.mem_filter.2 ⟨hst.SoS (Finset.inl_mem_disjSum.1 h1), h2⟩, h2.subset, h3⟩
  · refine prOn_of_fintype (σ := ↥F.toRight) A (fun q => st.Jn q.1) (fun q => st.gn q.1)
      (fun q => ψ (Sum.inr q.1)) (fun q => ?_)
      (fun x => (Finset.sum_coe_sort F.toRight
        (fun l => st.gn l x * ψ (Sum.inr l) x)).symm) ?_
    · obtain ⟨h1, h2, h3⟩ := hFm _ (Finset.mem_toRight.1 q.2)
      have h4 := hst.new q.1 (Finset.inr_mem_disjSum.1 h1)
      have h2' : st.Jn q.1 ⊂ A := h2
      refine ⟨h2'.subset, Finset.card_pos.1 (by omega), ?_, h4.2.1, h3⟩
      rw [Finset.sdiff_nonempty]
      exact h2'.2
    · rw [Fintype.card_coe]
      refine Finset.card_le_card fun l hl => ?_
      exact Finset.inr_mem_disjSum.1 (hFm _ (Finset.mem_toRight.1 hl)).1
  · rw [hα x hx]
    exact hsplit x

set_option maxHeartbeats 800000 in
/-- **The loss at one support** ([G, Lemma 3.3] applied to the lost labels). -/
theorem Good.loss_at {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) {U : Bx p G} {A : Finset ι} (hA : 2 ≤ A.card)
    {L : ℝ} (hL : 0 ≤ L) (hsl : Slope J g S A U L) :
    L * (((S \ st.So).filter fun k => J k = A).card : ℝ) ≤
      (st.Sn.card : ℝ) + ∑ i ∈ A, (cdim (U i) (st.K i) : ℝ) := by
  classical
  set lostA : Finset κ := (S \ st.So).filter fun k => J k = A with hlostA
  have hmem : ∀ k ∈ lostA, k ∈ S ∧ k ∉ st.So ∧ J k = A := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact ⟨(Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h1).2, h2⟩
  have hc3 : ∀ k, ∃ c : κ → ZMod p, k ∈ lostA →
      (fun x => g k x - ∑ l ∈ st.So.filter (fun l => J l = A), c l * g l x) ∈ st.Low J g A := by
    intro k
    by_cases hk : k ∈ lostA
    · obtain ⟨h1, h2, h3⟩ := hmem k hk
      obtain ⟨c, hc⟩ := hst.c3 k h1 h2
      rw [h3] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose cc hcc using hc3
  set T0 : Finset κ := st.So.filter (fun l => J l = A) with hT0
  set lam : κ → κ → ZMod p := fun k k' =>
    (if k' = k then 1 else 0) - (if k' ∈ T0 then cc k k' else 0) with hlam
  set T : Submodule (ZMod p) (κ → ZMod p) :=
    Submodule.span (ZMod p) (Set.range fun k : ↥lostA => lam k.1) with hT
  -- the labels of `T` are at `A`
  have hTA : ∀ c ∈ T, ∀ k, ¬ (k ∈ S ∧ J k = A) → c k = 0 := by
    intro c hc k hk
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨k0, rfl⟩ := hc
      simp only [hlam]
      rw [if_neg, if_neg, sub_zero]
      · intro h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        exact hk ⟨hst.SoS h1, h2⟩
      · rintro rfl
        exact hk ⟨(hmem _ k0.2).1, (hmem _ k0.2).2.2⟩
    | zero => rfl
    | add c c' _ _ h1 h2 => rw [Pi.add_apply, h1, h2, add_zero]
    | smul a c _ h1 => rw [Pi.smul_apply, h1, smul_zero]
  -- the forms of the labels of `T` are in the strictly lower ideal of the state
  have hTlow : ∀ c ∈ T, (fun x => ∑ k ∈ S, c k * g k x) ∈ st.Low J g A := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨k0, rfl⟩ := hc
      refine idl_congr (hcc k0.1 k0.2) fun x _ => ?_
      simp only [hlam, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos (hmem _ k0.2).1]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [Finset.mem_filter, hT0]
      exact ⟨fun h => h.2, fun h => ⟨hst.SoS h.1, h⟩⟩
    | zero => exact idl_congr idl_zero fun x _ => by simp
    | add c c' _ _ h1 h2 =>
      refine idl_congr (idl_add h1 h2) fun x _ => ?_
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    | smul a c _ h1 =>
      refine idl_congr (idl_smul a h1) fun x _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  -- the dimension of `T`
  have hli : LinearIndependent (ZMod p) (fun k : ↥lostA => lam k.1) := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ k0
    have h1 := congrFun hμ k0.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      at h1
    · have h2 : lam k0.1 k0.1 = 1 := by
        simp only [hlam]
        rw [if_true, if_neg, sub_zero]
        intro h
        exact (hmem _ k0.2).2.1 (Finset.mem_filter.1 h).1
      rwa [h2, mul_one] at h1
    · have h2 : lam k.1 k0.1 = 0 := by
        simp only [hlam]
        rw [if_neg, if_neg, sub_zero]
        · intro h
          exact (hmem _ k0.2).2.1 (Finset.mem_filter.1 h).1
        · intro h
          exact hne (Subtype.ext h).symm
      rw [h2, mul_zero]
  have hdim : finrank (ZMod p) T = lostA.card := by
    rw [hT, finrank_span_eq_card hli, Fintype.card_coe]
  have := lost hg hA hL hsl st.K T hTA st.Sn.card (fun c hc => hst.low_rel (hTlow c hc))
  rw [hdim] at this
  exact this

/-- **The loss of a cleaning**: `z ≤ σ(𝒢) (#new + codim(K ≤ U))`. -/
theorem Good.loss_le {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hsz : ∀ k ∈ S, 2 ≤ (J k).card) {U : Bx p G}
    {Lsl : Finset ι → ℝ} (hL : ∀ A, 0 < Lsl A)
    (hsl : ∀ A, 2 ≤ A.card → Slope J g S A U (Lsl A)) :
    ((S \ st.So).card : ℝ) ≤
      sig J S Lsl * ((st.Sn.card : ℝ) + ((∑ i, cdim (U i) (st.K i) : ℕ) : ℝ)) := by
  classical
  set X : ℝ := (st.Sn.card : ℝ) + ((∑ i, cdim (U i) (st.K i) : ℕ) : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : ∀ A ∈ (S \ st.So).image J,
      ((((S \ st.So).filter fun k => J k = A).card : ℕ) : ℝ) ≤ X * (1 / Lsl A) := by
    intro A hA
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hA
    have hk2 := hsz k (Finset.mem_sdiff.1 hk).1
    have h2 := hst.loss_at hg hk2 (hL (J k)).le (hsl (J k) hk2)
    have h3 : ∑ i ∈ J k, (cdim (U i) (st.K i) : ℝ) ≤ ((∑ i, cdim (U i) (st.K i) : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => Nat.cast_nonneg _
    rw [mul_one_div, le_div_iff₀ (hL (J k))]
    linarith
  have h2 : ((S \ st.So).card : ℝ) =
      ∑ A ∈ (S \ st.So).image J, ((((S \ st.So).filter fun k => J k = A).card : ℕ) : ℝ) := by
    rw [Finset.card_eq_sum_card_image J (S \ st.So)]
    push_cast
    rfl
  rw [h2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hX0
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
    fun A _ _ => div_nonneg zero_le_one (hL A).le
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hA
  exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem J (Finset.mem_sdiff.1 hk).1,
    hsz k (Finset.mem_sdiff.1 hk).1⟩

/-- **[G, (7)]**: the loss of a cleaning is `≤ 2 σ(𝒢) (a N + c)`, `a = b^M`, `c = codim(Y ≤ U)`,
if `a σ(𝒢) ≤ 1/2`. -/
theorem Good.loss {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    (hb1 : 1 ≤ b) (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hsz : ∀ k ∈ S, 2 ≤ (J k).card)
    {U : Bx p G} {Lsl : Finset ι → ℝ} (hL : ∀ A, 0 < Lsl A)
    (hsl : ∀ A, 2 ≤ A.card → Slope J g S A U (Lsl A))
    (ha : b ^ M * sig J S Lsl ≤ 1 / 2) :
    ((S \ st.So).card : ℝ) ≤
      2 * sig J S Lsl * (b ^ M * N + ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ)) := by
  have h1 := hst.loss_le hg hsz hL hsl
  have h2 := hst.size hb1
  have hσ : 0 ≤ sig J S Lsl := sig_nonneg J S fun A => (hL A).le
  have h3 : ((∑ i, cdim (U i) (st.K i) : ℕ) : ℝ) ≤ ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) +
      ((∑ i, cdim (Y i) (st.K i) : ℕ) : ℝ) := by
    have : ∑ i, cdim (U i) (st.K i) ≤ ∑ i, cdim (U i) (Y i) + ∑ i, cdim (Y i) (st.K i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 := cdim_chain (U i) (Y i) (st.K i)
      rwa [inf_eq_left.2 (hst.KY i)] at h4
    exact_mod_cast this
  set z : ℝ := ((S \ st.So).card : ℝ) with hz
  set σ : ℝ := sig J S Lsl with hσdef
  set c : ℝ := ((∑ i, cdim (U i) (Y i) : ℕ) : ℝ) with hc
  have h5 : z ≤ σ * (b ^ M * (N + z) + c) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hσ)
  have hz0 : 0 ≤ z := Nat.cast_nonneg _
  have h6 : σ * (b ^ M * z) ≤ 1 / 2 * z := by
    have := mul_le_mul_of_nonneg_right ha hz0
    linarith
  nlinarith

end Loss

end RestrictedKAP.PIT.Gen14
