module

public import RestrictedKAP.PIT.GenCoreClean

/-!
# `CoreStmt`: one step of the cleaning algorithm ([G, Proposition 7.3], "Algorithm")

`clean_step` : a good state in which the slope `≥ L` holds at all `A' ⊊ A` and fails at `A`
(`|A| = q`) is followed, by `Cap_q` (`CapI`), by a good state with fewer active generators of
degree `q` and no more active generators of each degree `> q`.  The invariants (I1), (c2), (c3),
(c4) and the ledger (as a potential) are those of the proof of [G, Proposition 7.3].

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen14
open Module RestrictedKAP.PIT RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_chain cdim_of_le)

theorem sum_sdiff_ite {α M : Type} [DecidableEq α] [AddCommMonoid M] (s R : Finset α)
    (F : α → M) : ∑ a ∈ s \ R, F a = ∑ a ∈ s, if a ∈ R then 0 else F a := by
  have h1 : ∑ a ∈ s \ R, F a = ∑ a ∈ s \ R, if a ∈ R then 0 else F a :=
    Finset.sum_congr rfl fun a ha => by rw [if_neg (Finset.mem_sdiff.1 ha).2]
  rw [h1]
  refine Finset.sum_subset Finset.sdiff_subset fun a ha hna => ?_
  rw [if_pos]
  by_contra h
  exact hna (Finset.mem_sdiff.2 ⟨ha, h⟩)

section Step

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {κ : Type}
  [Fintype κ] [DecidableEq κ] {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ}
  {Y : Bx p G} {N : ℕ} {Jn0 : Fin N → Finset ι} {gn0 : Fin N → (∀ i, G i) → ZMod p}

/-- Forms of the active generators of a good state. -/
theorem Good.forms {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) :
    ∀ l ∈ st.act, IsFormOn p (st.J J l) (st.g g l) := by
  rintro (k | l) hl
  · exact hg k (hst.SoS (Finset.inl_mem_disjSum.1 hl))
  · exact (hst.new l (Finset.inr_mem_disjSum.1 hl)).2.1

theorem Good.sizes {b : ℝ} {M : ℕ} {st : CSt p G κ} (hst : Good J g S Y Jn0 gn0 b M st)
    (hsz : ∀ k ∈ S, 2 ≤ (J k).card) : ∀ l ∈ st.act, 2 ≤ (st.J J l).card := by
  rintro (k | l) hl
  · exact hsz k (hst.SoS (Finset.inl_mem_disjSum.1 hl))
  · exact (hst.new l (Finset.inr_mem_disjSum.1 hl)).1

set_option maxHeartbeats 1600000 in
/-- **One step of the cleaning.** -/
theorem clean_step {q M : ℕ} {Lc Cc L b : ℝ} (hcap : CapI p ι q Lc Cc) (hLc : Lc ≤ L)
    (hL0 : 0 ≤ L) (hCc : 0 ≤ Cc) (hb : b = 1 + Cc * L) (hqM : q ≤ M)
    (hg : ∀ k ∈ S, IsFormOn p (J k) (g k)) (hsz : ∀ k ∈ S, 2 ≤ (J k).card)
    (st : CSt p G κ) (hst : Good J g S Y Jn0 gn0 b M st) (A : Finset ι) (hA : A.card = q)
    (hlow : ∀ A', A' ⊂ A → 2 ≤ A'.card → st.SlopeAt J g A' L)
    (hfail : ¬ st.SlopeAt J g A L) :
    ∃ st' : CSt p G κ, Good J g S Y Jn0 gn0 b M st' ∧ st'.cnt J q < st.cnt J q ∧
      ∀ q', q < q' → st'.cnt J q' ≤ st.cnt J q' := by
  classical
  have hκ0 : 0 ≤ Cc * L := mul_nonneg hCc hL0
  have hb1 : 1 ≤ b := by rw [hb]; linarith
  have hgst := hst.forms hg
  have hszst := hst.sizes hsz
  -- the failure of the slope
  have hex : ∃ W : Submodule (ZMod p) (κ ⊕ st.ν → ZMod p),
      (∀ c ∈ W, ∀ k, ¬ (k ∈ st.act ∧ st.J J k = A) → c k = 0) ∧ 0 < finrank (ZMod p) W ∧
      ∀ c ∈ W, ∃ r : ℕ, RelLE (st.J J) (st.g g) st.act A st.K
        (fun x => ∑ k ∈ st.act, c k * st.g g k x) r ∧ (r : ℝ) ≤ L * (finrank (ZMod p) W : ℝ) := by
    by_contra hcon
    apply hfail
    intro W hW hpos
    by_contra hc2
    apply hcon
    refine ⟨W, hW, hpos, fun c hc => ?_⟩
    by_contra hc3
    exact hc2 ⟨c, hc, fun r hr => by
      by_contra hlt
      exact hc3 ⟨r, hr, not_lt.1 hlt⟩⟩
  obtain ⟨W, hW, hpos, hWr⟩ := hex
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = finrank (ZMod p) W := ⟨_, rfl⟩
  rw [← ht] at hpos hWr
  set r0 := ⌊L * (t : ℝ)⌋₊ with hr0
  have hr0le : (r0 : ℝ) ≤ L * t := Nat.floor_le (mul_nonneg hL0 (Nat.cast_nonneg _))
  have hrel : ∀ c ∈ W, RelLE (st.J J) (st.g g) st.act A st.K
      (fun x => ∑ k ∈ st.act, c k * st.g g k x) r0 := fun c hc => by
    obtain ⟨r, h1, h2⟩ := hWr c hc
    exact h1.mono (Finset.Subset.refl _) (fun _ => le_rfl) (Nat.le_floor h2)
  obtain ⟨bW⟩ : Nonempty (Basis (Fin t) (ZMod p) W) := ⟨ht ▸ Module.finBasis (ZMod p) W⟩
  set f : Fin t → (∀ i, G i) → ZMod p := fun s x =>
    ∑ k ∈ st.act, (bW s : κ ⊕ st.ν → ZMod p) k * st.g g k x with hf
  have hff : ∀ s, IsFormOn p A (f s) := fun s => fo_label hgst (hW _ (bW s).2)
  have hcomb : ∀ (c : Fin t → ZMod p) (x : ∀ i, G i), ∑ s, c s * f s x =
      ∑ k ∈ st.act, (∑ s, c s • (bW s : κ ⊕ st.ν → ZMod p)) k * st.g g k x := by
    intro c x
    simp only [hf, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
  have hrelf : ∀ c : Fin t → ZMod p, RelLE (st.J J) (st.g g) st.act A st.K
      (fun x => ∑ s, c s * f s x) r0 := fun c =>
    (hrel _ (W.sum_mem fun s _ => W.smul_mem _ (bW s).2)).congr fun x _ => hcomb c x
  obtain ⟨K', m, Jm, gm, hK'K, hK'out, hm, hcost, hcapt⟩ := hcap G (κ ⊕ st.ν) (st.J J)
    (st.g g) st.act st.K A hA hgst hszst (fun A' h1 h2 => (hlow A' h1 h2).anti hLc) t f r0
    hff hrelf
  -- pivots
  obtain ⟨R, hRcard, hRdual⟩ := exists_pivots (fun l : κ ⊕ st.ν => l.isRight = true) W
  rw [← ht] at hRcard
  choose! τ hτW hτδ hτP using hRdual
  have hRact : ∀ l ∈ R, l ∈ st.act ∧ st.J J l = A := by
    intro l hl
    by_contra hcon
    have h1 := hW _ (hτW l hl) l hcon
    rw [hτδ l hl l hl, if_pos rfl] at h1
    exact one_ne_zero h1
  have hRsub : R ⊆ st.act := fun a ha => (hRact a ha).1
  have hRne : R.Nonempty := Finset.card_pos.1 (by omega)
  have hq2 : 2 ≤ q := by
    obtain ⟨l, hl⟩ := hRne
    have := hszst l (hRact l hl).1
    rw [(hRact l hl).2, hA] at this
    exact this
  -- the new state
  set st' : CSt p G κ := CSt.mk (st.ν ⊕ Fin m) (Sum.elim st.Jn Jm) (Sum.elim st.gn gm) K'
    (st.So \ R.toLeft) ((st.Sn \ R.toRight).disjSum Finset.univ) with hst'
  set e0 : κ ⊕ st.ν → κ ⊕ st'.ν := Sum.map id Sum.inl with he0
  have hJe0 : ∀ l, st'.J J (e0 l) = st.J J l := by rintro (k | l) <;> rfl
  have hge0 : ∀ l, st'.g g (e0 l) = st.g g l := by rintro (k | l) <;> rfl
  have hacte0 : ∀ l ∈ st.act, l ∉ R → e0 l ∈ st'.act := by
    rintro (k | l) hl hR
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_sdiff.2 ⟨Finset.inl_mem_disjSum.1 hl,
        fun h => hR (Finset.mem_toLeft.1 h)⟩)
    · exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 (Finset.mem_sdiff.2
        ⟨Finset.inr_mem_disjSum.1 hl, fun h => hR (Finset.mem_toRight.1 h)⟩))
  -- the labels of `W` are in the strictly lower ideal of the new state at `A`
  have hF1 : ∀ c ∈ W, (fun x => ∑ k ∈ st.act, c k * st.g g k x) ∈ st'.Low J g A := by
    intro c hc
    have hc' : (∑ s, (bW.repr ⟨c, hc⟩ s) • (bW s : κ ⊕ st.ν → ZMod p)) = c := by
      have h2 : ((∑ s, (bW.repr ⟨c, hc⟩ s) • bW s : W) : κ ⊕ st.ν → ZMod p) = c :=
        congrArg Subtype.val (bW.sum_repr ⟨c, hc⟩)
      refine Eq.trans ?_ h2
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun s _ => rfl
    have h1 : (fun x => ∑ s, bW.repr ⟨c, hc⟩ s * f s x) ∈ st'.Low J g A := by
      refine idl_sum Finset.univ (fun s x => bW.repr ⟨c, hc⟩ s * f s x) fun s _ =>
        idl_smul _ ?_
      refine idl_reindex (Equiv.sumAssoc κ st.ν (Fin m)) (fun x hx hxA => ?_)
        (fun _ => le_rfl) (hcapt s)
      rcases x with l0 | s'
      · have hl0 := Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hx)
        have hl0R : l0 ∉ R := fun h => (ne_of_lt hl0.2) (hRact l0 h).2
        have he : Equiv.sumAssoc κ st.ν (Fin m) (Sum.inl l0) = e0 l0 := by
          rcases l0 with k | l <;> rfl
        rw [he]
        refine ⟨Finset.mem_filter.2 ⟨hacte0 l0 hl0.1 hl0R, ?_⟩, hJe0 l0, hge0 l0⟩
        rw [hJe0]
        exact hl0.2
      · exact ⟨Finset.mem_filter.2 ⟨Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2
          (Finset.mem_univ _)), (hm s').1⟩, rfl, rfl⟩
    refine idl_congr h1 fun x _ => ?_
    rw [hcomb, hc']
  -- the pivot identity
  have hpiv : ∀ l ∈ R, ∀ x : ∀ i, G i, ∑ k ∈ st.act, τ l k * st.g g k x =
      st.g g l x + ∑ k ∈ st.act \ R, τ l k * st.g g k x := by
    intro l hl x
    rw [← Finset.sum_sdiff hRsub, add_comm]
    congr 1
    rw [Finset.sum_eq_single l (fun a ha hne => by rw [hτδ l hl a ha, if_neg hne, zero_mul])
      (fun h => absurd hl h), hτδ l hl l hl, if_pos rfl, one_mul]
  -- the generators of the old state in the ideals of the new state
  have hsurv : ∀ l ∈ st.act, l ∉ R →
      st.g g l ∈ Idl (st'.J J) (st'.g g) st'.act (st.J J l) K' := by
    intro l hl hR
    have h1 := idl_gen (J := st'.J J) (g := st'.g g) (Y := K') (hacte0 l hl hR)
    rwa [hJe0, hge0] at h1
  have hremoved : ∀ l ∈ R, st.g g l ∈ Idl (st'.J J) (st'.g g) st'.act A K' := by
    intro l hl
    have h1 : (fun x => ∑ k ∈ st.act, τ l k * st.g g k x) ∈
        Idl (st'.J J) (st'.g g) st'.act A K' :=
      idl_mono (fun k hk _ => (Finset.mem_filter.1 hk).1) (fun _ => le_rfl)
        (hF1 _ (hτW l hl))
    have h2 : (fun x => ∑ k ∈ st.act \ R, τ l k * st.g g k x) ∈
        Idl (st'.J J) (st'.g g) st'.act A K' := by
      refine idl_sum _ (fun k x => τ l k * st.g g k x) fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.1 hk
      by_cases hkA : st.J J k = A
      · exact idl_smul _ (hkA ▸ hsurv k hk1 hk2)
      · refine idl_congr idl_zero fun x _ => ?_
        rw [hW _ (hτW l hl) k (fun h => hkA h.2), zero_mul]
    exact idl_congr (idl_sub h1 h2) fun x _ => by rw [hpiv l hl x]; ring
  have hgenall : ∀ l ∈ st.act, st.g g l ∈ Idl (st'.J J) (st'.g g) st'.act (st.J J l) K' := by
    intro l hl
    by_cases hR : l ∈ R
    · rw [(hRact l hR).2]
      exact hremoved l hR
    · exact hsurv l hl hR
  have hG1 : ∀ (B : Finset ι) (α : (∀ i, G i) → ZMod p),
      α ∈ Idl (st.J J) (st.g g) st.act B st.K → α ∈ Idl (st'.J J) (st'.g g) st'.act B K' :=
    fun B α h => idl_of_gens (fun l hl _ => hgenall l hl) hK'K h
  have hG2 : ∀ (B : Finset ι) (α : (∀ i, G i) → ZMod p), α ∈ st.Low J g B →
      α ∈ st'.Low J g B := by
    intro B α h
    refine idl_of_gens (fun l hl _ => ?_) hK'K h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    exact idl_mono (fun k' hk' hk'J => Finset.mem_filter.2 ⟨hk', lt_of_le_of_lt hk'J h2⟩)
      (fun _ => le_rfl) (hgenall l h1)
  -- an old pivot is, modulo the new lower ideal, a combination of surviving old generators
  have hpivold : ∀ k, Sum.inl k ∈ R →
      g k ∈ Mid g (st'.So.filter fun l => J l = A) (st'.Low J g A) := by
    intro k hk
    have hτr : ∀ l, τ (Sum.inl k) (Sum.inr l) = 0 := fun l =>
      hτP (Sum.inl k) hk (by simp) (Sum.inr l) (by simp)
    refine ⟨fun l => - τ (Sum.inl k) (Sum.inl l), ?_⟩
    refine idl_congr (hF1 _ (hτW _ hk)) fun x _ => ?_
    rw [hpiv _ hk x, sum_sdiff_ite]
    have e1 : ∑ a ∈ st.act, (if a ∈ R then 0 else τ (Sum.inl k) a * st.g g a x) =
        ∑ l ∈ st.So, if Sum.inl l ∈ R then 0 else τ (Sum.inl k) (Sum.inl l) * g l x := by
      show ∑ a ∈ st.So.disjSum st.Sn, _ = _
      rw [Finset.sum_disjSum]
      have : ∑ l ∈ st.Sn, (if Sum.inr l ∈ R then 0
          else τ (Sum.inl k) (Sum.inr l) * st.g g (Sum.inr l) x) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [hτr, zero_mul, ite_self]
      rw [this, add_zero]
      rfl
    have e2 : ∑ l ∈ (st.So \ R.toLeft).filter (fun l => J l = A),
        (- τ (Sum.inl k) (Sum.inl l)) * g l x =
        - ∑ l ∈ st.So, if Sum.inl l ∈ R then 0 else τ (Sum.inl k) (Sum.inl l) * g l x := by
      rw [Finset.sum_filter, sum_sdiff_ite, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      by_cases hlR : Sum.inl l ∈ R
      · rw [if_pos (Finset.mem_toLeft.2 hlR), if_pos hlR, neg_zero]
      · rw [if_neg (fun h => hlR (Finset.mem_toLeft.1 h)), if_neg hlR]
        by_cases hlA : J l = A
        · rw [if_pos hlA]; ring
        · rw [if_neg hlA, hW _ (hτW _ hk) (Sum.inl l) (fun h => hlA h.2), zero_mul, neg_zero]
    show g k x - ∑ l ∈ (st.So \ R.toLeft).filter (fun l => J l = A),
        (- τ (Sum.inl k) (Sum.inl l)) * g l x = _
    rw [e2, e1]
    show _ = g k x + _
    ring
  -- counting
  have hcl : R.toLeft ⊆ st.So := fun k hk =>
    Finset.inl_mem_disjSum.1 (hRsub (Finset.mem_toLeft.1 hk))
  have hcr : R.toRight ⊆ st.Sn := fun l hl =>
    Finset.inr_mem_disjSum.1 (hRsub (Finset.mem_toRight.1 hl))
  have hnew : ∀ q', q ≤ q' → (st'.Sn.filter fun l => (st'.Jn l).card = q').card ≤
      ((st.Sn \ R.toRight).filter fun l => (st.Jn l).card = q').card := by
    intro q' hq'
    refine (Finset.card_le_card (t := ((st.Sn \ R.toRight).filter
      fun l => (st.Jn l).card = q').map ⟨Sum.inl, Sum.inl_injective⟩) fun l hl => ?_).trans
      (Finset.card_map _).le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    rcases l with l | s
    · exact Finset.mem_map.2 ⟨l, Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.1 h1, h2⟩, rfl⟩
    · exfalso
      have h3 := Finset.card_lt_card (hm s).1
      have h2' : (Jm s).card = q' := h2
      omega
  have hold : ∀ q', ((st.So \ R.toLeft).filter fun k => (J k).card = q').card ≤
      (st.So.filter fun k => (J k).card = q').card := fun q' =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hnew2 : ∀ q', ((st.Sn \ R.toRight).filter fun l => (st.Jn l).card = q').card ≤
      (st.Sn.filter fun l => (st.Jn l).card = q').card := fun q' =>
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  refine ⟨st', ⟨fun i => (hK'K i).trans (hst.KY i), Finset.sdiff_subset.trans hst.SoS, ?_,
    fun k hk => hG1 _ _ (hst.c2 k hk), fun s => hG1 _ _ (hst.c2n s), ?_, ?_⟩, ?_, ?_⟩
  · -- (c4)
    rintro (l | s) hl
    · exact hst.new l (Finset.mem_sdiff.1 (Finset.inl_mem_disjSum.1 hl)).1
    · refine ⟨(hm s).2.1, (hm s).2.2, ?_⟩
      obtain ⟨l0, hl0⟩ := hRne
      obtain ⟨h1, h2⟩ := hRact l0 hl0
      rcases l0 with k | l
      · have h2' : J k = A := h2
        exact Or.inr ⟨k, hst.SoS (Finset.inl_mem_disjSum.1 h1), by rw [h2']; exact (hm s).1⟩
      · have h2' : st.Jn l = A := h2
        rcases (hst.new l (Finset.inr_mem_disjSum.1 h1)).2.2 with ⟨t', ht'⟩ | ⟨k, hk, hk'⟩
        · rw [h2'] at ht'
          exact Or.inl ⟨t', (hm s).1.subset.trans ht'⟩
        · rw [h2'] at hk'
          exact Or.inr ⟨k, hk, lt_trans (hm s).1 hk'⟩
  · -- (c3)
    intro k hk hkS
    by_cases hkR : Sum.inl k ∈ R
    · have hkA : J k = A := (hRact _ hkR).2
      rw [hkA]
      exact hpivold k hkR
    · have hkSo : k ∉ st.So := fun h => hkS (Finset.mem_sdiff.2 ⟨h, fun h' =>
        hkR (Finset.mem_toLeft.1 h')⟩)
      obtain ⟨c, hc⟩ := hst.c3 k hk hkSo
      have hD := hG2 _ _ hc
      have hl : ∀ l ∈ st.So.filter (fun l => J l = J k),
          g l ∈ Mid g (st'.So.filter fun l => J l = J k) (st'.Low J g (J k)) := by
        intro l hl
        obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
        by_cases hlR : Sum.inl l ∈ R
        · have hlA : J l = A := (hRact _ hlR).2
          have := hpivold l hlR
          rwa [← hlA, hl2] at this
        · exact mid_gen (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hl1, fun h' =>
            hlR (Finset.mem_toLeft.1 h')⟩, hl2⟩)
      refine mid_congr (mid_add (mid_of_idl hD) (mid_sum _ (fun l x => c l * g l x)
        fun l hl' => mid_smul (c l) (hl l hl'))) fun x _ => ?_
      ring
  · -- the potential
    have hcd : ∀ i, cdim (Y i) (K' i) ≤ cdim (Y i) (st.K i) + cdim (st.K i) (K' i) := by
      intro i
      have h1 := cdim_chain (Y i) (st.K i) (K' i)
      rwa [inf_eq_left.2 (hK'K i)] at h1
    have hcA : ∑ i, cdim (st.K i) (K' i) = ∑ i ∈ A, cdim (st.K i) (K' i) :=
      (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by
        rw [hK'out i hi]
        exact cdim_of_le le_rfl).symm
    have h1 : ∑ i, cdim (Y i) (K' i) ≤ ∑ i, cdim (Y i) (st.K i) +
        ∑ i ∈ A, cdim (st.K i) (K' i) := by
      rw [← hcA, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hcd i
    have h2 : ∑ l ∈ st'.Sn, b ^ (st'.Jn l).card =
        ∑ l ∈ st.Sn \ R.toRight, b ^ (st.Jn l).card + ∑ s, b ^ (Jm s).card := by
      show ∑ l ∈ (st.Sn \ R.toRight).disjSum Finset.univ, _ = _
      rw [Finset.sum_disjSum]
      rfl
    have h3 : ∑ l ∈ st.Sn \ R.toRight, b ^ (st.Jn l).card + (R.toRight.card : ℝ) * b ^ q =
        ∑ l ∈ st.Sn, b ^ (st.Jn l).card := by
      rw [← Finset.sum_sdiff hcr]
      congr 1
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun l hl => ?_
      have := (hRact _ (Finset.mem_toRight.1 hl)).2
      show b ^ q = b ^ (st.Jn l).card
      rw [show st.Jn l = A from this, hA]
    have hB1 : (1 : ℝ) ≤ b ^ (q - 1) := one_le_pow₀ hb1
    have h4 : ∑ s, b ^ (Jm s).card ≤ (m : ℝ) * b ^ (q - 1) := by
      have : ∀ s ∈ (Finset.univ : Finset (Fin m)), b ^ (Jm s).card ≤ b ^ (q - 1) := by
        intro s _
        refine pow_le_pow_right₀ hb1 ?_
        have := Finset.card_lt_card (hm s).1
        omega
      have h5 := Finset.sum_le_sum this
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      exact h5
    have h5 : (S \ st'.So).card = (S \ st.So).card + R.toLeft.card := by
      have : S \ st'.So = (S \ st.So) ∪ R.toLeft := by
        ext k
        simp only [hst', Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
        constructor
        · rintro ⟨h6, h7⟩
          by_cases h8 : k ∈ st.So
          · exact Or.inr (h7 h8)
          · exact Or.inl ⟨h6, h8⟩
        · rintro (⟨h6, h7⟩ | h6)
          · exact ⟨h6, fun h8 => absurd h8 h7⟩
          · exact ⟨hst.SoS (hcl h6), fun _ => h6⟩
      rw [this, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro k h6 h7
      exact (Finset.mem_sdiff.1 h6).2 (hcl h7)
    have h6 : (t : ℝ) ≤ (R.toLeft.card : ℝ) + R.toRight.card := by
      have := Finset.card_toLeft_add_card_toRight (u := R)
      exact_mod_cast (by omega : t ≤ R.toLeft.card + R.toRight.card)
    have h7 : b ^ q = b ^ (q - 1) * b := by
      rw [← pow_succ]
      congr 1
      omega
    have h8 : b ^ q ≤ b ^ M := pow_le_pow_right₀ hb1 hqM
    have hpot := hst.pot
    show ((∑ i, cdim (Y i) (K' i) : ℕ) : ℝ) + ∑ l ∈ st'.Sn, b ^ (st'.Jn l).card ≤
      b ^ M * (N + ((S \ st'.So).card : ℝ))
    rw [h2, h5, Nat.cast_add]
    have h1' : ((∑ i, cdim (Y i) (K' i) : ℕ) : ℝ) ≤ ((∑ i, cdim (Y i) (st.K i) : ℕ) : ℝ) +
        ((∑ i ∈ A, cdim (st.K i) (K' i) : ℕ) : ℝ) := by exact_mod_cast h1
    set cA : ℝ := ((∑ i ∈ A, cdim (st.K i) (K' i) : ℕ) : ℝ) with hcAdef
    have hcA0 : 0 ≤ cA := Nat.cast_nonneg _
    set B1 : ℝ := b ^ (q - 1) with hB1def
    set rl : ℝ := (R.toLeft.card : ℝ) with hrl
    set rr : ℝ := (R.toRight.card : ℝ) with hrr
    have hrl0 : 0 ≤ rl := Nat.cast_nonneg _
    have hrr0 : 0 ≤ rr := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h9 : cA + m ≤ Cc * L * (rl + rr) := by
      have : Cc * (r0 : ℝ) ≤ Cc * (L * t) := mul_le_mul_of_nonneg_left hr0le hCc
      have h10 : Cc * L * t ≤ Cc * L * (rl + rr) := mul_le_mul_of_nonneg_left h6 hκ0
      linarith
    have h10 : cA + m * B1 ≤ B1 * (Cc * L * (rl + rr)) := by
      have : cA + m * B1 ≤ B1 * (cA + m) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left h9 (by linarith))
    have h11 : B1 * (Cc * L) * rl ≤ b ^ M * rl := by
      refine mul_le_mul_of_nonneg_right ?_ hrl0
      have : B1 * (Cc * L) ≤ B1 * b := mul_le_mul_of_nonneg_left (by rw [hb]; linarith)
        (by linarith)
      linarith
    have h12 : rr * b ^ q = B1 * (Cc * L) * rr + B1 * rr := by rw [h7, hb]; ring
    have h13 : 0 ≤ B1 * rr := mul_nonneg (by linarith) hrr0
    have h14 : B1 * (Cc * L * (rl + rr)) = B1 * (Cc * L) * rl + B1 * (Cc * L) * rr := by ring
    have h15 : b ^ M * ((N : ℝ) + (((S \ st.So).card : ℝ) + rl)) =
        b ^ M * ((N : ℝ) + ((S \ st.So).card : ℝ)) + b ^ M * rl := by ring
    rw [h15]
    linarith [h3, h4, hpot, h1', h10, h11, h12, h13, h14]
  · -- the count at `q` decreases
    obtain ⟨l0, hl0⟩ := hRne
    obtain ⟨h1, h2⟩ := hRact l0 hl0
    rcases l0 with k | l
    · have h2' : J k = A := h2
      have hlt : ((st.So \ R.toLeft).filter fun k => (J k).card = q).card <
          (st.So.filter fun k => (J k).card = q).card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ Finset.sdiff_subset,
          fun h => ?_⟩
        have h3 := h (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.1 h1, by rw [h2', hA]⟩)
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h3).1).2 (Finset.mem_toLeft.2 hl0)
      exact add_lt_add_of_lt_of_le hlt ((hnew q le_rfl).trans (hnew2 q))
    · have h2' : st.Jn l = A := h2
      have hlt : ((st.Sn \ R.toRight).filter fun l => (st.Jn l).card = q).card <
          (st.Sn.filter fun l => (st.Jn l).card = q).card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ Finset.sdiff_subset,
          fun h => ?_⟩
        have h3 := h (Finset.mem_filter.2 ⟨Finset.inr_mem_disjSum.1 h1, by rw [h2', hA]⟩)
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h3).1).2 (Finset.mem_toRight.2 hl0)
      exact add_lt_add_of_le_of_lt (hold q) (lt_of_le_of_lt (hnew q le_rfl) hlt)
  · intro q' hq'
    exact add_le_add (hold q') ((hnew q' hq'.le).trans (hnew2 q'))

end Step

end RestrictedKAP.PIT.Gen14
