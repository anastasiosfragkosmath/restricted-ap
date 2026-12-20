module

public import RestrictedKAP.PIT.UH4TableC

/-!
# One stage, averaged, with the ledger ([U, Corollary 6.2] at `d = 4`)

[U] = `halving_UH.tex`, [H] = `halving_general.tex`.  No `sorry`.

* `UStepAt ω q ΔW A δ Z' R' S`: there is a decoder `nxt` from the training tuples `Fin q → Λ` and
  the anchors to states of level `Z'` with cap `R'` such that for every subspace `𝒦` of labels
  with a row there are `t, a` in `𝒦` with: all labels of `𝒦` have a row, the weighted length
  grows by at most `ΔW`, and `∑_{h ∈ 𝒦} m'_h ≤ A ∑_{h ∈ 𝒦} m_h + |𝒦| δ`   ([U, (17)]).
* `ustage_gen`: **the averaged stage for a block `A = {a, b}`**, from the statement of one label
  (`hpair`): training modulo the moving ideals (`train_van`, [H, Lemma 9.2]), the anchor
  (`exists_anchor`, [H, Lemma 5.4]), the fixed forms of the stage and the ledger (`RegOK`).
  The fixed forms of the stage are the forms spanning the six moving supports of the training
  labels `t_k` and of the anchor (a superset of the set `𝔇` of [U, Proposition 6.1]); the new
  state is the canonical state (`USt.ofList`) of the regularized list, so it is a function of
  the old state and of `(t, a)`.  No flags are needed: the training tuple is padded by `0`, which
  only enlarges the list.
* `ustage2`, `ustage3`, `ustage4`: the stages of the three types, from `pair2`, `pair3`, `pair4`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Thm14.UH4
open Module RestrictedKAP.PIT RestrictedKAP.PIT.CommonFactors RestrictedAPInverse
open RestrictedKAP.PIT.RanSteps RestrictedKAP.PIT.RanSteps.Raw RestrictedKAP.PIT.Thm14S16
open RestrictedKAP.PIT.RanSteps.Three RestrictedKAP.PIT.Thm14 RestrictedKAP.PIT.Thm14.S4T
open RestrictedKAP.PIT.RanSteps.Ledger RestrictedKAP.PIT.RanSteps.High
open RestrictedKAP.PIT.Thm14.S5 RestrictedKAP.PIT.Thm14.S5.Transfer

section Stage

variable {p : ℕ} [Fact p.Prime] {G : Fin 4 → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {Λ : Type} [AddCommGroup Λ]
  [Module (ZMod p) Λ] {m₀ : ℕ} {J₀ : Fin m₀ → Finset (Fin 4)}
  {φ₀ : Fin m₀ → (∀ i, G i) → ZMod p} {T : Λ → (∀ i, G i) → ZMod p}

theorem boxFun_le {X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)}
    {f : ∀ i : Fin 4, Submodule (ZMod p) (G i)} (h : X.le (toBox4 f)) (u : Fin 4) :
    boxFun X u ≤ f u := by
  fin_cases u
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem cdim_pair_le_cd4 (f : ∀ i : Fin 4, Submodule (ZMod p) (G i))
    (X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3)) {a b : Fin 4} (hab : a ≠ b) :
    cdim (f a) (boxFun X a) + cdim (f b) (boxFun X b) ≤ cd4 (toBox4 f) X := by
  rw [← fcd_yBox_boxFun]
  unfold fcd
  calc cdim (f a) (boxFun X a) + cdim (f b) (boxFun X b)
      = ∑ u ∈ ({a, b} : Finset (Fin 4)), cdim (f u) (boxFun X u) := (Finset.sum_pair (f := fun u => cdim (f u) (boxFun X u)) hab).symm
    _ ≤ ∑ u, cdim (f u) (boxFun X u) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {L : ℝ} {Z : Finset (Fin 3)} {R : ℕ}

/-- **One averaged stage with its decoder** (see the file docstring). -/
def UStepAt (ω : ℝ) (q : ℕ) (ΔW A δ : ℝ) (Z' : Finset (Fin 3)) (R' : ℕ)
    (S : USt T J₀ φ₀ L Z R) : Prop :=
  ∃ nxt : (Fin q → Λ) → Λ → USt T J₀ φ₀ L Z' R',
    ∀ (𝒦 : Submodule (ZMod p) Λ) [Fintype 𝒦], (∀ h ∈ 𝒦, S.has h) →
      ∃ (t : Fin q → Λ) (a : Λ), (∀ k, t k ∈ 𝒦) ∧ a ∈ 𝒦 ∧ (∀ h ∈ 𝒦, (nxt t a).has h) ∧
        wlen ω (nxt t a).J ≤ wlen ω S.J + ΔW ∧
        ∑ h : 𝒦, (((nxt t a).cost h : ℕ) : ℝ) ≤
          A * ∑ h : 𝒦, ((S.cost h : ℕ) : ℝ) + Fintype.card 𝒦 * δ

/-- The supports of the fixed forms of a stage. -/
def stJ (q R : ℕ) : Option (Fin q) × (Fin 6 × Fin R) → Finset (Fin 4) := fun v => rowJ R v.2

/-- The fixed forms of a stage: the forms spanning the moving supports of the rows of the
training labels and of the anchor. -/
def stφ (S : USt T J₀ φ₀ L Z R) {q : ℕ} (t : Fin q → Λ) (a : Λ) :
    Option (Fin q) × (Fin 6 × Fin R) → (∀ i, G i) → ZMod p := fun v =>
  S.fφ (v.1.elim a t) v.2

theorem stφ_proper (S : USt T J₀ φ₀ L Z R) {q : ℕ} (t : Fin q → Λ) (a : Λ)
    (v : Option (Fin q) × (Fin 6 × Fin R)) :
    (stJ q R v).Nonempty ∧ (stJ q R v)ᶜ.Nonempty ∧ IsFormOn p (stJ q R v) (stφ S t a v) :=
  S.fφ_proper _ v.2

/-- The moving supports of the rows of the training labels and of the anchor lie in the binary
spaces of the list extended by the fixed forms of the stage. -/
theorem supIn_st (S : USt T J₀ φ₀ L Z R) {q : ℕ} (t : Fin q → Λ) (a : Λ) (x : Λ)
    (hx : S.has x) (o : Option (Fin q)) (ho : o.elim a t = x) :
    (S.row x hx).SupIn (extJ S.J (stJ q R)) (extφ S.φ (stφ S t a)) := by
  subst ho
  have hPe := proper_ext S.hs.1 (stφ_proper S t a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact bil_mem_qS_ext hPe (a := 0) (b := 1) (by decide) _ (o, (0, e)) rfl
      (by show S.fφ (o.elim a t) (0, e) = _; rw [S.fφ_eq hx]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact bil_mem_qS_ext hPe (a := 2) (b := 3) (by decide) _ (o, (1, e)) rfl
      (by show S.fφ (o.elim a t) (1, e) = _; rw [S.fφ_eq hx]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact bil_mem_qS_ext hPe (a := 0) (b := 2) (by decide) _ (o, (2, e)) rfl
      (by show S.fφ (o.elim a t) (2, e) = _; rw [S.fφ_eq hx]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact bil_mem_qS_ext hPe (a := 1) (b := 3) (by decide) _ (o, (3, e)) rfl
      (by show S.fφ (o.elim a t) (3, e) = _; rw [S.fφ_eq hx]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact bil_mem_qS_ext hPe (a := 0) (b := 3) (by decide) _ (o, (4, e)) rfl
      (by show S.fφ (o.elim a t) (4, e) = _; rw [S.fφ_eq hx]; rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact bil_mem_qS_ext hPe (a := 1) (b := 2) (by decide) _ (o, (5, e)) rfl
      (by show S.fφ (o.elim a t) (5, e) = _; rw [S.fφ_eq hx]; rfl)

/-- **[U, Corollary 6.2] at `d = 4` for a block `A = {a, b}`** (see the file docstring). -/
theorem ustage_gen {ω : ℝ} (hreg : RegOK p 4 L ω) {Z' : Finset (Fin 3)} {R' : ℕ}
    (S : USt T J₀ φ₀ L Z R) (a b : Fin 4) (hab : a ≠ b)
    (U : ∀ h, S.has h → Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)))
    (hUR : ∀ h hh, finrank (ZMod p) (U h hh) ≤ R)
    (hUin : ∀ h hh {m' : ℕ} (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
      (S.row h hh).SupIn J' φ' → U h hh ≤ qS J' φ' a b)
    (β : ℝ) (hβ : 0 < β) (D : ℕ) (C δ : ℝ)
    (hcapR : ⌈1 / β⌉₊ * D + D ≤ R')
    (hpair : ∀ (h h' : Λ) (hh : S.has h) (hh' : S.has h') (ha : S.has (h' - h)),
      ∃ X : Box4 (ZMod p) (G 0) (G 1) (G 2) (G 3), X.le (toBox4 (yBox S.J S.φ)) ∧
        cd4 (toBox4 (yBox S.J S.φ)) X ≤ D ∧
        ∀ I : Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)),
          qS S.J S.φ a b ⊔ van (boxFun X a) (boxFun X b) ≤ I →
        ∀ {m' : ℕ} (J' : Fin m' → Finset (Fin 4)) (φ' : Fin m' → (∀ i, G i) → ZMod p),
          ProperFactors p J' φ' → gens S.J S.φ ⊆ gens J' φ' →
          ∀ (N1 : Submodule (ZMod p) (G a)) (N2 : Submodule (ZMod p) (G b)),
            cdim (yBox S.J S.φ a) N1 + cdim (yBox S.J S.φ b) N2 + D ≤ R' →
            I ≤ qS J' φ' a b ⊔ van (boxFun X a ⊓ N1) (boxFun X b ⊓ N2) →
            (S.row (h' - h) ha).SupIn J' φ' →
            ∃ r' : URow J' φ' (tenOf (T h)) R', r'.Lv Z' ∧
              ((r'.cost : ℕ) : ℝ) ≤ (S.cost h : ℝ) +
                C * ((S.cost h : ℝ) + S.cost (h' - h) + S.cost h') + δ +
                ((finrank (ZMod p) ↥((U h hh ⊔ I) ⊓ (U h' hh' ⊔ I)) -
                  finrank (ZMod p) ↥I : ℕ) : ℝ)) :
    UStepAt ω ⌈1 / β⌉₊ ((⌈1 / β⌉₊ + 1 : ℕ) * (6 * R : ℕ) * ω) (1 + 3 * C) (β * R + δ) Z' R' S := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈1 / β⌉₊ := ⟨_, rfl⟩
  rw [← hq] at hcapR ⊢
  have hPe : ∀ (t : Fin q → Λ) (x : Λ),
      ProperFactors p (extJ S.J (stJ q R)) (extφ S.φ (stφ S t x)) :=
    fun t x => proper_ext S.hs.1 (stφ_proper S t x)
  choose m' J' φ' hs' hG hw using fun (t : Fin q → Λ) (x : Λ) => hreg G _ _ _ (hPe t x)
  obtain ⟨nxt, hnxt, hnxtJ⟩ : ∃ nxt : (Fin q → Λ) → Λ → USt T J₀ φ₀ L Z' R',
      (∀ t x h (r : URow (J' t x) (φ' t x) (tenOf (T h)) R'), r.Lv Z' →
        (nxt t x).has h ∧ (nxt t x).cost h ≤ r.cost) ∧
      ∀ t x, wlen ω (nxt t x).J = wlen ω (J' t x) :=
    ⟨fun t x => USt.ofList (hs' t x)
      (genLE_trans S.hle (genLE_trans (genLE_ext _ _) (hG t x))) Z' R',
      fun t x h r hr => USt.ofList_cost_le (hs' t x) _ r hr, fun t x => rfl⟩
  refine ⟨nxt, fun 𝒦 _ h𝒦 => ?_⟩
  have hsub : ∀ i j : 𝒦, S.has ((j : Λ) - i) := fun i j => h𝒦 _ (𝒦.sub_mem j.2 i.2)
  choose X hXY hXD hX using fun i j : 𝒦 => hpair i j (h𝒦 i i.2) (h𝒦 j j.2) (hsub i j)
  obtain ⟨s, N1, N2, mh, hscard, hN, hsum⟩ := train_van (qS S.J S.φ a b) (yBox S.J S.φ a)
    (yBox S.J S.φ b) (fun i : 𝒦 => U i (h𝒦 i i.2)) R (fun i => hUR _ _) β hβ D
    (fun i j => boxFun (X i j) a) (fun i j => boxFun (X i j) b)
    (fun i j => boxFun_le (hXY i j) a) (fun i j => boxFun_le (hXY i j) b)
    (fun i j => (cdim_pair_le_cd4 _ _ hab).trans (hXD i j))
  rw [← hq] at hscard
  obtain ⟨W, hW⟩ : ∃ W : 𝒦 → 𝒦 → Submodule (ZMod p) (Bil (ZMod p) (G a) (G b)),
      W = fun i j => (⨆ k ∈ s, U k (h𝒦 k k.2)) ⊔ mh i ⊔
        (qS S.J S.φ a b ⊔ van (boxFun (X i j) a) (boxFun (X i j) b)) := ⟨_, rfl⟩
  have hsum' : ∑ i : 𝒦, ∑ j : 𝒦, ((finrank (ZMod p) ↥((U i (h𝒦 i i.2) ⊔ W i j) ⊓
      (U j (h𝒦 j j.2) ⊔ W i j)) - finrank (ZMod p) ↥(W i j) : ℕ) : ℝ) ≤
      β * R * (Fintype.card 𝒦 : ℝ) ^ 2 := by
    rw [hW]
    exact hsum
  obtain ⟨g, hg⟩ : ∃ g : Λ → Λ → ℝ, ∀ i j : 𝒦, g i j =
      ((finrank (ZMod p) ↥((U i (h𝒦 i i.2) ⊔ W i j) ⊓ (U j (h𝒦 j j.2) ⊔ W i j)) -
        finrank (ZMod p) ↥(W i j) : ℕ) : ℝ) :=
    ⟨fun h h' => if hh : h ∈ 𝒦 ∧ h' ∈ 𝒦 then
        ((finrank (ZMod p) ↥((U h (h𝒦 h hh.1) ⊔ W ⟨h, hh.1⟩ ⟨h', hh.2⟩) ⊓
          (U h' (h𝒦 h' hh.2) ⊔ W ⟨h, hh.1⟩ ⟨h', hh.2⟩)) -
          finrank (ZMod p) ↥(W ⟨h, hh.1⟩ ⟨h', hh.2⟩) : ℕ) : ℝ) else 0,
      fun i j => by
        show (if hh : (i : Λ) ∈ 𝒦 ∧ (j : Λ) ∈ 𝒦 then _ else _) = _
        rw [dif_pos ⟨i.2, j.2⟩]⟩
  obtain ⟨x, hx, hanch⟩ := exists_anchor 𝒦 (fun h => C * (S.cost h : ℝ)) g (β * R) (by
    simp only [hg]
    exact hsum')
  -- the training tuple
  obtain ⟨t, ht𝒦, hts⟩ : ∃ t : Fin q → Λ, (∀ k, t k ∈ 𝒦) ∧ ∀ j ∈ s, ∃ k, t k = (j : Λ) := by
    refine ⟨fun k => if hk : k.1 < s.card then ((s.equivFin.symm ⟨k.1, hk⟩ : s) : 𝒦) else 0,
      fun k => ?_, fun j hj => ?_⟩
    · by_cases hk : k.1 < s.card
      · simp only [dif_pos hk]
        exact (s.equivFin.symm ⟨k.1, hk⟩ : s).1.2
      · simp only [dif_neg hk]
        exact 𝒦.zero_mem
    · refine ⟨⟨(s.equivFin ⟨j, hj⟩).1, lt_of_lt_of_le (s.equivFin ⟨j, hj⟩).2 hscard⟩, ?_⟩
      simp only [dif_pos (s.equivFin ⟨j, hj⟩).2, Fin.eta, Equiv.symm_apply_apply]
  have hrow : ∀ h : 𝒦, ∃ r'' : URow (J' t x) (φ' t x) (tenOf (T h)) R', r''.Lv Z' ∧
      ((r''.cost : ℕ) : ℝ) ≤ (S.cost h : ℝ) +
        C * ((S.cost h : ℝ) + S.cost x + S.cost ((h : Λ) + x)) + δ + g h ((h : Λ) + x) := by
    intro h
    have hb : (h : Λ) + x ∈ 𝒦 := 𝒦.add_mem h.2 hx
    have hcap : cdim (yBox S.J S.φ a) (N1 h) + cdim (yBox S.J S.φ b) (N2 h) + D ≤ R' := by
      have h1 := (hN h).2.2.1
      have h2 := Nat.mul_le_mul_right D hscard
      omega
    have hIle : W h ⟨_, hb⟩ ≤ qS (extJ S.J (stJ q R)) (extφ S.φ (stφ S t x)) a b ⊔
        van (boxFun (X h ⟨_, hb⟩) a ⊓ N1 h) (boxFun (X h ⟨_, hb⟩) b ⊓ N2 h) := by
      have hQ := qS_mono (hPe t x) (gens_subset_ext (stJ q R) (stφ S t x)) a b
      rw [hW]
      refine sup_le (sup_le ?_ ?_) ?_
      · refine iSup₂_le fun k hk => ?_
        obtain ⟨k', hk'⟩ := hts k hk
        exact (hUin k _ _ _ (supIn_st S t x (k : Λ) (h𝒦 k k.2) (some k') hk')).trans le_sup_left
      · exact (hN h).2.2.2.trans (sup_le_sup hQ (van_anti inf_le_right inf_le_right))
      · exact sup_le_sup hQ (van_anti inf_le_left inf_le_left)
    obtain ⟨r', hlv, hcost⟩ := hX h ⟨_, hb⟩ (W h ⟨_, hb⟩) (by rw [hW]; exact le_sup_right)
      (extJ S.J (stJ q R)) (extφ S.φ (stφ S t x)) (hPe t x) (gens_subset_ext _ _) (N1 h) (N2 h)
      hcap hIle (supIn_st S t x _ _ none (add_sub_cancel_left _ _).symm)
    have e : (((⟨(h : Λ) + x, hb⟩ : 𝒦) : Λ)) - h = x := add_sub_cancel_left _ _
    rw [e] at hcost
    obtain ⟨r'', ec, hlv'⟩ := URow.transfer (hPe t x) (hs' t x).1 (hG t x) r'
    refine ⟨r'', hlv' _ hlv, ?_⟩
    have eg : g h ((h : Λ) + x) = _ := hg h ⟨_, hb⟩
    rw [ec, eg]
    exact hcost
  choose rr hrrlv hrrc using hrow
  refine ⟨t, x, ht𝒦, hx, fun h hh => (hnxt t x h (rr ⟨h, hh⟩) (hrrlv _)).1, ?_, ?_⟩
  · rw [hnxtJ]
    refine (hw t x).trans (le_of_eq ?_)
    rw [wlen_ext_card ω (stJ q R) 2 (fun v => rowJ_card R v.2)]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · have h1 : ∀ h : 𝒦, (((nxt t x).cost h : ℕ) : ℝ) ≤ (S.cost h : ℝ) + C * (S.cost h : ℝ) +
        (C * (S.cost x : ℝ) + C * (S.cost ((h : Λ) + x) : ℝ) + g h ((h : Λ) + x)) + δ := fun h => by
      have a1 := (hnxt t x h (rr h) (hrrlv h)).2
      have a2 := hrrc h
      have a3 : (((nxt t x).cost h : ℕ) : ℝ) ≤ ((rr h).cost : ℝ) := by exact_mod_cast a1
      linarith
    have h2 : ∑ h : 𝒦, ((S.cost h : ℝ) + C * (S.cost h : ℝ) +
        (C * (S.cost x : ℝ) + C * (S.cost ((h : Λ) + x) : ℝ) + g h ((h : Λ) + x)) + δ) =
        ∑ h : 𝒦, (S.cost h : ℝ) + C * ∑ h : 𝒦, (S.cost h : ℝ) +
        ∑ h : 𝒦, (C * (S.cost x : ℝ) + C * (S.cost ((h : Λ) + x) : ℝ) + g h ((h : Λ) + x)) +
        Fintype.card 𝒦 * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : ∑ h : 𝒦, C * (S.cost h : ℝ) = C * ∑ h : 𝒦, (S.cost h : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [h3] at hanch
    calc ∑ h : 𝒦, (((nxt t x).cost h : ℕ) : ℝ)
        ≤ ∑ h : 𝒦, ((S.cost h : ℝ) + C * (S.cost h : ℝ) +
          (C * (S.cost x : ℝ) + C * (S.cost ((h : Λ) + x) : ℝ) + g h ((h : Λ) + x)) + δ) :=
          Finset.sum_le_sum fun h _ => h1 h
      _ = _ := h2
      _ ≤ _ := by linarith

/-! ### The three types -/

variable (hp3 : 3 ≤ p) (hT : IsTensorPencil p T) {Ls ωs ω : ℝ} (hregs : RegOK p 4 Ls ωs)
  (hLs : (866602 : ℝ) ≤ Ls) (hωs : 1 ≤ ωs) (hL : 12 * ωs ^ 2 ≤ L) (hreg : RegOK p 4 L ω) (a : ℕ)
  (ha : 36 * ωs + 24 ≤ a) (β : ℝ) (hβ : 0 < β)

include hp3 hT hregs hLs hωs hL hreg ha hβ

/-- **The stage of the type `{12, 34}`** ([U, Corollary 6.2], [U, §8.3]). -/
theorem ustage2 (S : USt T J₀ φ₀ L Z R) :
    UStepAt ω ⌈1 / β⌉₊ ((⌈1 / β⌉₊ + 1 : ℕ) * (6 * R : ℕ) * ω) (1 + 3 * 110770570550875)
      (β * R + 110770570550875 * (3 * ((a * R : ℕ) : ℝ)) / (⌊L⌋₊ : ℝ)) (insert 0 Z)
      (R + (⌈1 / β⌉₊ + 1) * (4 * (a * R))) S := by
  classical
  refine ustage_gen hreg S 0 1 (by decide)
    (fun h hh => Submodule.span (ZMod p) (Set.range (S.row h hh).u12))
    (fun h hh => (finrank_range_le_card (R := ZMod p) _).trans (by simp))
    (fun h hh m' J' φ' hsup => hsup.1) β hβ (4 * (a * R)) _ _
    (by rw [Nat.add_mul, one_mul]; omega) (fun h h' hh hh' ha' => ?_)
  obtain ⟨X, hXY, hcd, key⟩ := pair2 hp3 hregs hLs hωs hL S.hs (Th := tenOf (T h))
    (Ta := tenOf (T (h' - h))) (Tb := tenOf (T h')) (by rw [← tenOf_add hT, add_sub_cancel])
    (S.row h hh) (S.row (h' - h) ha') (S.row h' hh') a ha
  refine ⟨X, hXY, hcd, fun I hI m' J' φ' hP' hsub N1 N2 hcap hIle hanc => ?_⟩
  obtain ⟨r', hlv, hc⟩ := key I hI J' φ' hP' hsub N1 N2 _ (Nat.le_add_right _ _) hcap hIle hanc
  refine ⟨r', hlv Z (S.hZ h hh), ?_⟩
  rw [S.cost_eq hh, S.cost_eq hh', S.cost_eq ha']
  exact hc

/-- **The stage of the type `{13, 24}`**. -/
theorem ustage3 (S : USt T J₀ φ₀ L Z R) :
    UStepAt ω ⌈1 / β⌉₊ ((⌈1 / β⌉₊ + 1 : ℕ) * (6 * R : ℕ) * ω) (1 + 3 * 110770570550875)
      (β * R + 110770570550875 * (3 * ((a * R : ℕ) : ℝ)) / (⌊L⌋₊ : ℝ)) (insert 1 Z)
      (R + (⌈1 / β⌉₊ + 1) * (4 * (a * R))) S := by
  classical
  refine ustage_gen hreg S 0 2 (by decide)
    (fun h hh => Submodule.span (ZMod p) (Set.range (S.row h hh).u13))
    (fun h hh => (finrank_range_le_card (R := ZMod p) _).trans (by simp))
    (fun h hh m' J' φ' hsup => hsup.2.2.1) β hβ (4 * (a * R)) _ _
    (by rw [Nat.add_mul, one_mul]; omega) (fun h h' hh hh' ha' => ?_)
  obtain ⟨X, hXY, hcd, key⟩ := pair3 hp3 hregs hLs hωs hL S.hs (Th := tenOf (T h))
    (Ta := tenOf (T (h' - h))) (Tb := tenOf (T h')) (by rw [← tenOf_add hT, add_sub_cancel])
    (S.row h hh) (S.row (h' - h) ha') (S.row h' hh') a ha
  refine ⟨X, hXY, hcd, fun I hI m' J' φ' hP' hsub N1 N2 hcap hIle hanc => ?_⟩
  obtain ⟨r', hlv, hc⟩ := key I hI J' φ' hP' hsub N1 N2 _ (Nat.le_add_right _ _) hcap hIle hanc
  refine ⟨r', hlv Z (S.hZ h hh), ?_⟩
  rw [S.cost_eq hh, S.cost_eq hh', S.cost_eq ha']
  exact hc

/-- **The stage of the type `{14, 23}`**. -/
theorem ustage4 (S : USt T J₀ φ₀ L Z R) :
    UStepAt ω ⌈1 / β⌉₊ ((⌈1 / β⌉₊ + 1 : ℕ) * (6 * R : ℕ) * ω) (1 + 3 * 110770570550875)
      (β * R + 110770570550875 * (3 * ((a * R : ℕ) : ℝ)) / (⌊L⌋₊ : ℝ)) (insert 2 Z)
      (R + (⌈1 / β⌉₊ + 1) * (4 * (a * R))) S := by
  classical
  refine ustage_gen hreg S 0 3 (by decide)
    (fun h hh => Submodule.span (ZMod p) (Set.range (S.row h hh).u14))
    (fun h hh => (finrank_range_le_card (R := ZMod p) _).trans (by simp))
    (fun h hh m' J' φ' hsup => hsup.2.2.2.2.1) β hβ (4 * (a * R)) _ _
    (by rw [Nat.add_mul, one_mul]; omega) (fun h h' hh hh' ha' => ?_)
  obtain ⟨X, hXY, hcd, key⟩ := pair4 hp3 hregs hLs hωs hL S.hs (Th := tenOf (T h))
    (Ta := tenOf (T (h' - h))) (Tb := tenOf (T h')) (by rw [← tenOf_add hT, add_sub_cancel])
    (S.row h hh) (S.row (h' - h) ha') (S.row h' hh') a ha
  refine ⟨X, hXY, hcd, fun I hI m' J' φ' hP' hsub N1 N2 hcap hIle hanc => ?_⟩
  obtain ⟨r', hlv, hc⟩ := key I hI J' φ' hP' hsub N1 N2 _ (Nat.le_add_right _ _) hcap hIle hanc
  refine ⟨r', hlv Z (S.hZ h hh), ?_⟩
  rw [S.cost_eq hh, S.cost_eq hh', S.cost_eq ha']
  exact hc

end Stage

end RestrictedKAP.PIT.Thm14.UH4
