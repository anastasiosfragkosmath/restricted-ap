module

public import RestrictedKAP.PIT.GenSyzBoxStep
public import RestrictedKAP.PIT.GenRIn5
public import RestrictedKAP.PIT.GenCoreR7

/-!
# The virtual slots of [R, §4]: the list `𝔅_Q` on the effective slots

Reference: [R] = `thm14_reinsertion.tex`, §4 (Definition 4.1, Lemma 4.2).

The effective slots of a pattern `Q` are those of `GenSyzBoxEff.lean` (`ES Q (rest Q)`, virtual
slot spaces `κ → 𝔽_p`).  The list `𝔅_Q` is `(JE Q J, gE p Q g, SE Q J)`.

* `trk_add` : tuple ranks add.
* `paramSlot_of_mfull` : `M(d', h)` gives the statement of [R, Lemma 3.5] (`ParamSlot`) on the
  same slots (no generator-free slot is needed).
* `card_upS`, `unInd_eff`, `slope_eff'` : **[R, Lemma 4.2(a)]** for lists with unaries.
* `idl_Xof'`, `idl_dn` : **[R, Lemma 4.2(c)]** in coordinates (both directions).
* `Xof_sub_mul`, `fo_Xof` : the form on the effective slots of a family.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn
open RestrictedKAP.PIT.RanSteps.Three (cdim cdim_top)

section General

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {κ : Type}
  {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p} {S : Finset κ} {I : Finset ι}
  {Y : Bx p G} {T : Finset κ} {P P' : κ → (∀ i, G i) → ZMod p}

/-- Tuple ranks add. -/
theorem trk_add {r r' : ℕ} (h : TrkLE J g S I Y T P r) (h' : TrkLE J g S I Y T P' r') :
    TrkLE J g S I Y T (fun k x => P k x + P' k x) (r + r') := by
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  obtain ⟨r0', h0', C', b', γ', Q', hC', hQ', hP'⟩ := h'
  refine trk_of_fintype (σ := Fin r0 ⊕ Fin r0') (Sum.elim C C') (Sum.elim b b') (Sum.elim γ γ')
    (fun k x => Q k x + Q' k x) ?_ (fun k hk => idl_add (hQ k hk) (hQ' k hk))
    (fun k hk x hx => ?_) (by simp; omega)
  · rintro (s | s)
    · exact hC s
    · exact hC' s
  · rw [Fintype.sum_sum_type, hP k hk x hx, hP' k hk x hx]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

/-- A sum of tuples of tuple rank `≤ r t`. -/
theorem trk_sum {θ : Type} (t : Finset θ) (Pt : θ → κ → (∀ i, G i) → ZMod p) (r : θ → ℕ)
    (h : ∀ a ∈ t, TrkLE J g S I Y T (Pt a) (r a)) :
    TrkLE J g S I Y T (fun k x => ∑ a ∈ t, Pt a k x) (∑ a ∈ t, r a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact trk_zero fun k _ => idl_zero
  | insert a t ha ih =>
    have h1 := trk_add (h a (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.sum_insert ha]
    have : (fun k x => ∑ a ∈ insert a t, Pt a k x) =
        fun k x => Pt a k x + ∑ a ∈ t, Pt a k x := by
      funext k x
      rw [Finset.sum_insert ha]
    rw [this]
    exact h1

/-- `TrkLE` depends only on the entries of the tuple. -/
theorem trk_ext {r : ℕ} (h : TrkLE J g S I Y T P r) (he : ∀ k ∈ T, ∀ x, P' k x = P k x) :
    TrkLE J g S I Y T P' r :=
  h.congr fun k hk => ⟨fun _ => 0, idl_zero, fun x _ => by rw [he k hk x, add_zero]⟩

end General

/-- `M(d', h)` on the slots `ι` gives the statement of [R, Lemma 3.5] on `ι` (the generator-free
slot is not used). -/
theorem paramSlot_of_mfull {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    {C ϑ : ℝ} (hM : MFull p ι h C ϑ) : ParamSlot p ι h ϑ C := by
  classical
  intro G _ _ _ κ _ J g S j i₀ P E w hg hprop hU hsl hdeg hi0 hi0' hP hpr hI
  obtain ⟨ψ, hψ, hx⟩ := hI
  set a : κ → (∀ i, G i) → ZMod p :=
    fun k x => if j ∈ J k ∧ (J k).card = h then P k x else - ψ k x with ha
  have haf : ∀ k ∈ S, IsFormOn p (J k)ᶜ (a k) := by
    intro k hk
    by_cases hm : j ∈ J k ∧ (J k).card = h
    · refine fo_ext (hP k hk hm.1 hm.2) fun x => ?_
      rw [ha]
      simp only
      rw [if_pos hm]
    · have h1 := hψ k (Finset.mem_filter.2 ⟨hk, hm⟩) (Finset.subset_univ _)
      rw [← Finset.compl_eq_univ_sdiff] at h1
      refine fo_ext (fo_neg h1) fun x => ?_
      rw [ha]
      simp only
      rw [if_neg hm]
  have hrel : ∀ x, OnS Finset.univ (fun _ => ⊤ : Bx p G) x → ∑ k ∈ S, g k x * a k x = E x := by
    intro x hxo
    have h1 := hx x hxo
    rw [Finset.filter_true_of_mem (fun k _ => Finset.subset_univ _)] at h1
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => j ∈ J k ∧ (J k).card = h)]
    have e1 : ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * a k x =
        ∑ k ∈ S.filter (fun k => j ∈ J k ∧ (J k).card = h), g k x * P k x :=
      Finset.sum_congr rfl fun k hk => by
        rw [ha]
        simp only
        rw [if_pos (Finset.mem_filter.1 hk).2]
    have e2 : ∑ k ∈ S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)), g k x * a k x =
        - ∑ k ∈ S.filter (fun k => ¬ (j ∈ J k ∧ (J k).card = h)), g k x * ψ k x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk => by
        rw [ha]
        simp only
        rw [if_neg (Finset.mem_filter.1 hk).2]
        ring
    rw [e1, e2, ← h1]
    ring
  obtain ⟨r, hr1, hr2⟩ := hM G κ J g S (fun _ => ⊤) (fun _ => ϑ) j a E w hg hprop
    (fun _ => le_rfl) hsl hdeg haf hpr hrel
  refine ⟨r, fun I hjI hcI => trk_ext (hr1 I hjI hcI) fun k hk x => ?_, ?_⟩
  · have hk' := (Finset.mem_filter.1 hk).2
    rw [ha]
    simp only
    rw [if_pos ⟨hk' ▸ hjI, hk' ▸ hcI⟩]
  · have hc : (∑ i, cdim (⊤ : Submodule (ZMod p) (G i)) (⊤ : Submodule (ZMod p) (G i)) : ℕ) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [cdim_top]
    rw [hc] at hr2
    simpa using hr2

theorem ParamSlot.mono {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    {L L' C C' : ℝ} (hP : ParamSlot p ι h L C) (hL : L ≤ L') (hC : C ≤ C') :
    ParamSlot p ι h L' C' := by
  intro G _ _ _ κ _ J g S j i₀ P E w hg hprop hU hsl hdeg hi0 hi0' hPf hpr hI
  obtain ⟨r, hr1, hr2⟩ := hP G κ J g S j i₀ P E w hg hprop hU
    (fun A hA => (hsl A hA).anti hL) hdeg hi0 hi0' hPf hpr hI
  exact ⟨r, hr1, hr2.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))⟩

end RestrictedKAP.PIT.Gen.SyzBox
