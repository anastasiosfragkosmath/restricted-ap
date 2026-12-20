module

public import RestrictedKAP.PIT.GenVS10

/-!
# Relabelling of the slots for `RPU`

* `unInd_pull`, `reg_down`, `trk_push` : transport along a bijection `e : Fin q → ι`.
* `RPU.transfer` : `RPU p (Fin d) h L b → |ι| = d → RPU p ι h L b`.

No `sorry`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert RestrictedKAP.PIT.GenRIn

section Transport

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {q : ℕ} {e : Fin q → ι}
  {κ : Type} {J : κ → Finset ι} {g : κ → (∀ i, G i) → ZMod p}

theorem preT_compl [Fintype ι] (B : Finset ι) : (preT e B)ᶜ = preT e Bᶜ := by
  ext a
  simp [preT]

theorem compl_image' [Fintype ι] (he : Function.Injective e) (hs : Function.Surjective e)
    (B' : Finset (Fin q)) : (B'.image e)ᶜ = (B'ᶜ).image e := by
  ext i
  obtain ⟨a, rfl⟩ := hs i
  simp [he.eq_iff]

theorem upT_dnT_all (he : Function.Injective e) (hs : Function.Surjective e)
    {π : ∀ i, G i →ₗ[ZMod p] tb p G i} (hπ : ∀ i (y : tb p G i), π i (y : G i) = y)
    (x : ∀ i, G i) : upT e (dnT π e x) = x := by
  funext i
  obtain ⟨a, rfl⟩ := hs i
  exact upT_dnT he hπ x a Submodule.mem_top

theorem unInd_pull (he : Function.Injective e) (hs : Function.Surjective e)
    {π : ∀ i, G i →ₗ[ZMod p] tb p G i} (hπ : ∀ i (y : tb p G i), π i (y : G i) = y)
    {S : Finset κ} (hU : UnInd J g S (tb p G)) :
    UnInd (Jt e J) (gt e g) S (tb p _) := by
  intro a c hc h0
  refine hU (e a) c (fun k hk => hc k fun hk' => hk ⟨hk'.1, ?_⟩) (fun x _ => ?_)
  · ext i
    obtain ⟨b, rfl⟩ := hs i
    have := Finset.ext_iff.1 hk'.2 b
    rw [mem_preT, Finset.mem_singleton] at this
    rw [this, Finset.mem_singleton, he.eq_iff]
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h0 (dnT π e x) (onS_top _ _))
    show c k * g k x = c k * g k (upT e (dnT π e x))
    rw [upT_dnT_all he hs hπ]

theorem reg_down [DecidableEq κ] (he : Function.Injective e) (hs : Function.Surjective e)
    {π : ∀ i, G i →ₗ[ZMod p] tb p G i} (hπ : ∀ i (y : tb p G i), π i (y : G i) = y)
    {T : Finset κ} {k₀ : κ} (hg : ∀ k ∈ T, IsFormOn p (J k) (g k)) (hR : Reg J g T k₀) :
    Reg (Jt e J) (gt e g) T k₀ := by
  classical
  intro I' hkI b' hb' hmem
  have hJk : (preT e (J k₀)).image e = J k₀ :=
    image_preT (A := J k₀) (fun i _ => hs i) (Finset.Subset.refl _)
  have e1 : (I' \ Jt e J k₀).image e = I'.image e \ J k₀ := by
    show (I' \ preT e (J k₀)).image e = _
    rw [Finset.image_sdiff _ _ he, hJk]
  have h1 := idl_push he hπ (fun k hk => hg k (Finset.mem_of_mem_erase hk))
    (fun k _ i _ => hs i) hmem
  have h2 := hR (I'.image e) (by rw [← hJk]; exact Finset.image_subset_image hkI)
    (fun x => b' (dnT π e x)) (by have := fo_push he π hb'; rwa [e1] at this)
    (idl_congr h1 fun x _ => by
      show g k₀ x * _ = g k₀ (upT e (dnT π e x)) * _
      rw [upT_dnT_all he hs hπ])
  have h3 := idl_pull (e := e) he h2
  rw [preT_sdiff, preT_image he] at h3
  refine idl_congr h3 fun y _ => ?_
  show b' y = b' (dnT π e (upT e y))
  rw [dnT_upT he hπ]

theorem trk_push [Fintype ι] (he : Function.Injective e) (hs : Function.Surjective e)
    {π : ∀ i, G i →ₗ[ZMod p] tb p G i} (hπ : ∀ i (y : tb p G i), π i (y : G i) = y)
    {Os : Finset κ} (hg : ∀ k ∈ Os, IsFormOn p (J k) (g k)) {I : Finset ι} {T : Finset κ}
    {P : κ → (∀ i, G i) → ZMod p} {r : ℕ}
    (h : TrkLE (Jt e J) (gt e g) Os (preT e I) (tb p _) T
      (fun k (y : ∀ a, tb p G (e a)) => P k (upT e y)) r) :
    TrkLE J g Os I (tb p G) T P r := by
  classical
  obtain ⟨r0, h0, C, b, γ, Q, hC, hQ, hP⟩ := h
  have hI : ((preT e I)ᶜ).image e = Iᶜ := by
    rw [← compl_image' he hs, image_preT (A := I) (fun i _ => hs i) (Finset.Subset.refl _)]
  refine ⟨r0, h0, fun s => (C s).image e, fun s k x => b s k (dnT π e x),
    fun s x => γ s (dnT π e x), fun k x => Q k (dnT π e x), fun s => ?_, fun k hk => ?_,
    fun k hk x _ => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC s
    refine ⟨h1.image e, ?_, fun k => ?_, fo_push he π h4⟩
    · rw [← hI]; exact Finset.image_subset_image h2
    · rw [← hI, ← Finset.image_sdiff _ _ he]; exact fo_push he π (h3 k)
  · have := idl_push he hπ hg (fun k _ i _ => hs i) (hQ k hk)
    rwa [hI] at this
  · have := hP k hk (dnT π e x) (onS_top _ _)
    simp only [upT_dnT_all he hs hπ] at this
    exact this

end Transport

/-- Relabelling of the slots. -/
theorem RPU.transfer {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {h : ℕ} {L b : ℝ} (hc : Fintype.card ι = d) (hR : RPU p (Fin d) h L b) : RPU p ι h L b := by
  classical
  intro G _ _ _ κ _ _ J g S j Os Bq P θ _ A γ Γ hg hprop hU hsl hdeg hOs hBq hP hγ hrel hreg
    I hjI hcI
  obtain ⟨eqv0⟩ := Fintype.card_eq.1
    (by simpa using hc.symm : Fintype.card (Fin d) = Fintype.card ι)
  set eqv : Fin d ≃ ι := eqv0 with heqv
  have he : Function.Injective (fun a => eqv a) := eqv.injective
  have hs : Function.Surjective (fun a => eqv a) := eqv.surjective
  have hJ : ∀ k ∈ S, ∀ i ∈ J k, ∃ a, (fun a => eqv a) a = i := fun k _ i _ => hs i
  obtain ⟨π, hπ⟩ := exists_proj (tb p G)
  letI : ∀ a, Fintype ↥(tb p G (eqv a)) := fun a => Fintype.ofFinite _
  have hcard : ∀ B : Finset ι, (preT (fun a => eqv a) B).card = B.card := fun B =>
    card_preT he (A := B) (fun i _ => hs i) (Finset.Subset.refl _)
  have hjm : ∀ B : Finset ι, eqv.symm j ∈ preT (fun a => eqv a) B ↔ j ∈ B := fun B => by
    rw [mem_preT]; simp
  have hne : ∀ B : Finset ι, B.Nonempty → (preT (fun a => eqv a) B).Nonempty := fun B hB =>
    Finset.card_pos.1 (by rw [hcard]; exact Finset.card_pos.2 hB)
  have hnu : ∀ B : Finset ι, B ≠ Finset.univ → preT (fun a => eqv a) B ≠ Finset.univ :=
    fun B hB hu => hB (by
      rw [Finset.eq_univ_iff_forall]
      intro i
      obtain ⟨a, rfl⟩ := hs i
      exact mem_preT.1 (hu ▸ Finset.mem_univ a))
  have hmk : ∀ k, (eqv.symm j ∈ preT (fun a => eqv a) (J k) ∧
      (preT (fun a => eqv a) (J k)).card = h) ↔ (j ∈ J k ∧ (J k).card = h) := fun k => by
    rw [hjm, hcard]
  obtain ⟨r, hr, ht⟩ := hR (fun a => ↥(tb p G (eqv a))) κ
    (fun k => preT (fun a => eqv a) (J k))
    (fun k y => g k (upT (K := tb p G) (fun a => eqv a) y)) S (eqv.symm j) Os Bq
    (fun k y => P k (upT (K := tb p G) (fun a => eqv a) y)) θ
    (fun a => preT (fun a => eqv a) (A a))
    (fun a y => γ a (upT (K := tb p G) (fun a => eqv a) y))
    (fun a y => Γ a (upT (K := tb p G) (fun a => eqv a) y))
    (fun k hk => fo_pull he (hg k hk))
    (fun k hk => ⟨hne _ (hprop k hk).1, hnu _ (hprop k hk).2⟩)
    (unInd_pull he hs hπ hU)
    (fun A' hA' => by
      refine slope_pull he hπ hg hJ (hsl (A'.image fun a => eqv a) ?_)
      rwa [Finset.card_image_of_injective _ he])
    (fun k hk hj => by rw [hcard]; exact hdeg k hk ((hjm _).1 hj))
    (fun k hk => ⟨(hOs k hk).1, fun hj => (hOs k hk).2 ((hjm _).1 hj)⟩)
    (fun k hk => ⟨(hBq k hk).1, by
      rcases (hBq k hk).2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨(hjm _).2 h1.1, by rw [hcard]; exact h1.2⟩⟩)
    (fun k hk hj hc' => by
      obtain ⟨h1, h2⟩ := hP k hk ((hjm _).1 hj) (by rw [← hcard]; exact hc')
      rw [preT_compl]
      exact ⟨fo_pull he h1, idl_pull he h2⟩)
    (fun a => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hγ a
      refine ⟨hne _ h1, hnu _ h2, fo_pull he h3, ?_, ?_⟩
      · refine idl_mono (fun k hk _ => ?_) (fun _ => le_rfl) (idl_pull (e := fun a => eqv a) he h4)
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨hk1, fun hm => hk2 ((hmk k).1 hm)⟩
      · rw [preT_compl]
        exact fo_pull he h5)
    (by
      have := idl_pull (e := fun a => eqv a) he hrel
      rw [preT_univ (fun a => Finset.mem_univ _)] at this
      refine idl_congr this fun y _ => ?_
      beta_reduce
      congr 1
      refine Finset.sum_congr (Finset.filter_congr fun k _ => hmk k) fun k _ => rfl)
    (fun T hT hTne => by
      obtain ⟨k, hk, hRk⟩ := hreg T (fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 (hT hk)
        exact Finset.mem_filter.2 ⟨hk1, fun hm => hk2 ((hmk k).2 hm)⟩) hTne
      exact ⟨k, hk, reg_down he hs hπ
        (fun k hk => hg k (Finset.mem_filter.1 (hT hk)).1) hRk⟩)
    (preT (fun a => eqv a) I) ((hjm I).2 hjI) (by rw [hcard]; exact hcI)
  refine ⟨r, hr, ?_⟩
  refine trk_push he hs hπ (fun k hk => hg k (hOs k hk).1) (ht.mono (Finset.Subset.refl _)
    (fun k hk => ?_) (fun _ => le_rfl) le_rfl)
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨hk1, by rw [hk2]⟩

end RestrictedKAP.PIT.Gen.SyzBox
