module

public import RestrictedKAP.PIT.GenSyzBoxMain
public import RestrictedKAP.PIT.GenCoreR7

/-!
# The syzygy bound on a box, part 8: `SyzBoxStmt` from the inputs

[U] = `halving_UH.tex`, Theorem 3.1.  No `sorry`.

* `SyzBox.slope_sub`, `SyzBox.idl_sub` : reindexing a list by its active generators.
* `SyzBox.syzBoxAt_of_inputs` : `Cert.SyzBoxAt p d L C_syz` (the syzygy bound for the active
  generators of a system on a box `K`) from `syz_top` on the spaces `K_i`
  (restriction to the box, extension by projections, [G, Lemma 3.1]).
* `SyzBox.syzBoxStmt_of_inputs` : **`Cert.SyzBoxStmt p d`** from `M(d, h)` (`2 ≤ h < d`,
  `Gen14.MFull`), the bounded presentation `BPStmt p d` ([H, Proposition 4.2]) and the one-sided
  presentation `OSStmt p d` ([R, Lemma 3.3] on fewer than `d` slots).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

@[expose] public noncomputable section

open scoped BigOperators

namespace RestrictedKAP.PIT.Gen.SyzBox
open Module RestrictedKAP.PIT RestrictedAPInverse RestrictedKAP.PIT.Gen14 RestrictedKAP.PIT.GenFree
open RestrictedKAP.PIT.Gen RestrictedKAP.PIT.Gen.Cert

section Reindex

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] {θ : Type} [Fintype θ] [DecidableEq θ]
  {J : θ → Finset ι} {g : θ → (∀ i, G i) → ZMod p} {act : Finset θ} {A : Finset ι}
  {U : Bx p G}

theorem idl_sub {β : (∀ i, G i) → ZMod p}
    (h : β ∈ Idl (fun k : {k // k ∈ act} => J k.1) (fun k => g k.1) Finset.univ A U) :
    β ∈ Idl J g act A U := by
  classical
  obtain ⟨ψ, hψ, hx⟩ := h
  exact idl_of_finset (Finset.univ.filter fun k : {k // k ∈ act} => J k.1 ⊆ A) Subtype.val ψ
    (fun k hk => ⟨k.2, (Finset.mem_filter.1 hk).2,
      hψ k (Finset.mem_univ k) (Finset.mem_filter.1 hk).2⟩) hx

/-- The list of the active generators, indexed by itself, has the slopes of the list. -/
theorem slope_sub {L : ℝ} (h : Slope J g act A U L) :
    Slope (fun k : {k // k ∈ act} => J k.1) (fun k => g k.1) Finset.univ A U L := by
  classical
  intro W' hW' hpos
  set ext0 : ({k // k ∈ act} → ZMod p) →ₗ[ZMod p] (θ → ZMod p) :=
    Function.ExtendByZero.linearMap (ZMod p) (ZMod p) (Subtype.val : {k // k ∈ act} → θ) with hext0
  have hval : ∀ (c : {k // k ∈ act} → ZMod p) (k : {k // k ∈ act}), ext0 c k.1 = c k := by
    intro c k
    rw [hext0, Function.ExtendByZero.linearMap_apply]
    exact Subtype.val_injective.extend_apply c 0 k
  have hout : ∀ (c : {k // k ∈ act} → ZMod p) (k : θ), k ∉ act → ext0 c k = 0 := by
    intro c k hk
    rw [hext0, Function.ExtendByZero.linearMap_apply, Function.extend_apply']
    · rfl
    · rintro ⟨a, rfl⟩
      exact hk a.2
  have hinj : Function.Injective ext0 := by
    intro c c' hcc
    funext k
    rw [← hval c k, ← hval c' k, hcc]
  set W : Submodule (ZMod p) (θ → ZMod p) := W'.map ext0 with hW
  have hfr : finrank (ZMod p) W = finrank (ZMod p) W' :=
    (Submodule.equivMapOfInjective ext0 hinj W').finrank_eq.symm
  have hWA : ∀ c ∈ W, ∀ k, ¬ (k ∈ act ∧ J k = A) → c k = 0 := by
    intro c hc k hk
    obtain ⟨c', hc', rfl⟩ := Submodule.mem_map.1 hc
    by_cases hka : k ∈ act
    · rw [hval c' ⟨k, hka⟩]
      exact hW' c' hc' ⟨k, hka⟩ fun h' => hk ⟨hka, h'.2⟩
    · exact hout c' k hka
  obtain ⟨c, hc, hr⟩ := h W hWA (by rw [hfr]; exact hpos)
  obtain ⟨c', hc', rfl⟩ := Submodule.mem_map.1 hc
  refine ⟨c', hc', fun r hrel => ?_⟩
  have hlt := hr r ?_
  · rwa [hfr] at hlt
  obtain ⟨β, ε, hβ, hε, he⟩ := hrel
  refine ⟨β, ε, ?_, hε, fun x hx => ?_⟩
  · obtain ⟨ψ, hψ, hβx⟩ := hβ
    refine idl_of_finset ((Finset.univ.filter fun k : {k // k ∈ act} => J k.1 ⊂ A).filter
      fun k => J k.1 ⊆ A) Subtype.val (fun k => ψ k) (fun k hk => ?_) (fun x hx => hβx x hx)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact ⟨Finset.mem_filter.2 ⟨k.2, (Finset.mem_filter.1 h1).2⟩, h2, hψ k h1 h2⟩
  · rw [← he x hx]
    show ∑ k ∈ act, ext0 c' k * g k x = ∑ k : {k // k ∈ act}, c' k * g k.1 x
    rw [← Finset.sum_coe_sort act]
    exact Finset.sum_congr rfl fun k _ => by rw [hval]

end Reindex

theorem BPAt.mono_L {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {L L' C : ℝ}
    (h : BPAt p ι L C) (hL : L ≤ L') : BPAt p ι L' C := by
  intro G _ _ _ κ _ J g S X e h1 h2 h3 h4 h5
  exact h G κ J g S X e h1 h2 (fun A hA => (h3 A hA).anti hL) h4 h5

theorem OSAt.mono_L {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {L L' C : ℝ}
    (h : OSAt p ι L C) (hL : L ≤ L') : OSAt p ι L' C := by
  intro G _ _ _ κ _ J g S j' X e h1 h2 h3 h4 h5
  exact h G κ J g S j' X e h1 h2 (fun A hA => (h3 A hA).anti hL) h4 h5

/-- **The syzygy bound on a box** ([U, Theorem 3.1]) from the inputs, with explicit constants. -/
theorem syzBoxAt_of_inputs {p d : ℕ} [Fact p.Prime] {L CBP COS Csyz : ℝ} (hCBP : 0 ≤ CBP)
    (hCOS : 1 ≤ COS) (hBP : BPAt p (Fin d) L CBP)
    (hOS : ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'], 2 ≤ Fintype.card ι' →
      Fintype.card ι' < d → OSAt p ι' L COS)
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, ϑ ≤ L ∧ MFull p (Fin d) h C ϑ)
    (hCs : (d * COS) ^ d * CBP ≤ Csyz) : SyzBoxAt p d L Csyz := by
  classical
  intro G _ _ _ θ _ _ J g act K hg hsupp hsl s q hsact hq ord hord sel hsel Tσ E w ψ hT hE hψ
    hrel
  have hCs0 : 0 ≤ Csyz := le_trans (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg d)
    (by linarith)) d) hCBP) hCs
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  obtain ⟨π, hπ⟩ := exists_proj K
  letI : ∀ i, Fintype ↥(K i) := fun i => Fintype.ofFinite _
  -- the list of the active generators on the box
  set J' : {k // k ∈ act} → Finset (Fin d) := fun k => J k.1 with hJ'
  set g' : {k // k ∈ act} → (∀ i, K i) → ZMod p := fun k => resF K (g k.1) with hg'd
  set s' : Finset {k // k ∈ act} := Finset.univ.filter fun k => k.1 ∈ s with hs'
  set up : Finset {k // k ∈ act} → Finset θ :=
    fun σ' => σ'.map (Function.Embedding.subtype _) with hup
  set dn : Finset θ → Finset {k // k ∈ act} := fun σ => σ.subtype (· ∈ act) with hdn
  have hud : ∀ σ', dn (up σ') = σ' := by
    intro σ'
    ext k
    simp [hdn, hup]
  have hdu : ∀ σ : Finset θ, σ ⊆ act → up (dn σ) = σ := fun σ hσ =>
    Finset.subtype_map_of_mem fun k hk => hσ hk
  have hmem_dn : ∀ (σ : Finset θ) (k : {k // k ∈ act}), k ∈ dn σ ↔ k.1 ∈ σ := fun σ k =>
    Finset.mem_subtype
  have hgs : ∀ σ', GSel J' s' ord σ' ↔ GSel J s ord (up σ') := by
    intro σ'
    unfold GSel
    refine and_congr ?_ (and_congr ?_ ?_)
    · constructor
      · intro h k hk
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hk
        exact (Finset.mem_filter.1 (h ha)).2
      · intro h a ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a, h (Finset.mem_map_of_mem _ ha)⟩
    · rw [hup, Finset.card_map]
    · rw [hup, Finset.coe_map]
      exact (Set.InjOn.pairwiseDisjoint_image (Subtype.val_injective.injOn)).symm
  have hrest : ∀ σ', gRest J (up σ') = gRest J' σ' := by
    intro σ'
    unfold gRest
    congr 1
    ext i
    simp [hup, hJ']
  have hselS : ∀ σ ∈ sel, σ ⊆ act := fun σ hσ => ((hsel σ).1 hσ).1.trans hsact
  have hdnsel : ∀ σ ∈ sel, GSel J' s' ord (dn σ) := fun σ hσ =>
    (hgs _).2 (by rw [hdu σ (hselS σ hσ)]; exact (hsel σ).1 hσ)
  have hgf : ∀ k : {k // k ∈ act}, IsFormOn p (J' k) (g' k) := fun k => fo_resF K (hg k.1 k.2)
  have h2' : ∀ k : {k // k ∈ act}, 2 ≤ (J' k).card ∧ (J' k)ᶜ.Nonempty := fun k =>
    hsupp k.1 k.2
  have hne' : ∀ k : {k // k ∈ act}, (J' k).Nonempty := fun k =>
    Finset.card_pos.1 (by have := (h2' k).1; omega)
  have hsl' : ∀ A : Finset (Fin d), 2 ≤ A.card →
      Slope J' g' Finset.univ A (tb p (fun i => ↥(K i))) L := fun A hA =>
    slope_sub (slope_res hπ hg (hsl A hA))
  have hE' : PartitionRankLE p (resF K E) w := by
    obtain ⟨r', hr', Sp, β, γ, hS, hEe⟩ := hE
    exact ⟨r', hr', Sp, fun j => resF K (β j), fun j => resF K (γ j),
      fun j => ⟨(hS j).1, (hS j).2.1, fo_resF K (hS j).2.2.1, fo_resF K (hS j).2.2.2⟩,
      fun y => hEe _⟩
  have hT' : ∀ σ' ∈ sels J' s' ord, IsFormOn p (gRest J' σ') (resF K (Tσ (up σ'))) := by
    intro σ' hσ'
    rw [← hrest]
    exact fo_resF K (hT (up σ') ((hsel _).2 ((hgs σ').1 (mem_sels.1 hσ'))))
  have hrel' : ∀ y : ∀ i, K i,
      ∑ σ' ∈ sels J' s' ord, (∏ k ∈ σ', g' k y) * resF K (Tσ (up σ')) y - resF K E y =
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ s'), g' k y * resF K (ψ k.1) y := by
    intro y
    have hx : InBox K (fun i => ((y i : K i) : G i)) := fun i => (y i).2
    have h0 := hrel _ hx
    have hLs : ∑ σ' ∈ sels J' s' ord, (∏ k ∈ σ', g' k y) * resF K (Tσ (up σ')) y =
        ∑ σ ∈ sel, (∏ k ∈ σ, g k (fun i => ((y i : K i) : G i))) *
          Tσ σ (fun i => ((y i : K i) : G i)) := by
      refine Finset.sum_nbij' up dn ?_ ?_ ?_ ?_ ?_
      · intro σ' h
        exact (hsel _).2 ((hgs σ').1 (mem_sels.1 h))
      · intro σ h
        exact mem_sels.2 (hdnsel σ h)
      · intro σ' _
        exact hud σ'
      · intro σ h
        exact hdu σ (hselS σ h)
      · intro σ' _
        show (∏ k ∈ σ', g k.1 (fun i => ((y i : K i) : G i))) * _ =
          (∏ k ∈ σ'.map (Function.Embedding.subtype _), g k (fun i => ((y i : K i) : G i))) * _
        rw [Finset.prod_map]
        rfl
    have hRs : ∑ k ∈ Finset.univ.filter (fun k => k ∉ s'), g' k y * resF K (ψ k.1) y =
        ∑ k ∈ q, g k (fun i => ((y i : K i) : G i)) * ψ k (fun i => ((y i : K i) : G i)) := by
      have hqmap : q = (Finset.univ.filter (fun k : {k // k ∈ act} => k ∉ s')).map
          (Function.Embedding.subtype _) := by
        ext k
        rw [hq, Finset.mem_map]
        constructor
        · rintro ⟨h1, h3⟩
          exact ⟨⟨k, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h =>
            h3 (Finset.mem_filter.1 h).2⟩, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.2, fun h => (Finset.mem_filter.1 ha).2
            (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)⟩
      rw [hqmap, Finset.sum_map]
      rfl
    rw [hLs, hRs]
    exact h0
  obtain ⟨ε', hτ', hEff'⟩ := syz_top hCBP hCOS hBP hOS hM hgf h2' hsl' s' ord hord
    (fun σ' => resF K (Tσ (up σ'))) (resF K E) w (fun k => resF K (ψ k.1)) hT' hE'
    (fun k => fo_resF K (hψ k.1)) hrel'
  refine ⟨fun σ => extF π (fun y => resF K (Tσ σ) y - ε' (dn σ) y),
    fun σ => extF π (ε' (dn σ)), fun σ hσ => ⟨?_, fun x hx => ?_⟩, fun Q hQc => ?_⟩
  · have h1 : (fun y => resF K (Tσ (up (dn σ))) y - ε' (dn σ) y) ∈
        Idl J' g' Finset.univ (gRest J' (dn σ)) (tb p (fun i => ↥(K i))) :=
      hτ' (dn σ) (mem_sels.2 (hdnsel σ hσ))
    have e1 := hrest (dn σ)
    rw [hdu σ (hselS σ hσ)] at e1
    rw [hdu σ (hselS σ hσ), ← e1] at h1
    exact idl_ext hπ hg (idl_sub h1)
  · have hdnx : (fun i => ((π i (x i) : K i) : G i)) = x :=
      funext fun i => congrArg Subtype.val (hπ i ⟨x i, hx i⟩)
    show Tσ σ x = (Tσ σ (fun i => ((π i (x i) : K i) : G i)) -
      ε' (dn σ) (fun i => π i (x i))) + ε' (dn σ) (fun i => π i (x i))
    rw [hdnx]
    ring
  · by_cases hpat : IsPat Q
    · obtain ⟨n, Q₁, D₁, β', γ', hn, hsh, heq⟩ := hEff' Q hpat hQc
      refine ⟨n, Q₁, D₁, fun b σ => extF π (β' b (dn σ)), fun b σ => extF π (γ' b (dn σ)),
        ?_, fun b => ⟨(hsh b).1, (hsh b).2.1, (hsh b).2.2.1, (hsh b).2.2.2.1,
          fun σ => fo_extF π ((hsh b).2.2.2.2.1 _), fun σ => fo_extF π ((hsh b).2.2.2.2.2 _)⟩,
        fun σ hσ himg x hx => ?_⟩
      · exact hn.trans (mul_le_mul_of_nonneg_right hCs hw0)
      · have hsel' : dn σ ∈ selOf J' s' Q := by
          refine mem_selOf.2 ⟨(hdnsel σ hσ).1, gSel_inj hne' (hdnsel σ hσ), ?_⟩
          rw [← himg]
          ext X
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact ⟨k.1, (hmem_dn σ k).1 hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨⟨k, hselS σ hσ hk⟩, (hmem_dn σ _).2 hk, rfl⟩
        have hf1 : ∀ (Q₀ : Finset (Finset (Fin d))),
            dn (σ.filter fun k => J k ∈ Q₀) = (dn σ).filter fun k => J' k ∈ Q₀ := by
          intro Q₀
          ext k
          simp only [hmem_dn, Finset.mem_filter, hJ']
        have hf2 : ∀ (Q₀ : Finset (Finset (Fin d))),
            dn (σ.filter fun k => J k ∉ Q₀) = (dn σ).filter fun k => J' k ∉ Q₀ := by
          intro Q₀
          ext k
          simp only [hmem_dn, Finset.mem_filter, hJ']
        show ε' (dn σ) (fun i => π i (x i)) =
          ∑ b, β' b (dn (σ.filter fun k => J k ∈ Q₁ b)) (fun i => π i (x i)) *
            γ' b (dn (σ.filter fun k => J k ∉ Q₁ b)) (fun i => π i (x i))
        rw [heq (dn σ) hsel' _]
        exact Finset.sum_congr rfl fun b _ => by rw [hf1, hf2]
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun b => b.elim0,
        fun σ hσ himg => absurd (himg ▸ gSel_pat ((hsel σ).1 hσ)) hpat⟩
      simpa using mul_nonneg hCs0 hw0

/-- **`Cert.SyzBoxStmt p d`** ([U, Theorem 3.1] on a box) from `M(d, h)` (`2 ≤ h < d`), the
bounded presentation at arity `d` and the one-sided presentation on fewer than `d` slots. -/
theorem syzBoxStmt_of_inputs {p d : ℕ} [Fact p.Prime]
    (hM : ∀ h, 2 ≤ h → h < d → ∃ C ϑ : ℝ, MFull p (Fin d) h C ϑ)
    (hBP : BPStmt p d) (hOS : OSStmt p d) : SyzBoxStmt p d := by
  classical
  obtain ⟨LBP, CBP, hLBP, hCBP, hBPa⟩ := hBP
  obtain ⟨LOS, COS, hLOS, hCOS, hOSa⟩ := hOS
  have hM' : ∀ h, ∃ C ϑ : ℝ, 2 ≤ h → h < d → MFull p (Fin d) h C ϑ := by
    intro h
    by_cases hh : 2 ≤ h ∧ h < d
    · obtain ⟨C, ϑ, hCϑ⟩ := hM h hh.1 hh.2
      exact ⟨C, ϑ, fun _ _ => hCϑ⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  choose C ϑ hCϑ using hM'
  set thr : ℝ := ∑ h ∈ Finset.range d, |ϑ h| with hthr
  have hϑ : ∀ h, h < d → ϑ h ≤ thr := fun h hh =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun h => |ϑ h|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hh))
  set L : ℝ := max (max LBP LOS) (max 1 thr) with hL
  have hL1 : LBP ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL2 : LOS ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL3 : (1 : ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL4 : thr ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine syzBoxStmt_iff.2 ⟨L, max 1 ((d * COS) ^ d * CBP), hL3, le_max_left _ _, ?_⟩
  exact syzBoxAt_of_inputs (by linarith) hCOS (hBPa.mono_L hL1)
    (fun ι' _ _ h2 hd => (hOSa ι' h2 hd).mono_L hL2)
    (fun h h2 hh => ⟨C h, ϑ h, (hϑ h hh).trans hL4, hCϑ h h2 hh⟩) (le_max_right _ _)

end RestrictedKAP.PIT.Gen.SyzBox
