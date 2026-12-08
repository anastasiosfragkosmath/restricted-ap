module

public import RestrictedAPInverse.Mil26E.ConnLayers3
public import RestrictedAPInverse.Mil26E.QuasiRest
public import RestrictedAPInverse.Fourier.Basic

/-!
# [Mil26] §4: the claim on good slices

Claim `claim-good-slices` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L898-L908): `claim_good_slices`.

For `Y ⊆ V^{(I^c)} ∩ U^{(I^c)}` the set of slices `y_{I^c}` where
* (i) `α` is `η^{1/4}`-quasirandom with respect to `(β_y, γ_y)` (this is `quasirandomrest`, with `J = I^c`), and
* (ii) `{α ≠ 0} ∩ V_y ∩ U_y` is non-empty and connected.

Representation (as in `QuasiRest.lean`): a slice `y_{I^c}` is represented by a full point `y` (everything below depends
only on `y_{I^c}`), so counts of slices become counts of full points, and the printed bound `p^{2r} √η |G_{I^c}|` becomes
`p^{2r} √η |G_{[k]}|`. "Connected" is `NearIn` of bounded length between points of the set agreeing outside `I`
(the set is invariant under changing the coordinates outside `I`).

Steps that the source does not print, proved here:
* the quasirandomness of every nonzero multiple `c α` (`isQuasirandomWrt_smul`; the layers lemma needs `α` as a map
  `G → F_p^1`, whose nonzero combinations are the multiples `c α`): rescale one coordinate of `I`;
* the joining of the layers `{α = μ}`, `μ ≠ 0`: rescaling one coordinate of `I` by `μ'/μ` is a single move that carries
  the layer `{α = μ}` onto `{α = μ'}` (it preserves the components of `β_y, γ_y`, which are linear in each coordinate of
  their support, and the constant components vanish for `y ∈ V^{(I^c)} ∩ U^{(I^c)}`);
* `I ≠ ∅` (`form_nonempty_of_qr`).

Deviation: the hypothesis is `η ≤ p^{-C(r+1)}`. The printed claim has `p^{-Cr}`, which is vacuous at `r = 0`: there `η`
may be any number in `(0, 1]`, and the connectedness lemma, which needs `η^{1/4}` below a power of `p`, is out of reach
(at `η = 1` itself the size bound makes the claim trivial). The proposition assumes `η ≤ p^{-C(r+1)}`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Smul

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

/-- Scaling the coordinate `i₀` by a nonzero scalar, as an equivalence of the product. -/
def scaleAt (i₀ : ι) (c : ZMod p) (hc : c ≠ 0) : (∀ i, G i) ≃ (∀ i, G i) where
  toFun x := Function.update x i₀ (c • x i₀)
  invFun x := Function.update x i₀ (c⁻¹ • x i₀)
  left_inv x := by
    simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv x := by
    simp [smul_smul, mul_inv_cancel₀ hc]

lemma scaleAt_apply (i₀ : ι) (c : ZMod p) (hc : c ≠ 0) (x : ∀ i, G i) :
    scaleAt i₀ c hc x = Function.update x i₀ (c • x i₀) := rfl

lemma _root_.RestrictedAPInverse.IsFormOn.scaleAt_mem {S : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) {i₀ : ι} (hi : i₀ ∈ S) (c : ZMod p) (hc : c ≠ 0) (x : ∀ i, G i) :
    f (scaleAt i₀ c hc x) = c * f x := by
  rw [scaleAt_apply, hf.map_update_smul hi x c (x i₀)]
  simp

lemma _root_.RestrictedAPInverse.IsFormOn.scaleAt_notMem {S : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) {i₀ : ι} (hi : i₀ ∉ S) (c : ZMod p) (hc : c ≠ 0) (x : ∀ i, G i) :
    f (scaleAt i₀ c hc x) = f x := by
  refine hf.1 _ _ fun i hiS => ?_
  have : i ≠ i₀ := fun h => hi (h ▸ hiS)
  simp [scaleAt_apply, Function.update_of_ne this]

/-- A form `α` on `I` that is quasirandom with respect to `β` has all its nonzero multiples quasirandom with respect to
`β` (rescale a coordinate of `I`). -/
lemma isQuasirandomWrt_smul {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {i₀ : ι}
    (hi : i₀ ∈ I) {η : ℝ} {β : MixedLinearMap p G r} (hqr : IsQuasirandomWrt p η α β) (c : ZMod p)
    (hc : c ≠ 0) : IsQuasirandomWrt p η (fun x => c * α x) β := by
  intro μ
  have h := hqr (fun j => if i₀ ∈ β.supp j then c⁻¹ * μ j else μ j)
  rw [← Fintype.expect_equiv (scaleAt i₀ c hc) (fun x : ∀ i, G i =>
      ep p (c * α x + ∑ j, μ j * β.comp j x)) (fun y : ∀ i, G i =>
      ep p (α y + ∑ j, (if i₀ ∈ β.supp j then c⁻¹ * μ j else μ j) * β.comp j y)) ?_] at h
  · exact h
  · intro x
    congr 1
    rw [hα.scaleAt_mem hi c hc x]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i₀ ∈ β.supp j
    · rw [if_pos hj, (β.isFormOn j).scaleAt_mem hj c hc x]
      field_simp
    · rw [if_neg hj, (β.isFormOn j).scaleAt_notMem hj c hc x]

end Smul

section Good

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {r : ℕ}

lemma connC_mono : Monotone connC := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n with _ | _ | n
  · simp [connC]
  · simp [connC]
  · rw [show n + 1 + 1 + 1 = (n + 1) + 2 from rfl]
    simp only [connC]
    omega

lemma subZeroSet_append (β γ : MixedLinearMap p G r) (I : Finset ι) :
    (β.append γ).subZeroSet I = β.subZeroSet I ∩ γ.subZeroSet I := by
  ext x
  simp only [MixedLinearMap.subZeroSet, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have e1 : (β.append γ).supp (Fin.castAdd r j) = β.supp j := Fin.append_left _ _ _
      have e2 : (β.append γ).comp (Fin.castAdd r j) = β.comp j := Fin.append_left _ _ _
      have := h (Fin.castAdd r j) (by rwa [e1])
      rwa [e2] at this
    · have e1 : (β.append γ).supp (Fin.natAdd r j) = γ.supp j := Fin.append_right _ _ _
      have e2 : (β.append γ).comp (Fin.natAdd r j) = γ.comp j := Fin.append_right _ _ _
      have := h (Fin.natAdd r j) (by rwa [e1])
      rwa [e2] at this
  · rintro ⟨h₁, h₂⟩ j
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · have e1 : (β.append γ).supp (Fin.castAdd r j) = β.supp j := Fin.append_left _ _ _
      have e2 : (β.append γ).comp (Fin.castAdd r j) = β.comp j := Fin.append_left _ _ _
      rw [e2]; exact h₁ j (by rwa [e1] at hj)
    · have e1 : (β.append γ).supp (Fin.natAdd r j) = γ.supp j := Fin.append_right _ _ _
      have e2 : (β.append γ).comp (Fin.natAdd r j) = γ.comp j := Fin.append_right _ _ _
      rw [e2]; exact h₂ j (by rwa [e1] at hj)

/-- A form on the empty set is constant, hence not quasirandom (at `η ≤ 1`): `I ≠ ∅`. -/
lemma form_nonempty_of_qr {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {η : ℝ}
    (hη1 : η ≤ 1) {B : MixedLinearMap p G r} (hq : IsQuasirandomWrt p η α B) : I.Nonempty := by
  by_contra hIe
  rw [Finset.not_nonempty_iff_eq_empty] at hIe
  have h0 := hq 0
  have hconst : ∀ x : ∀ i, G i, α x = α 0 := fun x => hα.1 _ _ (fun i hi => by simp [hIe] at hi)
  have : ‖𝔼 x : ∀ i, G i, ep p (α x + ∑ j, (0 : Fin r → ZMod p) j * B.comp j x)‖ = 1 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hconst]
    rw [Finset.expect_const Finset.univ_nonempty]
    exact norm_ep p _
  linarith

/-- The set `{α ≠ 0} ∩ V_y ∩ U_y` of the claim, as a set of full points (`V_y ∩ U_y` is the zero set of the slice of
`β.append γ` at `I^c`). -/
def goodSet (α : (∀ i, G i) → ZMod p) (β γ : MixedLinearMap p G r) (I : Finset ι) (y : ∀ i, G i) :
    Set (∀ i, G i) :=
  {z | α z ≠ 0 ∧ z ∈ ((β.append γ).slice Iᶜ y).zeroSet}

/-- Items (i) and (ii) of the claim at the slice `y`: (i) quasirandomness of the slice of `α`; (ii) the set `goodSet` is
non-empty and connected (two of its points agreeing outside `I` are joined by at most `(|I|+2)²+1` single-coordinate
moves inside it). -/
def GoodSlice (η : ℝ) (α : (∀ i, G i) → ZMod p) (β γ : MixedLinearMap p G r) (I : Finset ι)
    (y : ∀ i, G i) : Prop :=
  IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => α (Iᶜ.piecewise y z)) ((β.append γ).slice Iᶜ y) ∧
    (goodSet α β γ I y).Nonempty ∧
    ∀ x ∈ goodSet α β γ I y, ∀ x' ∈ goodSet α β γ I y, (∀ i ∉ I, x i = x' i) →
      NearIn (goodSet α β γ I y) ((I.card + 2) ^ 2 + 1) x x'

/-- Item (ii) from item (i): a slice `y ∈ V^{(I^c)} ∩ U^{(I^c)}` where the slice of `α` is `η^{1/4}`-quasirandom is good
(`η ≤ p^{-C(r+1)}`, `C ≥ 8 connC |ι|`). -/
lemma goodSlice_of_quasirandom {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α)
    (β γ : MixedLinearMap p G r) {η : ℝ} (hη0 : 0 < η) {C : ℕ} (hC : 8 * connC (Fintype.card ι) ≤ C)
    (hη : η ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹) {y : ∀ i, G i} (hyβ : y ∈ β.subZeroSet Iᶜ)
    (hyγ : y ∈ γ.subZeroSet Iᶜ)
    (hq : IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => α (Iᶜ.piecewise y z)) ((β.append γ).slice Iᶜ y)) :
    GoodSlice η α β γ I y := by
  refine ⟨hq, ?_⟩
  set B := (β.append γ).slice Iᶜ y with hB
  have hαy : (fun z => α (Iᶜ.piecewise y z)) = α := by
    funext z
    refine hα.1 _ _ fun i hi => ?_
    exact Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hi)
  rw [hαy] at hq
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set m := I.card with hm
  have hmle : m ≤ Fintype.card ι := Finset.card_le_univ _
  have hη' : η ^ (1 / 4 : ℝ) ≤ ((p : ℝ) ^ (connC m * (1 + (r + r) + 1)))⁻¹ := by
    have h1 := rpow_quarter_le (p := p) hη0 (C := 4 * connC (Fintype.card ι)) (C' := connC (Fintype.card ι))
      (n := 2 * (r + 1)) le_rfl (hη.trans (by
        apply inv_anti₀ (by positivity)
        refine pow_le_pow_right₀ hp1 ?_
        nlinarith))
    refine h1.trans ?_
    apply inv_anti₀ (by positivity)
    refine pow_le_pow_right₀ hp1 ?_
    have : 1 + (r + r) + 1 = 2 * (r + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (connC_mono hmle)
  have hρ : ∀ l : Fin 1, IsFormOn p I ((fun _ : Fin 1 => α) l) := fun _ => hα
  have hBsupp : ∀ j, B.supp j ⊆ I := fun j i hi => by simpa using (Finset.mem_sdiff.1 hi).2
  have hBc : ∀ j, B.supp j = ∅ → ∀ x, B.comp j x = 0 := by
    intro j hj x
    have hsub : (β.append γ).supp j ⊆ Iᶜ := by
      intro i hi
      by_contra hni
      have : i ∈ B.supp j := Finset.mem_sdiff.2 ⟨hi, hni⟩
      rw [hj] at this
      exact Finset.notMem_empty i this
    have hy : y ∈ (β.append γ).subZeroSet Iᶜ := by
      rw [subZeroSet_append]; exact ⟨hyβ, hyγ⟩
    have := hy j hsub
    show (β.append γ).comp j (Iᶜ.piecewise y x) = 0
    rw [← this]
    refine ((β.append γ).isFormOn j).1 _ _ fun i hi => ?_
    exact Finset.piecewise_eq_of_mem _ _ _ (hsub hi)
  have hI : I.Nonempty := by
    have hη1 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hη0.le (hη.trans (by
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ hp1)) (by norm_num)
    exact form_nonempty_of_qr hα hη1 hq
  obtain ⟨i₀, hi₀⟩ := hI
  have hqm : IsQuasirandomMapWrt p (η ^ (1 / 4 : ℝ)) (fun _ : Fin 1 => α) B := by
    intro μ hμ
    have hμ0 : μ 0 ≠ 0 := fun h => hμ (funext fun l => by
      have : l = 0 := Subsingleton.elim _ _
      rw [this, h]; rfl)
    simpa using isQuasirandomWrt_smul hα hi₀ hq (μ 0) hμ0
  have hC' := connAux_connC p G m I rfl 1 (r + r) (fun _ => α) B hρ hBsupp hBc (η ^ (1 / 4 : ℝ))
    (Real.rpow_pos_of_pos hη0 _) hη' hqm
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨x, hx⟩, -⟩ := hC' (fun _ => 1)
    exact ⟨x, by have := hx.1 0; simp only at this; rw [this]; exact one_ne_zero, hx.2⟩
  · intro x hx x' hx' hagree
    obtain ⟨hxα, hxB⟩ := hx
    obtain ⟨hx'α, hx'B⟩ := hx'
    have hc : α x' / α x ≠ 0 := div_ne_zero hx'α hxα
    set c := α x' / α x with hcdef
    set z := scaleAt i₀ c hc x with hz
    have hzα : α z = α x' := by
      rw [hz, hα.scaleAt_mem hi₀ c hc x, hcdef]; field_simp
    have hzB : z ∈ B.zeroSet := by
      intro j
      by_cases hj : i₀ ∈ B.supp j
      · rw [hz, (B.isFormOn j).scaleAt_mem hj c hc x, hxB j, mul_zero]
      · rw [hz, (B.isFormOn j).scaleAt_notMem hj c hc x]; exact hxB j
    have hzS : z ∈ goodSet α β γ I y := ⟨by rw [hzα]; exact hx'α, hzB⟩
    have h1 : NearIn (goodSet α β γ I y) 1 x z :=
      NearIn.of_adj ⟨hxα, hxB⟩ hzS i₀ (fun j hj => by simp [hz, scaleAt_apply, Function.update_of_ne hj])
    have hlayer := (hC' (fun _ => α x')).2 z ⟨fun l => hzα, hzB⟩ x' ⟨fun l => rfl, hx'B⟩ (fun i hi => by
      have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀)
      rw [hz, scaleAt_apply, Function.update_of_ne hne]
      exact hagree i hi)
    have h2 : NearIn (goodSet α β γ I y) ((m + 2) ^ 2) z x' :=
      hlayer.mono_set fun w hw => ⟨by have := hw.1 0; simp only at this; rw [this]; exact hx'α, hw.2⟩
    exact (h1.trans h2).mono_len (by omega)

open Classical in
/-- **`simext-singlestepprop` (`claim-good-slices`)** ([Mil26] L898-L908). The constant `C = 8 connC |ι|` depends on
`|ι|` only. `Y` is a set of (representatives of) slices `y_{I^c} ∈ V^{(I^c)} ∩ U^{(I^c)}`, with
`|Y| ≥ |V^{(I^c)} ∩ U^{(I^c)}| - p^{2r} √η |G_{[k]}|` (the full-point form of the printed `|G_{I^c}|` bound), at each of
which `α` is `η^{1/4}`-quasirandom with respect to `(β_y, γ_y)` and `{α ≠ 0} ∩ V_y ∩ U_y` is non-empty and connected
(`GoodSlice`). -/
theorem claim_good_slices (ι : Type*) [DecidableEq ι] [Fintype ι] :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : ι → Type*) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (I : Finset ι) (α : (∀ i, G i) → ZMod p),
      IsFormOn p I α → ∀ (r : ℕ) (β γ : MixedLinearMap p G r) (η : ℝ), η ≤ ((p : ℝ) ^ (C * (r + 1)))⁻¹ →
      IsQuasirandomWrt p η α (β.append γ) →
      ∃ Y : Finset (∀ i, G i),
        (∀ y ∈ Y, y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ ∧ GoodSlice η α β γ I y) ∧
        ((univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ).card : ℝ) -
          Real.sqrt η * (p : ℝ) ^ (r + r) * Fintype.card (∀ i, G i) ≤ Y.card := by
  refine ⟨8 * connC (Fintype.card ι), fun p _ G _ _ _ I α hα r β γ η hη hqr => ?_⟩
  have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) (hqr 0)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hη1 : η ≤ 1 := hη.trans (by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hp1)
  have hI : I.Nonempty := form_nonempty_of_qr hα hη1 hqr
  have hIJ : (I ∩ (Iᶜ)ᶜ).Nonempty := by simpa using hI
  have hbad := quasirandomrest hα (β.append γ) hqr Iᶜ hIJ
  refine ⟨univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ ∧
    GoodSlice η α β γ I y, fun y hy => by simpa using hy, ?_⟩
  set P : Finset (∀ i, G i) := univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun y => GoodSlice η α β γ I y)
  have hP : (P.filter fun y => GoodSlice η α β γ I y) =
      univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ ∧ GoodSlice η α β γ I y := by
    ext y; simp [P, and_assoc]
  have hnot : (P.filter fun y => ¬ GoodSlice η α β γ I y).card ≤ (univ.filter fun y : ∀ i, G i =>
      ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => α (Iᶜ.piecewise y z))
        ((β.append γ).slice Iᶜ y)).card := by
    refine Finset.card_le_card fun y hy => ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro hq
    exact hy.2 (goodSlice_of_quasirandom hα β γ hη0 le_rfl hη hy.1.1 hy.1.2 hq)
  rw [hP] at hsplit
  have hnat : P.card ≤ (univ.filter fun y : ∀ i, G i => y ∈ β.subZeroSet Iᶜ ∧ y ∈ γ.subZeroSet Iᶜ ∧
      GoodSlice η α β γ I y).card + (univ.filter fun y : ∀ i, G i =>
      ¬ IsQuasirandomWrt p (η ^ (1 / 4 : ℝ)) (fun z => α (Iᶜ.piecewise y z))
        ((β.append γ).slice Iᶜ y)).card := by omega
  have hnat' := (Nat.cast_le (α := ℝ)).2 hnat
  push_cast at hnat'
  linarith

end Good

end RestrictedAPInverse.Mil26E
