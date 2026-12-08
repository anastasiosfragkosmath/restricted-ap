module

public import RestrictedAPInverse.Mil26E.SimExtSliceExt
public import RestrictedAPInverse.Mil26E.SimExtPairSlices

/-!
# [Mil26] §4: the glued map is multilinear in the directions of `I^c`, slice by slice

Step `multilinearity-in-Ic-directions` of `simext-singlestepprop` (arXiv:2609.33733v2/multihom2.tex L913-L921):
`tau_zero`. At a base point `x` and `z₁, z₂ ∈ G_d` (`d ∈ I^c`), `fa, fb, fc` are the slice extensions
(`SliceExtSpec`, from `slice_extension`) at `x[d := z₁]`, `x[d := z₂]`, `x[d := z₁ + z₂]`. If `α` is `θ`-quasirandom with
respect to the pair of slices `(β_{z₁}, γ_{z₁}, β_{z₂}, γ_{z₂})` at `x_{I^c ∖ {d}}` (the output of
`pair_slices_quasirandom`), then `fa + fb = fc` on `V_{x[d:=z₁]} ∩ V_{x[d:=z₂]}`.

Two gaps in the source are closed here:
* the point `a_I ∈ V_{z₁} ∩ V_{z₂} ∩ U_{z₁} ∩ U_{z₂} ∩ {α ≠ 0}` (L916) exists by the layers argument applied to the
  `4r`-component pair map (`exists_point_of_qr`, the argument of `claim_good_slices` for an arbitrary map `B`);
* the quasirandomness at the slice `y` of the pair of slices is `pair_slices_quasirandom` (identification of the slice of
  the pair map with the pair of slices at `y[d := z_i]`: `pair_comp_left`, `pair_comp_right`).
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section Tau

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]
  {H : Type} [AddCommGroup H] [Module (ZMod p) H]

/-- The data of the slicewise extension at the slice `y`, as in `slice_extension`. -/
def SliceExtSpec (I : Finset ι) (α : (∀ i, G i) → ZMod p) {r : ℕ} (β γ : MixedLinearMap p G r)
    (φ ψ : (∀ i, G i) → H) (y : ∀ i, G i) (f : (∀ i, G i) → H) : Prop :=
  (∀ x x' : ∀ i, G i, (∀ i ∈ I, x i = x' i) → f x = f x') ∧
  IsMultilinearOnCoords (↑I : Set ι) (β.slice Iᶜ y).zeroSet f ∧
  (∀ x ∈ (β.slice Iᶜ y).zeroSet, α x = 0 → f x = φ (Iᶜ.piecewise y x)) ∧
  (∀ x ∈ ((β.append γ).slice Iᶜ y).zeroSet, f x = ψ (Iᶜ.piecewise y x))

/-- Non-emptiness of `{α ≠ 0} ∩ {B = 0}` for a `η`-quasirandom `α` (the layers argument of the claim on good slices,
for an arbitrary map `B` supported in `I` whose constant components vanish). -/
lemma exists_point_of_qr {I : Finset ι} {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {m : ℕ}
    (B : MixedLinearMap p G m) (hBsupp : ∀ j, B.supp j ⊆ I) (hBc : ∀ j, B.supp j = ∅ → ∀ x, B.comp j x = 0)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ ((p : ℝ) ^ (connC I.card * (1 + m + 1)))⁻¹)
    (hq : IsQuasirandomWrt p η α B) : ∃ x ∈ B.zeroSet, α x ≠ 0 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hη1 : η ≤ 1 := hη.trans (by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hp1)
  obtain ⟨i₀, hi₀⟩ := form_nonempty_of_qr hα hη1 hq
  have hρ : ∀ l : Fin 1, IsFormOn p I ((fun _ : Fin 1 => α) l) := fun _ => hα
  have hqm : IsQuasirandomMapWrt p η (fun _ : Fin 1 => α) B := by
    intro μ hμ
    have hμ0 : μ 0 ≠ 0 := fun h => hμ (funext fun l => by
      have : l = 0 := Subsingleton.elim _ _
      rw [this, h]; rfl)
    simpa using isQuasirandomWrt_smul hα hi₀ hq (μ 0) hμ0
  have hC' := connAux_connC p G I.card I rfl 1 m (fun _ => α) B hρ hBsupp hBc η hη0 hη hqm
  obtain ⟨⟨x, hx⟩, -⟩ := hC' (fun _ => 1)
  exact ⟨x, hx.2, by have := hx.1 0; simp only at this; rw [this]; exact one_ne_zero⟩

/-- The constant components of a slice at a point of `V^{(I^c)}` vanish. -/
lemma slice_const_zero {m : ℕ} (I : Finset ι) (B : MixedLinearMap p G m) {y : ∀ i, G i}
    (hy : y ∈ B.subZeroSet Iᶜ) : ∀ j, (B.slice Iᶜ y).supp j = ∅ → ∀ x, (B.slice Iᶜ y).comp j x = 0 := by
  intro j hj x
  have hsub : B.supp j ⊆ Iᶜ := by
    intro i hi
    by_contra hni
    have : i ∈ (B.slice Iᶜ y).supp j := Finset.mem_sdiff.2 ⟨hi, hni⟩
    rw [hj] at this
    exact Finset.notMem_empty i this
  have := hy j hsub
  show B.comp j (Iᶜ.piecewise y x) = 0
  rw [← this]
  refine (B.isFormOn j).1 _ _ fun i hi => ?_
  exact Finset.piecewise_eq_of_mem _ _ _ (hsub hi)

lemma pair_arg_eq {I : Finset ι} {d : ι} (hd : d ∉ I) (x w : ∀ i, G i) (a : G d) :
    ({d} : Finset ι).piecewise (Function.update (0 : ∀ i, G i) d a) ((Iᶜ \ {d}).piecewise x w) =
      Iᶜ.piecewise (Function.update x d a) w := by
  funext i
  by_cases hid : i = d
  · subst hid
    simp [Finset.piecewise, hd]
  · by_cases hiI : i ∈ I
    · simp [Finset.piecewise, hid, hiI]
    · simp [Finset.piecewise, hid, hiI]

lemma pair_comp_left {s : ℕ} (B : MixedLinearMap p G s) {I : Finset ι} {d : ι} (hd : d ∉ I) (a b : G d)
    (x : ∀ i, G i) (j : Fin s) (w : ∀ i, G i) :
    ((pairMap B d a b).slice (Iᶜ \ {d}) x).comp (Fin.castAdd s j) w =
      (B.slice Iᶜ (Function.update x d a)).comp j w := by
  simp [pairMap, MixedLinearMap.slice, MixedLinearMap.append, pair_arg_eq hd]

lemma pair_comp_right {s : ℕ} (B : MixedLinearMap p G s) {I : Finset ι} {d : ι} (hd : d ∉ I) (a b : G d)
    (x : ∀ i, G i) (j : Fin s) (w : ∀ i, G i) :
    ((pairMap B d a b).slice (Iᶜ \ {d}) x).comp (Fin.natAdd s j) w =
      (B.slice Iᶜ (Function.update x d b)).comp j w := by
  simp only [pairMap, MixedLinearMap.slice, MixedLinearMap.append, Fin.append_right]
  rw [pair_arg_eq hd]

lemma mem_zeroSet_append_slice {r : ℕ} (β γ : MixedLinearMap p G r) (I : Finset ι) (y w : ∀ i, G i) :
    w ∈ ((β.append γ).slice Iᶜ y).zeroSet ↔ Iᶜ.piecewise y w ∈ β.zeroSet ∧ Iᶜ.piecewise y w ∈ γ.zeroSet := by
  rw [MixedLinearMap.mem_zeroSet_slice, MixedLinearMap.zeroSet_append]
  rfl

lemma piecewise_update_of_mem_compl {I : Finset ι} {d : ι} (hd : d ∈ Iᶜ) (x w : ∀ i, G i) (a : G d) :
    Iᶜ.piecewise (Function.update x d a) w = Function.update (Iᶜ.piecewise x w) d a :=
  (Finset.update_piecewise_of_mem Iᶜ x w hd a).symm

/-- **`simext-singlestepprop` (`multilinearity-in-Ic-directions`)** ([Mil26] L913-L921), at one base point: `fa, fb, fc`
are the slice extensions at `y[d := z₁]`, `y[d := z₂]`, `y[d := z₁ + z₂]` (`y = x`), `α` is `θ`-quasirandom with respect to
the pair of slices `(β_{z₁}, γ_{z₁}, β_{z₂}, γ_{z₂})` at `x_{I^c ∖ {d}}`; then `fa + fb = fc` on `V_a ∩ V_b`. The point of
`{α ≠ 0} ∩ V_a ∩ V_b ∩ U_a ∩ U_b` is produced by the layers argument for the `4r`-component pair map (a step the source
does not prove), and `τ = fa + fb - fc` is zero by `qr_unique_sub`. -/
theorem tau_zero (I : Finset ι) {α : (∀ i, G i) → ZMod p} (hα : IsFormOn p I α) {r : ℕ}
    (β γ : MixedLinearMap p G r) {d : ι} (hd : d ∉ I) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ qrExtThreshold p I.card (r + r))
    (hθ2 : θ ≤ ((p : ℝ) ^ (connC I.card * (1 + ((r + r) + (r + r)) + 1)))⁻¹)
    {x : ∀ i, G i} {z₁ z₂ : G d}
    (hq : IsQuasirandomWrt p θ (fun z => α ((Iᶜ \ {d}).piecewise x z))
      ((pairMap (β.append γ) d z₁ z₂).slice (Iᶜ \ {d}) x))
    (hya : Function.update x d z₁ ∈ (β.append γ).subZeroSet Iᶜ)
    (hyb : Function.update x d z₂ ∈ (β.append γ).subZeroSet Iᶜ)
    {φ ψ : (∀ i, G i) → H} (hφ : IsMultilinearOn (β.zeroSet ∩ {x | α x = 0}) φ)
    (hψ : IsMultilinearOn γ.zeroSet ψ)
    {fa fb fc : (∀ i, G i) → H}
    (ha : SliceExtSpec I α β γ φ ψ (Function.update x d z₁) fa)
    (hb : SliceExtSpec I α β γ φ ψ (Function.update x d z₂) fb)
    (hc : SliceExtSpec I α β γ φ ψ (Function.update x d (z₁ + z₂)) fc) :
    ∀ w ∈ (β.slice Iᶜ (Function.update x d z₁)).zeroSet,
      w ∈ (β.slice Iᶜ (Function.update x d z₂)).zeroSet → fa w + fb w = fc w := by
  classical
  have hdc : d ∈ Iᶜ := by simpa using hd
  set ya := Function.update x d z₁ with hya_def
  set yb := Function.update x d z₂ with hyb_def
  set yc := Function.update x d (z₁ + z₂) with hyc_def
  set Ba := (β.append γ).slice Iᶜ ya with hBa
  set Bb := (β.append γ).slice Iᶜ yb with hBb
  set Ball := Ba.append Bb with hBall
  have hαJ : (fun z => α ((Iᶜ \ {d}).piecewise x z)) = α := by
    funext z
    refine hα.1 _ _ fun i hi => ?_
    have : i ∉ Iᶜ \ {d} := by simp [hi]
    exact Finset.piecewise_eq_of_notMem _ _ _ this
  rw [hαJ] at hq
  have hqall : IsQuasirandomWrt p θ α Ball := by
    refine isQuasirandomWrt_of_comp (B := (pairMap (β.append γ) d z₁ z₂).slice (Iᶜ \ {d}) x) id
      Function.injective_id (fun i => ?_) hq
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · funext w
      simp only [id, hBall, MixedLinearMap.append, Fin.append_left]
      exact (pair_comp_left _ hd z₁ z₂ x j w).symm
    · funext w
      simp only [id, hBall, MixedLinearMap.append, Fin.append_right]
      exact (pair_comp_right _ hd z₁ z₂ x j w).symm
  have hBallsupp : ∀ j, Ball.supp j ⊆ I := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hBall, MixedLinearMap.append, Fin.append_left]
      exact slice_supp_subset_ext I _ _ j
    · simp only [hBall, MixedLinearMap.append, Fin.append_right]
      exact slice_supp_subset_ext I _ _ j
  have hBallc : ∀ j, Ball.supp j = ∅ → ∀ w, Ball.comp j w = 0 := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hBall, MixedLinearMap.append, Fin.append_left]
      exact slice_const_zero I _ hya j
    · simp only [hBall, MixedLinearMap.append, Fin.append_right]
      exact slice_const_zero I _ hyb j
  obtain ⟨a0, ha0, ha0α⟩ := exists_point_of_qr hα Ball hBallsupp hBallc hθ0 hθ2 hqall
  rw [hBall, MixedLinearMap.zeroSet_append] at ha0
  obtain ⟨ha0a, ha0b⟩ := ha0
  -- the map `τ`
  set Bt := (β.slice Iᶜ ya).append (β.slice Iᶜ yb) with hBt
  have hBtmem : ∀ w, w ∈ Bt.zeroSet ↔ w ∈ (β.slice Iᶜ ya).zeroSet ∧ w ∈ (β.slice Iᶜ yb).zeroSet := by
    intro w
    rw [hBt, MixedLinearMap.zeroSet_append]
    rfl
  let e : Fin (r + r) → Fin ((r + r) + (r + r)) := fun j =>
    ⟨if j.val < r then j.val else j.val + r, by have := j.isLt; split_ifs <;> omega⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only [e] at this
    split_ifs at this <;> omega
  have he_left : ∀ j : Fin r, e (Fin.castAdd r j) = Fin.castAdd (r + r) (Fin.castAdd r j) := by
    intro j
    apply Fin.ext
    simp [e]
  have he_right : ∀ j : Fin r, e (Fin.natAdd r j) = Fin.natAdd (r + r) (Fin.castAdd r j) := by
    intro j
    apply Fin.ext
    have := j.isLt
    simp only [e, Fin.val_natAdd, Fin.val_castAdd]
    split_ifs <;> omega
  have hqt : IsQuasirandomWrt p θ α Bt := by
    refine isQuasirandomWrt_of_comp (B := Ball) e he (fun i => ?_) hqall
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [he_left]
      funext w
      simp only [hBt, hBall, hBa, MixedLinearMap.append, MixedLinearMap.slice, Fin.append_left]
    · rw [he_right]
      funext w
      simp only [hBt, hBall, hBb, MixedLinearMap.append, MixedLinearMap.slice, Fin.append_right,
        Fin.append_left]
  have hqtB : ∀ μ : Fin (r + r) → ZMod p, ‖𝔼 x, ep p (α x + ∑ i, μ i * Bt.comp i x)‖ <
      qrExtThreshold p I.card (r + r) := fun μ => lt_of_lt_of_le (hqt μ) hθ1
  have hBtsupp : ∀ j, Bt.supp j ⊆ I := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hBt, MixedLinearMap.append, Fin.append_left]
      exact slice_supp_subset_ext I _ _ j
    · simp only [hBt, MixedLinearMap.append, Fin.append_right]
      exact slice_supp_subset_ext I _ _ j
  -- triple closure in direction `d`
  have hcl : ∀ w, w ∈ Bt.zeroSet → w ∈ (β.slice Iᶜ yc).zeroSet := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hBtmem w).1 hw
    have h1' : Function.update (Iᶜ.piecewise x w) d z₁ ∈ β.zeroSet := by
      have : Iᶜ.piecewise ya w ∈ β.zeroSet := h1
      rwa [hya_def, piecewise_update_of_mem_compl hdc] at this
    have h2' : Function.update (Iᶜ.piecewise x w) d z₂ ∈ β.zeroSet := by
      have : Iᶜ.piecewise yb w ∈ β.zeroSet := h2
      rwa [hyb_def, piecewise_update_of_mem_compl hdc] at this
    show Iᶜ.piecewise yc w ∈ β.zeroSet
    rw [hyc_def, piecewise_update_of_mem_compl hdc]
    exact (isTripleClosed_zeroSet β d _ z₁ z₂).1 h1' h2'
  set τ : (∀ i, G i) → H := fun w => fa w + fb w - fc w with hτ
  have hτml : IsMultilinearOnCoords (↑I : Set ι) Bt.zeroSet τ := by
    intro i hi w a' b' h1 h2 h3
    have e1 := ha.2.1 i hi w a' b' ((hBtmem _).1 h1).1 ((hBtmem _).1 h2).1 ((hBtmem _).1 h3).1
    have e2 := hb.2.1 i hi w a' b' ((hBtmem _).1 h1).2 ((hBtmem _).1 h2).2 ((hBtmem _).1 h3).2
    have e3 := hc.2.1 i hi w a' b' (hcl _ h1) (hcl _ h2) (hcl _ h3)
    simp only [hτ]
    rw [← e1, ← e2, ← e3]
    abel
  have hτ0 : ∀ w ∈ Bt.zeroSet, α w = 0 → τ w = 0 := by
    intro w hw hw0
    obtain ⟨h1, h2⟩ := (hBtmem w).1 hw
    have h3 := hcl w hw
    have hq0 : α (Iᶜ.piecewise x w) = 0 := by rw [form_piecewise hα]; exact hw0
    have hαu : ∀ z : G d, α (Function.update (Iᶜ.piecewise x w) d z) = 0 := by
      intro z
      rw [← hq0]
      refine hα.1 _ _ fun i hi => ?_
      have : i ≠ d := fun h => hd (h ▸ hi)
      simp [Function.update_of_ne this]
    have h1' : Function.update (Iᶜ.piecewise x w) d z₁ ∈ β.zeroSet := by
      have : Iᶜ.piecewise ya w ∈ β.zeroSet := h1
      rwa [hya_def, piecewise_update_of_mem_compl hdc] at this
    have h2' : Function.update (Iᶜ.piecewise x w) d z₂ ∈ β.zeroSet := by
      have : Iᶜ.piecewise yb w ∈ β.zeroSet := h2
      rwa [hyb_def, piecewise_update_of_mem_compl hdc] at this
    have h3' : Function.update (Iᶜ.piecewise x w) d (z₁ + z₂) ∈ β.zeroSet := by
      have : Iᶜ.piecewise yc w ∈ β.zeroSet := h3
      rwa [hyc_def, piecewise_update_of_mem_compl hdc] at this
    have hadd := hφ d (Iᶜ.piecewise x w) z₁ z₂ ⟨h1', hαu z₁⟩ ⟨h2', hαu z₂⟩ ⟨h3', hαu _⟩
    have ea := ha.2.2.1 w h1 hw0
    have eb := hb.2.2.1 w h2 hw0
    have ec := hc.2.2.1 w h3 hw0
    simp only [hτ]
    rw [ea, eb, ec, hya_def, hyb_def, hyc_def, piecewise_update_of_mem_compl hdc, piecewise_update_of_mem_compl hdc,
      piecewise_update_of_mem_compl hdc, hadd]
    abel
  have ha0τ : τ a0 = 0 := by
    have hVa : Iᶜ.piecewise ya a0 ∈ β.zeroSet ∧ Iᶜ.piecewise ya a0 ∈ γ.zeroSet :=
      (mem_zeroSet_append_slice β γ I ya a0).1 ha0a
    have hVb : Iᶜ.piecewise yb a0 ∈ β.zeroSet ∧ Iᶜ.piecewise yb a0 ∈ γ.zeroSet :=
      (mem_zeroSet_append_slice β γ I yb a0).1 ha0b
    have hcβ : Iᶜ.piecewise yc a0 ∈ β.zeroSet := by
      rw [hyc_def, piecewise_update_of_mem_compl hdc]
      refine (isTripleClosed_zeroSet β d _ z₁ z₂).1 ?_ ?_
      · have := hVa.1; rwa [hya_def, piecewise_update_of_mem_compl hdc] at this
      · have := hVb.1; rwa [hyb_def, piecewise_update_of_mem_compl hdc] at this
    have hcγ : Iᶜ.piecewise yc a0 ∈ γ.zeroSet := by
      rw [hyc_def, piecewise_update_of_mem_compl hdc]
      refine (isTripleClosed_zeroSet γ d _ z₁ z₂).1 ?_ ?_
      · have := hVa.2; rwa [hya_def, piecewise_update_of_mem_compl hdc] at this
      · have := hVb.2; rwa [hyb_def, piecewise_update_of_mem_compl hdc] at this
    have ea := ha.2.2.2 a0 ha0a
    have eb := hb.2.2.2 a0 ha0b
    have ec := hc.2.2.2 a0 ((mem_zeroSet_append_slice β γ I yc a0).2 ⟨hcβ, hcγ⟩)
    have hadd := hψ d (Iᶜ.piecewise x a0) z₁ z₂
      (by have := hVa.2; rwa [hya_def, piecewise_update_of_mem_compl hdc] at this)
      (by have := hVb.2; rwa [hyb_def, piecewise_update_of_mem_compl hdc] at this)
      (by have := hcγ; rwa [hyc_def, piecewise_update_of_mem_compl hdc] at this)
    simp only [hτ]
    rw [ea, eb, ec, hya_def, hyb_def, hyc_def, piecewise_update_of_mem_compl hdc, piecewise_update_of_mem_compl hdc,
      piecewise_update_of_mem_compl hdc, hadd]
    abel
  have hmain := qr_unique_sub I hα Bt hBtsupp hqtB (ψ := τ) (ψ' := fun _ => (0 : H))
    (fun x x' h => by simp only [hτ]; rw [ha.1 x x' h, hb.1 x x' h, hc.1 x x' h])
    (fun _ _ _ => rfl) hτml (fun i _ x a b _ _ _ => by simp) (fun w hw hw0 => hτ0 w hw hw0)
    (z := a0) ((hBtmem _).2 ⟨((mem_zeroSet_append_slice β γ I ya a0).1 ha0a).1,
      ((mem_zeroSet_append_slice β γ I yb a0).1 ha0b).1⟩) ha0α (by simpa using ha0τ)
  intro w hw1 hw2
  have := hmain w ((hBtmem w).2 ⟨hw1, hw2⟩)
  simp only [hτ] at this
  exact sub_eq_zero.1 this

end Tau

end RestrictedAPInverse.Mil26E
