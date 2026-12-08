module

public import RestrictedAPInverse.Mil26E.SimExtFinalAux

/-!
# [Mil26] §4: iteration of the single step
First application of `simext-singlestepprop` in the proof of `sim-ext-final-ver` (arXiv:2609.33733v2/multihom2.tex
L952-L957): `simext_iter` extends `φ` from `V ∩ U^{(I^c)} ∩ {α = 0}` to `V ∩ U^{(I^c)}`, one component of `α` at a time
(induction on the number of components; the already freed components are absorbed into the base variety by `vPad`).
The quasirandomness hypothesis `QGood` is transported to the enlarged variety by `qgood_step`. As in
`simext_singlestep`, `I^c ≠ ∅` is assumed.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section FinalIter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The base variety of one step of the iteration, padded to a common number of components:
`V ∩ U^{(I^c)} ∩ {α' = 0}`. -/
def vPad (I : Finset ι) {r : ℕ} (VV UU : MixedLinearMap p G r) {r₁ : ℕ} (α' : Fin r₁ → (∀ i, G i) → ZMod p)
    (hα' : ∀ l, IsFormOn p I (α' l)) (r₂ : ℕ) : MixedLinearMap p G ((r + r + r₁) + (r + r₂)) :=
  ((VV.append (subMap UU Iᶜ)).append (formsML I α' hα')).append (zeroML I (r + r₂))

/-- The second variety of one step of the iteration, padded: `U ∩ {β = 0}`. -/
def uPad (I : Finset ι) {r : ℕ} (UU : MixedLinearMap p G r) (r₁ : ℕ) {r₂ : ℕ}
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) :
    MixedLinearMap p G ((r + r + r₁) + (r + r₂)) :=
  (zeroML I (r + r + r₁)).append (UU.append (formsML I β hβ))

lemma zeroSet_vPad (I : Finset ι) {r : ℕ} (VV UU : MixedLinearMap p G r) {r₁ : ℕ}
    (α' : Fin r₁ → (∀ i, G i) → ZMod p) (hα' : ∀ l, IsFormOn p I (α' l)) (r₂ : ℕ) :
    (vPad I VV UU α' hα' r₂).zeroSet = VV.zeroSet ∩ UU.subZeroSet Iᶜ ∩ {x | ∀ l, α' l x = 0} := by
  simp [vPad, zeroSet_zeroML, zeroSet_formsML, zeroSet_subMap]

lemma zeroSet_uPad (I : Finset ι) {r : ℕ} (UU : MixedLinearMap p G r) (r₁ : ℕ) {r₂ : ℕ}
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) :
    (uPad I UU r₁ β hβ).zeroSet = UU.zeroSet ∩ {x | ∀ l, β l x = 0} := by
  simp [uPad, zeroSet_zeroML, zeroSet_formsML]

lemma isHomogeneous_vPad {I : Finset ι} (hI : I.Nonempty) {r : ℕ} {VV UU : MixedLinearMap p G r}
    (hVV : VV.IsHomogeneous) (hUU : UU.IsHomogeneous) {r₁ : ℕ} (α' : Fin r₁ → (∀ i, G i) → ZMod p)
    (hα' : ∀ l, IsFormOn p I (α' l)) (r₂ : ℕ) : (vPad I VV UU α' hα' r₂).IsHomogeneous :=
  isHomogeneous_append (isHomogeneous_append (isHomogeneous_append hVV (isHomogeneous_subMap hUU _))
    (isHomogeneous_formsML hI _ _)) (isHomogeneous_zeroML hI _)

lemma isHomogeneous_uPad {I : Finset ι} (hI : I.Nonempty) {r : ℕ} {UU : MixedLinearMap p G r}
    (hUU : UU.IsHomogeneous) (r₁ : ℕ) {r₂ : ℕ} (β : Fin r₂ → (∀ i, G i) → ZMod p)
    (hβ : ∀ l, IsFormOn p I (β l)) : (uPad I UU r₁ β hβ).IsHomogeneous :=
  isHomogeneous_append (isHomogeneous_zeroML hI _) (isHomogeneous_append hUU (isHomogeneous_formsML hI _ _))

lemma zeroSet_vPad_subset {I : Finset ι} (hI : I.Nonempty) {r : ℕ} (VV UU : MixedLinearMap p G r) {r₁ : ℕ}
    (α' : Fin r₁ → (∀ i, G i) → ZMod p) (hα' : ∀ l, IsFormOn p I (α' l)) {r₂ : ℕ}
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) :
    (vPad I VV UU α' hα' r₂).zeroSet ⊆ (uPad I UU r₁ β hβ).subZeroSet Iᶜ := by
  intro x hx
  rw [zeroSet_vPad] at hx
  unfold uPad
  rw [subZeroSet_append_final, subZeroSet_append_final]
  exact ⟨mem_subZeroSet_zeroML x, hx.1.2, mem_subZeroSet_forms (disjoint_compl_right) hI β hβ x⟩

/-- Quasirandomness transfers to the enlarged varieties of one step. -/
lemma qgood_step {I : Finset ι} (hI : I.Nonempty) {d : ι} (hd : d ∉ I) {r : ℕ} (VV UU : MixedLinearMap p G r)
    {r₁ r₂ : ℕ} (α : Fin (r₁ + 1) → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l))
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l))
    (T : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) {η : ℝ} (a b : G d)
    (hT : CompsIn T (VV.slice {d} (Function.update 0 d a)) ∧ CompsIn T (VV.slice {d} (Function.update 0 d b)) ∧
      CompsIn T (UU.slice {d} (Function.update 0 d a)) ∧ CompsIn T (UU.slice {d} (Function.update 0 d b)))
    (hQ : QGood p η α β T) :
    IsQuasirandomWrt p η (α (Fin.last r₁))
      (pairMap ((vPad I VV UU (fun l => α (Fin.castSucc l)) (fun l => hα _) r₂).append
        (uPad I UU r₁ β hβ)) d a b) := by
  set α' : Fin r₁ → (∀ i, G i) → ZMod p := fun l => α (Fin.castSucc l) with hα'
  set S : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    T ⊔ Submodule.span (ZMod p) (Set.range α') ⊔ Submodule.span (ZMod p) (Set.range β) with hS
  have hTS : ∀ f ∈ T, f ∈ S := fun f hf => Submodule.mem_sup_left (Submodule.mem_sup_left hf)
  have hαS : ∀ l, α' l ∈ S := fun l =>
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨l, rfl⟩))
  have hβS : ∀ l, β l ∈ S := fun l => Submodule.mem_sup_right (Submodule.subset_span ⟨l, rfl⟩)
  have hslice : ∀ (u : G d), CompsIn T (VV.slice {d} (Function.update 0 d u)) →
      CompsIn T (UU.slice {d} (Function.update 0 d u)) →
      CompsIn S (((vPad I VV UU α' (fun l => hα _) r₂).append (uPad I UU r₁ β hβ)).slice {d}
        (Function.update 0 d u)) := by
    intro u hV hU
    have hsub : CompsIn S ((subMap UU Iᶜ).slice {d} (Function.update 0 d u)) := by
      intro j
      by_cases h : UU.supp j ⊆ Iᶜ
      · have : ((subMap UU Iᶜ).slice {d} (Function.update 0 d u)).comp j =
            (UU.slice {d} (Function.update 0 d u)).comp j := by
          simp [subMap, MixedLinearMap.slice, h]
        rw [this]; exact hTS _ (hU j)
      · have : ((subMap UU Iᶜ).slice {d} (Function.update 0 d u)).comp j = 0 := by
          funext y; simp [subMap, MixedLinearMap.slice, h]
        rw [this]; exact S.zero_mem
    refine compsIn_slice_append ?_ ?_
    · refine compsIn_slice_append ?_ (compsIn_zeroML I _ _ _)
      refine compsIn_slice_append ?_ (compsIn_forms hd α' (fun l => hα _) _ hαS)
      exact compsIn_slice_append (fun j => hTS _ (hV j)) hsub
    · refine compsIn_slice_append (compsIn_zeroML I _ _ _) ?_
      exact compsIn_slice_append (fun j => hTS _ (hU j)) (compsIn_forms hd β hβ _ hβS)
  have hcomps : CompsIn S (pairMap ((vPad I VV UU α' (fun l => hα _) r₂).append (uPad I UU r₁ β hβ)) d a b) :=
    compsIn_pairMap (hslice a hT.1 hT.2.2.1) (hslice b hT.2.1 hT.2.2.2)
  intro μ'
  set B' := pairMap ((vPad I VV UU α' (fun l => hα _) r₂).append (uPad I UU r₁ β hβ)) d a b with hB'
  have hfS : (fun x => ∑ j, μ' j * B'.comp j x) ∈ S := by
    have : (fun x => ∑ j, μ' j * B'.comp j x) = ∑ j, μ' j • B'.comp j := by
      funext x; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => S.smul_mem _ (hcomps j)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hfS
  obtain ⟨y₀, hy₀, y₁, hy₁, hy₀₁⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hy₁
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hz
  have hne : (Fin.snoc (α := fun _ => ZMod p) c 1 : Fin (r₁ + 1) → ZMod p) ≠ 0 := by
    intro h
    have := congrFun h (Fin.last r₁)
    simp at this
  have key := hQ _ hne c' y₀ hy₀
  have hpt : ∀ x, α (Fin.last r₁) x + ∑ j, μ' j * B'.comp j x =
      (∑ l, (Fin.snoc (α := fun _ => ZMod p) c 1 : Fin (r₁ + 1) → ZMod p) l * α l x) +
        (∑ l, c' l * β l x) + y₀ x := by
    intro x
    have h1 : ∑ j, μ' j * B'.comp j x = y₀ x + y₁ x + z x := by
      have := congrFun hyz x
      have h2 := congrFun hy₀₁ x
      simp only [Pi.add_apply] at this h2
      rw [← this, ← h2]
    have h3 : y₁ x = ∑ l, c l * α' l x := by
      rw [← hc]; simp [Finset.sum_apply]
    have h4 : z x = ∑ l, c' l * β l x := by
      rw [← hc']; simp [Finset.sum_apply]
    rw [h1, h3, h4, Fin.sum_univ_castSucc]
    simp [hα']
    ring
  have : ∀ x, ep p (α (Fin.last r₁) x + ∑ j, μ' j * B'.comp j x) =
      ep p ((∑ l, (Fin.snoc (α := fun _ => ZMod p) c 1 : Fin (r₁ + 1) → ZMod p) l * α l x) +
        (∑ l, c' l * β l x) + y₀ x) := fun x => by rw [hpt x]
  simp only [this]
  exact key

lemma qgood_castSucc {r₁ r₂ : ℕ} {α : Fin (r₁ + 1) → (∀ i, G i) → ZMod p}
    {β : Fin r₂ → (∀ i, G i) → ZMod p} {T : Submodule (ZMod p) ((∀ i, G i) → ZMod p)} {η : ℝ}
    (h : QGood p η α β T) : QGood p η (fun l => α (Fin.castSucc l)) β T := by
  intro μ₁ hμ₁ μ₂ f hf
  have hne : (Fin.snoc (α := fun _ => ZMod p) μ₁ 0 : Fin (r₁ + 1) → ZMod p) ≠ 0 := by
    intro h0
    apply hμ₁
    funext i
    have := congrFun h0 (Fin.castSucc i)
    simpa using this
  have := h _ hne μ₂ f hf
  simpa [Fin.sum_univ_castSucc] using this

open Classical in
/-- **Iteration of the single step over the components of `α`** (the first application in the proof of
`sim-ext-final-ver`, [Mil26] L952-L957). The map `φ` lives on `V ∩ U^{(I^c)} ∩ {α = 0}` (the source first restricts
`φ` to this set); the extension `Φ` lives on `V ∩ U^{(I^c)}`; it agrees with `φ` on `{α = 0}` and with `ψ` on `V ∩ U ∩ {β = 0}`,
and is unique with these properties. The quasirandomness hypothesis is `QGood` for the spaces `T d a b` containing the
slices of `V` and `U` in direction `d` at `a` and `b`. -/
theorem simext_iter (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)), Iᶜ.Nonempty → ∀ (r r₂ : ℕ) (VV UU : MixedLinearMap p G r), VV.IsHomogeneous →
      UU.IsHomogeneous → ∀ (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l))
      (T : ∀ d : Fin k, G d → G d → Submodule (ZMod p) ((∀ i, G i) → ZMod p)),
      (∀ d, d ∉ I → ∀ a b, CompsIn (T d a b) (VV.slice {d} (Function.update 0 d a)) ∧
        CompsIn (T d a b) (VV.slice {d} (Function.update 0 d b)) ∧
        CompsIn (T d a b) (UU.slice {d} (Function.update 0 d a)) ∧
        CompsIn (T d a b) (UU.slice {d} (Function.update 0 d b))) →
      ∀ (r₁ : ℕ) (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l)), (I.Nonempty ∨ r₁ = 0) →
      ∀ η : ℝ, 0 < η → η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      (∀ d, d ∉ I → ((univ.filter fun ab : G d × G d => ¬ QGood p η α β (T d ab.1 ab.2)).card : ℝ) ≤
        η * (Fintype.card (G d) : ℝ) ^ 2) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (UU.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ Φ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ) Φ ∧
        (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, (∀ l, α l x = 0) → Φ x = φ x) ∧
        (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → Φ x = ψ x) ∧
        ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ) Ψ →
          (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, (∀ l, α l x = 0) → Ψ x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → Ψ x = ψ x) →
          ∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, Ψ x = Φ x := by
  obtain ⟨C0, hss⟩ := simext_singlestep k hk
  refine ⟨3 * C0, ?_⟩
  intro p _ G _ _ _ H _ _ I hIc r r₂ VV UU hVV hUU β hβ T hT r₁
  induction r₁ with
  | zero =>
    intro α hα _ η hη0 hηC hbad φ ψ hφ hψ hagree
    have hset : {x : ∀ i, G i | ∀ l : Fin 0, α l x = 0} = Set.univ := by
      ext x; simp
    rw [hset, Set.inter_univ] at hφ
    refine ⟨φ, hφ, fun x _ _ => rfl, fun x hx hβ0 => ?_, fun Ψ _ hΨ _ x hx => ?_⟩
    · exact hagree x hx.1 (fun l => l.elim0) hx.2 hβ0
    · exact hΨ x hx (fun l => l.elim0)
  | succ r₁ ih =>
    intro α hα hI η hη0 hηC hbad φ ψ hφ hψ hagree
    have hIne : I.Nonempty := hI.resolve_right (Nat.succ_ne_zero r₁)
    set α' : Fin r₁ → (∀ i, G i) → ZMod p := fun l => α (Fin.castSucc l) with hα'def
    have hα' : ∀ l, IsFormOn p I (α' l) := fun l => hα _
    have hVz := zeroSet_vPad I VV UU α' hα' r₂
    have hUz := zeroSet_uPad I UU r₁ β hβ
    have hsub := zeroSet_vPad_subset hIne VV UU α' hα' β hβ
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hηC' : η ≤ ((p : ℝ) ^ (C0 * (((r + r + r₁) + (r + r₂)) + 1)))⁻¹ := by
      refine hηC.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 ?_))
      calc C0 * (((r + r + r₁) + (r + r₂)) + 1) ≤ C0 * (3 * (r + (r₁ + 1) + r₂ + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 3 * C0 * (r + (r₁ + 1) + r₂ + 1) := by ring
    have hηC'' : η ≤ ((p : ℝ) ^ (3 * C0 * (r + r₁ + r₂ + 1)))⁻¹ := by
      refine hηC.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 ?_))
      exact Nat.mul_le_mul_left _ (by omega)
    have hpair : ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomWrt p η (α (Fin.last r₁))
          (pairMap ((vPad I VV UU α' hα' r₂).append (uPad I UU r₁ β hβ)) d ab.1 ab.2)).card : ℝ) ≤
        η * (Fintype.card (G d) : ℝ) ^ 2 := by
      intro d hd
      refine le_trans ?_ (hbad d hd)
      refine Nat.cast_le.2 (Finset.card_le_card ?_)
      intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      intro hQ
      exact hab (qgood_step hIne hd VV UU α hα β hβ (T d ab.1 ab.2) ab.1 ab.2 (hT d hd ab.1 ab.2) hQ)
    have hall : ∀ x : ∀ i, G i, (∀ l, α l x = 0) ↔ (∀ l, α' l x = 0) ∧ α (Fin.last r₁) x = 0 := by
      intro x; exact Fin.forall_fin_succ'
    have hsetφ : (vPad I VV UU α' hα' r₂).zeroSet ∩ {x | α (Fin.last r₁) x = 0} =
        VV.zeroSet ∩ UU.subZeroSet Iᶜ ∩ {x | ∀ l, α l x = 0} := by
      rw [hVz]; ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hall x]
      tauto
    have hagree' : ∀ x ∈ (vPad I VV UU α' hα' r₂).zeroSet, α (Fin.last r₁) x = 0 →
        x ∈ (uPad I UU r₁ β hβ).zeroSet → φ x = ψ x := by
      intro x hx hx0 hxU
      rw [hVz] at hx
      rw [hUz] at hxU
      exact hagree x hx.1.1 ((hall x).2 ⟨hx.2, hx0⟩) hxU.1 hxU.2
    obtain ⟨Θ, hΘm, hΘφ, hΘψ, hΘu⟩ := hss p G H I hIc (α (Fin.last r₁)) (hα _) ((r + r + r₁) + (r + r₂))
      (vPad I VV UU α' hα' r₂) (uPad I UU r₁ β hβ) (isHomogeneous_vPad hIne hVV hUU α' hα' r₂)
      (isHomogeneous_uPad hIne hUU r₁ β hβ) η hη0 hηC' hpair φ ψ (by rw [hsetφ]; exact hφ)
      (by rw [hUz]; exact hψ) hagree'
    have hdom : (vPad I VV UU α' hα' r₂).zeroSet ∩
        ({x | α (Fin.last r₁) x = 0} ∪ (uPad I UU r₁ β hβ).subZeroSet Iᶜ) =
        (vPad I VV UU α' hα' r₂).zeroSet :=
      Set.inter_eq_left.2 fun x hx => Or.inr (hsub hx)
    rw [hdom] at hΘm
    have hbad' : ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ QGood p η α' β (T d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2 := by
      intro d hd
      refine le_trans ?_ (hbad d hd)
      refine Nat.cast_le.2 (Finset.card_le_card ?_)
      intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact fun hQ => hab (qgood_castSucc hQ)
    have hagreeΘ : ∀ x ∈ VV.zeroSet, (∀ l, α' l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → Θ x = ψ x := by
      intro x hxV hx0 hxU hxβ
      have hx' : x ∈ (vPad I VV UU α' hα' r₂).zeroSet := by
        rw [hVz]; exact ⟨⟨hxV, UU.zeroSet_subset_subZeroSet Iᶜ hxU⟩, hx0⟩
      exact hΘψ x ⟨hx', by rw [hUz]; exact ⟨hxU, hxβ⟩⟩
    obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦu⟩ := ih α' hα' (Or.inl hIne) η hη0 hηC'' hbad' Θ ψ
      (by rw [← hVz]; exact hΘm) hψ hagreeΘ
    refine ⟨Φ, hΦm, fun x hx hx0 => ?_, hΦ2, fun Ψ hΨm hΨ1 hΨ2 x hx => ?_⟩
    · have hxα := (hall x).1 hx0
      have hxV : x ∈ (vPad I VV UU α' hα' r₂).zeroSet := by rw [hVz]; exact ⟨hx, hxα.1⟩
      rw [hΦ1 x hx hxα.1]
      exact hΘφ x hxV hxα.2
    · refine hΦu Ψ hΨm (fun y hy hy0 => ?_) hΨ2 x hx
      have hyV : y ∈ (vPad I VV UU α' hα' r₂).zeroSet := by rw [hVz]; exact ⟨hy, hy0⟩
      refine hΘu Ψ (by rw [hdom]; exact isMultilinearOn_mono (by rw [hVz]; exact fun z hz => hz.1) hΨm)
        (fun z hz hz0 => ?_) (fun z hz => ?_) y ⟨hyV, Or.inr (hsub hyV)⟩
      · rw [hVz] at hz
        exact hΨ1 z hz.1 ((hall z).2 ⟨hz.2, hz0⟩)
      · rw [hVz, hUz] at hz
        exact hΨ2 z ⟨hz.1.1.1, hz.2.1⟩ hz.2.2

end FinalIter

end RestrictedAPInverse.Mil26E
