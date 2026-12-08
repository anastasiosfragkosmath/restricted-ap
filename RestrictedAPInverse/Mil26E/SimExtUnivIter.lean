module

public import RestrictedAPInverse.Mil26E.SimExtUnivStep
public import RestrictedAPInverse.Mil26E.SimExtFinal

/-!
# [Mil26] §4: iteration of the single step for `I = [k]`
The case `I = [k]` of the first application of `simext-singlestepprop` in the proof of `sim-ext-final-ver`
([Mil26] L952-L957): `simext_iter_univ` extends `φ` from `V ∩ {α = 0}` to `V`, one component of `α` at a time (induction on the
number of components; the freed components are absorbed into the base variety by `vPadU`). There are no slices: the
quasirandomness hypothesis is `QGood` for a space `T` containing the components of `V` and `U` (for `I = [k]` it comes from
the global quasirandomness of `(α, β)` with respect to `V ∩ U`, `qgood_of_qmap`), transported to the enlarged varieties by
`qgood_univ_step`. The single step is `simext_singlestep_univ`.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section UnivIter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The base variety of one step of the iteration for `I = [k]`, padded to a common number of components:
`V ∩ {α' = 0}`. -/
def vPadU {r : ℕ} (VV : MixedLinearMap p G r) {r₁ : ℕ} (α' : Fin r₁ → (∀ i, G i) → ZMod p)
    (hα' : ∀ l, IsFormOn p Finset.univ (α' l)) (r₂ : ℕ) : MixedLinearMap p G ((r + r₁) + (r + r₂)) :=
  (VV.append (formsML Finset.univ α' hα')).append (zeroML Finset.univ (r + r₂))

/-- The second variety of one step of the iteration for `I = [k]`, padded: `U ∩ {β = 0}`. -/
def uPadU {r : ℕ} (UU : MixedLinearMap p G r) (r₁ : ℕ) {r₂ : ℕ}
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p Finset.univ (β l)) :
    MixedLinearMap p G ((r + r₁) + (r + r₂)) :=
  (zeroML Finset.univ (r + r₁)).append (UU.append (formsML Finset.univ β hβ))

lemma zeroSet_vPadU {r : ℕ} (VV : MixedLinearMap p G r) {r₁ : ℕ} (α' : Fin r₁ → (∀ i, G i) → ZMod p)
    (hα' : ∀ l, IsFormOn p Finset.univ (α' l)) (r₂ : ℕ) :
    (vPadU VV α' hα' r₂).zeroSet = VV.zeroSet ∩ {x | ∀ l, α' l x = 0} := by
  simp [vPadU, zeroSet_zeroML, zeroSet_formsML]

lemma zeroSet_uPadU {r : ℕ} (UU : MixedLinearMap p G r) (r₁ : ℕ) {r₂ : ℕ}
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p Finset.univ (β l)) :
    (uPadU UU r₁ β hβ).zeroSet = UU.zeroSet ∩ {x | ∀ l, β l x = 0} := by
  simp [uPadU, zeroSet_zeroML, zeroSet_formsML]

lemma isHomogeneous_vPadU (hI : (Finset.univ : Finset ι).Nonempty) {r : ℕ} {VV : MixedLinearMap p G r}
    (hVV : VV.IsHomogeneous) {r₁ : ℕ} (α' : Fin r₁ → (∀ i, G i) → ZMod p)
    (hα' : ∀ l, IsFormOn p Finset.univ (α' l)) (r₂ : ℕ) : (vPadU VV α' hα' r₂).IsHomogeneous :=
  isHomogeneous_append (isHomogeneous_append hVV (isHomogeneous_formsML hI _ _)) (isHomogeneous_zeroML hI _)

lemma isHomogeneous_uPadU (hI : (Finset.univ : Finset ι).Nonempty) {r : ℕ} {UU : MixedLinearMap p G r}
    (hUU : UU.IsHomogeneous) (r₁ : ℕ) {r₂ : ℕ} (β : Fin r₂ → (∀ i, G i) → ZMod p)
    (hβ : ∀ l, IsFormOn p Finset.univ (β l)) : (uPadU UU r₁ β hβ).IsHomogeneous :=
  isHomogeneous_append (isHomogeneous_zeroML hI _) (isHomogeneous_append hUU (isHomogeneous_formsML hI _ _))

/-- Global quasirandomness transfers to the enlarged varieties of one step (`I = [k]`). -/
lemma qgood_univ_step {r r₁ r₂ : ℕ} (VV UU : MixedLinearMap p G r)
    (α : Fin (r₁ + 1) → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p Finset.univ (α l))
    (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p Finset.univ (β l))
    (T : Submodule (ZMod p) ((∀ i, G i) → ZMod p)) {η : ℝ} (hV : CompsIn T VV) (hU : CompsIn T UU)
    (hQ : QGood p η α β T) :
    IsQuasirandomWrt p η (α (Fin.last r₁))
      ((vPadU VV (fun l => α (Fin.castSucc l)) (fun l => hα _) r₂).append (uPadU UU r₁ β hβ)) := by
  set α' : Fin r₁ → (∀ i, G i) → ZMod p := fun l => α (Fin.castSucc l) with hα'
  set S : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    T ⊔ Submodule.span (ZMod p) (Set.range α') ⊔ Submodule.span (ZMod p) (Set.range β) with hS
  have hTS : ∀ f ∈ T, f ∈ S := fun f hf => Submodule.mem_sup_left (Submodule.mem_sup_left hf)
  have hαS : ∀ l, α' l ∈ S := fun l =>
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨l, rfl⟩))
  have hβS : ∀ l, β l ∈ S := fun l => Submodule.mem_sup_right (Submodule.subset_span ⟨l, rfl⟩)
  have hzero : ∀ n : ℕ, CompsIn S (zeroML (p := p) (G := G) Finset.univ n) := fun n _ => S.zero_mem
  have hcomps : CompsIn S ((vPadU VV α' (fun l => hα _) r₂).append (uPadU UU r₁ β hβ)) := by
    refine compsIn_append ?_ ?_
    · refine compsIn_append (compsIn_append (fun j => hTS _ (hV j)) hαS) (hzero _)
    · exact compsIn_append (hzero _) (compsIn_append (fun j => hTS _ (hU j)) hβS)
  intro μ'
  set B' := (vPadU VV α' (fun l => hα _) r₂).append (uPadU UU r₁ β hβ) with hB'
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

open Classical in
/-- **Iteration of the single step over the components of `α`, case `I = [k]`** (the first application in the proof of
`sim-ext-final-ver`, [Mil26] L952-L957). The map `φ` lives on `V ∩ {α = 0}`; the extension `Φ` lives on `V`; it agrees
with `φ` on `{α = 0}` and with `ψ` on `V ∩ U ∩ {β = 0}`, and is unique with these properties. The quasirandomness hypothesis
is `QGood` for a space `T` containing the components of `V` and of `U`. -/
theorem simext_iter_univ (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (r r₂ : ℕ) (VV UU : MixedLinearMap p G r), VV.IsHomogeneous →
      UU.IsHomogeneous → ∀ (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p Finset.univ (β l))
      (T : Submodule (ZMod p) ((∀ i, G i) → ZMod p)), CompsIn T VV → CompsIn T UU →
      ∀ (r₁ : ℕ) (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p Finset.univ (α l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ → QGood p η α β T →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (UU.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ Φ : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet Φ ∧
        (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → Φ x = φ x) ∧
        (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → Φ x = ψ x) ∧
        ∀ Ψ : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet Ψ →
          (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → Ψ x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → Ψ x = ψ x) →
          ∀ x ∈ VV.zeroSet, Ψ x = Φ x := by
  obtain ⟨C0, hss⟩ := simext_singlestep_univ k hk
  refine ⟨2 * C0, ?_⟩
  intro p _ G _ _ _ H _ _ r r₂ VV UU hVV hUU β hβ T hTV hTU r₁
  have hIne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  induction r₁ with
  | zero =>
    intro α hα η hη0 hηC hQ φ ψ hφ hψ hagree
    have hset : {x : ∀ i, G i | ∀ l : Fin 0, α l x = 0} = Set.univ := by
      ext x; simp
    rw [hset, Set.inter_univ] at hφ
    refine ⟨φ, hφ, fun x _ _ => rfl, fun x hx hβ0 => ?_, fun Ψ _ hΨ _ x hx => ?_⟩
    · exact hagree x hx.1 (fun l => l.elim0) hx.2 hβ0
    · exact hΨ x hx (fun l => l.elim0)
  | succ r₁ ih =>
    intro α hα η hη0 hηC hQ φ ψ hφ hψ hagree
    set α' : Fin r₁ → (∀ i, G i) → ZMod p := fun l => α (Fin.castSucc l) with hα'def
    have hα' : ∀ l, IsFormOn p Finset.univ (α' l) := fun l => hα _
    have hVz := zeroSet_vPadU VV α' hα' r₂
    have hUz := zeroSet_uPadU UU r₁ β hβ
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hηC' : η ≤ ((p : ℝ) ^ (C0 * (((r + r₁) + (r + r₂)) + 1)))⁻¹ := by
      refine hηC.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 ?_))
      calc C0 * (((r + r₁) + (r + r₂)) + 1) ≤ C0 * (2 * (r + (r₁ + 1) + r₂ + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * C0 * (r + (r₁ + 1) + r₂ + 1) := by ring
    have hηC'' : η ≤ ((p : ℝ) ^ (2 * C0 * (r + r₁ + r₂ + 1)))⁻¹ := by
      refine hηC.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 ?_))
      exact Nat.mul_le_mul_left _ (by omega)
    have hq := qgood_univ_step VV UU α hα β hβ T hTV hTU hQ
    have hall : ∀ x : ∀ i, G i, (∀ l, α l x = 0) ↔ (∀ l, α' l x = 0) ∧ α (Fin.last r₁) x = 0 := by
      intro x; exact Fin.forall_fin_succ'
    have hsetφ : (vPadU VV α' hα' r₂).zeroSet ∩ {x | α (Fin.last r₁) x = 0} =
        VV.zeroSet ∩ {x | ∀ l, α l x = 0} := by
      rw [hVz]; ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hall x]
      tauto
    have hagree' : ∀ x ∈ (vPadU VV α' hα' r₂).zeroSet, α (Fin.last r₁) x = 0 →
        x ∈ (uPadU UU r₁ β hβ).zeroSet → φ x = ψ x := by
      intro x hx hx0 hxU
      rw [hVz] at hx
      rw [hUz] at hxU
      exact hagree x hx.1 ((hall x).2 ⟨hx.2, hx0⟩) hxU.1 hxU.2
    obtain ⟨Θ, hΘm, hΘφ, hΘψ, hΘu⟩ := hss p G H (α (Fin.last r₁)) (hα _) ((r + r₁) + (r + r₂))
      (vPadU VV α' hα' r₂) (uPadU UU r₁ β hβ) (isHomogeneous_vPadU hIne hVV α' hα' r₂)
      (isHomogeneous_uPadU hIne hUU r₁ β hβ) η hη0 hηC' hq φ ψ (by rw [hsetφ]; exact hφ)
      (by rw [hUz]; exact hψ) hagree'
    have hQ' : QGood p η α' β T := qgood_castSucc hQ
    have hagreeΘ : ∀ x ∈ VV.zeroSet, (∀ l, α' l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → Θ x = ψ x := by
      intro x hxV hx0 hxU hxβ
      have hx' : x ∈ (vPadU VV α' hα' r₂).zeroSet := by
        rw [hVz]; exact ⟨hxV, hx0⟩
      exact hΘψ x ⟨hx', by rw [hUz]; exact ⟨hxU, hxβ⟩⟩
    obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦu⟩ := ih α' hα' η hη0 hηC'' hQ' Θ ψ
      (by rw [← hVz]; exact hΘm) hψ hagreeΘ
    refine ⟨Φ, hΦm, fun x hx hx0 => ?_, hΦ2, fun Ψ hΨm hΨ1 hΨ2 x hx => ?_⟩
    · have hxα := (hall x).1 hx0
      have hxV : x ∈ (vPadU VV α' hα' r₂).zeroSet := by rw [hVz]; exact ⟨hx, hxα.1⟩
      rw [hΦ1 x hx hxα.1]
      exact hΘφ x hxV hxα.2
    · refine hΦu Ψ hΨm (fun y hy hy0 => ?_) hΨ2 x hx
      have hyV : y ∈ (vPadU VV α' hα' r₂).zeroSet := by rw [hVz]; exact ⟨hy, hy0⟩
      refine hΘu Ψ (isMultilinearOn_mono (fun z hz => by rw [hVz] at hz; exact hz.1) hΨm)
        (fun z hz hz0 => ?_) (fun z hz => ?_) y hyV
      · rw [hVz] at hz
        exact hΨ1 z hz.1 ((hall z).2 ⟨hz.2, hz0⟩)
      · rw [hVz, hUz] at hz
        exact hΨ2 z ⟨hz.1.1, hz.2.1⟩ hz.2.2

end UnivIter

end RestrictedAPInverse.Mil26E
