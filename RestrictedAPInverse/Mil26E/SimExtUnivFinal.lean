module

public import RestrictedAPInverse.Mil26E.SimExtUnivIter

/-!
# [Mil26] §4: `sim-ext-final-ver` and `simextcorsinglevar` for `I = [k]`

Statements `sim-ext-final-ver` (arXiv:2609.33733v2/multihom2.tex L938-L968) and `simextcorsinglevar` (L969-L981),
case `I = [k]`. For `I = [k]` the printed pair hypothesis is vacuous; the hypothesis
used here is the global quasirandomness of the tuple `(α, β)` with respect to `V ∩ U` (for the corollary: with respect to
`V`), and the extension domains `V ∩ U^{(∅)}`, `U ∩ V^{(∅)}` are `V`, `U` (a homogeneous variety has no component supported on
`∅`).

The proof is that of `sim_ext_final_ver` and `simext_cor_singlevar` with `simext_iter_univ` in place of `simext_iter`: `φ^ext`
and `ψ^ext` are obtained by iterating the single step; `φ^ext = ψ^ext` on `V ∩ U` comes from `vanishingmmmaps` (the global
quasirandomness is now the hypothesis, so no `2η` is lost); uniqueness is the uniqueness part of the iteration.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section UnivFinal

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- A homogeneous variety has no component supported on the empty set: `V^{(∅)}` is everything. -/
lemma subZeroSet_compl_univ_of_hom {r : ℕ} {VV : MixedLinearMap p G r} (hVV : VV.IsHomogeneous) :
    VV.subZeroSet (Finset.univ : Finset ι)ᶜ = Set.univ := by
  ext x
  refine ⟨fun _ => trivial, fun _ j hj => ?_⟩
  exfalso
  obtain ⟨i, hi⟩ := hVV j
  have := hj hi
  simp at this

open Classical in
/-- **`sim-ext-final-ver` for `I = [k]`** ([Mil26] L938-L968). The hypothesis is the
global `η`-quasirandomness of `(α, β)` with respect to `V ∩ U`; `φ^ext` lives on `V`, `ψ^ext` on `U`.

Deviations from the printed statement: (1) the printed pair hypothesis (vacuous for `I = [k]`) is replaced by the global
quasirandomness; (2) `η ≤ p^{-C(r+r₁+r₂+1)}`; (3) the constant `C` depends on `k` only and precedes `p`; (4) `V = {VV = 0}`,
`U = {UU = 0}` are homogeneous mixed-linear maps with `r` components each; (5) uniqueness is stated for the pair together with
the "Moreover" clause. -/
theorem sim_ext_final_ver_univ (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (r r₁ r₂ : ℕ) (VV UU : MixedLinearMap p G r), VV.IsHomogeneous →
      UU.IsHomogeneous → ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p Finset.univ (α l))
      (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p Finset.univ (β l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) (VV.append UU) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (UU.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ φe ψe : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet φe ∧
        IsMultilinearOn UU.zeroSet ψe ∧
        (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → φe x = φ x) ∧
        (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → φe x = ψ x) ∧
        (∀ x ∈ UU.zeroSet, (∀ l, β l x = 0) → ψe x = ψ x) ∧
        (∀ x ∈ UU.zeroSet ∩ VV.zeroSet, (∀ l, α l x = 0) → ψe x = φ x) ∧
        (∀ φ' ψ' : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet φ' →
          IsMultilinearOn UU.zeroSet ψ' →
          (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → φ' x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → φ' x = ψ x) →
          (∀ x ∈ UU.zeroSet, (∀ l, β l x = 0) → ψ' x = ψ x) →
          (∀ x ∈ UU.zeroSet ∩ VV.zeroSet, (∀ l, α l x = 0) → ψ' x = φ x) →
          (∀ x ∈ VV.zeroSet, φ' x = φe x) ∧ (∀ x ∈ UU.zeroSet, ψ' x = ψe x) ∧
          ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, φ' x = ψ' x) ∧
        ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, φe x = ψe x := by
  obtain ⟨C₁, hiter⟩ := simext_iter_univ k hk
  obtain ⟨C₂, hvan⟩ := vanishingmmmaps (Fin k)
  refine ⟨C₁ + 2 * C₂, ?_⟩
  intro p _ G _ _ _ H _ _ r r₁ r₂ VV UU hVV hUU α hα β hβ η hη0 hηC hQ φ ψ hφ hψ hagree
  have hIne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set T : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    Submodule.span (ZMod p) (Set.range (VV.append UU).comp) with hT
  have hTV : CompsIn T VV := fun j =>
    Submodule.subset_span ⟨Fin.castAdd r j, by simp only [MixedLinearMap.append, Fin.append_left]⟩
  have hTU : CompsIn T UU := fun j =>
    Submodule.subset_span ⟨Fin.natAdd r j, by simp only [MixedLinearMap.append, Fin.append_right]⟩
  have hη₁ : η ≤ ((p : ℝ) ^ (C₁ * (r + r₁ + r₂ + 1)))⁻¹ :=
    inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC
  have hη₂ : η ≤ ((p : ℝ) ^ (C₁ * (r + r₂ + r₁ + 1)))⁻¹ := by
    have : r + r₂ + r₁ + 1 = r + r₁ + r₂ + 1 := by omega
    rw [this]; exact hη₁
  have hφ' := (qgood_of_qmap hQ).1
  have hψ' := (qgood_of_qmap hQ).2
  obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦu⟩ := hiter p G H r r₂ VV UU hVV hUU β hβ T hTV hTU r₁ α hα η hη0 hη₁ hφ'
    φ ψ hφ hψ hagree
  obtain ⟨Ψ, hΨm, hΨ1, hΨ2, hΨu⟩ := hiter p G H r r₁ UU VV hUU hVV α hα T hTU hTV r₂ β hβ η hη0 hη₂ hψ'
    ψ φ hψ hφ (fun x hxU hxβ hxV hxα => (hagree x hxV hxα hxU hxβ).symm)
  -- vanishing of the difference on `V ∩ U`
  have hΔm : IsMultilinearOn (VV.zeroSet ∩ UU.zeroSet) (fun x => Φ x - Ψ x) :=
    isMultilinearOn_sub_final (isMultilinearOn_mono (fun x hx => hx.1) hΦm)
      (isMultilinearOn_mono (fun x hx => hx.2) hΨm)
  have hv1 : ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, α l x = 0) → Φ x - Ψ x = 0 := by
    intro x hx hx0
    rw [hΦ1 x hx.1 hx0, hΨ2 x ⟨hx.2, hx.1⟩ hx0, sub_self]
  have hv2 : ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → Φ x - Ψ x = 0 := by
    intro x hx hx0
    rw [hΦ2 x hx hx0, hΨ1 x hx.2 hx0, sub_self]
  have hΦΨ : ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, Φ x = Ψ x := by
    intro x hx
    by_cases hr1 : r₁ = 0
    · have := hv1 x hx (by intro l; exact absurd l.2 (by omega))
      exact sub_eq_zero.1 this
    by_cases hr2 : r₂ = 0
    · have := hv2 x hx (by intro l; exact absurd l.2 (by omega))
      exact sub_eq_zero.1 this
    have hle : C₂ * (r₁ + r₂ + (r + r)) ≤ (C₁ + 2 * C₂) * (r + r₁ + r₂ + 1) := by
      have h1 : C₂ * (r₁ + r₂ + (r + r)) ≤ C₂ * (2 * (r + r₁ + r₂ + 1)) := Nat.mul_le_mul_left _ (by omega)
      have h2 : C₂ * (2 * (r + r₁ + r₂ + 1)) = 2 * C₂ * (r + r₁ + r₂ + 1) := by ring
      have h3 : 2 * C₂ * (r + r₁ + r₂ + 1) ≤ (C₁ + 2 * C₂) * (r + r₁ + r₂ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h2η : η ≤ ((p : ℝ) ^ (C₂ * (r₁ + r₂ + (r + r))))⁻¹ := inv_pow_anti hle hηC
    have := hvan p G H Finset.univ hIne r₁ r₂ (r + r) α β hα hβ (VV.append UU) (isHomogeneous_append hVV hUU) η h2η
      hQ (fun x => Φ x - Ψ x) (by rw [MixedLinearMap.zeroSet_append]; exact hΔm)
      (fun x hx h => hv1 x (by simpa using hx) h) (fun x hx h => hv2 x (by simpa using hx) h) x
      (by simpa using hx)
    exact sub_eq_zero.1 this
  refine ⟨Φ, Ψ, hΦm, hΨm, hΦ1, hΦ2, hΨ1, hΨ2, ?_, hΦΨ⟩
  intro φ' ψ' hφ'm hψ'm h1 h2 h3 h4
  have e1 := hΦu φ' hφ'm h1 h2
  have e2 := hΨu ψ' hψ'm h3 h4
  refine ⟨fun x hx => e1 x hx, fun x hx => e2 x hx, fun x hx => ?_⟩
  rw [e1 x hx.1, e2 x hx.2]
  exact hΦΨ x hx

open Classical in
/-- **`simextcorsinglevar` for `I = [k]`** ([Mil26] L969-L981). Here `U = V`; the
hypothesis is the global `η`-quasirandomness of `(α, β)` with respect to `V`. Deviations: the printed pair hypothesis is
replaced by the global quasirandomness; `η ≤ p^{-C(r+r₁+r₂+1)}`; `C` depends on `k` only and precedes `p`; `V = {VV = 0}`
homogeneous with `r` components. -/
theorem simext_cor_singlevar_univ (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (r r₁ r₂ : ℕ) (VV : MixedLinearMap p G r), VV.IsHomogeneous →
      ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p Finset.univ (α l))
      (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p Finset.univ (β l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) VV →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ θ : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ ∧
        (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ x = φ x) ∧
        (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ x = ψ x) ∧
        ∀ θ' : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ' →
          (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ' x = φ x) →
          (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ' x = ψ x) → ∀ x ∈ VV.zeroSet, θ' x = θ x := by
  obtain ⟨C₁, hiter⟩ := simext_iter_univ k hk
  refine ⟨C₁, ?_⟩
  intro p _ G _ _ _ H _ _ r r₁ r₂ VV hVV α hα β hβ η hη0 hηC hQ φ ψ hφ hψ hagree
  set T : Submodule (ZMod p) ((∀ i, G i) → ZMod p) :=
    Submodule.span (ZMod p) (Set.range VV.comp) with hT
  have hTV : CompsIn T VV := fun j => Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦu⟩ := hiter p G H r r₂ VV VV hVV hVV β hβ T hTV hTV r₁ α hα η hη0 hηC
    (qgood_of_qmap hQ).1 φ ψ hφ hψ (fun x hx h1 _ h2 => hagree x hx h1 h2)
  refine ⟨Φ, hΦm, hΦ1, fun x hx h => hΦ2 x ⟨hx, hx⟩ h, ?_⟩
  intro θ' hθ'm h1 h2 x hx
  exact hΦu θ' hθ'm h1 (fun y hy h => h2 y hy.1 h) x hx

end UnivFinal

end RestrictedAPInverse.Mil26E
