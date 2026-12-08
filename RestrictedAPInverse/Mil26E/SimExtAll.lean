module

public import RestrictedAPInverse.Mil26E.SimExtUnivFinal
public import RestrictedAPInverse.Mil26E.SimExtCor

/-!
# [Mil26] §4: the simultaneous extension theorems for every `I`, case split

Statements `sim-ext-final-ver` (arXiv:2609.33733v2/multihom2.tex L938-L968) and `simextcorsinglevar` (L969-L981):
`sim_ext_final_ver_all` and
`simext_cor_singlevar_all` combine the case `I ≠ [k]` (`sim_ext_final_ver`, `simext_cor_singlevar`: the pair hypothesis for
the directions `d ∉ I`) and the case `I = [k]` (`sim_ext_final_ver_univ`, `simext_cor_singlevar_univ`: global
quasirandomness of `(α, β)` with respect to `V ∩ U`, resp. `V`; there the printed pair hypothesis is vacuous and the
printed statement false). The hypothesis is the disjunction of the two, the constant is the sum of the two constants.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section All

open Classical in
/-- **`sim-ext-final-ver`, all `I`** ([Mil26] L938-L968). Hypothesis: either `I^c ≠ ∅` and the pair condition of the source
(for the directions `d ∉ I`), or `I = [k]` and the global `η`-quasirandomness of `(α, β)` with respect to `V ∩ U`
(for `I = [k]` the printed pair condition is vacuous and the printed statement false). Deviations from the printed
statement: the disjunctive hypothesis; `η ≤ p^{-C(r+r₁+r₂+1)}`; `C` depends on `k` only and precedes `p`; `V = {VV = 0}`,
`U = {UU = 0}` homogeneous with `r` components each; `U^{(I^c)}` is `UU.subZeroSet Iᶜ`; uniqueness is stated for the pair
together with the "Moreover" clause. -/
theorem sim_ext_final_ver_all (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)) (r r₁ r₂ : ℕ) (VV UU : MixedLinearMap p G r), VV.IsHomogeneous →
      UU.IsHomogeneous → ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l))
      (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      ((Iᶜ.Nonempty ∧ ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p)
          (pairMap (VV.append UU) d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2) ∨
        (I = Finset.univ ∧
          IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) (VV.append UU))) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (UU.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → x ∈ UU.zeroSet → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ φe ψe : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ) φe ∧
        IsMultilinearOn (UU.zeroSet ∩ VV.subZeroSet Iᶜ) ψe ∧
        (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, (∀ l, α l x = 0) → φe x = φ x) ∧
        (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → φe x = ψ x) ∧
        (∀ x ∈ UU.zeroSet ∩ VV.subZeroSet Iᶜ, (∀ l, β l x = 0) → ψe x = ψ x) ∧
        (∀ x ∈ UU.zeroSet ∩ VV.zeroSet, (∀ l, α l x = 0) → ψe x = φ x) ∧
        (∀ φ' ψ' : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ UU.subZeroSet Iᶜ) φ' →
          IsMultilinearOn (UU.zeroSet ∩ VV.subZeroSet Iᶜ) ψ' →
          (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, (∀ l, α l x = 0) → φ' x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.zeroSet, (∀ l, β l x = 0) → φ' x = ψ x) →
          (∀ x ∈ UU.zeroSet ∩ VV.subZeroSet Iᶜ, (∀ l, β l x = 0) → ψ' x = ψ x) →
          (∀ x ∈ UU.zeroSet ∩ VV.zeroSet, (∀ l, α l x = 0) → ψ' x = φ x) →
          (∀ x ∈ VV.zeroSet ∩ UU.subZeroSet Iᶜ, φ' x = φe x) ∧ (∀ x ∈ UU.zeroSet ∩ VV.subZeroSet Iᶜ, ψ' x = ψe x) ∧
          ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, φ' x = ψ' x) ∧
        ∀ x ∈ VV.zeroSet ∩ UU.zeroSet, φe x = ψe x := by
  obtain ⟨C₁, hC₁⟩ := sim_ext_final_ver k hk
  obtain ⟨C₂, hC₂⟩ := sim_ext_final_ver_univ k hk
  refine ⟨C₁ + C₂, ?_⟩
  intro p _ G _ _ _ H _ _ I r r₁ r₂ VV UU hVV hUU α hα β hβ η hη0 hηC hhyp φ ψ hφ hψ hagree
  rcases hhyp with ⟨hIc, hpair⟩ | ⟨hI, hQ⟩
  · exact hC₁ p G H I hIc r r₁ r₂ VV UU hVV hUU α hα β hβ η hη0
      (inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC) hpair φ ψ hφ hψ hagree
  · subst hI
    obtain ⟨φe, ψe, hφe, hψe, h1, h2, h3, h4, hu, hΦΨ⟩ := hC₂ p G H r r₁ r₂ VV UU hVV hUU α hα β hβ η hη0
      (inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC) hQ φ ψ hφ hψ hagree
    rw [subZeroSet_compl_univ_of_hom hUU, subZeroSet_compl_univ_of_hom hVV]
    simp only [Set.inter_univ]
    exact ⟨φe, ψe, hφe, hψe, h1, h2, h3, h4, hu, hΦΨ⟩

open Classical in
/-- **`simextcorsinglevar`, all `I`** ([Mil26] L969-L981). Hypothesis: either `I^c ≠ ∅` and the pair condition of the
source, or `I = [k]` and the global `η`-quasirandomness of `(α, β)` with respect to `V`. Deviations: the
disjunctive hypothesis; `η ≤ p^{-C(r+r₁+r₂+1)}`; `C` depends on `k` only and precedes `p`; `V = {VV = 0}` homogeneous with `r`
components. -/
theorem simext_cor_singlevar_all (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)]
      [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H]
      (I : Finset (Fin k)) (r r₁ r₂ : ℕ) (VV : MixedLinearMap p G r), VV.IsHomogeneous →
      ∀ (α : Fin r₁ → (∀ i, G i) → ZMod p) (hα : ∀ l, IsFormOn p I (α l))
      (β : Fin r₂ → (∀ i, G i) → ZMod p) (hβ : ∀ l, IsFormOn p I (β l)) (η : ℝ), 0 < η →
      η ≤ ((p : ℝ) ^ (C * (r + r₁ + r₂ + 1)))⁻¹ →
      ((Iᶜ.Nonempty ∧ ∀ d, d ∉ I → ((univ.filter fun ab : G d × G d =>
        ¬ IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p)
          (pairMap VV d ab.1 ab.2)).card : ℝ) ≤ η * (Fintype.card (G d) : ℝ) ^ 2) ∨
        (I = Finset.univ ∧
          IsQuasirandomMapWrt p η (Fin.append α β : Fin (r₁ + r₂) → (∀ i, G i) → ZMod p) VV)) →
      ∀ φ ψ : (∀ i, G i) → H, IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, α l x = 0}) φ →
      IsMultilinearOn (VV.zeroSet ∩ {x | ∀ l, β l x = 0}) ψ →
      (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → (∀ l, β l x = 0) → φ x = ψ x) →
      ∃ θ : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ ∧
        (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ x = φ x) ∧
        (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ x = ψ x) ∧
        ∀ θ' : (∀ i, G i) → H, IsMultilinearOn VV.zeroSet θ' →
          (∀ x ∈ VV.zeroSet, (∀ l, α l x = 0) → θ' x = φ x) →
          (∀ x ∈ VV.zeroSet, (∀ l, β l x = 0) → θ' x = ψ x) → ∀ x ∈ VV.zeroSet, θ' x = θ x := by
  obtain ⟨C₁, hC₁⟩ := simext_cor_singlevar k hk
  obtain ⟨C₂, hC₂⟩ := simext_cor_singlevar_univ k hk
  refine ⟨C₁ + C₂, ?_⟩
  intro p _ G _ _ _ H _ _ I r r₁ r₂ VV hVV α hα β hβ η hη0 hηC hhyp φ ψ hφ hψ hagree
  rcases hhyp with ⟨hIc, hpair⟩ | ⟨hI, hQ⟩
  · exact hC₁ p G H I hIc r r₁ r₂ VV hVV α hα β hβ η hη0
      (inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC) hpair φ ψ hφ hψ hagree
  · subst hI
    exact hC₂ p G H r r₁ r₂ VV hVV α hα β hβ η hη0
      (inv_pow_anti (Nat.mul_le_mul_right _ (by omega)) hηC) hQ φ ψ hφ hψ hagree

end All

end RestrictedAPInverse.Mil26E
