module

public import RestrictedAPInverse.Mil26E.DichotomyThetaPrime
public import RestrictedAPInverse.Mil26E.DichotomyDomQr

/-!
# [Mil26] §3: quasirandomness of every slice and every pair of slices

Step `extension-to-U` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1172-L1196).

From `dich_qr_tuple`: if `ρ` is `η`-quasirandom with respect to `V ⊕ β`, then `ρ` is `η`-quasirandom with respect to the slice
`(V ⊕ β)_{y_{I^c}}` for every `y` (`etu_qr_slice`) and with respect to the pair of slices
`(V ⊕ β)_{u} ⊕ (V ⊕ β)_{u'}` for every `u, u'` (`etu_qr_pair`). This replaces the exceptional set `X` of bad slices and the
pair counts of the printed proof.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section ExtToUQr

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma etu_append_comp_left {r s : ℕ} (M₁ : MixedLinearMap p G r) (M₂ : MixedLinearMap p G s) (j : Fin r) :
    (M₁.append M₂).comp (Fin.castAdd s j) = M₁.comp j := by
  simp [MixedLinearMap.append]

lemma etu_append_comp_right {r s : ℕ} (M₁ : MixedLinearMap p G r) (M₂ : MixedLinearMap p G s) (j : Fin s) :
    (M₁.append M₂).comp (Fin.natAdd r j) = M₂.comp j := by
  simp [MixedLinearMap.append]

lemma etu_slice_sum {I : Finset ι} {sV m : ℕ} (V : MixedLinearMap p G sV) (β : MixedLinearMap p G m)
    (hβs : ∀ j, β.supp j = I) (y : ∀ i, G i) (μ : Fin (sV + m) → ZMod p) (x : ∀ i, G i) :
    ∑ j, μ j * ((V.append β).slice Iᶜ y).comp j x =
      ∑ l, μ (Fin.castAdd m l) * V.comp l (Iᶜ.piecewise y x) + ∑ i, μ (Fin.natAdd sV i) * β.comp i x := by
  rw [Fin.sum_univ_add]
  congr 1
  · simp [MixedLinearMap.append, MixedLinearMap.slice, Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [MixedLinearMap.append, MixedLinearMap.slice, Fin.append_right]
    congr 1
    refine (β.isFormOn i).1 _ _ fun k hk => ?_
    have : k ∉ Iᶜ := by rw [hβs i] at hk; simpa using hk
    simp [Finset.piecewise_eq_of_notMem _ _ _ this]

/-- Quasirandomness of every slice (`dich_qr_tuple`). -/
lemma etu_qr_slice {I : Finset ι} (hI : I.Nonempty) {sV m t : ℕ} (V : MixedLinearMap p G sV)
    (hVI : ∀ j, ¬ I ⊆ V.supp j) (β : MixedLinearMap p G m) (hβs : ∀ j, β.supp j = I)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ}
    (hq : IsQuasirandomMapWrt p η ρ (V.append β)) (y : ∀ i, G i) :
    IsQuasirandomMapWrt p η ρ ((V.append β).slice Iᶜ y) := by
  intro ν hν μ
  have h := dich_qr_tuple hI V hVI β hβs ρ hρ hq (J := Unit) (fun _ => y) ν hν
    (fun _ => fun i => μ (Fin.natAdd sV i)) (fun _ => fun l => μ (Fin.castAdd m l))
  refine lt_of_eq_of_lt ?_ h
  congr 2
  funext x
  congr 1
  simp only [etu_slice_sum V β hβs y μ x, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
  ring

/-- Quasirandomness of every pair of slices (`dich_qr_tuple`). -/
lemma etu_qr_pair {I : Finset ι} (hI : I.Nonempty) {sV m t : ℕ} (V : MixedLinearMap p G sV)
    (hVI : ∀ j, ¬ I ⊆ V.supp j) (β : MixedLinearMap p G m) (hβs : ∀ j, β.supp j = I)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ}
    (hq : IsQuasirandomMapWrt p η ρ (V.append β)) (ya yb : ∀ i, G i) :
    IsQuasirandomMapWrt p η ρ (((V.append β).slice Iᶜ ya).append ((V.append β).slice Iᶜ yb)) := by
  intro ν hν μ
  have h := dich_qr_tuple hI V hVI β hβs ρ hρ hq (J := Bool) (fun b => if b then yb else ya) ν hν
    (fun b => fun i => if b then μ (Fin.natAdd (sV + m) (Fin.natAdd sV i)) else μ (Fin.castAdd (sV + m) (Fin.natAdd sV i)))
    (fun b => fun l => if b then μ (Fin.natAdd (sV + m) (Fin.castAdd m l)) else μ (Fin.castAdd (sV + m) (Fin.castAdd m l)))
  refine lt_of_eq_of_lt ?_ h
  congr 2
  funext x
  congr 1
  have e1 : ∑ j, μ j * (((V.append β).slice Iᶜ ya).append ((V.append β).slice Iᶜ yb)).comp j x =
      ∑ j : Fin (sV + m), μ (Fin.castAdd (sV + m) j) * ((V.append β).slice Iᶜ ya).comp j x +
      ∑ j : Fin (sV + m), μ (Fin.natAdd (sV + m) j) * ((V.append β).slice Iᶜ yb).comp j x := by
    rw [Fin.sum_univ_add]
    simp only [etu_append_comp_left, etu_append_comp_right]
  rw [e1, etu_slice_sum V β hβs ya (fun j => μ (Fin.castAdd (sV + m) j)) x,
    etu_slice_sum V β hβs yb (fun j => μ (Fin.natAdd (sV + m) j)) x]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

end ExtToUQr

end RestrictedAPInverse.Mil26E
