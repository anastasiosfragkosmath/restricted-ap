module

public import RestrictedAPInverse.Mil26E.DichotomyWire
public import RestrictedAPInverse.Mil26E.LinSysVanishCore

/-!
# [Mil26] §3: quasirandomness with respect to every tuple of slices

Step `extension-to-U` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1172-L1196).

`dich_qr_tuple`: if `ρ` (forms on `I`) is `η`-quasirandom with respect to `V ⊕ β` (`β` of support `I`, no component of `V`
supported on a superset of `I`), then for *every* tuple of slices `V_{u_j}` (`u_j` arbitrary points) the character sum of
`ν·ρ + ∑ a_j·β + ∑ w_j·V_{u_j}` is below `η` in absolute value. The proof is Lovett's domination `dom_x`: the slices of the
components of `V` are forms on sets not containing `I`, so the sum is dominated by the bias of the form `ν·ρ + ∑ (∑_j a_j) β`
on `I`, which is below `η` by hypothesis. Consequently every slice (and every pair of slices) is good, which would replace the
exceptional set `X` (`quasirandomrest`, `bad_slices_card`) and the pair counts (`pair_slices_quasirandom`) of the printed proof.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open RestrictedAPInverse.Rank

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section DomQr

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

theorem dich_qr_tuple {I : Finset ι} (hI : I.Nonempty) {sV m t : ℕ} (V : MixedLinearMap p G sV)
    (hVI : ∀ j, ¬ I ⊆ V.supp j) (β : MixedLinearMap p G m) (hβs : ∀ j, β.supp j = I)
    (ρ : Fin t → (∀ i, G i) → ZMod p) (hρ : ∀ l, IsFormOn p I (ρ l)) {η : ℝ}
    (hq : IsQuasirandomMapWrt p η ρ (V.append β)) {J : Type} [Fintype J] (u : J → ∀ i, G i)
    (ν : Fin t → ZMod p) (hν : ν ≠ 0) (a : J → Fin m → ZMod p) (w : J → Fin sV → ZMod p) :
    ‖𝔼 x, ep p (∑ l, ν l * ρ l x + ∑ j, ∑ i, a j i * β.comp i x +
      ∑ j, ∑ l, w j l * V.comp l (Iᶜ.piecewise (u j) x))‖ < η := by
  set f : (∀ i, G i) → ZMod p := fun x => ∑ l, ν l * ρ l x + ∑ i, (∑ j, a j i) * β.comp i x with hf
  have hfI : IsFormOn p I f := by
    refine Rank.isFormOn_add (Rank.isFormOn_sum _ _ fun l _ => Rank.isFormOn_const_mul (hρ l) _)
      (Rank.isFormOn_sum _ _ fun i _ => Rank.isFormOn_const_mul (hβs i ▸ β.isFormOn i) _)
  have hdom := dom_x hI hfI (C := J × Fin sV) (fun c => V.supp c.2 \ Iᶜ)
    (fun c h => hVI c.2 (h.trans Finset.sdiff_subset))
    (fun c x => V.comp c.2 (Iᶜ.piecewise (u c.1) x)) (fun c => (V.slice Iᶜ (u c.1)).isFormOn c.2)
    (fun c => w c.1 c.2)
  have hph : ∀ x, ∑ l, ν l * ρ l x + ∑ j, ∑ i, a j i * β.comp i x +
      ∑ j, ∑ l, w j l * V.comp l (Iᶜ.piecewise (u j) x) =
      f x + ∑ c : J × Fin sV, w c.1 c.2 * V.comp c.2 (Iᶜ.piecewise (u c.1) x) := by
    intro x
    rw [Fintype.sum_prod_type, hf]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j i => a j i * β.comp i x)]
  simp only [hph]
  refine lt_of_le_of_lt hdom ?_
  have := hq ν hν (Fin.append (fun _ => 0) (fun i => ∑ j, a j i))
  have e : ∀ x, ∑ l, ν l * ρ l x + ∑ j : Fin (sV + m), (Fin.append (fun _ : Fin sV => (0 : ZMod p))
      (fun i => ∑ j, a j i)) j * (V.append β).comp j x = f x := by
    intro x
    rw [Fin.sum_univ_add]
    simp [MixedLinearMap.append, Fin.append_left, Fin.append_right, hf]
  simpa only [e] using this

end DomQr

end RestrictedAPInverse.Mil26E
