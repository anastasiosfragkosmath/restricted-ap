module

public import RestrictedAPInverse.Mil26E.LinSysSplit

/-!
# [Mil26] §3: the quasirandom split with the combined quasirandomness

Step `biased-quasirandom-split` of `nonvanishing-or-variety-dichotomy` (arXiv:2609.33733v2/multihom2.tex L1153), a
complement to `quasirandom_split` (`LinSysSplit.lean`), which exports the quasirandomness of the `ρ_j` only in the
normalised form "coefficient `1` on `ρ_j`" (item 4) and without the biased forms `β_i` (item 5). The slice map of
`extension-to-X-slices` is `V ⊕ β` and needs *every* nonzero combination `ν·ρ` quasirandom with respect to `V` and all the
`β_i` (the character sum is not invariant under the scaling `ν ↦ c ν`, so item 4 does not give it):

* `quasirandom_split_full`: the same split, with `‖𝔼 ω(∑ ν_j ρ_j + ∑ a_i β_i + ∑ w_l V_l)‖ < η` for every `ν ≠ 0`, every `a`
  and every `w`;
* `qrMap_append_of_split`: this is `IsQuasirandomMapWrt p η ρ (V.append β)`.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Module

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26E

section SplitFull

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- `quasirandom_split` with the combined quasirandomness (every `ν ≠ 0`, every `a`, every `w`). -/
theorem quasirandom_split_full (η : ℝ) {s r : ℕ} (α : Fin s → (∀ i, G i) → ZMod p) (V : MixedLinearMap p G r) :
    ∃ (m t : ℕ) (lam : Fin m → (Fin s → ZMod p)) (mu : Fin t → (Fin s → ZMod p))
      (bs : Basis (Fin m ⊕ Fin t) (ZMod p) (Fin s → ZMod p)),
      (∀ i, bs (Sum.inl i) = lam i) ∧ (∀ j, bs (Sum.inr j) = mu j) ∧ m + t = s ∧
      (∀ i, ¬ IsQuasirandomWrt p η (comb α (lam i)) V) ∧
      (∀ x, (∀ l, α l x = 0) ↔ (∀ i, comb α (lam i) x = 0) ∧ ∀ j, comb α (mu j) x = 0) ∧
      (∀ (ν : Fin t → ZMod p), ν ≠ 0 → ∀ (w : Fin r → ZMod p) (a : Fin m → ZMod p),
        ‖𝔼 x, ep p (∑ j, ν j * comb α (mu j) x + ∑ i, a i * comb α (lam i) x + ∑ l, w l * V.comp l x)‖ < η) := by
  obtain ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, hspan⟩ :=
    exists_maximal_split (p := p) (s := s) (fun κ => ¬ IsQuasirandomWrt p η (comb α κ) V)
  have hgood : ∀ κ, κ ∉ Submodule.span (ZMod p) (Set.range lam) → IsQuasirandomWrt p η (comb α κ) V := by
    intro κ hκ
    by_contra h
    exact hκ (hspan κ h)
  have hlin : ∀ (a : Fin m → ZMod p) (b : Fin t → ZMod p) (x : ∀ i, G i),
      comb α (∑ i, a i • lam i + ∑ j, b j • mu j) x =
        ∑ i, a i * comb α (lam i) x + ∑ j, b j * comb α (mu j) x := by
    intro a b x
    simp [comb, map_add, map_sum, map_smul]
  refine ⟨m, t, lam, mu, bs, hl, hm, hmt, hB, fun x => zero_iff_basis α bs hl hm x, ?_⟩
  intro ν hν w a
  have hq := hgood _ (not_mem_span_lam bs hl hm a ν hν) w
  have e : ∀ x, comb α (∑ i, a i • lam i + ∑ j, ν j • mu j) x + ∑ l, w l * V.comp l x =
      ∑ j, ν j * comb α (mu j) x + ∑ i, a i * comb α (lam i) x + ∑ l, w l * V.comp l x := by
    intro x
    rw [hlin]
    ring
  simpa only [e] using hq

/-- The combined quasirandomness: the `ρ_j = μ_j·α` form an `η`-quasirandom map with respect to `V` together with the forms
`β_i = λ_i·α` (the map `V ⊕ β` of the slices). -/
lemma qrMap_append_of_split {η : ℝ} {s r m t : ℕ} (α : Fin s → (∀ i, G i) → ZMod p) (V : MixedLinearMap p G r)
    (lam : Fin m → (Fin s → ZMod p)) (mu : Fin t → (Fin s → ZMod p))
    (hq : ∀ (ν : Fin t → ZMod p), ν ≠ 0 → ∀ (w : Fin r → ZMod p) (a : Fin m → ZMod p),
      ‖𝔼 x, ep p (∑ j, ν j * comb α (mu j) x + ∑ i, a i * comb α (lam i) x + ∑ l, w l * V.comp l x)‖ < η)
    (β : MixedLinearMap p G m) (hβ : ∀ i, β.comp i = comb α (lam i)) :
    IsQuasirandomMapWrt p η (fun j => comb α (mu j)) (V.append β) := by
  intro ν hν w'
  have := hq ν hν (fun l => w' (Fin.castAdd m l)) (fun i => w' (Fin.natAdd r i))
  convert this using 4 with x
  simp only [Fin.sum_univ_add, MixedLinearMap.append, Fin.append_left, Fin.append_right, hβ]
  ring

end SplitFull

end RestrictedAPInverse.Mil26E
