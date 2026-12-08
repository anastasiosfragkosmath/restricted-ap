module

public import RestrictedAPInverse.Mil26E.BasicExt
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §8: the lemma on MM-`r`-maps with dense zero sets, steps 1-2

Steps of `mmrmapszerosetslemma` (arXiv:2609.33733v2/multihom2.tex, L1984-L1993):

* the global extension (L1989): `mmr_global_extension`, from `Mil26E.basicextensionstheory`;
* the layer pigeonhole (L1989-L1990): **the printed inequality does not follow** from the stated
  properties of the extension (see the docstring of `layer_pigeonhole_repaired`); only the repaired form is proved here and the
  printed inequality is not claimed.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

/-- **The global extension in `mmrmapszerosetslemma`** ([Mil26] L1989). An MM-`r`-map `φ` (homogeneous domain variety, `k` spaces)
agrees with a global multilinear map `Φ` on a homogeneous multilinear variety `W = {α = 0} ⊆ V` of codimension `s ≤ C (2r)^D`
(`C, D > 0` depend on `k` only; `(2r)^{O(1)}` is `C (2r)^D`). -/
theorem mmr_global_extension (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime] (G : Fin k → Type) [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)]
        [∀ i, Fintype (G i)] (H : Type) [AddCommGroup H] [Module (ZMod p) H] (r : ℕ) (φ : MMMap p G H r),
        φ.dom.IsHomogeneous →
          ∃ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ ∧
            ∃ (s : ℕ) (α : MixedLinearMap p G s), α.IsHomogeneous ∧ (s : ℝ) ≤ C * (2 * (r : ℝ)) ^ D ∧
              α.zeroSet ⊆ {x | x ∈ φ.dom.zeroSet ∧ Φ x = φ.toFun x} := by
  obtain ⟨C, D, hC, hD, h⟩ := Mil26E.basicextensionstheory k
  exact ⟨C, D, hC, hD, fun p _ G _ _ _ H _ _ r φ hφ => h p G H r φ.dom hφ φ.toFun φ.isMultilinearOn⟩

section Layer

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

open Classical in
/-- **The layer pigeonhole in `mmrmapszerosetslemma`, repaired.** The printed inequality
`|Z(φ) ∩ {α = λ}| ≥ c |{α = λ}| ≥ c p^{-ks} |G_{[k]}|` (L1990) does not follow from the stated properties of `W = {α = 0} ⊆ V`:
for `k = 1`, `G = F_p^n` (`n ≥ 2`), `V = {β = 0}` a hyperplane (`r = 1`), `φ = 0` on `V` (so `Z(φ) = V`, `c = 1`) and `α` a linear
form independent of `β` (`W = V ∩ {α = 0}` is a valid variety `⊆ V` of codimension `s = 1` on which `φ = Φ = 0`), every layer
`{α = λ}` has `|Z(φ) ∩ {α = λ}| = |G|/p² < |G|/p = c |{α = λ}|`. The repaired statement, which is what the rest of the proof
needs, is: if `|Z| ≥ c |V|` with `V = {β = 0}` homogeneous of codimension `r` and `α` has `s` components, some layer `{α = λ}` has
`|Z ∩ {α = λ}| ≥ c p^{-(kr + s)} |G_{[k]}|` (pigeonhole over the `p^s` values of `α`, and `lowcodsize` for `|V|`). -/
theorem layer_pigeonhole_repaired {r s : ℕ} (β : MixedLinearMap p G r) (hβ : β.IsHomogeneous) (α : MixedLinearMap p G s)
    (Z : Finset (∀ i, G i)) (c : ℝ) (hc : 0 ≤ c)
    (hZ : c * ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) ≤ Z.card) :
    ∃ lam : Fin s → ZMod p,
      c * (((p : ℝ) ^ (Fintype.card ι * r + s))⁻¹) * Fintype.card (∀ i, G i) ≤
        ((Z.filter fun y => ∀ j, α.comp j y = lam j).card : ℝ) := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hV := Mil26E.lowcodsize β hβ
  have hsum : (Z.card : ℝ) = ∑ lam : Fin s → ZMod p, ((Z.filter fun y => ∀ j, α.comp j y = lam j).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro hy; exact ⟨fun j => α.comp j y, hy, fun j => rfl⟩
      · rintro ⟨_, hy, _⟩; exact hy
    · intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y h1 h2
      apply hne
      funext j
      rw [← (Finset.mem_filter.1 h1).2 j, ← (Finset.mem_filter.1 h2).2 j]
  have hcardfun : Fintype.card (Fin s → ZMod p) = p ^ s := by simp [ZMod.card]
  set m : ℝ := (p : ℝ) ^ s with hm
  have hmpos : 0 < m := by positivity
  have hle : (∑ _l : Fin s → ZMod p, (Z.card : ℝ) / m) ≤
      ∑ lam : Fin s → ZMod p, ((Z.filter fun y => ∀ j, α.comp j y = lam j).card : ℝ) := by
    rw [← hsum, Finset.sum_const, Finset.card_univ, hcardfun, nsmul_eq_mul]
    push_cast
    rw [← hm]
    field_simp
    exact le_rfl
  obtain ⟨lam, _, hlam⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin s → ZMod p)) hle
  refine ⟨lam, le_trans ?_ hlam⟩
  have hN : (0 : ℝ) < ((p : ℝ) ^ (Fintype.card ι * r)) := by positivity
  calc c * (((p : ℝ) ^ (Fintype.card ι * r + s))⁻¹) * Fintype.card (∀ i, G i)
      = c / m * (((p : ℝ) ^ (Fintype.card ι * r))⁻¹ * Fintype.card (∀ i, G i)) := by
        rw [pow_add, mul_inv, hm]; field_simp
    _ ≤ c / m * ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = c * ((Finset.univ.filter fun y => y ∈ β.zeroSet).card : ℝ) / m := by ring
    _ ≤ Z.card / m := div_le_div_of_nonneg_right hZ hmpos.le

end Layer

end RestrictedAPInverse.Mil26F
