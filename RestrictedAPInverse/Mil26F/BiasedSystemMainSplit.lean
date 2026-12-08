module

public import RestrictedAPInverse.Mil26F.BiasedSystem

/-!
# [Mil26] §6: splitting off the last coordinate in `biasedsystemmm`

Freiman multihomomorphism step of `biasedsystemmm` ([Mil26] L1482-L1484), setting. The source writes `G_{[k]} = G_{[k-1]} × G_k`
and the dot-product map `A(x, y_{[k-1]}) · y_k = α_x(y_{[k]})`. Here the distinguished coordinate is any `i₀ : ι`
(`ι` of cardinality `k`), `G_{[k-1]}` is `PP G i₀ = ∏_{j ≠ i₀} G_j`, and the "dot product" is the duality: `A(x, w)` is the linear
functional `z ↦ α_x(w, z)` on `G_{i₀}`, an element of `Module.Dual (ZMod p) (G i₀)`. The extension `ins w z` of `w ∈ PP` and
`z ∈ G_{i₀}` to a point of `G_ι` is `Function.update (ext0 w) i₀ z`.

* `bias_eq_fibre`: the bias of a form `g` is the density of `{w ∈ PP : ∀ z, g(w, z) = 0}` (the orthogonality of characters in `G_{i₀}`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Ins

variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] (i₀ : ι)

/-- `G_{[k-1]}`: the product over the coordinates other than `i₀`. -/
abbrev PP (G : ι → Type) (i₀ : ι) : Type := ∀ j : {j : ι // j ≠ i₀}, G j.1

/-- Extension of `w ∈ PP` to a point of `G_ι` by `0` at `i₀`. -/
def ext0 (w : PP G i₀) : ∀ i, G i := fun i => if h : i = i₀ then 0 else w ⟨i, h⟩

/-- The point `(w, z)`: `w` outside `i₀`, `z` at `i₀`. -/
def ins (w : PP G i₀) (z : G i₀) : ∀ i, G i := Function.update (ext0 i₀ w) i₀ z

/-- Restriction to the coordinates outside `i₀`. -/
def res (y : ∀ i, G i) : PP G i₀ := fun j => y j.1

lemma ins_self (w : PP G i₀) (z : G i₀) : ins i₀ w z i₀ = z := by simp [ins]

lemma ins_ne (w : PP G i₀) (z : G i₀) {j : ι} (h : j ≠ i₀) : ins i₀ w z j = w ⟨j, h⟩ := by
  simp [ins, ext0, h]

lemma res_ins (w : PP G i₀) (z : G i₀) : res i₀ (ins i₀ w z) = w := by
  funext j
  exact ins_ne i₀ w z j.2

lemma ins_res (y : ∀ i, G i) : ins i₀ (res i₀ y) (y i₀) = y := by
  funext i
  by_cases h : i = i₀
  · subst h; simp [ins_self]
  · rw [ins_ne i₀ _ _ h]; rfl

lemma ins_update_self (w : PP G i₀) (z z' : G i₀) :
    ins i₀ w z' = Function.update (ins i₀ w z) i₀ z' := by
  simp [ins]

lemma ins_update_ne (w : PP G i₀) (z : G i₀) (j : {j : ι // j ≠ i₀}) (a : G j.1) :
    ins i₀ (Function.update w j a) z = Function.update (ins i₀ w z) j.1 a := by
  funext i
  by_cases h : i = i₀
  · subst h
    simp [ins_self, Function.update_of_ne j.2.symm]
  · rw [ins_ne i₀ _ _ h]
    by_cases hij : i = j.1
    · subst hij
      simp
    · rw [Function.update_of_ne hij, ins_ne i₀ _ _ h]
      have : (⟨i, h⟩ : {j : ι // j ≠ i₀}) ≠ j := fun e => hij (congrArg Subtype.val e)
      rw [Function.update_of_ne this]

/-- The splitting equivalence `G_ι ≃ G_{i₀} × PP`. -/
def splitEquiv : (∀ i, G i) ≃ G i₀ × PP G i₀ where
  toFun y := (y i₀, res i₀ y)
  invFun q := ins i₀ q.2 q.1
  left_inv y := ins_res i₀ y
  right_inv q := Prod.ext (ins_self i₀ q.2 q.1) (res_ins i₀ q.2 q.1)

variable [Fintype ι] [∀ i, Fintype (G i)]

lemma card_split : Fintype.card (∀ i, G i) = Fintype.card (G i₀) * Fintype.card (PP G i₀) := by
  rw [Fintype.card_congr (splitEquiv i₀), Fintype.card_prod]

end Ins

section Bias

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)] (i₀ : ι)

open Classical in
/-- The bias of a form `g` is the density of the fibres `{w ∈ PP : ∀ z, g(w, z) = 0}` ([LukaLowCodim] L200, in the product form
used here). -/
theorem bias_eq_fibre (g : (∀ i, G i) → ZMod p) (hg : IsFormOn p Finset.univ g) :
    bias p g = (((Finset.univ.filter fun w : PP G i₀ => ∀ z : G i₀, g (ins i₀ w z) = 0).card : ℕ) : ℂ) /
      (Fintype.card (PP G i₀) : ℂ) := by
  have hsum : ∑ x : ∀ i, G i, ep p (g x) = (Fintype.card (G i₀) : ℂ) *
      (((Finset.univ.filter fun w : PP G i₀ => ∀ z : G i₀, g (ins i₀ w z) = 0).card : ℕ) : ℂ) := by
    rw [← (splitEquiv (G := G) i₀).symm.sum_comp, Fintype.sum_prod_type_right]
    have h2 : ∀ w : PP G i₀, ∑ z : G i₀, ep p (g ((splitEquiv i₀).symm (z, w))) =
        if ∀ z : G i₀, g (ins i₀ w z) = 0 then (Fintype.card (G i₀) : ℂ) else 0 := by
      intro w
      have := Rank.sum_ep_update (p := p) i₀ (fun _ => 0) g (fun _ _ => rfl)
        (fun x a b => hg.2 i₀ (Finset.mem_univ _) x a b) (ext0 i₀ w)
      simp only [ep_zero, one_mul] at this
      simp only [zero_add] at this
      exact this
    simp only [h2]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (Fintype.card (∀ i, G i) : ℂ) =
      (Fintype.card (G i₀) : ℂ) * (Fintype.card (PP G i₀) : ℂ) := by
    exact_mod_cast card_split i₀
  have hpos : (Fintype.card (G i₀) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpos' : (Fintype.card (PP G i₀) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold bias
  rw [Fintype.expect_eq_sum_div_card, hsum, hcard]
  field_simp

end Bias

end RestrictedAPInverse.Mil26F
