module

public import RestrictedAPInverse.Mil26E.PassStepCube
public import RestrictedAPInverse.Mil26E.Basic

/-!
# [Mil26] §8: the cube step of the lemma on MM-`r`-maps with dense zero sets

Cube count in `mmrmapszerosetslemma` (arXiv:2609.33733v2/multihom2.tex L1990-L1993): if all `2^k` mixed points
`(y_I, z_{[k]∖I})` of a pair `(y, z)` lie in `Z(φ) ∩ {α = λ}`, then `y - z ∈ W = {α = 0}` and `Φ(y - z) = 0`.

The identity behind it is the mixed-difference expansion `f(y - z) = ∑_{I ⊆ K} (-1)^{|K|-|I|} f(y_I, z_{K∖I})` for a map
`f` that is additive only in the coordinates of `K` (`expand_diff`), and only at the points whose coordinates are all among
`y_i, z_i, y_i - z_i` (this is what makes it usable for the MM-`r`-map `φ`, which is multilinear on `V` only); it extends
`Mil26E.mixedDiff_of_additive`, which needs additivity in every coordinate everywhere.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Finset RestrictedAPInverse

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

section Expand

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] {H : Type} [AddCommGroup H]

lemma corner_update {y z b : ∀ i, G i} (hb : ∀ j, b j = y j ∨ b j = z j) (a : ι) {v : G a}
    (hv : v = y a ∨ v = z a) (j : ι) :
    Function.update b a v j = y j ∨ Function.update b a v j = z j := by
  by_cases hj : j = a
  · subst hj; simpa using hv
  · rw [Function.update_of_ne hj]; exact hb j

/-- The mixed-difference expansion for a map that satisfies the subtraction rule in the coordinates of `K₀` at the points
whose coordinates are among `y_i, z_i, y_i - z_i`. -/
lemma expand_diff {f : (∀ i, G i) → H} (y z : ∀ i, G i) (K0 : Finset ι)
    (hsub : ∀ i ∈ K0, ∀ x : ∀ i, G i, (∀ j, x j = y j ∨ x j = z j ∨ x j = y j - z j) →
      f (Function.update x i (y i - z i)) = f (Function.update x i (y i)) - f (Function.update x i (z i))) :
    ∀ K : Finset ι, K ⊆ K0 → ∀ b : ∀ i, G i, (∀ j, b j = y j ∨ b j = z j) →
      f (K.piecewise (y - z) b) =
        ∑ I ∈ K.powerset, ((-1 : ℤ) ^ (K.card - I.card)) • f (I.piecewise y (K.piecewise z b)) := by
  intro K
  induction K using Finset.induction_on with
  | empty => intro _ b _; simp
  | insert a K ha ih =>
    intro hK0 b hb
    have hKK : K ⊆ K0 := fun x hx => hK0 (Finset.mem_insert_of_mem hx)
    have haK0 : a ∈ K0 := hK0 (Finset.mem_insert_self a K)
    have hx : ∀ j, K.piecewise (y - z) b j = y j ∨ K.piecewise (y - z) b j = z j ∨
        K.piecewise (y - z) b j = y j - z j := by
      intro j
      by_cases hj : j ∈ K
      · right; right; simp [Finset.piecewise_eq_of_mem _ _ _ hj]
      · rcases hb j with h | h
        · left; simp [Finset.piecewise_eq_of_notMem _ _ _ hj, h]
        · right; left; simp [Finset.piecewise_eq_of_notMem _ _ _ hj, h]
    have hL : f ((insert a K).piecewise (y - z) b) =
        f (K.piecewise (y - z) (Function.update b a (y a))) -
          f (K.piecewise (y - z) (Function.update b a (z a))) := by
      rw [Finset.piecewise_insert, Mil26E.pw_update_notMem' ha, Mil26E.pw_update_notMem' ha]
      simp only [Pi.sub_apply]
      exact hsub a haK0 _ hx
    rw [hL, ih hKK _ (corner_update hb a (Or.inl rfl)), ih hKK _ (corner_update hb a (Or.inr rfl)),
      Finset.sum_powerset_insert ha]
    have hcard : (insert a K).card = K.card + 1 := Finset.card_insert_of_notMem ha
    have h1 : ∑ I ∈ K.powerset, ((-1 : ℤ) ^ ((insert a K).card - I.card)) •
        f (I.piecewise y ((insert a K).piecewise z b)) =
        ∑ I ∈ K.powerset, -(((-1 : ℤ) ^ (K.card - I.card)) •
          f (I.piecewise y (K.piecewise z (Function.update b a (z a))))) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIK : I ⊆ K := Finset.mem_powerset.1 hI
      have hc : K.card + 1 - I.card = (K.card - I.card) + 1 := by
        have := Finset.card_le_card hIK; omega
      rw [hcard, hc, pow_succ, mul_neg_one, neg_smul, Finset.piecewise_insert, Mil26E.pw_update_notMem' ha]
    have h2 : ∑ I ∈ K.powerset, ((-1 : ℤ) ^ ((insert a K).card - (insert a I).card)) •
        f ((insert a I).piecewise y ((insert a K).piecewise z b)) =
        ∑ I ∈ K.powerset, ((-1 : ℤ) ^ (K.card - I.card)) •
          f (I.piecewise y (K.piecewise z (Function.update b a (y a)))) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIK : I ⊆ K := Finset.mem_powerset.1 hI
      have haI : a ∉ I := fun h => ha (hIK h)
      have hc : (insert a K).card - (insert a I).card = K.card - I.card := by
        rw [Finset.card_insert_of_notMem haI, hcard]; omega
      rw [hc]
      congr 2
      funext i
      by_cases hia : i = a
      · subst hia
        simp [Finset.piecewise, haI, ha]
      · by_cases hiI : i ∈ I
        · simp [Finset.piecewise, hia, hiI]
        · by_cases hiK : i ∈ K
          · simp [Finset.piecewise, hia, hiI, hiK]
          · simp [Finset.piecewise, hia, hiI, hiK]
    rw [h1, h2, Finset.sum_neg_distrib]
    abel

lemma corner_pw {y z b : ∀ i, G i} (hb : ∀ j, b j = y j ∨ b j = z j) (I K : Finset ι) (j : ι) :
    I.piecewise y (K.piecewise z b) j = y j ∨ I.piecewise y (K.piecewise z b) j = z j := by
  by_cases hI : j ∈ I
  · left; simp [Finset.piecewise_eq_of_mem _ _ _ hI]
  · by_cases hK : j ∈ K
    · right; simp [Finset.piecewise_eq_of_notMem _ _ _ hI, Finset.piecewise_eq_of_mem _ _ _ hK]
    · simpa [Finset.piecewise_eq_of_notMem _ _ _ hI, Finset.piecewise_eq_of_notMem _ _ _ hK] using hb j

lemma corner_eq_piecewise (y z c : ∀ i, G i) (hc : ∀ j, c j = y j ∨ c j = z j) :
    ∃ J : Finset ι, c = J.piecewise y z := by
  classical
  refine ⟨Finset.univ.filter fun i => c i = y i, ?_⟩
  funext i
  by_cases h : c i = y i
  · simp [Finset.piecewise, h]
  · have := (hc i).resolve_left h
    simp [Finset.piecewise, this]

section Forms

variable {p : ℕ} [Fact p.Prime] [∀ i, Module (ZMod p) (G i)]

lemma form_sub {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) {i : ι} (hi : i ∈ I)
    (x : ∀ i, G i) (u v : G i) :
    f (Function.update x i (u - v)) = f (Function.update x i u) - f (Function.update x i v) := by
  have := hf.2 i hi x (u - v) v
  rw [sub_add_cancel] at this
  rw [this]; abel

/-- A form on `I` vanishes at every point whose coordinates are among `y_i, z_i, y_i - z_i`, provided it vanishes at all
`2^k` mixed points `(y_J, z_{J^c})`. -/
lemma form_zero_of_corners {I : Finset ι} {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p I f) (y z : ∀ i, G i)
    (hc : ∀ c : ∀ i, G i, (∀ j, c j = y j ∨ c j = z j) → f c = 0)
    (x : ∀ i, G i) (hx : ∀ j, x j = y j ∨ x j = z j ∨ x j = y j - z j) : f x = 0 := by
  classical
  set K : Finset ι := I.filter fun i => x i = y i - z i with hK
  set b : ∀ i, G i := fun i => if x i = y i then y i else z i with hb
  have hbc : ∀ j, b j = y j ∨ b j = z j := by
    intro j; simp only [hb]; split_ifs <;> simp
  have hxe : f x = f (K.piecewise (y - z) b) := by
    refine hf.1 _ _ fun i hi => ?_
    by_cases hiK : i ∈ K
    · have := (Finset.mem_filter.1 hiK).2
      simp [Finset.piecewise_eq_of_mem _ _ _ hiK, this]
    · have hne : x i ≠ y i - z i := fun h => hiK (Finset.mem_filter.2 ⟨hi, h⟩)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hiK]
      simp only [hb]
      by_cases h : x i = y i
      · simp [h]
      · have := (hx i).resolve_left h
        simp [this.resolve_right hne]
  rw [hxe, expand_diff (f := f) y z I (fun i hi x _ => form_sub hf hi x _ _) K (Finset.filter_subset _ _) b hbc]
  exact Finset.sum_eq_zero fun J _ => by rw [hc _ (corner_pw hbc _ _), smul_zero]

lemma neg_one_pow_sub_mul {a b : ℕ} (h : b ≤ a) : ((-1 : ℤ) ^ (a - b)) = (-1) ^ a * (-1) ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add]
  have h2 : ((-1 : ℤ) ^ b) * ((-1) ^ b) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  generalize ((-1 : ℤ) ^ d) = x at *
  generalize ((-1 : ℤ) ^ b) = u at *
  linear_combination (-x) * h2

/-- **The cube step of `Mil26.mmrmapszerosetslemma`** ([Mil26] L1990-L1993): if all `2^k` mixed points of `(y, z)`
lie in `V`, have `φ = 0` and `α = λ`, then `y - z ∈ W`, `φ(y - z) = 0`, hence `Φ(y - z) = 0`. -/
theorem key_cube {r s : ℕ} (β : MixedLinearMap p G r) (φ : (∀ i, G i) → H)
    (hφ : IsMultilinearOn β.zeroSet φ) (α : MixedLinearMap p G s) (hα : α.IsHomogeneous)
    (Φ : (∀ i, G i) → H) (hαΦ : ∀ x ∈ α.zeroSet, x ∈ β.zeroSet ∧ Φ x = φ x)
    (lam : Fin s → ZMod p) (y z : ∀ i, G i)
    (hc : ∀ I : Finset ι, I.piecewise y z ∈ β.zeroSet ∧ φ (I.piecewise y z) = 0 ∧
      ∀ j, α.comp j (I.piecewise y z) = lam j) :
    Φ (y - z) = 0 := by
  have hV : ∀ x : ∀ i, G i, (∀ j, x j = y j ∨ x j = z j ∨ x j = y j - z j) → x ∈ β.zeroSet := by
    intro x hx j
    refine form_zero_of_corners (β.isFormOn j) y z (fun c hcc => ?_) x hx
    obtain ⟨J, rfl⟩ := corner_eq_piecewise y z c hcc
    exact (hc J).1 j
  have hα0 : ∀ j, α.comp j (y - z) = 0 := by
    intro j
    have hf := α.isFormOn j
    have hz : ∀ j', (z : ∀ i, G i) j' = y j' ∨ z j' = z j' := fun _ => Or.inr rfl
    have h := expand_diff (f := α.comp j) y z (α.supp j) (fun i hi x _ => form_sub hf hi x _ _)
      (α.supp j) (Finset.Subset.refl _) z hz
    rw [Finset.piecewise_same] at h
    have h1 : α.comp j ((α.supp j).piecewise (y - z) z) = α.comp j (y - z) := by
      refine hf.1 _ _ fun i hi => ?_
      simp [Finset.piecewise_eq_of_mem _ _ _ hi]
    rw [h1] at h
    rw [h]
    have h2 : ∀ I ∈ (α.supp j).powerset, ((-1 : ℤ) ^ ((α.supp j).card - I.card)) • α.comp j (I.piecewise y z) =
        ((-1 : ℤ) ^ (α.supp j).card * (-1) ^ I.card) • lam j := by
      intro I hI
      have hle := Finset.card_le_card (Finset.mem_powerset.1 hI)
      rw [(hc I).2.2 j, neg_one_pow_sub_mul hle]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_smul, ← Finset.mul_sum,
      Finset.sum_powerset_neg_one_pow_card_of_nonempty (hα j)]
    simp
  have hyz : y - z ∈ α.zeroSet := hα0
  obtain ⟨hyzV, hΦ⟩ := hαΦ _ hyz
  rw [hΦ]
  have hsub : ∀ i ∈ (Finset.univ : Finset ι), ∀ x : ∀ i, G i,
      (∀ j, x j = y j ∨ x j = z j ∨ x j = y j - z j) →
      φ (Function.update x i (y i - z i)) = φ (Function.update x i (y i)) - φ (Function.update x i (z i)) := by
    intro i _ x hx
    have hmem : ∀ v : G i, (v = y i ∨ v = z i ∨ v = y i - z i) → Function.update x i v ∈ β.zeroSet := by
      intro v hv
      refine hV _ fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa using hv
      · simpa [Function.update_of_ne hj] using hx j
    have := hφ i x (y i - z i) (z i) (hmem _ (Or.inr (Or.inr rfl))) (hmem _ (Or.inr (Or.inl rfl)))
      (by rw [sub_add_cancel]; exact hmem _ (Or.inl rfl))
    rw [sub_add_cancel] at this
    rw [← this]; abel
  have h := expand_diff (f := φ) y z Finset.univ hsub Finset.univ (Finset.Subset.refl _) z (fun _ => Or.inr rfl)
  rw [Finset.piecewise_same, Finset.piecewise_univ] at h
  rw [h]
  exact Finset.sum_eq_zero fun I _ => by rw [(hc I).2.1, smul_zero]

end Forms

end Expand

end RestrictedAPInverse.Mil26F
