module

public import RestrictedAPInverse.Mil26F.Phase3TauQr

/-!
# [Mil26] the `τ` extension and agreement claims: auxiliary lemmas

* `isMultilinearOn_sub_on`, `isMultilinearOn_sum_zsmul`: closure of multilinearity on a set under differences and signed sums;
* `quasirandom_mono`: `IsQuasirandomWrt` is monotone in the threshold;
* `thresh_mul`: the threshold bookkeeping `p^A η ≤ (p^B)⁻¹` from `η ≤ (p^(A+B))⁻¹`;
* `linFn_pairMap_nzVar`: a combination of the components of the slice pair of the compression `nzVar B` is one of those of
  the slice pair of `B`;
* `lamRole_one`: a `LamRole4` form of a triple is a `LamRole` form of the one-term tuple;
* `MLBogData.famP_x_zero_iff`, `famP_y_zero_iff`: the zero sets of the two halves of the `qr`-family (the roles `x_i + a_i, x_i` and
  `y_i + a_i, y_i`) are `∩_i Q_{a_i,x_i}` and `∩_i Q_{a_i,y_i}`;
* `MLBogData.xTup`, `yTup`: the `4d`-tuples `(x_i + a_i, x_i)_i` and `(y_i + a_i, y_i)_i` of L1590 (with the pair order
  flipped for odd `i`, so that the tuple is additive when `∑ (-1)^i a_i = 0`), `sum_xTup`, `sum_yTup`: their alternating sums
  `∑_i (-1)^i (φ_{x_i+a_i} - φ_{x_i})`; `isAdditiveTuple_xTup`, `isAdditiveTuple_yTup`.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E Module

section Gen

variable {ι : Type*} {G : ι → Type*} {H : Type*} [AddCommGroup H]

lemma isMultilinearOn_sub_on [DecidableEq ι] [∀ i, AddCommGroup (G i)] {T : Set (∀ i, G i)} {f g : (∀ i, G i) → H}
    (hf : IsMultilinearOn T f) (hg : IsMultilinearOn T g) : IsMultilinearOn T (fun w => f w - g w) := by
  intro i x a b ha hb hab
  have h1 := hf i x a b ha hb hab
  have h2 := hg i x a b ha hb hab
  simp only
  rw [sub_add_sub_comm, h1, h2]

lemma isMultilinearOn_sum_zsmul [DecidableEq ι] [∀ i, AddCommGroup (G i)] {T : Set (∀ i, G i)} {J : Type*} [Fintype J]
    (c : J → ℤ) {f : J → (∀ i, G i) → H} (hf : ∀ j, IsMultilinearOn T (f j)) :
    IsMultilinearOn T (fun w => ∑ j, c j • f j w) := by
  intro i x a b ha hb hab
  simp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, hf j i x a b ha hb hab]

end Gen

section Pi

variable {p : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

lemma quasirandom_mono {η η' : ℝ} {f : (∀ i, G i) → ZMod p} {N : ℕ} {B : MixedLinearMap p G N}
    (h : IsQuasirandomWrt p η f B) (hle : η ≤ η') : IsQuasirandomWrt p η' f B :=
  fun μ => (h μ).trans_le hle

lemma linFn_pairMap_nzVar {N : ℕ} (B : MixedLinearMap p G N) {κ : ι} (z z' : G κ) {g : (∀ i, G i) → ZMod p}
    (h : LinFn (pairMap (nzVar B) κ z z') g) : LinFn (pairMap B κ z z') g := by
  obtain ⟨g₁, g₂, h₁, h₂, h12⟩ := linFn_append h
  have hl : ∀ pt : ∀ i, G i, ∀ g', LinFn ((nzVar B).slice {κ} pt) g' → LinFn (B.slice {κ} pt) g' := fun pt g' hg' =>
    LinFn.of_comp (fun l => ((nzIdx B).equivFin.symm l).1) (fun _ _ => rfl) hg'
  have := LinFn.of_append (hl _ _ h₁) (hl _ _ h₂)
  have hg : g = fun y => g₁ y + g₂ y := funext h12
  rw [hg]
  exact this

lemma thresh_mul [Fact p.Prime] {η : ℝ} (A B : ℕ) (h : η ≤ ((p : ℝ) ^ (A + B))⁻¹) :
    (p : ℝ) ^ A * η ≤ ((p : ℝ) ^ B)⁻¹ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc (p : ℝ) ^ A * η ≤ (p : ℝ) ^ A * ((p : ℝ) ^ (A + B))⁻¹ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((p : ℝ) ^ B)⁻¹ := by
        rw [pow_add]
        field_simp

end Pi

section Tuples

variable {p k m r : ℕ} [Fact p.Prime] {G₀ : Type} {G : Fin k → Type} [AddCommGroup G₀] [Fintype G₀]
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

namespace MLBogData

variable (d : MLBogData p k m r G₀ G) {s : G₀ → ℕ} {lam : ∀ x, Fin (s x) → (Fin r → ZMod p)}

lemma lamRole_one {t : G₀ × G₀ × G₀} {g : (∀ i, G i) → ZMod p} (h : d.LamRole4 lam t g) :
    d.LamRole lam (fun _ : Fin 1 => t) g := by
  have := LamRole.of_four (d := d) (lam := lam) (q := fun _ : Fin 1 => t) (gi := fun _ => g) (fun _ => h)
  simpa using this

/-- The `x`-roles `ρ.2 < 2` of the roles of a tuple. -/
def IsXRole {n : ℕ} (ρ : Fin n × Fin 4) : Prop := (ρ.2 : ℕ) < 2

instance {n : ℕ} : DecidablePred (IsXRole (n := n)) := fun ρ => inferInstanceAs (Decidable ((ρ.2 : ℕ) < 2))

lemma famP_x_zero_iff (sp : QrSplit lam) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (w : ∀ i, G i) :
    (∀ l, famP (d.Fall sp q) (fun σ => IsXRole σ.1) l w = 0) ↔
      ∀ i, w ∈ (d.Qvar sp.mu (q i).1 (q i).2.1).zeroSet := by
  rw [famP_zero_iff]
  constructor
  · intro h i
    rw [mem_zeroSet_Qvar]
    exact ⟨fun j => h ⟨(i, 0), j⟩ (by simp [IsXRole]), fun j => h ⟨(i, 1), j⟩ (by simp [IsXRole])⟩
  · intro h
    rintro ⟨⟨i, κ⟩, j⟩ hP
    have := h i
    rw [mem_zeroSet_Qvar] at this
    obtain ⟨h0, h1⟩ := this
    fin_cases κ
    · exact h0 j
    · exact h1 j
    · exact absurd hP (by simp [IsXRole])
    · exact absurd hP (by simp [IsXRole])

lemma famP_y_zero_iff (sp : QrSplit lam) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (w : ∀ i, G i) :
    (∀ l, famP (d.Fall sp q) (fun σ => ¬ IsXRole σ.1) l w = 0) ↔
      ∀ i, w ∈ (d.Qvar sp.mu (q i).1 (q i).2.2).zeroSet := by
  rw [famP_zero_iff]
  constructor
  · intro h i
    rw [mem_zeroSet_Qvar]
    exact ⟨fun j => h ⟨(i, 2), j⟩ (by simp [IsXRole]), fun j => h ⟨(i, 3), j⟩ (by simp [IsXRole])⟩
  · intro h
    rintro ⟨⟨i, κ⟩, j⟩ hP
    have := h i
    rw [mem_zeroSet_Qvar] at this
    obtain ⟨h0, h1⟩ := this
    fin_cases κ
    · exact absurd hP (by simp [IsXRole])
    · exact absurd hP (by simp [IsXRole])
    · exact h0 j
    · exact h1 j

open Classical in
/-- **The `x`-side `4d`-tuple** `(x_i + a_i, x_i)_i` of [Mil26] L1590 (position `2i + ε`; the order of the pair is flipped for
odd `i`, so that the tuple is additive when `∑ (-1)^i a_i = 0`). -/
def xTup {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (j : Fin (n * 2)) : G₀ :=
  if (((finProdFinEquiv.symm j).1 : ℕ) % 2 = 0) ↔ (((finProdFinEquiv.symm j).2 : ℕ) = 0) then
    (q (finProdFinEquiv.symm j).1).2.1 + (q (finProdFinEquiv.symm j).1).1 else (q (finProdFinEquiv.symm j).1).2.1

open Classical in
/-- **The `y`-side `4d`-tuple** `(y_i + a_i, y_i)_i` (same convention). -/
def yTup {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (j : Fin (n * 2)) : G₀ :=
  if (((finProdFinEquiv.symm j).1 : ℕ) % 2 = 0) ↔ (((finProdFinEquiv.symm j).2 : ℕ) = 0) then
    (q (finProdFinEquiv.symm j).1).2.2 + (q (finProdFinEquiv.symm j).1).1 else (q (finProdFinEquiv.symm j).1).2.2

lemma sum_tup_aux {H : Type} [AddCommGroup H] {n : ℕ} (F : Fin n → H) (F' : Fin n → H) (u : Fin (n * 2) → H)
    (hu : ∀ i : Fin n, u (finProdFinEquiv (i, 0)) = if (i : ℕ) % 2 = 0 then F i else F' i)
    (hu' : ∀ i : Fin n, u (finProdFinEquiv (i, 1)) = if (i : ℕ) % 2 = 0 then F' i else F i) :
    ∑ j : Fin (n * 2), ((-1 : ℤ) ^ (j : ℕ)) • u j = ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • (F i - F' i) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, hu i, hu' i]
  simp only [finProdFinEquiv_apply_val, Fin.val_zero, Fin.val_one, zero_add]
  have h0 : ((-1 : ℤ)) ^ (2 * (i : ℕ)) = 1 := by rw [pow_mul]; norm_num
  have h1 : ((-1 : ℤ)) ^ (1 + 2 * (i : ℕ)) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [h0, h1]
  rcases Nat.even_or_odd (i : ℕ) with he | ho
  · have hm : (i : ℕ) % 2 = 0 := Nat.even_iff.1 he
    simp [hm, he.neg_one_pow, sub_eq_add_neg]
  · have hm : ¬ (i : ℕ) % 2 = 0 := by rw [← Nat.even_iff]; exact Nat.not_even_iff_odd.2 ho
    simp [hm, ho.neg_one_pow, sub_eq_add_neg, add_comm]

variable {H : Type} [AddCommGroup H]

lemma sum_xTup (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (w : ∀ i, G i) :
    ∑ j : Fin (n * 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (xTup q j) w =
      ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • (φ ((q i).2.1 + (q i).1) w - φ (q i).2.1 w) := by
  refine sum_tup_aux (fun i => φ ((q i).2.1 + (q i).1) w) (fun i => φ (q i).2.1 w) _ (fun i => ?_) (fun i => ?_)
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [xTup, h]
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [xTup, h]

lemma sum_yTup (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (w : ∀ i, G i) :
    ∑ j : Fin (n * 2), ((-1 : ℤ) ^ (j : ℕ)) • φ (yTup q j) w =
      ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) • (φ ((q i).2.2 + (q i).1) w - φ (q i).2.2 w) := by
  refine sum_tup_aux (fun i => φ ((q i).2.2 + (q i).1) w) (fun i => φ (q i).2.2 w) _ (fun i => ?_) (fun i => ?_)
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [yTup, h]
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [yTup, h]

lemma isAdditiveTuple_xTup {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (h : altSum (fun i => (q i).1) = 0) :
    IsAdditiveTuple (xTup q) := by
  unfold IsAdditiveTuple altSum
  rw [sum_tup_aux (fun i => (q i).2.1 + (q i).1) (fun i => (q i).2.1) _ (fun i => ?_) (fun i => ?_)]
  · simpa [altSum] using h
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [xTup, h]
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [xTup, h]

lemma isAdditiveTuple_yTup {n : ℕ} (q : Fin n → G₀ × G₀ × G₀) (h : altSum (fun i => (q i).1) = 0) :
    IsAdditiveTuple (yTup q) := by
  unfold IsAdditiveTuple altSum
  rw [sum_tup_aux (fun i => (q i).2.2 + (q i).1) (fun i => (q i).2.2) _ (fun i => ?_) (fun i => ?_)]
  · simpa [altSum] using h
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [yTup, h]
  · by_cases h : (i : ℕ) % 2 = 0 <;> simp [yTup, h]

end MLBogData

end Tuples

end RestrictedAPInverse.Mil26F
