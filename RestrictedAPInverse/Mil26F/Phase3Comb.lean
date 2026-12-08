module

public import RestrictedAPInverse.Mil26F.Phase3Defs
public import RestrictedAPInverse.Mil26E.LinSysVanishCore

/-!
# [Mil26] The biased structure claim, the (ii) case: combinatorial and linear-algebra tools

Tools for the proof of the failure of (ii) of `mlbogregularization` (arXiv:2609.33733v2/multihom2.tex L1547-L1559):

* `expect_eq_expect_sliceI`, `norm_expect_le_expect_slice`: `‖𝔼_x ω(f x)‖ ≤ 𝔼_t ‖bias f_t‖`, where `f_t` is the form on `G_I`
  with the coordinates outside `I` frozen at `t` (the average over `t_{[k] ∖ I}` of L1556-L1559);
* `fsum`, `rsum`: the splitting of a linear combination `∑_l c_l β_l` of the components of a mixed-linear map into the
  components whose coordinate set contains `I` (the parts depending on all variables of `I`, `θ̃'`, `γ̃'`) and the others
  (the parts removed by Gowers-Cauchy-Schwarz), with their behaviour on `append`, `slice` and `padVar`;
  `rsum_decomp` presents `rsum` as a finite sum of forms each ignoring a coordinate of `I` (the input `R` of
  `gcs_removal_slice`);
* `Enum`, `enumSum`, `exists_enum`: a combination of the forms indexed by a set of size at most `r` is `enumSum e f`
  for an enumeration `e` of `((m + 1) p)^r` possible values (the count of at most `(pm)^{O(r)}` choices of `θ̃'`, `γ̃'`,
  L1555-L1556).
-/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse.Mil26E RestrictedAPInverse.Extension

section Slice

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]

/-- `𝔼_x F(x) = 𝔼_t 𝔼_u F(t with `I`-coordinates `u`)`. -/
lemma expect_eq_expect_sliceI (I : Finset ι) (F : (∀ i, G i) → ℂ) :
    𝔼 x, F x = 𝔼 t : ∀ i, G i, 𝔼 u : ∀ i : I, G i, F (sliceI I t u) := by
  have e1 : 𝔼 x, F x = 𝔼 w : ∀ i, G i, 𝔼 y : ∀ i, G i, F (I.piecewise y w) := by
    rw [Finset.expect_comm]
    exact (expect_expect_piecewise I F).symm
  rw [e1]
  refine Finset.expect_congr rfl fun w _ => ?_
  rw [expect_slice I w (fun y => F (I.piecewise y w)) (fun x y h => by
    have : I.piecewise x w = I.piecewise y w := by
      funext i
      by_cases hi : i ∈ I
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi, h i hi]
      · simp [Finset.piecewise_eq_of_notMem _ _ _ hi]
    rw [this])]
  refine Finset.expect_congr rfl fun q _ => ?_
  congr 1
  funext i
  by_cases hi : i ∈ I
  · simp [sliceI, sext, hi]
  · simp [sliceI, hi]

/-- `‖𝔼_x ω(f x)‖ ≤ 𝔼_t ‖bias f_t‖`. -/
lemma norm_expect_le_expect_slice (I : Finset ι) (f : (∀ i, G i) → ZMod p) :
    ‖𝔼 x, ep p (f x)‖ ≤ 𝔼 t : ∀ i, G i, ‖bias p (fun u : ∀ i : I, G i => f (sliceI I t u))‖ := by
  rw [expect_eq_expect_sliceI I (fun x => ep p (f x))]
  exact RCLike.norm_expect_le (K := ℂ)

end Slice

section FSum

variable {p : ℕ} {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- The part of the combination `∑ c_l β_l` on the components whose coordinate set contains `I`. -/
def fsum (I : Finset ι) {n : ℕ} (β : MixedLinearMap p G n) (c : Fin n → ZMod p) (w : ∀ i, G i) : ZMod p :=
  ∑ l, if I ⊆ β.supp l then c l * β.comp l w else 0

/-- The part of the combination on the components whose coordinate set does not contain `I`. -/
def rsum (I : Finset ι) {n : ℕ} (β : MixedLinearMap p G n) (c : Fin n → ZMod p) (w : ∀ i, G i) : ZMod p :=
  ∑ l, if I ⊆ β.supp l then 0 else c l * β.comp l w

lemma sum_eq_fsum_add_rsum (I : Finset ι) {n : ℕ} (β : MixedLinearMap p G n) (c : Fin n → ZMod p)
    (w : ∀ i, G i) : ∑ l, c l * β.comp l w = fsum I β c w + rsum I β c w := by
  unfold fsum rsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : I ⊆ β.supp l <;> simp [h]

lemma fsum_append (I : Finset ι) {n₁ n₂ : ℕ} (β : MixedLinearMap p G n₁) (γ : MixedLinearMap p G n₂)
    (c : Fin (n₁ + n₂) → ZMod p) (w : ∀ i, G i) :
    fsum I (β.append γ) c w = fsum I β (fun i => c (Fin.castAdd n₂ i)) w +
      fsum I γ (fun j => c (Fin.natAdd n₁ j)) w := by
  unfold fsum
  rw [Fin.sum_univ_add]
  simp [MixedLinearMap.append, Fin.append_left, Fin.append_right]

lemma fsum_slice (I : Finset ι) {n : ℕ} (β : MixedLinearMap p G n) (κ : ι) (hκ : κ ∉ I) (t : ∀ i, G i)
    (c : Fin n → ZMod p) (w : ∀ i, G i) :
    fsum I (β.slice {κ} t) c w = fsum I β c (({κ} : Finset ι).piecewise t w) := by
  unfold fsum
  refine Finset.sum_congr rfl fun l _ => ?_
  have : I ⊆ (β.slice {κ} t).supp l ↔ I ⊆ β.supp l := by
    show I ⊆ β.supp l \ {κ} ↔ _
    rw [Finset.subset_sdiff]
    simp [Finset.disjoint_singleton_right, hκ]
  simp only [this]
  rfl

lemma fsum_pad (I : Finset ι) {m : ℕ} (J : Fin m → Finset ι) (Φ : Fin m → (∀ i, G i) → ZMod p)
    (hΦ : ∀ i, IsFormOn p (J i) (Φ i)) (A : Finset (Fin m)) (c : Fin m → ZMod p) (w : ∀ i, G i) :
    fsum I (padVar J Φ hΦ A) c w = ∑ i ∈ A, c i * (if I ⊆ J i then Φ i w else 0) := by
  unfold fsum padVar
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ A)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ A),
      (if I ⊆ (if i ∈ A then J i else ∅) then c i * (if i ∈ A then Φ i else fun _ => 0) w else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i ∉ A := (Finset.mem_filter.1 hi).2
    simp [this]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [hi]

lemma fsum_eq_zero_of {I : Finset ι} {n : ℕ} (β : MixedLinearMap p G n) (c : Fin n → ZMod p) (w : ∀ i, G i)
    (h : ∀ l, ¬ I ⊆ β.supp l) : fsum I β c w = 0 := by
  unfold fsum
  exact Finset.sum_eq_zero fun l _ => by simp [h l]

lemma fsum_add_coef (I : Finset ι) {n : ℕ} (β : MixedLinearMap p G n) (c c' : Fin n → ZMod p) (w : ∀ i, G i) :
    fsum I β (c + c') w = fsum I β c w + fsum I β c' w := by
  unfold fsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : I ⊆ β.supp l <;> simp [h, add_mul]

/-- The `rsum` is a finite sum of forms each ignoring a coordinate of `I`. -/
lemma rsum_decomp (I : Finset ι) {n : ℕ} (β : MixedLinearMap p G n) (c : Fin n → ZMod p) :
    ∃ (R : {l : Fin n // ¬ I ⊆ β.supp l} → (∀ i, G i) → ZMod p) (j : {l : Fin n // ¬ I ⊆ β.supp l} → ι),
      (∀ l, j l ∈ I) ∧
      (∀ l, ∀ x x' : ∀ i, G i, (∀ i, i ≠ j l → x i = x' i) → R l x = R l x') ∧
      ∀ w, rsum I β c w = ∑ l, R l w := by
  have hj : ∀ l : {l : Fin n // ¬ I ⊆ β.supp l}, ∃ j, j ∈ I ∧ j ∉ β.supp l.1 := fun l => by
    simpa [Finset.not_subset] using l.2
  choose j hjI hjn using hj
  refine ⟨fun l w => c l.1 * β.comp l.1 w, j, hjI, fun l x x' h => ?_, fun w => ?_⟩
  · have := (β.isFormOn l.1).1 x x' (fun i hi => h i (fun e => hjn l (e ▸ hi)))
    simp [this]
  · unfold rsum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => ¬ I ⊆ β.supp l)]
    have h2 : ∑ l ∈ Finset.univ.filter (fun l => ¬ ¬ I ⊆ β.supp l),
        (if I ⊆ β.supp l then (0 : ZMod p) else c l * β.comp l w) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        have := (Finset.mem_filter.1 hl).2
        simp only [not_not] at this
        simp [this]
    rw [h2, add_zero]
    rw [Finset.sum_subtype (Finset.univ.filter (fun l => ¬ I ⊆ β.supp l))
      (p := fun l => ¬ I ⊆ β.supp l) (fun l => by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [l.2]

end FSum

section Enum

/-- An enumeration of at most `r` indices of `[m]` with coefficients in `F_p` (`none` is an empty slot). There are
`((m + 1) p)^r` of them (`card_enum`). -/
abbrev Enum (p m r : ℕ) := Fin r → Option (Fin m) × ZMod p

variable {p : ℕ} {m r : ℕ}

/-- The combination `∑_j c_j f_{i_j}` of the enumeration `e = (i_j, c_j)_j`. -/
def enumSum (e : Enum p m r) (f : Fin m → ZMod p) : ZMod p :=
  ∑ j, (e j).1.elim 0 fun i => (e j).2 * f i

lemma enumSum_add (e : Enum p m r) (f g : Fin m → ZMod p) :
    enumSum e (fun i => f i + g i) = enumSum e f + enumSum e g := by
  unfold enumSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (e j).1 with _ | i <;> simp [mul_add]

lemma card_enum (p m r : ℕ) [NeZero p] : Fintype.card (Enum p m r) = ((m + 1) * p) ^ r := by
  simp [Enum, Fintype.card_prod, Fintype.card_option]

/-- A combination over an index set `A` with `|A| ≤ r` is realized by an enumeration. -/
lemma exists_enum (A : Finset (Fin m)) (hA : A.card ≤ r) (c : Fin m → ZMod p) :
    ∃ e : Enum p m r, ∀ f : Fin m → ZMod p, ∑ i ∈ A, c i * f i = enumSum e f := by
  classical
  let ℓ : Fin A.card ≃ A := A.equivFin.symm
  let e : Enum p m r := fun j =>
    if h : j.val < A.card then (some (ℓ ⟨j.val, h⟩).1, c (ℓ ⟨j.val, h⟩).1) else (none, 0)
  refine ⟨e, fun f => ?_⟩
  set g : ℕ → ZMod p := fun j =>
    if h : j < A.card then c (ℓ ⟨j, h⟩).1 * f (ℓ ⟨j, h⟩).1 else 0 with hg
  have h1 : enumSum e f = ∑ j : Fin r, g j.val := by
    unfold enumSum
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val < A.card <;> simp [e, hg, h]
  rw [h1, Fin.sum_univ_eq_sum_range g r]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hA) (fun j _ hj => by
    have : ¬ j < A.card := by simpa using hj
    simp [hg, this])]
  rw [← Fin.sum_univ_eq_sum_range g A.card]
  have h2 : ∑ j : Fin A.card, g j.val = ∑ j : Fin A.card, c (ℓ j).1 * f (ℓ j).1 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hg, j.2]
  rw [h2, Fintype.sum_equiv ℓ _ (fun a : A => c a.1 * f a.1) (fun _ => rfl)]
  exact (Finset.sum_coe_sort A (fun i => c i * f i)).symm

end Enum

end RestrictedAPInverse.Mil26F
