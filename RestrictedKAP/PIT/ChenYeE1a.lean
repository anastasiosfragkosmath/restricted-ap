module

public import RestrictedKAP.PIT.ChenYeE2Defs
public import RestrictedKAP.PIT.WeakInvE
public import RestrictedAPInverse.Mil26E.PosCor

/-!
# Chen-Ye over an arbitrary finite field `E`: forms, bias, partition rank (part a)

`E`-versions of the basic vocabulary used in `ChenYeBasic`, `ChenYeLovett`, `ChenYeSteps`:
closure properties of `IsFormOnE`, orthogonality of the character `psiE`, the slice formula for the
bias, subadditivity of the bias (`biasE_mul_le`), and `PRLE` bookkeeping.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace RestrictedKAP.PIT.ChenYe.E

open RestrictedKAP.PIT.ChenYe.Small RestrictedKAP.PIT.ChenYe.Fq Finset
open scoped BigOperators Classical

section Forms

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)]

lemma isFormOnE_zero (I : Finset ι) : IsFormOnE E I (fun _ : (∀ i, G i) => (0 : E)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩

lemma isFormOnE_add {I : Finset ι} {f g : (∀ i, G i) → E} (hf : IsFormOnE E I f)
    (hg : IsFormOnE E I g) : IsFormOnE E I (fun x => f x + g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_, fun i hi x c a => ?_⟩
  · simp only [hf.1 x y h, hg.1 x y h]
  · simp only [hf.2.1 i hi, hg.2.1 i hi]; ring
  · simp only [hf.2.2 i hi, hg.2.2 i hi]; ring

lemma isFormOnE_const_mul {I : Finset ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E I f) (c : E) :
    IsFormOnE E I (fun x => c * f x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_, fun i hi x d a => ?_⟩
  · simp only [hf.1 x y h]
  · simp only [hf.2.1 i hi]; ring
  · simp only [hf.2.2 i hi]; ring

lemma isFormOnE_sum {I : Finset ι} {J : Type*} (s : Finset J) (f : J → (∀ i, G i) → E)
    (hf : ∀ j ∈ s, IsFormOnE E I (f j)) : IsFormOnE E I (fun x => ∑ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using isFormOnE_zero (E := E) (G := G) I
  | insert j s hj ih =>
    have := isFormOnE_add (hf j (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert hj] using this

lemma isFormOnE_mul_disjoint {I I' : Finset ι} (hd : Disjoint I I') {f g : (∀ i, G i) → E}
    (hf : IsFormOnE E I f) (hg : IsFormOnE E I' g) :
    IsFormOnE E (I ∪ I') (fun x => f x * g x) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_, fun i hi x c a => ?_⟩
  · beta_reduce
    rw [hf.1 x y fun i hi => h i (Finset.mem_union_left _ hi),
      hg.1 x y fun i hi => h i (Finset.mem_union_right _ hi)]
  · beta_reduce
    rcases Finset.mem_union.1 hi with hiI | hiI'
    · have hiI'' : i ∉ I' := fun h => Finset.disjoint_left.1 hd hiI h
      rw [hf.2.1 i hiI, isFormOnE_update_of_notMem hg hiI'', isFormOnE_update_of_notMem hg hiI'',
        isFormOnE_update_of_notMem hg hiI'']
      ring
    · have hiI'' : i ∉ I := fun h => Finset.disjoint_left.1 hd h hiI'
      rw [hg.2.1 i hiI', isFormOnE_update_of_notMem hf hiI'', isFormOnE_update_of_notMem hf hiI'',
        isFormOnE_update_of_notMem hf hiI'']
      ring
  · beta_reduce
    rcases Finset.mem_union.1 hi with hiI | hiI'
    · have hiI'' : i ∉ I' := fun h => Finset.disjoint_left.1 hd hiI h
      rw [hf.2.2 i hiI, isFormOnE_update_of_notMem hg hiI'', isFormOnE_update_of_notMem hg hiI'']
      ring
    · have hiI'' : i ∉ I := fun h => Finset.disjoint_left.1 hd h hiI'
      rw [hg.2.2 i hiI', isFormOnE_update_of_notMem hf hiI'', isFormOnE_update_of_notMem hf hiI'']
      ring

variable [Fintype ι]

lemma isFormOnE_prod_compl {I : Finset ι} {β γ : (∀ i, G i) → E}
    (hβ : IsFormOnE E I β) (hγ : IsFormOnE E Iᶜ γ) :
    IsFormOnE E Finset.univ (fun x => β x * γ x) := by
  have := isFormOnE_mul_disjoint (disjoint_compl_right (a := I)) hβ hγ
  rwa [Finset.union_compl] at this

/-- The linear functional `a ↦ f (x with x_i := a)` of a form `f` in a coordinate `i ∈ I`. -/
def sliceLin {I : Finset ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E I f) {c : ι} (hc : c ∈ I)
    (x : ∀ i, G i) : G c →ₗ[E] E where
  toFun y := f (Function.update x c y)
  map_add' a b := hf.2.1 c hc x a b
  map_smul' r a := by simpa using hf.2.2 c hc x r a

lemma sliceLin_apply {I : Finset ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E I f) {c : ι}
    (hc : c ∈ I) (x : ∀ i, G i) (y : G c) : sliceLin hf hc x y = f (Function.update x c y) := rfl

end Forms

section Bias

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
  {ι : Type*} [DecidableEq ι] [Fintype ι] {G : ι → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module E (G i)] [∀ i, Fintype (G i)]

lemma expect_psiE_slice {I : Finset ι} {f : (∀ i, G i) → E} (hf : IsFormOnE E I f) {c : ι}
    (hc : c ∈ I) (x : ∀ i, G i) :
    𝔼 y : G c, psiE p E (f (Function.update x c y)) =
      if (∀ y : G c, f (Function.update x c y) = 0) then 1 else 0 := by
  have h := sum_char_linear (psiE p E) psiE_zero psiE_add psiE_nontrivial (sliceLin hf hc x)
  have hc0 : (Fintype.card (G c) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hiff : sliceLin hf hc x = 0 ↔ ∀ y : G c, f (Function.update x c y) = 0 :=
    ⟨fun h0 y => LinearMap.congr_fun h0 y, fun h0 => LinearMap.ext h0⟩
  simp only [sliceLin_apply, hiff] at h
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, h]
  split_ifs <;> simp [hc0]

/-- The bias of a form on `I ∋ c` is the density of the points `x` whose `c`-slice vanishes. -/
lemma biasE_eq_expect_ind {I : Finset ι} {S : (∀ i, G i) → E} (hS : IsFormOnE E I S) {c : ι}
    (hc : c ∈ I) :
    biasE p E S =
      𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) := by
  unfold biasE
  rw [← RestrictedAPInverse.Mil26E.expect_expect_update c (fun x => psiE p E (S x))]
  exact Finset.expect_congr rfl fun x _ => expect_psiE_slice hS hc x

/-- For a form on a nonempty coordinate set, the bias is a nonnegative real. -/
lemma biasE_real {I : Finset ι} (hI : I.Nonempty) {S : (∀ i, G i) → E} (hS : IsFormOnE E I S) :
    ∃ b : ℝ, 0 ≤ b ∧ biasE p E S = b := by
  obtain ⟨c, hc⟩ := hI
  refine ⟨𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℝ) else 0),
    Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num, ?_⟩
  rw [biasE_eq_expect_ind hS hc, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Fubini along the coordinate `c`. -/
lemma biasE_eq_expect_slice (S : (∀ i, G i) → E) (c : ι) :
    biasE p E S = 𝔼 y : G c, biasE p E (fun x => S (Function.update x c y)) := by
  unfold biasE
  rw [Finset.expect_comm]
  exact (RestrictedAPInverse.Mil26E.expect_expect_update c (fun x => psiE p E (S x))).symm

lemma biasE_mul_le_empty {S T : (∀ i, G i) → E} (hS : IsFormOnE E ∅ S) (hT : IsFormOnE E ∅ T) :
    (biasE p E S * biasE p E T).re ≤ (biasE p E (fun x => S x + T x)).re := by
  have hb : ∀ {U : (∀ i, G i) → E}, IsFormOnE E ∅ U → biasE p E U = psiE p E (U 0) := by
    intro U hU
    unfold biasE
    rw [Finset.expect_congr rfl (g := fun _ => psiE p E (U 0)) fun x _ => by
      rw [hU.1 x 0 (fun i hi => absurd hi (Finset.notMem_empty i))]]
    exact Finset.expect_const Finset.univ_nonempty _
  have hST : IsFormOnE E ∅ (fun x => S x + T x) := isFormOnE_add hS hT
  rw [hb hS, hb hT, hb hST, ← psiE_add]

/-- **Subadditivity of the bias** (Lovett's Claim 1.6), over `E`. -/
theorem biasE_mul_le : ∀ (n : ℕ) (I : Finset ι), I.card = n → ∀ {S T : (∀ i, G i) → E},
    IsFormOnE E I S → IsFormOnE E I T →
      (biasE p E S * biasE p E T).re ≤ (biasE p E (fun x => S x + T x)).re := by
  intro n
  induction n with
  | zero =>
    intro I hI S T hS hT
    have : I = ∅ := Finset.card_eq_zero.1 hI
    subst this
    exact biasE_mul_le_empty hS hT
  | succ n ih =>
    intro I hI S T hS hT
    obtain ⟨c, hc⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    have hcard : (I.erase c).card = n := by rw [Finset.card_erase_of_mem hc]; omega
    have hST : IsFormOnE E I (fun x => S x + T x) := isFormOnE_add hS hT
    have e1 := biasE_eq_expect_slice (p := p) S c
    have e2 := biasE_eq_expect_slice (p := p) T c
    have hprod : biasE p E S * biasE p E T =
        𝔼 y : G c, 𝔼 z : G c, biasE p E (fun x => S (Function.update x c y)) *
          biasE p E (fun x => T (Function.update x c z)) := by
      rw [e1, e2, Finset.expect_mul_expect]
    have h1 : (biasE p E S * biasE p E T).re ≤
        𝔼 y : G c, 𝔼 z : G c, (biasE p E (fun x => S (Function.update x c y) +
          T (Function.update x c z))).re := by
      rw [hprod, Complex.re_expect]
      refine Finset.expect_le_expect fun y _ => ?_
      rw [Complex.re_expect]
      refine Finset.expect_le_expect fun z _ => ?_
      exact ih (I.erase c) hcard (isFormOnE_slice hS c y) (isFormOnE_slice hT c z)
    have h2 : 𝔼 y : G c, 𝔼 z : G c, biasE p E (fun x => S (Function.update x c y) +
          T (Function.update x c z)) =
        𝔼 x : ∀ i, G i, (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) *
          (if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℂ) else 0) := by
      have h3 : ∀ x : ∀ i, G i,
          (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) *
          (if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℂ) else 0) =
          𝔼 y : G c, 𝔼 z : G c, psiE p E (S (Function.update x c y)) *
            psiE p E (T (Function.update x c z)) := by
        intro x
        rw [← expect_psiE_slice (p := p) hS hc x, ← expect_psiE_slice (p := p) hT hc x,
          Finset.expect_mul_expect]
      simp_rw [h3]
      unfold biasE
      simp_rw [psiE_add]
      let F : G c → G c → (∀ i, G i) → ℂ := fun y z x =>
        psiE p E (S (Function.update x c y)) * psiE p E (T (Function.update x c z))
      show (𝔼 y : G c, 𝔼 z : G c, 𝔼 x : ∀ i, G i, F y z x) =
        𝔼 x : ∀ i, G i, 𝔼 y : G c, 𝔼 z : G c, F y z x
      calc (𝔼 y : G c, 𝔼 z : G c, 𝔼 x : ∀ i, G i, F y z x)
          = 𝔼 y : G c, 𝔼 x : ∀ i, G i, 𝔼 z : G c, F y z x :=
            Finset.expect_congr rfl fun y _ => Finset.expect_comm _ _ _
        _ = _ := Finset.expect_comm _ _ _
    have h4 : (𝔼 x : ∀ i, G i,
          (if (∀ y : G c, S (Function.update x c y) = 0) then (1 : ℂ) else 0) *
          (if (∀ y : G c, T (Function.update x c y) = 0) then (1 : ℂ) else 0)).re ≤
        (biasE p E (fun x => S x + T x)).re := by
      rw [biasE_eq_expect_ind hST hc, Complex.re_expect, Complex.re_expect]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases ha : ∀ y : G c, S (Function.update x c y) = 0
      · by_cases hb : ∀ y : G c, T (Function.update x c y) = 0
        · have hab : ∀ y : G c, S (Function.update x c y) + T (Function.update x c y) = 0 :=
            fun y => by rw [ha y, hb y, add_zero]
          simp [ha, hb]
        · simp only [hb, ha, ite_false, mul_zero, Complex.zero_re]
          split_ifs <;> simp
      · simp only [ha, ite_false, zero_mul, Complex.zero_re]
        split_ifs <;> simp
    calc (biasE p E S * biasE p E T).re
        ≤ 𝔼 y : G c, 𝔼 z : G c, (biasE p E (fun x => S (Function.update x c y) +
          T (Function.update x c z))).re := h1
      _ = (𝔼 y : G c, 𝔼 z : G c, biasE p E (fun x => S (Function.update x c y) +
          T (Function.update x c z))).re := by
        rw [Complex.re_expect]
        exact Finset.expect_congr rfl fun y _ => (Complex.re_expect _ _).symm
      _ ≤ _ := by rw [h2]; exact h4

end Bias

section PR

variable {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] [Fintype ι] {H : ι → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]

/-- Partition-rank decompositions over `E` are subadditive. -/
theorem PRLE_add {α β : (∀ i, H i) → E} {r s : ℕ}
    (hα : PRLE E α r) (hβ : PRLE E β s) : PRLE E (fun x => α x + β x) (r + s) := by
  obtain ⟨r1, hr1, I1, b1, g1, h1, e1⟩ := hα
  obtain ⟨r2, hr2, I2, b2, g2, h2, e2⟩ := hβ
  refine ⟨r1 + r2, by omega, Fin.append I1 I2, Fin.append b1 b2, Fin.append g1 g2, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using h1 i
    · simpa using h2 i
  · intro x
    rw [Fin.sum_univ_add]
    simp [e1 x, e2 x]

theorem PRLE_mono {T : (∀ i, H i) → E} {r s : ℕ} (h : r ≤ s) (hT : PRLE E T r) : PRLE E T s := by
  obtain ⟨r', hr', I, b, g, hI, e⟩ := hT
  exact ⟨r', hr'.trans h, I, b, g, hI, e⟩

theorem PRLE_zero_iff (T : (∀ i, H i) → E) : PRLE E T 0 ↔ ∀ x, T x = 0 := by
  constructor
  · rintro ⟨r', hr', I, b, g, hI, e⟩ x
    obtain rfl : r' = 0 := by omega
    simp [e x]
  · intro h
    exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simp [h x]⟩

/-- A partition-rank decomposition of the difference gives one of the negation. -/
theorem PRLE_neg {T : (∀ i, H i) → E} {r : ℕ} (hT : PRLE E T r) : PRLE E (fun x => -T x) r := by
  obtain ⟨r', hr', I, b, g, hI, e⟩ := hT
  refine ⟨r', hr', I, fun j x => - b j x, g, fun j => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hI j
    refine ⟨h1, h2, ?_, h4⟩
    have := isFormOnE_const_mul h3 (-1 : E)
    simpa using this
  · simp [e x]

theorem PRLE_sub {α β : (∀ i, H i) → E} {r s : ℕ}
    (hα : PRLE E α r) (hβ : PRLE E β s) : PRLE E (fun x => α x - β x) (r + s) := by
  have := PRLE_add hα (PRLE_neg hβ)
  simpa [sub_eq_add_neg] using this

end PR

end RestrictedKAP.PIT.ChenYe.E
