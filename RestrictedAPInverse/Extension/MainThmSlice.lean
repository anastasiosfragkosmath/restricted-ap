module

public import RestrictedAPInverse.Extension.QrExtension
public import RestrictedAPInverse.Extension.Prelim

/-!
# [MultilinearExtensions] Theorem 1.4: slices over a coordinate set `S` (infrastructure for the induction step)

The inductive step of the proof of Theorem 1.4 ([MultilinearExtensions] L558-L587) slices the product `G_ι` along a
coordinate set `S`: a point is a pair `(x_{ι∖S}, y_S)`. Here `sext S x y` is the point with `S`-part `y : ∀ i : S, G i` and
the other coordinates taken from `x`; `sliceForm S x f` is the slice `y ↦ f (x_{ι∖S}, y)` of a form, a form on `I ∩ S` in the
index type `↥S` (`isFormOn_sliceForm`). The bias of a form on `S` is the bias of its slice (`bias_sliceForm`).

`mlmOfFam` builds a mixed-linear map from a family of forms indexed by a finite type, and `VarSet P r Z` says that `Z` is the
zero set of a mixed-linear map with at most `r` components whose coordinate sets all satisfy `P` (a multilinear variety of
codimension at most `r`, with the given restriction on the coordinate sets). `Tq p k N` is the quasirandomness threshold of
the extension theorem.
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Extension

open RestrictedAPInverse.Rank

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The point of `G_ι` with `S`-coordinates `y` and the other coordinates of `x`. -/
def sext (S : Finset ι) (x : ∀ i, G i) (y : ∀ i : S, G i.1) : ∀ i, G i :=
  fun i => if h : i ∈ S then y ⟨i, h⟩ else x i

/-- The slice `y ↦ f (x_{ι∖S}, y)` of a function on the product, as a function on the `S`-product. -/
def sliceForm (S : Finset ι) (x : ∀ i, G i) (f : (∀ i, G i) → ZMod p) : (∀ i : S, G i.1) → ZMod p :=
  fun y => f (sext S x y)

lemma sext_of_mem (S : Finset ι) (x : ∀ i, G i) (y : ∀ i : S, G i.1) {i : ι} (h : i ∈ S) :
    sext S x y i = y ⟨i, h⟩ := by simp [sext, h]

lemma sext_of_notMem (S : Finset ι) (x : ∀ i, G i) (y : ∀ i : S, G i.1) {i : ι} (h : i ∉ S) :
    sext S x y i = x i := by simp [sext, h]

lemma restrict_sext (S : Finset ι) (x : ∀ i, G i) (y : ∀ i : S, G i.1) : S.restrict (sext S x y) = y := by
  funext i
  exact sext_of_mem S x y i.2

lemma sext_restrict (S : Finset ι) (x w : ∀ i, G i) : sext S x (S.restrict w) = S.piecewise w x := by
  funext i
  by_cases h : i ∈ S
  · simp [sext_of_mem S x _ h, h]
  · simp [sext_of_notMem S x _ h, h]

lemma sext_update_of_mem (S : Finset ι) (x : ∀ i, G i) (y : ∀ i : S, G i.1) {j : ι} (hj : j ∈ S)
    (a : G j) : sext S x (Function.update y ⟨j, hj⟩ a) = Function.update (sext S x y) j a := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [sext_of_mem S x _ hj]
  · by_cases h : i ∈ S
    · rw [sext_of_mem S x _ h, Function.update_of_ne hij,
        Function.update_of_ne (fun e => hij (congrArg Subtype.val e))]
      exact (sext_of_mem S x y h).symm
    · rw [sext_of_notMem S x _ h, Function.update_of_ne hij, sext_of_notMem S x _ h]

lemma sext_update_of_notMem (S : Finset ι) (x : ∀ i, G i) (y : ∀ i : S, G i.1) {j : ι} (hj : j ∉ S)
    (a : G j) : sext S (Function.update x j a) y = Function.update (sext S x y) j a := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [sext_of_notMem S _ _ hj]
  · by_cases h : i ∈ S
    · rw [sext_of_mem S _ _ h, Function.update_of_ne hij, sext_of_mem S _ _ h]
    · rw [sext_of_notMem S _ _ h, Function.update_of_ne hij, Function.update_of_ne hij,
        sext_of_notMem S _ _ h]

lemma sext_eq_of_agree (S : Finset ι) {x x' : ∀ i, G i} (h : ∀ i, i ∉ S → x i = x' i) :
    sext S x = sext S x' := by
  funext y i
  by_cases hi : i ∈ S
  · rw [sext_of_mem S _ _ hi, sext_of_mem S _ _ hi]
  · rw [sext_of_notMem S _ _ hi, sext_of_notMem S _ _ hi, h i hi]

lemma sext_self_restrict (S : Finset ι) (w : ∀ i, G i) : sext S w (S.restrict w) = w := by
  rw [sext_restrict]
  exact Finset.piecewise_same S w

/-- The slice of a form on `I` is a form on `I ∩ S`, in the index type `↥S`. -/
lemma isFormOn_sliceForm (S : Finset ι) (x : ∀ i, G i) {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) :
    IsFormOn (ι := S) (G := fun i : S => G i.1) p (I.subtype (· ∈ S)) (sliceForm S x f) := by
  refine ⟨fun y y' h => ?_, fun i hi y a b => ?_⟩
  · refine hf.1 _ _ fun i hiI => ?_
    by_cases hS : i ∈ S
    · rw [sext_of_mem S _ _ hS, sext_of_mem S _ _ hS]
      exact h ⟨i, hS⟩ (Finset.mem_subtype.2 hiI)
    · rw [sext_of_notMem S _ _ hS, sext_of_notMem S _ _ hS]
  · have hi' : i.1 ∈ I := Finset.mem_subtype.1 hi
    show f (sext S x (Function.update y i (a + b))) = f (sext S x (Function.update y i a)) +
      f (sext S x (Function.update y i b))
    have e : ∀ c : G i.1, sext S x (Function.update y i c) = Function.update (sext S x y) i.1 c :=
      fun c => sext_update_of_mem S x y i.2 c
    rw [e, e, e]
    exact hf.2 i.1 hi' _ a b

/-- A form on `S` has full support in the index type `↥S`. -/
lemma isFormOn_sliceForm_self (S : Finset ι) (x : ∀ i, G i) {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p S f) :
    IsFormOn (ι := S) (G := fun i : S => G i.1) p Finset.univ (sliceForm S x f) := by
  have h := isFormOn_sliceForm S x hf
  have e : S.subtype (· ∈ S) = Finset.univ := by
    ext i
    simp
  rwa [e] at h

/-- The bias of a form on `S` equals the bias of its slice. -/
lemma bias_sliceForm (S : Finset ι) (x : ∀ i, G i) {f : (∀ i, G i) → ZMod p} (hf : IsFormOn p S f) :
    bias p f = bias (ι := S) (G := fun i : S => G i.1) p (sliceForm S x f) := by
  classical
  unfold bias
  have h1 : ∀ w : ∀ i, G i, ep p (f w) = ep p (sliceForm S x f (S.restrict w)) := by
    intro w
    congr 1
    refine hf.1 _ _ fun i hi => ?_
    rw [sext_restrict, Finset.piecewise_eq_of_mem _ _ _ hi]
  simp_rw [h1]
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) G
  rw [Fintype.expect_equiv e (fun w => ep p (sliceForm S x f (S.restrict w)))
    (fun q => ep p (sliceForm S x f q.1)) (fun w => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp [Finset.expect_const]

/-- `x ↦ f (z_S, x_{ι∖S})` is a form on `I ∖ S`. -/
lemma isFormOn_piecewise (S : Finset ι) (z : ∀ i, G i) {I : Finset ι} {f : (∀ i, G i) → ZMod p}
    (hf : IsFormOn p I f) : IsFormOn p (I \ S) (fun x => f (S.piecewise z x)) := by
  refine ⟨fun x y h => ?_, fun i hi x a b => ?_⟩
  · refine hf.1 _ _ fun i hiI => ?_
    by_cases hS : i ∈ S
    · rw [Finset.piecewise_eq_of_mem _ _ _ hS, Finset.piecewise_eq_of_mem _ _ _ hS]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hS, Finset.piecewise_eq_of_notMem _ _ _ hS]
      exact h i (Finset.mem_sdiff.2 ⟨hiI, hS⟩)
  · obtain ⟨hiI, hS⟩ := Finset.mem_sdiff.1 hi
    simp only [← Finset.update_piecewise_of_notMem S z x hS]
    exact hf.2 i hiI _ a b

/-- The quasirandomness threshold of the extension theorem `qr_extension` for arity `k` and `N` forms. -/
def Tq (p k N : ℕ) : ℝ :=
  1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹

lemma Tq_mono {a k N N' : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) (hN : N' ≤ N) : Tq p k N ≤ Tq p a N' := by
  unfold Tq
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hak' : (a : ℝ) ≤ k := by exact_mod_cast hak
  have hX : (2 * a ^ 2 + a + 1) * (N' + 1) * 2 ^ (2 * a + 3) ≤
      (2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3) := by
    have h1 : 2 ^ (2 * a + 3) ≤ 2 ^ (2 * k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
    gcongr
  have hpow : ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹ ≤
      ((p : ℝ) ^ ((2 * a ^ 2 + a + 1) * (N' + 1) * 2 ^ (2 * a + 3)))⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ hp hX
  have hc : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (2 * (a : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact mul_le_mul hc hpow (by positivity) (by positivity)

lemma Tq_le_inv_pow {k N a R : ℕ} (hk : 1 ≤ k) (hR : a * R ≤ k * (N + 1)) :
    Tq p k N ≤ ((p : ℝ) ^ (a * R))⁻¹ := by
  unfold Tq
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX : a * R ≤ (2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3) := by
    have h1 : 1 ≤ 2 ^ (2 * k + 3) := Nat.one_le_two_pow
    have h2 : k ≤ 2 * k ^ 2 + k + 1 := by nlinarith
    calc a * R ≤ k * (N + 1) := hR
      _ ≤ (2 * k ^ 2 + k + 1) * (N + 1) := Nat.mul_le_mul_right _ h2
      _ ≤ (2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3) := Nat.le_mul_of_pos_right _ h1
  have hpow : ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹ ≤
      ((p : ℝ) ^ (a * R))⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ hp hX
  have hc : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  calc 1 / (2 * (k : ℝ) ^ 2) * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹
      ≤ 1 * ((p : ℝ) ^ ((2 * k ^ 2 + k + 1) * (N + 1) * 2 ^ (2 * k + 3)))⁻¹ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact hpow

section Fam

variable {ι' : Type} [DecidableEq ι'] {G' : ι' → Type} [∀ i, AddCommGroup (G' i)]

/-- A mixed-linear map from a family of forms indexed by a finite type. -/
def mlmOfFam {κ : Type} [Fintype κ] (supp : κ → Finset ι') (comp : κ → (∀ i, G' i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) : MixedLinearMap p G' (Fintype.card κ) where
  supp t := supp ((Fintype.equivFin κ).symm t)
  comp t := comp ((Fintype.equivFin κ).symm t)
  isFormOn _ := h _

lemma mem_zeroSet_mlmOfFam {κ : Type} [Fintype κ] {supp : κ → Finset ι'} {comp : κ → (∀ i, G' i) → ZMod p}
    {h : ∀ k, IsFormOn p (supp k) (comp k)} {x : ∀ i, G' i} :
    x ∈ (mlmOfFam supp comp h).zeroSet ↔ ∀ k, comp k x = 0 := by
  constructor
  · intro hx k
    simpa [mlmOfFam] using hx (Fintype.equivFin κ k)
  · intro hx t
    exact hx _

/-- `Z` is the zero set of a mixed-linear map with at most `r` components, all of whose coordinate sets satisfy `P`. -/
def VarSet (p : ℕ) (P : Finset ι' → Prop) (r : ℕ) (Z : Set (∀ i, G' i)) : Prop :=
  ∃ r' : ℕ, r' ≤ r ∧ ∃ γ : MixedLinearMap p G' r', (∀ j, P (γ.supp j)) ∧ γ.zeroSet = Z

variable {P : Finset ι' → Prop} {r r₁ r₂ : ℕ} {Z Z₁ Z₂ : Set (∀ i, G' i)}

lemma VarSet.univ (p : ℕ) (P : Finset ι' → Prop) (r : ℕ) : VarSet p P r (Set.univ : Set (∀ i, G' i)) :=
  ⟨0, Nat.zero_le _, MixedLinearMap.empty, fun j => Fin.elim0 j, MixedLinearMap.zeroSet_empty⟩

lemma VarSet.mono_count (h : VarSet p P r₁ Z) (hr : r₁ ≤ r₂) : VarSet p P r₂ Z := by
  obtain ⟨r', h1, γ, h2, h3⟩ := h
  exact ⟨r', h1.trans hr, γ, h2, h3⟩

lemma VarSet.inter (h₁ : VarSet p P r₁ Z₁) (h₂ : VarSet p P r₂ Z₂) : VarSet p P (r₁ + r₂) (Z₁ ∩ Z₂) := by
  obtain ⟨a₁, ha₁, γ₁, hP₁, hz₁⟩ := h₁
  obtain ⟨a₂, ha₂, γ₂, hP₂, hz₂⟩ := h₂
  refine ⟨a₁ + a₂, Nat.add_le_add ha₁ ha₂, γ₁.append γ₂, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [MixedLinearMap.append] using hP₁ j
    · simpa [MixedLinearMap.append] using hP₂ j
  · rw [MixedLinearMap.zeroSet_append, hz₁, hz₂]

lemma VarSet.congr (h : VarSet p P r Z₁) (e : Z₁ = Z₂) : VarSet p P r Z₂ := e ▸ h

lemma VarSet.mono_pred {P' : Finset ι' → Prop} (h : VarSet p P r Z) (hP : ∀ I, P I → P' I) : VarSet p P' r Z := by
  obtain ⟨r', h1, γ, h2, h3⟩ := h
  exact ⟨r', h1, γ, fun j => hP _ (h2 j), h3⟩

lemma varSet_of_fam {κ : Type} [Fintype κ] (supp : κ → Finset ι') (comp : κ → (∀ i, G' i) → ZMod p)
    (h : ∀ k, IsFormOn p (supp k) (comp k)) (hP : ∀ k, P (supp k)) (hc : Fintype.card κ ≤ r) :
    VarSet p P r {x | ∀ k, comp k x = 0} := by
  refine ⟨Fintype.card κ, hc, mlmOfFam supp comp h, fun j => hP _, ?_⟩
  ext x
  exact mem_zeroSet_mlmOfFam

/-- A variety all of whose coordinate sets avoid `S` does not depend on the `S`-coordinates. -/
lemma VarSet.indep (h : VarSet p P r Z) (S : Finset ι') (hP : ∀ I, P I → Disjoint I S)
    {x x' : ∀ i, G' i} (hxx : ∀ i, i ∉ S → x i = x' i) (hx : x ∈ Z) : x' ∈ Z := by
  obtain ⟨r', -, γ, h2, h3⟩ := h
  rw [← h3] at hx ⊢
  intro j
  rw [← hx j]
  exact ((γ.isFormOn j).1 x' x fun i hi => (hxx i (Finset.disjoint_left.1 (hP _ (h2 j)) hi)).symm)

end Fam

end RestrictedAPInverse.Extension
