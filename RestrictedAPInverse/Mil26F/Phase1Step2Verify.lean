module

public import RestrictedAPInverse.Mil26F.Phase1Step2VerifyIndep
public import RestrictedAPInverse.Mil26F.Phase1Step1Prop
public import RestrictedAPInverse.Mil26E.Basic
public import RestrictedAPInverse.Mil26E.DenseLowCodim
public import RestrictedAPInverse.Mil26E.PosCor

/-!
# [Mil26] Phase 1, Step 1.2: verification that the tuples are respected

Verification of respectedness in `phase1step2prop` ([Mil26] L1303-L1314): `verify_respected`, with the supporting lemmas

* `exists_mixed_zeroSet_univ`: the zero set of a global multilinear map `Φ : G_{[k]} → H` is the zero set of a mixed-linear
  map all of whose forms are defined on all coordinates (needed to apply `Mil26E.poscorvars`; the statement of
  `Mil26E.exists_mixed_zeroSet_of_multilinearMap` does not record the support).
* `restrictSub`: the restriction of a mixed-linear map to a product of submodules `∏ S_i`.
* `exists_point_in_prod_variety` (`Mil26.lowcodsize` applied inside `P`): if every `S_i = span(e_i)` has `r` independent
  generators and `k p^{kR} < p^r`, a homogeneous variety `W = {γ = 0}` with `R` forms meets `P ∖ 𝖹`
  (`|W ∩ P| ≥ p^{-kR}|P|` by `lowcodsize` for the restricted map, `|P ∩ 𝖹| ≤ k p^{-r}|P|`, L1309-L1311).

`verify_respected` takes the outcomes of the previous steps as hypotheses (`hker` from `iteration_indep`, `hν` from
`choose_xprime`, `hlow` from `densetolowcodim_map`), so that the choice of constants is made in `Phase1Step2Prop`.

Deviation from the printed proof (L1308-L1311): the printed argument takes `dim W_i = r` exactly. The random model of
`Phase1Step2RandomPair` only has `dim ≤ r`, and a degenerate `P` (`P ⊆ 𝖹`) kills every `ψ_j` vacuously; this is repaired by
requiring independent generators (`Phase1Step2VerifyIndep`).
-/

@[expose] public noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace RestrictedAPInverse.Mil26F

open Finset RestrictedAPInverse

section Univ

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

/-- The zero set of a global multilinear map into a finite `F_p`-vector space is the zero set of a mixed-linear map all of
whose components are forms on all coordinates (the coordinate forms of `Φ` in a basis of `H`). -/
theorem exists_mixed_zeroSet_univ {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Finite H]
    (Φ : (∀ i, G i) → H) (hΦ : IsMultilinearOn Set.univ Φ) :
    ∃ (r : ℕ) (β : MixedLinearMap p G r), (∀ j, β.supp j = Finset.univ) ∧ β.zeroSet = {x | Φ x = 0} := by
  have : Module.Finite (ZMod p) H := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) H
  refine ⟨Module.finrank (ZMod p) H, ⟨fun _ => Finset.univ, fun j x => b.equivFun (Φ x) j, fun j => ?_⟩,
    fun _ => rfl, ?_⟩
  · refine ⟨fun x y h => ?_, fun i _ x a c => ?_⟩
    · have : x = y := funext fun i => h i (Finset.mem_univ i)
      rw [this]
    · have := hΦ i x a c trivial trivial trivial
      show b.equivFun (Φ (Function.update x i (a + c))) j =
        b.equivFun (Φ (Function.update x i a)) j + b.equivFun (Φ (Function.update x i c)) j
      rw [← this, map_add, Pi.add_apply]
  · ext x
    simp only [MixedLinearMap.zeroSet, Set.mem_ofPred_eq]
    constructor
    · intro h
      have : b.equivFun (Φ x) = 0 := funext h
      exact (LinearEquiv.map_eq_zero_iff _).1 this
    · intro h j
      show b.equivFun (Φ x) j = 0
      rw [h]; simp

end Univ

section Restrict

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)]

lemma coe_update_sub (S : ∀ i, Submodule (ZMod p) (G i)) (y : ∀ i, ↥(S i)) (i : ι) (a : ↥(S i)) :
    (fun j => ((Function.update y i a j : ↥(S j)) : G j)) =
      Function.update (fun j => ((y j : ↥(S j)) : G j)) i (a : G i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- The restriction of a mixed-linear map to the product `∏ S_i` of submodules. -/
def restrictSub (S : ∀ i, Submodule (ZMod p) (G i)) {R : ℕ} (γ : MixedLinearMap p G R) :
    MixedLinearMap p (fun i => ↥(S i)) R where
  supp := γ.supp
  comp j y := γ.comp j (fun i => (y i : G i))
  isFormOn j := by
    refine ⟨fun x y h => (γ.isFormOn j).1 _ _ fun i hi => congrArg Subtype.val (h i hi), fun i hi x a b => ?_⟩
    have h := (γ.isFormOn j).2 i hi (fun j => ((x j : ↥(S j)) : G j)) (a : G i) (b : G i)
    simp only [coe_update_sub, Submodule.coe_add]
    exact h

open Classical in
/-- **A point of `W ∩ P ∖ 𝖹`** ([Mil26] L1308-L1311): let `S_i = span(e_{i,1..r})` with independent generators and let
`γ` be homogeneous with `R` forms. If `k p^{kR} < p^r`, there is `y ∈ {γ = 0}` with `y_i ∈ S_i` and `y_i ≠ 0` for all `i`. -/
theorem exists_point_in_prod_variety {R r : ℕ} (γ : MixedLinearMap p G R) (hγ : γ.IsHomogeneous)
    (e : ∀ i, Fin r → G i) (hind : ∀ i, IndepVecs (p := p) (e i))
    (hr : Fintype.card ι * p ^ (Fintype.card ι * R) < p ^ r) :
    ∃ y ∈ γ.zeroSet, InProd (p := p) e y ∧ ∀ i, y i ≠ 0 := by
  let S : ∀ i, Submodule (ZMod p) (G i) := fun i => Submodule.span (ZMod p) (Set.range (e i))
  let γ' := restrictSub S γ
  have hγ' : γ'.IsHomogeneous := hγ
  have hlow := Mil26E.lowcodsize γ' hγ'
  set P := Fintype.card (∀ i, ↥(S i)) with hP
  set Z := (Finset.univ.filter fun y => y ∈ γ'.zeroSet) with hZ
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hPpos : 0 < P := Fintype.card_pos
  have hlowN : P ≤ p ^ (Fintype.card ι * R) * Z.card := by
    have h1 : (P : ℝ) ≤ ((p : ℝ) ^ (Fintype.card ι * R)) * Z.card := by
      have hpp : (0 : ℝ) < (p : ℝ) ^ (Fintype.card ι * R) := by positivity
      have := mul_le_mul_of_nonneg_left hlow hpp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpp.ne', one_mul] at this
    exact_mod_cast h1
  by_contra hcon
  push Not at hcon
  have hZsub : Z ⊆ (Finset.univ : Finset ι).biUnion fun i => Finset.univ.filter fun y : (∀ i, ↥(S i)) => y i = 0 := by
    intro y hy
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨i, hi⟩ : ∃ i, y i = 0 := by
      obtain ⟨i, hi⟩ := hcon (fun i => (y i : G i)) hy (fun i => (y i).2)
      exact ⟨i, Subtype.ext hi⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simpa using hi⟩
  have hfib : ∀ i, (Finset.univ.filter fun y : (∀ i, ↥(S i)) => y i = 0).card * p ^ r ≤ P := by
    intro i
    have hsurj : Function.Surjective (Pi.evalAddMonoidHom (fun i => ↥(S i)) i) := by
      intro a
      exact ⟨Pi.single i a, by simp⟩
    have := card_fiber_mul_card (Pi.evalAddMonoidHom (fun i => ↥(S i)) i) hsurj 0
    have hspan : p ^ r ≤ Fintype.card ↥(S i) := by
      rw [Fintype.card_subtype]
      exact pow_le_card_span (e i) (hind i)
    calc _ ≤ (Finset.univ.filter fun y : (∀ i, ↥(S i)) => y i = 0).card * Fintype.card ↥(S i) :=
          Nat.mul_le_mul_left _ hspan
      _ = P := by simpa [P] using this
  have hZle : Z.card * p ^ r ≤ Fintype.card ι * P := by
    calc Z.card * p ^ r ≤ (∑ i : ι, (Finset.univ.filter fun y : (∀ i, ↥(S i)) => y i = 0).card) * p ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hZsub).trans Finset.card_biUnion_le)
      _ = ∑ i : ι, (Finset.univ.filter fun y : (∀ i, ↥(S i)) => y i = 0).card * p ^ r := by rw [Finset.sum_mul]
      _ ≤ ∑ _i : ι, P := Finset.sum_le_sum fun i _ => hfib i
      _ = _ := by simp
  have hZpos : 0 < Z.card := by
    rcases Nat.eq_zero_or_pos Z.card with h | h
    · rw [h] at hlowN; omega
    · exact h
  have h2 : Z.card * p ^ r ≤ Fintype.card ι * (p ^ (Fintype.card ι * R) * Z.card) :=
    hZle.trans (Nat.mul_le_mul_left _ hlowN)
  have h3 : Fintype.card ι * (p ^ (Fintype.card ι * R)) * Z.card < p ^ r * Z.card :=
    Nat.mul_lt_mul_of_pos_right hr hZpos
  nlinarith

end Restrict

section Verify

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] [Fintype ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, Module (ZMod p) (G i)] [∀ i, Fintype (G i)] {H : Type} [AddCommGroup H] [Module (ZMod p) H] [Fintype H]

lemma isMultilinearOn_sub {f g : (∀ i, G i) → H} (hf : IsMultilinearOn Set.univ f) (hg : IsMultilinearOn Set.univ g) :
    IsMultilinearOn Set.univ (fun z => f z - g z) := by
  intro i x a b _ _ _
  have e1 := hf i x a b trivial trivial trivial
  have e2 := hg i x a b trivial trivial trivial
  simp only
  rw [← e1, ← e2]
  abel

lemma isMultilinearOn_altMap {G₀ : Type} [AddCommGroup G₀] (φ : G₀ → (∀ i, G i) → H) {n : ℕ} (x : Fin n → G₀)
    (hφ : ∀ i, IsMultilinearOn Set.univ (φ (x i))) : IsMultilinearOn Set.univ (altMap φ x) := by
  intro i₀ y a b _ _ _
  simp only [altMap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← smul_add, hφ t i₀ y a b trivial trivial trivial]

open Classical in
/-- **Verification of respectedness in `phase1step2prop`** ([Mil26] L1303-L1314), the verification that every additive `2d`-tuple of
`X'` is respected, for given data. The hypotheses are the outcomes of the previous steps:

* `hyp`: every additive `2d`-tuple of `X'` has a `j` with `|Z(∑ (-1)^i φ_{x_i} - ψ_j)| ≥ c |G_{[k]}|` (the hypothesis of
  `phase1step2prop`);
* `hker` (`iteration_indep`): every `j` with `|Z(ψ_j)| ≤ η |G_{[k]}|` is killed by some pair `(ω_a)` with independent `e_a`;
* `hν` (`choose_xprime`): `π_a ∘ φ_x` agrees with `ν_a` on `P_a` for every `x ∈ X'`;
* `hlow`: the density-`c` zero set of a global multilinear map contains a homogeneous variety of codimension `≤ R₀`
  (`Mil26E.densetolowcodim_map`, with `R₀ = C log(2c⁻¹)`);
* `hr`: `k p^{kR₀} < p^r`.

Conclusion: `|Z(∑ (-1)^i φ_{x_i})| ≥ η c |G_{[k]}|`. Case `j ∉ J` by `Mil26E.poscorvars`; case `j ∈ J` by a point of
`W ∩ P ∖ 𝖹` (`exists_point_in_prod_variety`). -/
theorem verify_respected {G₀ : Type} [AddCommGroup G₀] (X' : Finset G₀) (φ : G₀ → (∀ i, G i) → H)
    (hφ : ∀ x ∈ X', IsMultilinearOn Set.univ (φ x)) {m : ℕ} (ψ : Fin m → (∀ i, G i) → H)
    (hψ : ∀ j, IsMultilinearOn Set.univ (ψ j)) (c η : ℝ) (hc : 0 ≤ c) (d : ℕ)
    (hyp : ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X') → IsAdditiveTuple x →
      ∃ j, c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun z => altMap φ x z = ψ j z).card : ℝ))
    (R₀ : ℕ)
    (hlow : ∀ Φ : (∀ i, G i) → H, IsMultilinearOn Set.univ Φ →
      c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun z => Φ z = 0).card : ℝ) →
      ∃ R : ℕ, R ≤ R₀ ∧ ∃ γ : MixedLinearMap p G R, γ.IsHomogeneous ∧ γ.zeroSet ⊆ {z | Φ z = 0})
    (r s ℓ : ℕ) (ω : Fin ℓ → RPair p G H r s)
    (hker : ∀ j, ((Finset.univ.filter fun z => ψ j z = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i) →
      ∃ a, PairKills (ψ j) (ω a) ∧ ∀ i, IndepVecs (p := p) ((ω a).1 i))
    (ν : Fin ℓ → (∀ i, G i) → (Fin s → ZMod p))
    (hν : ∀ x ∈ X', ∀ a, ∀ y : ∀ i, G i, InProd (p := p) (ω a).1 y → (ω a).2 (φ x y) = ν a y)
    (hr : Fintype.card ι * p ^ (Fintype.card ι * R₀) < p ^ r) :
    ∀ x : Fin (2 * d) → G₀, (∀ i, x i ∈ X') → IsAdditiveTuple x →
      η * c * (Fintype.card (∀ i, G i) : ℝ) ≤ ((Finset.univ.filter fun z => altMap φ x z = 0).card : ℝ) := by
  intro x hx hadd
  obtain ⟨j, hj⟩ := hyp x hx hadd
  have hmulx : IsMultilinearOn Set.univ (altMap φ x) := isMultilinearOn_altMap φ x fun i => hφ _ (hx i)
  have hGpos : (0 : ℝ) < Fintype.card (∀ i, G i) := by exact_mod_cast Fintype.card_pos
  by_cases hJ : ((Finset.univ.filter fun z => ψ j z = 0).card : ℝ) ≤ η * Fintype.card (∀ i, G i)
  · -- the pair kills `ψ_j`: contradiction
    exfalso
    obtain ⟨a, hkill, hind⟩ := hker j hJ
    have hΦ : IsMultilinearOn Set.univ (fun z => altMap φ x z - ψ j z) := isMultilinearOn_sub hmulx (hψ j)
    have hΦc : c * (Fintype.card (∀ i, G i) : ℝ) ≤
        ((Finset.univ.filter fun z => (fun z => altMap φ x z - ψ j z) z = 0).card : ℝ) := by
      refine le_trans hj (Nat.cast_le.2 (le_of_eq ?_))
      congr 1
      ext z
      simp [sub_eq_zero]
    obtain ⟨R, hR, γ, hγh, hγsub⟩ := hlow _ hΦ hΦc
    have hr' : Fintype.card ι * p ^ (Fintype.card ι * R) < p ^ r := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_)) hr
      exact Nat.mul_le_mul_left _ hR
    obtain ⟨y, hyγ, hyP, hy0⟩ := exists_point_in_prod_variety γ hγh (ω a).1 hind hr'
    have hΦy : altMap φ x y = ψ j y := by
      have := hγsub hyγ
      simpa [sub_eq_zero] using this
    have hπ : (ω a).2 (ψ j y) = 0 := by
      rw [← hΦy]
      simp only [altMap, map_sum, map_zsmul]
      have : ∀ i, (ω a).2 (φ (x i) y) = ν a y := fun i => hν (x i) (hx i) a y hyP
      simp only [this]
      exact alt_const_even d (ν a y)
    obtain ⟨i, hi⟩ := hkill y hyP hπ
    exact hy0 i hi
  · -- `|Z(ψ_j)| > η |G|`: positive correlation of varieties
    push Not at hJ
    obtain ⟨r₁, β, hβs, hβ⟩ := exists_mixed_zeroSet_univ (p := p) (ψ j) (hψ j)
    have hΦ : IsMultilinearOn Set.univ (fun z => altMap φ x z - ψ j z) := isMultilinearOn_sub hmulx (hψ j)
    obtain ⟨r₂, γ, hγs, hγ⟩ := exists_mixed_zeroSet_univ (p := p) _ hΦ
    have hpc := Mil26E.poscorvars β γ hβs hγs
    have e1 : (Finset.univ.filter fun z => z ∈ β.zeroSet) = Finset.univ.filter fun z => ψ j z = 0 := by
      ext z; simp [hβ]
    have e2 : (Finset.univ.filter fun z => z ∈ γ.zeroSet) =
        Finset.univ.filter fun z => altMap φ x z = ψ j z := by
      ext z; simp [hγ, sub_eq_zero]
    have e3 : (Finset.univ.filter fun z => z ∈ β.zeroSet ∧ z ∈ γ.zeroSet) ⊆
        Finset.univ.filter fun z => altMap φ x z = 0 := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hβ, hγ, Set.mem_ofPred_eq, sub_eq_zero] at hz ⊢
      rw [hz.2, hz.1]
    rw [e1, e2] at hpc
    have h3 : ((Finset.univ.filter fun z => z ∈ β.zeroSet ∧ z ∈ γ.zeroSet).card : ℝ) ≤
        ((Finset.univ.filter fun z => altMap φ x z = 0).card : ℝ) := Nat.cast_le.2 (Finset.card_le_card e3)
    have h4 : η * Fintype.card (∀ i, G i) * (c * Fintype.card (∀ i, G i)) ≤
        ((Finset.univ.filter fun z => ψ j z = 0).card : ℝ) *
          ((Finset.univ.filter fun z => altMap φ x z = ψ j z).card : ℝ) := by
      refine mul_le_mul hJ.le hj (by positivity) (Nat.cast_nonneg _)
    have h5 : η * c * (Fintype.card (∀ i, G i) : ℝ) * Fintype.card (∀ i, G i) ≤
        ((Finset.univ.filter fun z => altMap φ x z = 0).card : ℝ) * Fintype.card (∀ i, G i) := by
      calc _ = η * Fintype.card (∀ i, G i) * (c * Fintype.card (∀ i, G i)) := by ring
        _ ≤ _ := h4
        _ ≤ _ := hpc
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hGpos.le
    exact le_of_mul_le_mul_right h5 hGpos

end Verify

end RestrictedAPInverse.Mil26F
